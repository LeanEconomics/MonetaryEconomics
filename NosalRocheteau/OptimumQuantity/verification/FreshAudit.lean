import NRMoneyInEquilibrium.MoneyDemand
import NREnvironment.Env
import NRMoneyInEquilibrium.NashDemand
import NRMoneyInEquilibrium.Proportional
import NRMoneyInEquilibrium.Walrasian
import NRMoneyInEquilibrium.CompetitivePosting
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Deriv
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Optimality of the Friedman rule

Nosal and Rocheteau (2011), Chapter 6 "The Optimum Quantity of Money", Section 6.1
"Optimality of the Friedman Rule", pp. 129–132, eqs. (6.1)–(6.8), Fig. 6.2.

Money grows at the gross rate `γ = M_{t+1}/M_t`, injected as lump-sum transfers
`T = φ_t (M_{t+1} − M_t) = (γ − 1) φ_t M_t` (`transfer_eq`). In a steady state
`φ_t M_t = φ_{t+1} M_{t+1}`, so `φ_t = γ φ_{t+1}` (`phi_eq_of_steady`). Substituting the budget
constraint (6.2) and (6.3) into (6.1) gives (6.4) (`cm_objective_eq`); linearity of `W^b`
gives (6.5) (`dm_value_eq`); and (6.4)–(6.5) reduce to the money-demand problem (6.6)
`max_z −i z + σ S(z)` with `i = γ/β − 1` (`nominalRate`, `inner_eq_demandObj`,
`isMaxOn_inner_iff`), so `1 + i = (1 + r) γ` (`one_add_nominalRate`). The price of an illiquid
nominal bond is `ω = β/γ` (`bondPrice`, `bondPrice_spec`) and `i = 1/ω − 1 = (γ − β)/β`
(`nominalRate_eq_bondPrice`, `nominalRate_eq_div`).

**Printed error 1 (p. 131).** The book's chain ends "`= (1 + r)γ`"; the correct end is
`(1 + r)γ − 1` (`nominalRate_eq_one_add_rate_mul_sub`). At `γ = 1`, `β = 9/10`: `i = 1/9`, while
`(1 + r)γ = 10/9` (`printed_nominalRate_false`).

With take-it-or-leave-it offers (the core `TakeItOrLeaveIt.tioli`), (6.6) is (6.7)
`max_{q ∈ [0, q*]} −i c(q) + σ(u(q) − c(q))` (`obj67`, `demandObj_c_eq`), whose unique solution
for `i > 0` is the root `q(i)` of (6.8) `u'(q)/c'(q) = 1 + i/σ` (`obj67_isMaxOn_iff`,
`ratio_qD_68`, `existsUnique_68`). The equilibrium quantity `qEq` is the quantity traded at the
chosen real balances: `qEq(i) ∈ (0, q*)` for `i > 0`, `qEq(0) = q*` (the Friedman rule attains the
first best, `qEq_zero`, and every solution of (6.6) at `i = 0` trades `q*`,
`tq_of_isMaxOn_zero`), `qEq` strictly decreasing on `[0, ∞)` (`qEq_strictAntiOn`), and
`qEq(i) → q*` as `i → 0` (`tendsto_qEq`). Welfare `σ (u − c)(qEq(i))` is strictly decreasing in
`i ≥ 0` (`welfare_strictAntiOn`), so the Friedman rule `i = 0`, i.e. `γ = β = 1/(1 + r) < 1`, is the
unique optimal policy (`friedman_rule_optimal`, `friedman_rule_gamma`, `welfareGamma_strictAntiOn`).
For `γ < β` the buyer's problem has no solution, so there is no equilibrium
(`not_exists_of_gamma_lt`). Instance: `u = 2√q`, `c = q` gives `qEq(i) = (σ/(σ + i))²`
(`sqrtLinear_qEq`) and welfare `σ²(σ + 2i)/(σ + i)²` (`sqrtLinear_welfare`).
-/

namespace NosalRocheteau.OptimumQuantity.FriedmanRule

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt

/-! ### The CM problem with money growth, (6.1)–(6.6) -/

/-- Nosal and Rocheteau (2011), p. 130: the real value of the lump-sum transfer,
`T = (γ − 1) φ_t M_t`. -/
def transfer (γ φ M : ℝ) : ℝ := (γ - 1) * φ * M

/-- Nosal and Rocheteau (2011), p. 130: `T = φ_t (M_{t+1} − M_t) = (γ − 1) φ_t M_t` when
`M_{t+1} = γ M_t`. -/
theorem transfer_eq (γ φ M : ℝ) : φ * (γ * M - M) = transfer γ φ M := by
  unfold transfer; ring

/-- Nosal and Rocheteau (2011), p. 129: in a steady state `φ_t M_t = φ_{t+1} M_{t+1}` with
`M_{t+1} = γ M_t` and `M_t > 0`, the price of money satisfies `φ_t = γ φ_{t+1}`. -/
theorem phi_eq_of_steady {φt φt1 M γ : ℝ} (hM : 0 < M) (h : φt * M = φt1 * (γ * M)) :
    φt = γ * φt1 := by
  have h' : (φt - γ * φt1) * M = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h1 | h1
  · linarith
  · exact absurd h1 hM.ne'

/-- Nosal and Rocheteau (2011), p. 129: the gross rate of return on money in a steady state is
`φ_{t+1}/φ_t = γ⁻¹`. -/
theorem return_eq_of_steady {φt φt1 M γ : ℝ} (hM : 0 < M) (hφ : φt ≠ 0)
    (h : φt * M = φt1 * (γ * M)) : φt1 / φt = γ⁻¹ := by
  have h1 := phi_eq_of_steady hM h
  have h0 : φt1 ≠ 0 := by
    rintro h0
    apply hφ
    rw [h1, h0, mul_zero]
  rw [h1, div_mul_cancel_right₀ h0]

/-- Nosal and Rocheteau (2011), eqs. (6.1)–(6.4), p. 130: on the budget constraint (6.2)
`x + φ_t m' = y + z + T` with `z' = φ_{t+1} m'` (6.3) and `φ_t = γ φ_{t+1}`, the CM objective
`x − y + β V^b(z')` equals `z + T + [−γ z' + β V^b(z')]`, the objective of (6.4). -/
theorem cm_objective_eq {x y z z' T φt φt1 m' γ β : ℝ} (V : ℝ → ℝ)
    (hbud : x + φt * m' = y + z + T) (hz' : z' = φt1 * m') (hφ : φt = γ * φt1) :
    x - y + β * V z' = z + T + (-γ * z' + β * V z') := by
  subst hz' hφ
  linear_combination hbud

/-- Nosal and Rocheteau (2011), eq. (6.5), p. 130: with `W^b(z) = z + W^b(0)` linear, the DM value
`σ [u(q) + W^b(z − d)] + (1 − σ) W^b(z)` equals `σ [u(q) − d] + W^b(z)`. -/
theorem dm_value_eq {σ uq d z W0 : ℝ} (W : ℝ → ℝ) (hW : ∀ x, W x = x + W0) :
    σ * (uq + W (z - d)) + (1 - σ) * W z = σ * (uq - d) + W z := by
  rw [hW (z - d), hW z]
  ring

/-- Nosal and Rocheteau (2011), eq. (6.6), p. 131: the nominal interest rate `i = γ/β − 1`. -/
noncomputable def nominalRate (β γ : ℝ) : ℝ := γ / β - 1

/-- Nosal and Rocheteau (2011), eq. (6.6), p. 131: `1 + i = (1 + r) γ` with `r = β⁻¹ − 1`. -/
theorem one_add_nominalRate {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    1 + nominalRate β γ = (1 + Env.rate β) * γ := by
  unfold nominalRate Env.rate
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 131 (corrected): `i = (1 + r) γ − 1`. -/
theorem nominalRate_eq_one_add_rate_mul_sub {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    nominalRate β γ = (1 + Env.rate β) * γ - 1 := by
  linarith [one_add_nominalRate hβ γ]

/-- Nosal and Rocheteau (2011), p. 131: `i = (γ − β)/β`. -/
theorem nominalRate_eq_div {β : ℝ} (hβ : 0 < β) (γ : ℝ) : nominalRate β γ = (γ - β) / β := by
  unfold nominalRate
  field_simp

/-- Nosal and Rocheteau (2011), p. 131: the dollar price `ω = β/γ` of a one-period illiquid
nominal bond paying one dollar next period. -/
noncomputable def bondPrice (β γ : ℝ) : ℝ := β / γ

/-- Nosal and Rocheteau (2011), p. 131: `ω_{t−1} φ_{t−1} = β φ_t` when `φ_{t−1} = γ φ_t`
(agents are indifferent between holding and not holding the bond). -/
theorem bondPrice_spec {β γ φ φprev : ℝ} (hγ : γ ≠ 0) (hφ : φprev = γ * φ) :
    bondPrice β γ * φprev = β * φ := by
  rw [hφ, bondPrice]
  field_simp

/-- Nosal and Rocheteau (2011), p. 131: the bond price is the unique `ω` with `ω φ_{t−1} = β φ_t`
when `φ_{t−1} = γ φ_t ≠ 0`. -/
theorem eq_bondPrice {β γ φ φprev ω : ℝ} (hφ0 : φ ≠ 0) (hγ : γ ≠ 0) (hφ : φprev = γ * φ)
    (hω : ω * φprev = β * φ) : ω = bondPrice β γ := by
  rw [hφ] at hω
  rw [bondPrice, eq_div_iff hγ]
  have : (ω * γ - β) * φ = 0 := by linear_combination hω
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hφ0

/-- Nosal and Rocheteau (2011), p. 131: `i = 1/ω − 1`. -/
theorem nominalRate_eq_bondPrice (β γ : ℝ) :
    nominalRate β γ = 1 / bondPrice β γ - 1 := by
  unfold nominalRate bondPrice
  rw [one_div_div]

/-- Nosal and Rocheteau (2011), p. 131, printed error 1: the printed chain
"`i = (γ − β)/β = (1 + r)γ`" is false: at `β = 9/10`, `γ = 1`, `i = 1/9` while
`(1 + r) γ = 10/9`. -/
theorem printed_nominalRate_false :
    nominalRate (9 / 10) 1 = 1 / 9 ∧ (1 + Env.rate (9 / 10)) * 1 = 10 / 9 ∧
      nominalRate (9 / 10) 1 ≠ (1 + Env.rate (9 / 10)) * 1 := by
  have h1 : nominalRate (9 / 10) 1 = 1 / 9 := by unfold nominalRate; norm_num
  have h2 : (1 + Env.rate (9 / 10)) * 1 = 10 / 9 := by unfold Env.rate; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Nosal and Rocheteau (2011), p. 131: `i ≥ 0` iff `γ ≥ β`. -/
theorem nominalRate_nonneg_iff {β γ : ℝ} (hβ : 0 < β) : 0 ≤ nominalRate β γ ↔ β ≤ γ := by
  rw [nominalRate_eq_div hβ, div_nonneg_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · linarith
    · linarith
  · intro h; left; exact ⟨by linarith, hβ.le⟩

/-- Nosal and Rocheteau (2011), p. 131: `i > 0` iff `γ > β`. -/
theorem nominalRate_pos_iff {β γ : ℝ} (hβ : 0 < β) : 0 < nominalRate β γ ↔ β < γ := by
  rw [nominalRate_eq_div hβ]
  constructor
  · intro h; by_contra h'; push Not at h'
    exact absurd h (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hβ.le))
  · intro h; exact div_pos (by linarith) hβ

/-- Nosal and Rocheteau (2011), p. 131: `i` is strictly increasing in `γ`. -/
theorem nominalRate_strictMono {β : ℝ} (hβ : 0 < β) : StrictMono (nominalRate β) := by
  intro x y hxy
  unfold nominalRate
  have := div_lt_div_of_pos_right hxy hβ
  linarith

/-- Nosal and Rocheteau (2011), eqs. (6.4)–(6.6), p. 131: with `V^b(z) = σ S(z) + z + W^b(0)`
((6.5) with linear `W^b`), the objective of (6.4) is `β` times the objective of (6.6) plus a
constant: `−γ z + β V^b(z) = β [−i z + σ S(z)] + β W^b(0)`. -/
theorem inner_eq_demandObj {β γ σ : ℝ} (hβ : 0 < β) (S : ℝ → ℝ) (W0 z : ℝ) :
    -γ * z + β * (σ * S z + z + W0) = β * demandObj S σ (nominalRate β γ) z + β * W0 := by
  unfold demandObj nominalRate
  field_simp
  ring

/-- Nosal and Rocheteau (2011), eq. (6.6), p. 131: maximising `f = a g + b` with `a > 0` is
maximising `g`. -/
theorem isMaxOn_affine_iff {f g : ℝ → ℝ} {s : Set ℝ} {a b z : ℝ} (ha : 0 < a)
    (h : ∀ x, f x = a * g x + b) : IsMaxOn f s z ↔ IsMaxOn g s z := by
  simp only [isMaxOn_iff, h]
  constructor
  · intro H x hx
    have := H x hx
    exact le_of_mul_le_mul_left (by linarith) ha
  · intro H x hx
    have := mul_le_mul_of_nonneg_left (H x hx) ha.le
    linarith

/-- Nosal and Rocheteau (2011), eqs. (6.4)–(6.6), p. 131: the buyer's choice of real balances in
(6.4) solves (6.6), `max_{z ≥ 0} −i z + σ S(z)`, and conversely. -/
theorem isMaxOn_inner_iff {β γ σ : ℝ} (hβ : 0 < β) (S : ℝ → ℝ) (W0 z : ℝ) :
    IsMaxOn (fun x => -γ * x + β * (σ * S x + x + W0)) (Set.Ici 0) z ↔
      IsMaxOn (demandObj S σ (nominalRate β γ)) (Set.Ici 0) z :=
  isMaxOn_affine_iff hβ (fun x => inner_eq_demandObj hβ S W0 x)

variable {P : DMPrefs} {σ i : ℝ}

/-- Nosal and Rocheteau (2011), p. 132: for `γ < β` (`i < 0`) the buyer's problem (6.6) with
take-it-or-leave-it offers has no solution, so there is no equilibrium. -/
theorem not_exists_of_gamma_lt {β γ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) (hγ : γ < β) :
    ¬ ∃ z, IsMaxOn (demandObj (tS P) σ (nominalRate β γ)) (Set.Ici 0) z := by
  refine tioli_not_exists_of_neg hσ ?_
  rw [nominalRate_eq_div hβ]
  exact div_neg_of_neg_of_pos (by linarith) hβ

/-- Nosal and Rocheteau (2011), eqs. (6.4) and (6.6), p. 132: for `γ < β` the CM problem (6.4)
itself has no solution. -/
theorem not_exists_inner_of_gamma_lt {β γ W0 : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) (hγ : γ < β) :
    ¬ ∃ z, IsMaxOn (fun x => -γ * x + β * (σ * tS P x + x + W0)) (Set.Ici 0) z := by
  rintro ⟨z, hz⟩
  exact not_exists_of_gamma_lt hβ hσ hγ ⟨z, (isMaxOn_inner_iff hβ (tS P) W0 z).mp hz⟩

/-! ### Take-it-or-leave-it: (6.7)–(6.8) -/

variable (P) in
/-- Nosal and Rocheteau (2011), eq. (6.7), p. 131: the objective `−i c(q) + σ [u(q) − c(q)]`. -/
def obj67 (σ i q : ℝ) : ℝ := -i * P.c q + σ * P.surplus q

/-- Nosal and Rocheteau (2011), eqs. (6.6)–(6.7), p. 131: for `q ∈ [0, q*]`, holding
`z = c(q)` gives the objective of (6.6) equal to that of (6.7). -/
theorem demandObj_c_eq {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ P.qstar) :
    demandObj (tS P) σ i (P.c q) = obj67 P σ i q := by
  have hc : P.c q ≤ P.c P.qstar :=
    P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq0) (Set.mem_Ici.mpr P.qstar_pos.le) hq
  unfold demandObj obj67
  rw [tS_eq_g (P.c_nonneg hq0) hc, g_c hq0]

/-- Nosal and Rocheteau (2011), eqs. (6.7)–(6.8), p. 131: for `i, σ > 0`, `q ∈ [0, q*]` solves
(6.7) iff `q = q(i)`, the take-it-or-leave-it money-demand quantity. -/
theorem obj67_isMaxOn_iff (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) {q : ℝ}
    (hq : q ∈ Set.Icc 0 P.qstar) :
    IsMaxOn (obj67 P σ i) (Set.Icc 0 P.qstar) q ↔ q = qD P σ i := by
  have hmem := (qD_mem hS hσ hi).1
  have hz : IsMaxOn (demandObj (tS P) σ i) (Set.Ici 0) (P.c (qD P σ i)) :=
    (tioli_isMaxOn_iff hS hσ hi (P.c_nonneg hmem.1.le)).mpr rfl
  constructor
  · intro hmax
    have hzq : IsMaxOn (demandObj (tS P) σ i) (Set.Ici 0) (P.c q) := by
      intro z (hz0 : 0 ≤ z)
      change demandObj (tS P) σ i z ≤ demandObj (tS P) σ i (P.c q)
      rw [demandObj_c_eq hq.1 hq.2]
      rcases le_or_gt z (P.c P.qstar) with hzc | hzc
      · have hcm : P.cinv z ∈ Set.Icc 0 P.qstar :=
          ⟨P.cinv_nonneg z, by
            have := P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hz0)
              (Set.mem_Ici.mpr (P.c_nonneg P.qstar_pos.le)) hzc
            rwa [P.cinv_c P.qstar_pos.le] at this⟩
        have h1 : demandObj (tS P) σ i z = obj67 P σ i (P.cinv z) := by
          rw [← demandObj_c_eq hcm.1 hcm.2, P.c_cinv hz0]
        rw [h1]
        exact hmax hcm
      · have h1 := demandObj_lt_of_gt (σ := σ) tS_demandShape hi hzc
        have h2 : obj67 P σ i P.qstar ≤ obj67 P σ i q :=
          hmax ⟨P.qstar_pos.le, le_rfl⟩
        rw [demandObj_c_eq P.qstar_pos.le le_rfl] at h1
        linarith
    have heq := (tioli_isMaxOn_iff hS hσ hi (P.c_nonneg hq.1)).mp hzq
    exact P.c_strictMonoOn.injOn (Set.mem_Ici.mpr hq.1) (Set.mem_Ici.mpr hmem.1.le) heq
  · rintro rfl q' hq'
    change obj67 P σ i q' ≤ obj67 P σ i (qD P σ i)
    rw [← demandObj_c_eq hq'.1 hq'.2, ← demandObj_c_eq hmem.1.le hmem.2.le]
    exact hz (Set.mem_Ici.mpr (P.c_nonneg hq'.1))

/-- Nosal and Rocheteau (2011), eq. (6.7), p. 131: for `i, σ > 0`, (6.7) has a unique solution
on `[0, q*]`. -/
theorem existsUnique_obj67 (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) :
    ∃! q, q ∈ Set.Icc 0 P.qstar ∧ IsMaxOn (obj67 P σ i) (Set.Icc 0 P.qstar) q := by
  have hmem := (qD_mem hS hσ hi).1
  have hI : qD P σ i ∈ Set.Icc 0 P.qstar := ⟨hmem.1.le, hmem.2.le⟩
  exact ⟨qD P σ i, ⟨hI, (obj67_isMaxOn_iff hS hσ hi hI).mpr rfl⟩,
    fun q hq => (obj67_isMaxOn_iff hS hσ hi hq.1).mp hq.2⟩

/-- Nosal and Rocheteau (2011), eq. (6.8), p. 131: the solution of (6.7) satisfies
`u'(q)/c'(q) = 1 + i/σ`. -/
theorem ratio_qD_68 (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) :
    ratio P (qD P σ i) = 1 + i / σ :=
  ratio_qD hS hσ hi

/-- Nosal and Rocheteau (2011), eq. (6.8), p. 131 ("necessary and sufficient"): for `i, σ > 0`,
(6.8) has a unique positive root, and it lies in `(0, q*)`. -/
theorem existsUnique_68 (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) :
    ∃! q, 0 < q ∧ ratio P q = 1 + i / σ :=
  ⟨qD P σ i, ⟨(qD_mem hS hσ hi).1.1, ratio_qD hS hσ hi⟩,
    fun _ hq => (eq_qD_iff hS hσ hi hq.1).mp hq.2⟩

/-- Nosal and Rocheteau (2011), eq. (6.8), p. 131, in terms of money growth: for `γ > β`,
`u'(q)/c'(q) = 1 + [(1 + r)γ − 1]/σ` at the solution. -/
theorem ratio_gamma {β γ : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hγ : β < γ) :
    ratio P (qD P σ (nominalRate β γ)) = 1 + ((1 + Env.rate β) * γ - 1) / σ := by
  rw [ratio_qD hS hσ ((nominalRate_pos_iff hβ).mpr hγ),
    nominalRate_eq_one_add_rate_mul_sub hβ]

/-- Nosal and Rocheteau (2011), p. 132: with a constant money supply (`γ = 1`), `i = r` and (6.8)
is the Ch 4 condition (4.14) `u'/c' = 1 + r/σ`. -/
theorem nominalRate_one {β : ℝ} (hβ : 0 < β) : nominalRate β 1 = Env.rate β := by
  rw [nominalRate_eq_one_add_rate_mul_sub hβ]
  ring

/-! ### The equilibrium quantity and welfare -/

variable (P) in
/-- Nosal and Rocheteau (2011), pp. 131–132: the quantity traded in a stationary monetary
equilibrium at nominal rate `i ≥ 0`, `q = min(q*, c⁻¹(z(i)))` at the chosen real balances. -/
noncomputable def qEq (σ i : ℝ) : ℝ := tq P (zD (tS P) σ i)

/-- Nosal and Rocheteau (2011), p. 132: at `i = 0`, `z(0)` solves (6.6). -/
theorem zD_zero_spec (hσ : 0 < σ) :
    0 ≤ zD (tS P) σ 0 ∧ IsMaxOn (demandObj (tS P) σ 0) (Set.Ici 0) (zD (tS P) σ 0) := by
  have h : ∃ z, 0 ≤ z ∧ IsMaxOn (demandObj (tS P) σ 0) (Set.Ici 0) z :=
    ⟨P.c P.qstar, (zbar_pos P).le, (tioli_isMaxOn_zero_iff hσ (zbar_pos P).le).mpr le_rfl⟩
  unfold zD
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- Nosal and Rocheteau (2011), p. 132: at the Friedman rule `i = 0` every solution of (6.6)
trades the efficient quantity `q*`. -/
theorem tq_of_isMaxOn_zero (hσ : 0 < σ) {z : ℝ} (hz : 0 ≤ z)
    (hmax : IsMaxOn (demandObj (tS P) σ 0) (Set.Ici 0) z) : tq P z = P.qstar :=
  tq_of_le ((tioli_isMaxOn_zero_iff hσ hz).mp hmax)

/-- Nosal and Rocheteau (2011), p. 132: `q(0) = q*`. -/
theorem qEq_zero (hσ : 0 < σ) : qEq P σ 0 = P.qstar :=
  tq_of_isMaxOn_zero hσ (zD_zero_spec hσ).1 (zD_zero_spec hσ).2

/-- Nosal and Rocheteau (2011), eq. (6.8), p. 131: for `i > 0` the traded quantity is the root
`q(i)` of (6.8). -/
theorem qEq_of_pos (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) : qEq P σ i = qD P σ i := by
  have hm := zD_mem (σ := σ) (tS_demandShape (P := P)) (tS_demandSmooth hS) hσ hi
  rw [qEq, tq_of_lt hm.2, qD]

/-- Nosal and Rocheteau (2011), eq. (6.8), p. 131: for `i > 0`, `0 < q(i) < q*`. -/
theorem qEq_mem_of_pos (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) :
    qEq P σ i ∈ Set.Ioo 0 P.qstar := by
  rw [qEq_of_pos hS hσ hi]
  exact (qD_mem hS hσ hi).1

/-- Nosal and Rocheteau (2011), eq. (6.8), p. 131: for `i > 0` and `q > 0`, `q` solves (6.8) iff
it is the equilibrium quantity. -/
theorem eq_qEq_iff (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) {q : ℝ} (hq : 0 < q) :
    ratio P q = 1 + i / σ ↔ q = qEq P σ i := by
  rw [qEq_of_pos hS hσ hi]
  exact eq_qD_iff hS hσ hi hq

/-- Nosal and Rocheteau (2011), p. 132: for `i ≥ 0`, `0 < q(i) ≤ q*`. -/
theorem qEq_mem (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 ≤ i) : qEq P σ i ∈ Set.Ioc 0 P.qstar := by
  rcases hi.lt_or_eq with h | h
  · exact ⟨(qEq_mem_of_pos hS hσ h).1, (qEq_mem_of_pos hS hσ h).2.le⟩
  · rw [← h, qEq_zero hσ]
    exact ⟨P.qstar_pos, le_rfl⟩

/-- Nosal and Rocheteau (2011), p. 132, Fig. 6.2: an increase in `i` strictly decreases DM
output: `q(i)` is strictly decreasing on `[0, ∞)`. -/
theorem qEq_strictAntiOn (hS : P.Smooth) (hσ : 0 < σ) : StrictAntiOn (qEq P σ) (Set.Ici 0) := by
  intro i (hi : 0 ≤ i) j (hj : 0 ≤ j) hij
  have hj' : 0 < j := hi.trans_lt hij
  rcases hi.lt_or_eq with h | h
  · rw [qEq_of_pos hS hσ h, qEq_of_pos hS hσ hj']
    exact qD_strictAntiOn hS hσ h hj' hij
  · rw [← h, qEq_zero hσ]
    exact (qEq_mem_of_pos hS hσ hj').2

/-- Nosal and Rocheteau (2011), p. 132: `q(i) → q*` as `i → 0⁺`. -/
theorem tendsto_qEq_nhdsGT (hS : P.Smooth) (hσ : 0 < σ) :
    Tendsto (qEq P σ) (𝓝[>] 0) (𝓝 P.qstar) :=
  (tendsto_qD hS hσ).congr' (eventually_nhdsWithin_of_forall fun _ hi =>
    (qEq_of_pos hS hσ hi).symm)

/-- Nosal and Rocheteau (2011), p. 132: `q(i) → q* = q(0)` as `i → 0` within `[0, ∞)`: the
equilibrium quantity is right-continuous at the Friedman rule. -/
theorem tendsto_qEq (hS : P.Smooth) (hσ : 0 < σ) :
    Tendsto (qEq P σ) (𝓝[≥] 0) (𝓝 P.qstar) := by
  rw [← Set.Ioi_insert, nhdsWithin_insert, tendsto_sup]
  refine ⟨?_, tendsto_qEq_nhdsGT hS hσ⟩
  rw [tendsto_pure_left]
  intro s hs
  rw [qEq_zero hσ]
  exact mem_of_mem_nhds hs

/-- Nosal and Rocheteau (2011), p. 132: `q → q*` as `γ → β⁺` (money growth tending to the
Friedman rule). -/
theorem tendsto_qEq_gamma {β : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) :
    Tendsto (fun γ => qEq P σ (nominalRate β γ)) (𝓝[>] β) (𝓝 P.qstar) := by
  have hc : Tendsto (nominalRate β) (𝓝[>] β) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (nominalRate β) (𝓝 β) (𝓝 (nominalRate β β)) := by
        unfold nominalRate
        exact ((continuous_id.div_const β).sub continuous_const).tendsto β
      have h0 : nominalRate β β = 0 := by unfold nominalRate; rw [div_self hβ.ne']; ring
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun γ hγ => (nominalRate_pos_iff hβ).mpr hγ
  exact (tendsto_qEq_nhdsGT hS hσ).comp hc

variable (P) in
/-- Nosal and Rocheteau (2011), p. 132: steady-state welfare (expected match surplus per period)
`σ [u(q(i)) − c(q(i))]` at nominal rate `i`. -/
noncomputable def welfare (σ i : ℝ) : ℝ := σ * P.surplus (qEq P σ i)

/-- Nosal and Rocheteau (2011), p. 132: at the Friedman rule welfare is the first best
`σ [u(q*) − c(q*)]`. -/
theorem welfare_zero (hσ : 0 < σ) : welfare P σ 0 = σ * P.surplus P.qstar := by
  rw [welfare, qEq_zero hσ]

/-- Nosal and Rocheteau (2011), p. 132: welfare is strictly decreasing in the nominal rate
`i ≥ 0`. -/
theorem welfare_strictAntiOn (hS : P.Smooth) (hσ : 0 < σ) :
    StrictAntiOn (welfare P σ) (Set.Ici 0) := by
  intro i hi j hj hij
  have hq := qEq_strictAntiOn hS hσ hi hj hij
  have hmi := qEq_mem hS hσ hi
  have hmj := qEq_mem hS hσ hj
  have := P.surplus_strictMonoOn ⟨hmj.1.le, hmj.2⟩ ⟨hmi.1.le, hmi.2⟩ hq
  exact mul_lt_mul_of_pos_left this hσ

/-- Nosal and Rocheteau (2011), p. 132: the Friedman rule `i = 0` is the optimal monetary policy,
and the unique one: `i = 0` maximises welfare over `i ≥ 0`, and every maximiser is `0`. -/
theorem friedman_rule_optimal (hS : P.Smooth) (hσ : 0 < σ) :
    IsMaxOn (welfare P σ) (Set.Ici 0) 0 ∧
      ∀ i, 0 ≤ i → IsMaxOn (welfare P σ) (Set.Ici 0) i → i = 0 := by
  have hA := welfare_strictAntiOn hS hσ (P := P)
  refine ⟨fun j (hj : 0 ≤ j) => ?_, fun i hi hmax => ?_⟩
  · change welfare P σ j ≤ welfare P σ 0
    rcases hj.lt_or_eq with h | h
    · exact (hA (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hj) h).le
    · rw [← h]
  · by_contra hne
    have hlt : 0 < i := lt_of_le_of_ne hi (Ne.symm hne)
    have h1 := hA (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hi) hlt
    have h2 : welfare P σ 0 ≤ welfare P σ i := hmax (Set.mem_Ici.mpr le_rfl)
    linarith

/-- Nosal and Rocheteau (2011), p. 132: the Friedman rule `i = 0` is `γ = β = 1/(1 + r)`, and with
`β < 1` it is a contraction of the money supply, `γ < 1`. -/
theorem friedman_rule_gamma {β γ : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    (nominalRate β γ = 0 ↔ γ = β) ∧ β = 1 / (1 + Env.rate β) ∧ β < 1 := by
  refine ⟨?_, Env.beta_eq_inv hβ, hβ1⟩
  rw [nominalRate_eq_div hβ, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h hβ.ne'
  · intro h; left; linarith

variable (P) in
/-- Nosal and Rocheteau (2011), p. 132: welfare as a function of money growth `γ ≥ β`. -/
noncomputable def welfareGamma (β σ γ : ℝ) : ℝ := welfare P σ (nominalRate β γ)

/-- Nosal and Rocheteau (2011), p. 132: welfare is strictly decreasing in money growth `γ ≥ β`, so
`γ = β` is the unique optimum. -/
theorem welfareGamma_strictAntiOn {β : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) :
    StrictAntiOn (welfareGamma P β σ) (Set.Ici β) := by
  intro x (hx : β ≤ x) y (hy : β ≤ y) hxy
  exact welfare_strictAntiOn hS hσ (Set.mem_Ici.mpr ((nominalRate_nonneg_iff hβ).mpr hx))
    (Set.mem_Ici.mpr ((nominalRate_nonneg_iff hβ).mpr hy)) (nominalRate_strictMono hβ hxy)

/-- Nosal and Rocheteau (2011), p. 132: under the Friedman rule `γ = β` the allocation is the
socially efficient one, and for every `γ > β` the quantity traded is strictly below `q*`. -/
theorem efficient_iff_gamma {β γ : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hγ : β ≤ γ) :
    qEq P σ (nominalRate β γ) = P.qstar ↔ γ = β := by
  constructor
  · intro h
    by_contra hne
    have hlt : β < γ := lt_of_le_of_ne hγ (Ne.symm hne)
    have := (qEq_mem_of_pos hS hσ ((nominalRate_pos_iff hβ).mpr hlt)).2
    linarith
  · intro h
    have h0 : nominalRate β γ = 0 := by rw [h, nominalRate, div_self hβ.ne', sub_self]
    rw [h0, qEq_zero hσ]

/-! ### Instance: `u = 2√q`, `c = q` -/

/-- Nosal and Rocheteau (2011), p. 132, with `u = 2√q`, `c = q` (`q* = 1`): the equilibrium
quantity is `q(i) = (σ/(σ + i))²` for `i ≥ 0` (so `q(0) = 1 = q*`). -/
theorem sqrtLinear_qEq (hσ : 0 < σ) (hi : 0 ≤ i) :
    qEq Examples.sqrtLinear σ i = (σ / (σ + i)) ^ 2 := by
  rcases hi.lt_or_eq with h | h
  · rw [qEq_of_pos Examples.sqrtLinear_smooth hσ h, sqrtLinear_qD hσ h]
  · rw [← h, qEq_zero hσ, Examples.sqrtLinear_qstar, add_zero, div_self hσ.ne']
    norm_num

/-- Nosal and Rocheteau (2011), p. 132, with `u = 2√q`, `c = q`: welfare is
`σ²(σ + 2i)/(σ + i)²`, equal to the first best `σ` at `i = 0`. -/
theorem sqrtLinear_welfare (hσ : 0 < σ) (hi : 0 ≤ i) :
    welfare Examples.sqrtLinear σ i = σ ^ 2 * (σ + 2 * i) / (σ + i) ^ 2 := by
  have hsi : 0 < σ + i := by linarith
  rw [welfare, sqrtLinear_qEq hσ hi]
  change σ * (2 * Real.sqrt ((σ / (σ + i)) ^ 2) - (σ / (σ + i)) ^ 2) = _
  rw [Real.sqrt_sq (div_pos hσ hsi).le]
  field_simp
  ring

end NosalRocheteau.OptimumQuantity.FriedmanRule

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Interest on currency

Nosal and Rocheteau (2011), Chapter 6, Section 6.2 "Interest on Currency", pp. 133–135,
eqs. (6.9)–(6.18).

The government pays interest `i_m ≥ 0` on money held at the start of the CM and finances it,
with the lump-sum transfer `T`, by money creation (6.9): `T = (γ − 1 − i_m) φ_t M_t`
(`transfer_ioc`), so `T = 0` iff `i_m = γ − 1` (`transfer_zero_iff`). Substituting the budget
constraint (6.11) and (6.12) into (6.10) gives (6.13) (`cm_objective_ioc`); with
`W^b(z) = (1 + i_m) z + W^b(0)` the DM value is (6.14) (`dm_value_ioc`).
The buyer's problem (6.15) is `β` times (6.16)
`max_z −[(γ − β(1 + i_m))/β] z + σ S((1 + i_m) z)` (`obj615_eq`), where `S` is the
take-it-or-leave-it surplus. In the units `(1 + i_m) z` that the seller values, (6.16) is the
money-demand problem (6.6) with the effective nominal rate
`ι = [γ − β(1 + i_m)]/[β(1 + i_m)]` (`iEff`, `obj616_eq_demandObj`, `isMaxOn_obj616_iff`).

* `γ ≥ β(1 + i_m)` is needed: otherwise (6.16) has no solution (`not_exists_of_lt`).
* **Corrected (6.17).** For `γ > β(1 + i_m)` the solution is unique,
  `z = c(q)/(1 + i_m)` (`isMaxOn_obj616_iff_of_lt`), and the traded `q` solves
  `u'(q)/c'(q) = 1 + [γ − β(1 + i_m)]/[σ β (1 + i_m)]` (`ratio_617`, `eq_617_iff`). **Printed
  error 2 (p. 134):** the printed `1 + σ [γ − β(1 + i_m)]/[β(1 + i_m)]` puts `σ` in the
  numerator; at `γ = 1.05`, `i_m = 0`, `σ = 1/2`, `β = 0.9` the true ratio is `4/3`, the printed
  one `13/12` (`printed_617_false`, with `u = 2√q`, `c = q`: `sqrtLinear_617`).
* **(6.18).** The traded quantity is `q*` iff `γ = β(1 + i_m)` (`efficient_iff_618`,
  `traded_eq_qstar_iff`); with `i_m = 0` this is `γ = β` (`im_zero_618`), and with a constant
  money supply `γ = 1` it is `i_m = r` (`gamma_one_618`). The rate of return of currency is
  `(1 + i_m)/γ` and (6.18) says it equals `1/β = 1 + r` (`returnOnCurrency_618`).
* **`T = 0` (p. 134).** If interest is financed by money creation alone, `ι = r` for every
  `γ > 0` (`iEff_T_zero`), so `u'/c' = 1 + r/σ` (`ratio_T_zero`) and the traded quantity is the
  Ch 4 steady state `q^ss`, independent of `i_m = γ − 1` and of `γ` (`traded_T_zero`), and
  below `q*`.
  **Printed error 3 (p. 134):** "`u'/c' = 1 + r`" holds only if `σ = 1`
  (`ratio_T_zero_eq_one_add_r_iff`); at `σ = 1/2`, `β = 0.9` the true ratio is `11/9`, the
  printed one `10/9` (`printed_T_zero_false`).
-/

namespace NosalRocheteau.OptimumQuantity.InterestOnCurrency

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.OptimumQuantity.FriedmanRule

/-! ### The government budget and the CM problem, (6.9)–(6.14) -/

/-- Nosal and Rocheteau (2011), eq. (6.9), p. 133: the government budget constraint
`T + i_m φ_t M_t = φ_t (M_{t+1} − M_t)` with `M_{t+1} = γ M_t` gives `T = (γ − 1 − i_m) φ_t M_t`. -/
theorem transfer_ioc {T im φ M γ : ℝ} (h : T + im * φ * M = φ * (γ * M - M)) :
    T = (γ - 1 - im) * φ * M := by
  linear_combination h

/-- Nosal and Rocheteau (2011), eq. (6.9), p. 134: with `φ_t M_t ≠ 0`, `T = 0` iff
`i_m = γ − 1` (interest financed entirely by money creation). -/
theorem transfer_zero_iff {T im φ M γ : ℝ} (hφM : φ * M ≠ 0)
    (h : T + im * φ * M = φ * (γ * M - M)) : T = 0 ↔ im = γ - 1 := by
  rw [transfer_ioc h]
  constructor
  · intro h0
    have : (γ - 1 - im) * (φ * M) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact absurd h1 hφM
  · intro h1
    rw [h1]
    ring

/-- Nosal and Rocheteau (2011), eqs. (6.10)–(6.13), p. 133: on the budget constraint (6.11)
`x + φ_t m' = y + z (1 + i_m) + T`, with (6.12) `z' = φ_{t+1} m'` and `φ_t = γ φ_{t+1}`, the CM
objective is `T + (1 + i_m) z + [−γ z' + β V^b(z')]`, as in (6.13). -/
theorem cm_objective_ioc {x y z z' T im φt φt1 m' γ β : ℝ} (V : ℝ → ℝ)
    (hbud : x + φt * m' = y + z * (1 + im) + T) (hz' : z' = φt1 * m') (hφ : φt = γ * φt1) :
    x - y + β * V z' = T + (1 + im) * z + (-γ * z' + β * V z') := by
  subst hz' hφ
  linear_combination hbud

/-- Nosal and Rocheteau (2011), eq. (6.14), p. 133: with `W^b(x) = (1 + i_m) x + W^b(0)`, the DM
value `σ [u(q) + W^b(z − d)] + (1 − σ) W^b(z)` equals `σ [u(q) − (1 + i_m) d] + W^b(z)`; under
take-it-or-leave-it `(1 + i_m) d = c(q)` this is `σ [u(q) − c(q)] + W^b(z)`. -/
theorem dm_value_ioc {σ uq d z im W0 : ℝ} (W : ℝ → ℝ) (hW : ∀ x, W x = (1 + im) * x + W0) :
    σ * (uq + W (z - d)) + (1 - σ) * W z = σ * (uq - (1 + im) * d) + W z := by
  rw [hW (z - d), hW z]
  ring

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), eq. (6.15), p. 134: the buyer's objective
`−γ z + σ β [u(q) − c(q)] + β (1 + i_m) z`, with `q` bought by take-it-or-leave-it offer with
real balances worth `(1 + i_m) z`. -/
noncomputable def obj615 (β γ im σ z : ℝ) : ℝ :=
  -γ * z + σ * β * tS P ((1 + im) * z) + β * (1 + im) * z

/-- Nosal and Rocheteau (2011), eq. (6.16), p. 134: the objective
`−[(γ − β(1 + i_m))/β] z + σ [u(q) − c(q)]`. -/
noncomputable def obj616 (β γ im σ z : ℝ) : ℝ :=
  -((γ - β * (1 + im)) / β) * z + σ * tS P ((1 + im) * z)

/-- Nosal and Rocheteau (2011), eq. (6.17), p. 134: the effective nominal rate
`ι = [γ − β(1 + i_m)]/[β(1 + i_m)]`, the cost of holding one unit of real balances as valued by
the seller. -/
noncomputable def iEff (β γ im : ℝ) : ℝ := (γ - β * (1 + im)) / (β * (1 + im))

variable {P}

/-- Nosal and Rocheteau (2011), eqs. (6.15)–(6.16), p. 134: (6.15) is `β` times (6.16). -/
theorem obj615_eq {β : ℝ} (hβ : 0 < β) (γ im σ z : ℝ) :
    obj615 P β γ im σ z = β * obj616 P β γ im σ z := by
  unfold obj615 obj616
  field_simp
  ring

/-- Nosal and Rocheteau (2011), eqs. (6.15)–(6.16), p. 134: (6.15) and (6.16) have the same
solutions. -/
theorem isMaxOn_obj615_iff {β : ℝ} (hβ : 0 < β) (γ im σ z : ℝ) :
    IsMaxOn (obj615 P β γ im σ) (Set.Ici 0) z ↔ IsMaxOn (obj616 P β γ im σ) (Set.Ici 0) z :=
  isMaxOn_affine_iff (b := 0) hβ (fun x => by rw [obj615_eq hβ, add_zero])

/-- Nosal and Rocheteau (2011), eq. (6.16), p. 134: in the units `(1 + i_m) z`, (6.16) is the
money-demand objective (6.6) at the effective rate `ι`. -/
theorem obj616_eq_demandObj {β im : ℝ} (hk : 0 < 1 + im) (γ σ z : ℝ) :
    obj616 P β γ im σ z = demandObj (tS P) σ (iEff β γ im) ((1 + im) * z) := by
  unfold obj616 demandObj iEff
  have hk' := hk.ne'
  field_simp

/-- Nosal and Rocheteau (2011), eq. (6.16), p. 134 (change of units): for `k > 0`, `z` maximises
`F(k z)` over `z ≥ 0` iff `k z` maximises `F` over `[0, ∞)`. -/
theorem isMaxOn_comp_mul_iff {F : ℝ → ℝ} {k z : ℝ} (hk : 0 < k) :
    IsMaxOn (fun x => F (k * x)) (Set.Ici 0) z ↔ IsMaxOn F (Set.Ici 0) (k * z) := by
  simp only [isMaxOn_iff, Set.mem_Ici]
  constructor
  · intro H y hy
    have := H (y / k) (div_nonneg hy hk.le)
    rwa [mul_div_cancel₀ y hk.ne'] at this
  · intro H x hx
    exact H (k * x) (mul_nonneg hk.le hx)

/-- Nosal and Rocheteau (2011), eq. (6.16), p. 134: `z` solves (6.16) iff `(1 + i_m) z` solves
the money-demand problem (6.6) at the effective rate `ι`. -/
theorem isMaxOn_obj616_iff {β γ im σ z : ℝ} (hk : 0 < 1 + im) :
    IsMaxOn (obj616 P β γ im σ) (Set.Ici 0) z ↔
      IsMaxOn (demandObj (tS P) σ (iEff β γ im)) (Set.Ici 0) ((1 + im) * z) := by
  have hfun : obj616 P β γ im σ = fun x => demandObj (tS P) σ (iEff β γ im) ((1 + im) * x) :=
    funext fun x => obj616_eq_demandObj hk γ σ x
  rw [hfun]
  exact isMaxOn_comp_mul_iff hk

/-- Nosal and Rocheteau (2011), p. 134: `ι ≥ 0` iff `γ ≥ β(1 + i_m)`. -/
theorem iEff_nonneg_iff {β γ im : ℝ} (hβ : 0 < β) (hk : 0 < 1 + im) :
    0 ≤ iEff β γ im ↔ β * (1 + im) ≤ γ := by
  unfold iEff
  rw [div_nonneg_iff]
  have hb : 0 < β * (1 + im) := mul_pos hβ hk
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · linarith
    · linarith
  · intro h; left; exact ⟨by linarith, hb.le⟩

/-- Nosal and Rocheteau (2011), p. 134: `ι > 0` iff `γ > β(1 + i_m)`. -/
theorem iEff_pos_iff {β γ im : ℝ} (hβ : 0 < β) (hk : 0 < 1 + im) :
    0 < iEff β γ im ↔ β * (1 + im) < γ := by
  have hb : 0 < β * (1 + im) := mul_pos hβ hk
  unfold iEff
  constructor
  · intro h; by_contra h'; push Not at h'
    exact absurd h (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le))
  · intro h; exact div_pos (by linarith) hb

/-- Nosal and Rocheteau (2011), p. 134: `ι = 0` iff `γ = β(1 + i_m)`. -/
theorem iEff_eq_zero_iff {β γ im : ℝ} (hβ : 0 < β) (hk : 0 < 1 + im) :
    iEff β γ im = 0 ↔ γ = β * (1 + im) := by
  have hb : 0 < β * (1 + im) := mul_pos hβ hk
  unfold iEff
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h hb.ne'
  · intro h; left; linarith

/-- Nosal and Rocheteau (2011), p. 134: "We must assume that `γ ≥ β(1 + i_m)`; otherwise, the
buyer's problem has no solution." -/
theorem not_exists_of_lt {β γ im σ : ℝ} (hβ : 0 < β) (hk : 0 < 1 + im) (hσ : 0 ≤ σ)
    (hγ : γ < β * (1 + im)) : ¬ ∃ z, IsMaxOn (obj616 P β γ im σ) (Set.Ici 0) z := by
  rintro ⟨z, hz⟩
  have hneg : iEff β γ im < 0 := by
    by_contra h; push Not at h
    have := (iEff_nonneg_iff hβ hk).mp h
    linarith
  exact tioli_not_exists_of_neg hσ hneg ⟨_, (isMaxOn_obj616_iff hk).mp hz⟩

/-! ### The first-order condition (6.17), corrected -/

/-- Nosal and Rocheteau (2011), eq. (6.17), p. 134: for `γ > β(1 + i_m)` the unique solution of
(6.16) is `z = c(q)/(1 + i_m)` with `q = q(ι)` the take-it-or-leave-it quantity at rate `ι`. -/
theorem isMaxOn_obj616_iff_of_lt {β γ im σ : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β)
    (hk : 0 < 1 + im) (hγ : β * (1 + im) < γ) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (obj616 P β γ im σ) (Set.Ici 0) z ↔
      z = P.c (qD P σ (iEff β γ im)) / (1 + im) := by
  rw [isMaxOn_obj616_iff hk,
    tioli_isMaxOn_iff hS hσ ((iEff_pos_iff hβ hk).mpr hγ) (mul_nonneg hk.le hz),
    eq_div_iff hk.ne', mul_comm]

/-- Nosal and Rocheteau (2011), eq. (6.17), p. 134 (corrected): at the solution of (6.16) the
traded quantity `q` satisfies `u'(q)/c'(q) = 1 + [γ − β(1 + i_m)]/[σ β (1 + i_m)]`. -/
theorem ratio_617 {β γ im σ : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hk : 0 < 1 + im)
    (hγ : β * (1 + im) < γ) {z : ℝ} (hz : 0 ≤ z)
    (hmax : IsMaxOn (obj616 P β γ im σ) (Set.Ici 0) z) :
    tq P ((1 + im) * z) = qD P σ (iEff β γ im) ∧
      ratio P (tq P ((1 + im) * z)) = 1 + (γ - β * (1 + im)) / (σ * β * (1 + im)) := by
  have hi := (iEff_pos_iff hβ hk).mpr hγ
  have hz' := (isMaxOn_obj616_iff_of_lt hS hσ hβ hk hγ hz).mp hmax
  have hq : tq P ((1 + im) * z) = qD P σ (iEff β γ im) := by
    have hm := (qD_mem hS hσ hi).1
    rw [hz', mul_div_cancel₀ _ hk.ne',
      tq_of_lt (P.c_strictMonoOn (Set.mem_Ici.mpr hm.1.le) (Set.mem_Ici.mpr P.qstar_pos.le) hm.2),
      P.cinv_c hm.1.le]
  refine ⟨hq, ?_⟩
  rw [hq, ratio_qD hS hσ hi, iEff]
  congr 1
  field_simp

/-- Nosal and Rocheteau (2011), eq. (6.17), p. 134 (corrected): for `γ > β(1 + i_m)`, a positive
`q` solves the corrected (6.17) iff it is the traded quantity `q(ι)`. -/
theorem eq_617_iff {β γ im σ : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hk : 0 < 1 + im)
    (hγ : β * (1 + im) < γ) {q : ℝ} (hq : 0 < q) :
    ratio P q = 1 + (γ - β * (1 + im)) / (σ * β * (1 + im)) ↔ q = qD P σ (iEff β γ im) := by
  have hi := (iEff_pos_iff hβ hk).mpr hγ
  have he : (γ - β * (1 + im)) / (σ * β * (1 + im)) = iEff β γ im / σ := by
    unfold iEff
    field_simp
  rw [he]
  exact eq_qD_iff hS hσ hi hq

variable (P) in
/-- Nosal and Rocheteau (2011), eq. (6.17), p. 134, as printed:
`1 + σ [γ − β(1 + i_m)]/[β(1 + i_m)]`. -/
noncomputable def printedRatio617 (β γ im σ : ℝ) : ℝ := 1 + σ * (γ - β * (1 + im)) / (β * (1 + im))

/-- Nosal and Rocheteau (2011), eq. (6.17), p. 134, printed error 2: at `γ = 21/20`, `i_m = 0`,
`σ = 1/2`, `β = 9/10`, for any smooth preferences the traded quantity has `u'/c' = 4/3`, while the
printed right-hand side is `13/12`. -/
theorem printed_617_false (hS : P.Smooth) :
    ratio P (qD P (1 / 2) (iEff (9 / 10) (21 / 20) 0)) = 4 / 3 ∧
      printedRatio617 (9 / 10) (21 / 20) 0 (1 / 2) = 13 / 12 ∧
      ratio P (qD P (1 / 2) (iEff (9 / 10) (21 / 20) 0)) ≠
        printedRatio617 (9 / 10) (21 / 20) 0 (1 / 2) := by
  have hi : iEff (9 / 10) (21 / 20) 0 = 1 / 6 := by unfold iEff; norm_num
  have h1 : ratio P (qD P (1 / 2) (iEff (9 / 10) (21 / 20) 0)) = 4 / 3 := by
    rw [ratio_qD hS (by norm_num) (by rw [hi]; norm_num), hi]
    norm_num
  have h2 : printedRatio617 (9 / 10) (21 / 20) 0 (1 / 2) = 13 / 12 := by
    unfold printedRatio617; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Nosal and Rocheteau (2011), eq. (6.17), p. 134, printed error 2 with `u = 2√q`, `c = q`: at
`γ = 21/20`, `i_m = 0`, `σ = 1/2`, `β = 9/10` the traded quantity is `q = 9/16` and
`u'(q)/c'(q) = 1/√q = 4/3 ≠ 13/12`. -/
theorem sqrtLinear_617 :
    qD Examples.sqrtLinear (1 / 2) (iEff (9 / 10) (21 / 20) 0) = 9 / 16 ∧
      1 / Real.sqrt (9 / 16) = (4 / 3 : ℝ) ∧ (4 / 3 : ℝ) ≠ 13 / 12 := by
  have hi : iEff (9 / 10) (21 / 20) 0 = 1 / 6 := by unfold iEff; norm_num
  refine ⟨?_, ?_, by norm_num⟩
  · rw [hi, sqrtLinear_qD (by norm_num) (by norm_num)]
    norm_num
  · rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

/-! ### Efficiency (6.18) -/

/-- Nosal and Rocheteau (2011), eq. (6.18), p. 134: for `γ ≥ β(1 + i_m)`, the equilibrium
quantity at the effective rate is `q*` iff `γ = β(1 + i_m)`. -/
theorem efficient_iff_618 {β γ im σ : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β)
    (hk : 0 < 1 + im) (hγ : β * (1 + im) ≤ γ) :
    qEq P σ (iEff β γ im) = P.qstar ↔ γ = β * (1 + im) := by
  constructor
  · intro h
    by_contra hne
    have hlt : β * (1 + im) < γ := lt_of_le_of_ne hγ (Ne.symm hne)
    have := (qEq_mem_of_pos hS hσ ((iEff_pos_iff hβ hk).mpr hlt)).2
    linarith
  · intro h
    rw [(iEff_eq_zero_iff hβ hk).mpr h, qEq_zero hσ]

/-- Nosal and Rocheteau (2011), eq. (6.18), p. 134: for `γ ≥ β(1 + i_m)` and any solution `z` of
(6.16), the traded quantity `q` (with `c(q) = min((1 + i_m) z, c(q*))`) is `q*` iff
`γ = β(1 + i_m)`. -/
theorem traded_eq_qstar_iff {β γ im σ : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β)
    (hk : 0 < 1 + im) (hγ : β * (1 + im) ≤ γ) {z : ℝ} (hz : 0 ≤ z)
    (hmax : IsMaxOn (obj616 P β γ im σ) (Set.Ici 0) z) :
    tq P ((1 + im) * z) = P.qstar ↔ γ = β * (1 + im) := by
  constructor
  · intro h
    by_contra hne
    have hlt : β * (1 + im) < γ := lt_of_le_of_ne hγ (Ne.symm hne)
    have h1 := (ratio_617 hS hσ hβ hk hlt hz hmax).1
    have := (qD_mem hS hσ ((iEff_pos_iff hβ hk).mpr hlt)).1.2
    rw [← h1, h] at this
    exact lt_irrefl _ this
  · intro h
    have h0 := (iEff_eq_zero_iff hβ hk).mpr h
    have hm := (isMaxOn_obj616_iff hk).mp hmax
    rw [h0] at hm
    exact tq_of_isMaxOn_zero hσ (mul_nonneg hk.le hz) hm

/-- Nosal and Rocheteau (2011), eq. (6.18), p. 134: without interest on currency (`i_m = 0`)
efficiency requires `γ = β`, a contraction of the money supply. -/
theorem im_zero_618 {β γ : ℝ} : γ = β * (1 + 0) ↔ γ = β := by
  rw [add_zero, mul_one]

/-- Nosal and Rocheteau (2011), eq. (6.18), p. 134: with a constant money supply `γ = 1`,
efficiency `1 = β(1 + i_m)` holds iff `i_m = r`. -/
theorem gamma_one_618 {β im : ℝ} (hβ : 0 < β) : (1 : ℝ) = β * (1 + im) ↔ im = Env.rate β := by
  unfold Env.rate
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- Nosal and Rocheteau (2011), p. 134: the gross rate of return of currency `(1 + i_m)/γ`. -/
noncomputable def returnOnCurrency (γ im : ℝ) : ℝ := (1 + im) / γ

/-- Nosal and Rocheteau (2011), eq. (6.18), p. 134: (6.18) says the rate of return of currency
equals the rate of time preference, `(1 + i_m)/γ = 1/β = 1 + r` (for `γ > 0`). -/
theorem returnOnCurrency_618 {β γ im : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    γ = β * (1 + im) ↔ returnOnCurrency γ im = 1 + Env.rate β := by
  unfold returnOnCurrency Env.rate
  rw [add_sub_cancel, div_eq_iff hγ.ne']
  constructor
  · intro h
    rw [h]
    field_simp
  · intro h
    rw [h]
    field_simp

/-! ### No lump-sum transfers: `T = 0` -/

/-- Nosal and Rocheteau (2011), p. 134: with `T = 0`, `i_m = γ − 1` and the effective rate is
`ι = r` for every `γ > 0`. -/
theorem iEff_T_zero {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    iEff β γ (γ - 1) = Env.rate β := by
  unfold iEff Env.rate
  rw [add_sub_cancel]
  field_simp

/-- Nosal and Rocheteau (2011), p. 134 (corrected): with `T = 0` and `0 < β < 1`, for every
`γ > 0` the traded quantity satisfies `u'(q)/c'(q) = 1 + r/σ`. -/
theorem ratio_T_zero {β γ σ : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβ1 : β < 1)
    (hγ : 0 < γ) :
    ratio P (qD P σ (iEff β γ (γ - 1))) = 1 + Env.rate β / σ := by
  rw [iEff_T_zero hβ hγ, ratio_qD hS hσ (Env.rate_pos hβ hβ1)]

/-- Nosal and Rocheteau (2011), p. 135: with `T = 0` and `0 < β < 1`, for every `γ > 0` and every
solution `z` of (6.16), the traded quantity is the Ch 4 steady-state quantity `q^ss(σ, r)`,
independent of `i_m = γ − 1` and inefficiently low. -/
theorem traded_T_zero {β γ σ : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβ1 : β < 1)
    (hγ : 0 < γ) {z : ℝ} (hz : 0 ≤ z)
    (hmax : IsMaxOn (obj616 P β γ (γ - 1) σ) (Set.Ici 0) z) :
    tq P ((1 + (γ - 1)) * z) = qD P σ (Env.rate β) ∧ qD P σ (Env.rate β) < P.qstar := by
  have hk : 0 < 1 + (γ - 1) := by linarith
  have hlt : β * (1 + (γ - 1)) < γ := by
    rw [add_sub_cancel]
    nlinarith
  refine ⟨?_, (qD_mem hS hσ (Env.rate_pos hβ hβ1)).1.2⟩
  rw [(ratio_617 hS hσ hβ hk hlt hz hmax).1, iEff_T_zero hβ hγ]

/-- Nosal and Rocheteau (2011), p. 134, printed error 3: with `r > 0`, `1 + r/σ = 1 + r` iff
`σ = 1`. -/
theorem ratio_T_zero_eq_one_add_r_iff {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    1 + r / σ = 1 + r ↔ σ = 1 := by
  constructor
  · intro h
    have h1 : r / σ = r := by linarith
    rw [div_eq_iff hσ.ne'] at h1
    have : r * (σ - 1) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp this with h2 | h2
    · exact absurd h2 hr.ne'
    · linarith
  · rintro rfl
    rw [div_one]

/-- Nosal and Rocheteau (2011), p. 134, printed error 3: the printed "`u'(q)/c'(q) = 1 + r`" is
false: with `T = 0`, `σ = 1/2`, `β = 9/10` (`r = 1/9`) and any `γ > 0`, the traded quantity has
`u'/c' = 11/9`, not `1 + r = 10/9`. -/
theorem printed_T_zero_false {γ : ℝ} (hS : P.Smooth) (hγ : 0 < γ) :
    ratio P (qD P (1 / 2) (iEff (9 / 10) γ (γ - 1))) = 11 / 9 ∧ 1 + Env.rate (9 / 10) = 10 / 9 ∧
      ratio P (qD P (1 / 2) (iEff (9 / 10) γ (γ - 1))) ≠ 1 + Env.rate (9 / 10) := by
  have hr : Env.rate (9 / 10) = 1 / 9 := by unfold Env.rate; norm_num
  have h1 : ratio P (qD P (1 / 2) (iEff (9 / 10) γ (γ - 1))) = 11 / 9 := by
    rw [ratio_T_zero hS (by norm_num) (by norm_num) (by norm_num) hγ, hr]
    norm_num
  have h2 : 1 + Env.rate (9 / 10) = 10 / 9 := by rw [hr]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

end NosalRocheteau.OptimumQuantity.InterestOnCurrency

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Friedman rule and the first best under other trading protocols

Nosal and Rocheteau (2011), Chapter 6, Section 6.3 "Friedman Rule and the First Best",
pp. 135–137, eqs. (6.19)–(6.22), Fig. 6.3.

**Generalised Nash bargaining.** The bargaining problem (6.19) is the Ch 4 problem (4.26): its
unique solution has the payment `z_θ(q)` of (6.20) (`zN_eq_620`, `nash_619`). The buyer's
problem (6.21) is the Ch 4 objective `NashDemand.nashObj` at the nominal rate `i`
(`demandObj_eq_621`). The solution set of (6.21) is antitone in `i` (`nash_argmax_antitone`,
by decreasing differences since `z_θ(q)` is increasing). At the Friedman rule every solution is
positive (`nash_fr_pos`) and, for `θ < 1`, below `q*` (`nash_fr_lt_qstar`); every solution at
`i > 0` lies strictly below every solution at `i = 0` (`nash_lt_fr`, by the first-order
condition (4.32)), so welfare is strictly lower (`nash_welfare_lt_fr`): **the Friedman rule is
optimal although it does not attain the first best** (`nash_fr_inefficient`). For `θ = 1` the
Friedman rule gives `q*` (`nash_one_fr_iff`). Instance: `u = 2√q`, `c = q`, `θ = 1/2`
(`sqrtLinear_nash_fr`).

**Proportional bargaining (6.22).** The buyer's surplus is the share `θ` of the match surplus
(`prop_buyer_surplus`), (6.22) is `Proportional.propObj` (`prop_obj_622`). At the Friedman rule
its unique solution is `q*` (`prop_fr_isMaxOn_iff`), and the solutions in real balances are
exactly `z ≥ z_θ(q*)`, all trading `q*` (`prop_fr_demand_iff`, `prop_fr_traded`). For `i > 0`
the solution is strictly decreasing in `i` (`qProp_strictAntiOn_i`), tends to `q*` as `i → 0`
(`prop_tendsto`), and welfare is strictly below the first best (`prop_welfare_lt_fr`): the
Friedman rule is optimal and efficient.

**Walrasian pricing and competitive posting** give the take-it-or-leave-it quantity (6.8) for
`i > 0` (`walras_68`, `walras_ratio_68`, `posting_68`, `posting_eq_68`) and `q*` at the Friedman
rule (`walras_fr_iff`, `posting_fr_iff`).
-/

namespace NosalRocheteau.OptimumQuantity.Protocols

open Filter Topology MeasureTheory NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.PhaseLine
open NosalRocheteau.MoneyInEquilibrium.NashLiquidity NosalRocheteau.MoneyInEquilibrium.NashDemand
open NosalRocheteau.MoneyInEquilibrium.Proportional NosalRocheteau.MoneyInEquilibrium.Walrasian
open NosalRocheteau.MoneyInEquilibrium.CompetitivePosting NosalRocheteau.Environment.Bargaining
open NosalRocheteau.OptimumQuantity.FriedmanRule

variable {P : DMPrefs} {θ σ i : ℝ}

/-! ### Generalised Nash bargaining, (6.19)–(6.21) -/

/-- Nosal and Rocheteau (2011), eq. (6.20), p. 135: for `θ ∈ [0, 1]` and `q > 0`,
`z_θ(q) = [(1 − θ) c'(q) u(q) + θ u'(q) c(q)]/[θ u'(q) + (1 − θ) c'(q)]
= Θ(q) c(q) + [1 − Θ(q)] u(q)`. -/
theorem zN_eq_620 (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    zN P θ q = ((1 - θ) * deriv P.c q * P.u q + θ * deriv P.u q * P.c q) /
      (θ * deriv P.u q + (1 - θ) * deriv P.c q) ∧
    zN P θ q = Theta P θ q * P.c q + (1 - Theta P θ q) * P.u q := by
  refine ⟨zN_eq_428 hS h0 h1 hq, ?_⟩
  unfold zN
  ring

/-- Nosal and Rocheteau (2011), eqs. (6.19)–(6.20), p. 135: for `θ ∈ (0, 1)` and real balances
`0 ≤ z < z_θ(q*)`, the unique solution of (6.19) is `q = q(z)` with the constraint `d ≤ z`
binding, `d = z_θ(q) = z`. -/
theorem nash_619 (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1) {z : ℝ}
    (hz : 0 ≤ z) (hzb : z < zN P θ P.qstar) :
    NashFeasible P z (qN P θ z) (zN P θ (qN P θ z)) ∧ zN P θ (qN P θ z) = z ∧
      ∀ q y, NashFeasible P z q y →
        nashProduct P θ q y ≤ nashProduct P θ (qN P θ z) (zN P θ (qN P θ z)) ∧
        (nashProduct P θ q y = nashProduct P θ (qN P θ z) (zN P θ (qN P θ z)) →
          q = qN P θ z ∧ y = zN P θ (qN P θ z)) :=
  ⟨(nash_isMaxOn hS hC h0 h1 hz).1, (nash_binds hS hC h0 h1.le hz).1 hzb,
    (nash_isMaxOn hS hC h0 h1 hz).2⟩

/-- Nosal and Rocheteau (2011), eq. (6.21), p. 136: for `z ≤ z_θ(q*)`, the money-demand objective
(6.6) with the Nash surplus equals the objective (6.21) `−i z_θ(q) + σ [u(q) − z_θ(q)]` at
`q = q(z)`. -/
theorem demandObj_eq_621 (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {z : ℝ}
    (hz : 0 ≤ z) (hzb : z ≤ zN P θ P.qstar) :
    demandObj (nashSb P θ) σ i z = nashObj P θ σ i (qN P θ z) :=
  demandObj_eq_nashObj hS hC h0 h1 hz hzb

/-- Nosal and Rocheteau (2011), eq. (6.21), p. 136: (6.21) has a solution on `[0, q*]` for every
`θ ∈ [0, 1]` and every `i`. -/
theorem nash_exists (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (σ i : ℝ) :
    ∃ q ∈ Set.Icc 0 P.qstar, IsMaxOn (nashObj P θ σ i) (Set.Icc 0 P.qstar) q :=
  nashObj_exists hS hC h0 h1 σ i

/-- Nosal and Rocheteau (2011), p. 137 ("if `i > 0`, then buyers will choose an even lower amount
of real balances"): for `θ ∈ (0, 1]` and `i < i'`, every solution of (6.21) at `i'` is at most
every solution at `i` (decreasing differences: `z_θ(q)` is strictly increasing on `[0, q*]`). -/
theorem nash_argmax_antitone (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {i' q q' : ℝ}
    (hii : i < i') (hq : q ∈ Set.Icc 0 P.qstar) (hq' : q' ∈ Set.Icc 0 P.qstar)
    (hmax : IsMaxOn (nashObj P θ σ i) (Set.Icc 0 P.qstar) q)
    (hmax' : IsMaxOn (nashObj P θ σ i') (Set.Icc 0 P.qstar) q') : q' ≤ q := by
  by_contra hlt
  push Not at hlt
  have a1 : nashObj P θ σ i q' ≤ nashObj P θ σ i q := hmax hq'
  have a2 : nashObj P θ σ i' q ≤ nashObj P θ σ i' q' := hmax' hq
  have hz := zN_strictMonoOn hS h0 h1 hq hq' hlt
  unfold nashObj at a1 a2
  nlinarith [mul_lt_mul_of_pos_left hz (sub_pos.mpr hii)]

/-- Nosal and Rocheteau (2011), p. 136: at the Friedman rule `i = 0`, with `θ ∈ (0, 1]`, every
solution of (6.21) is positive (the buyer's surplus `Θ(q)(u − c)(q)` is positive on `(0, q*)`). -/
theorem nash_fr_pos (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) (hσ : 0 < σ) {q : ℝ}
    (hq : q ∈ Set.Icc 0 P.qstar) (hmax : IsMaxOn (nashObj P θ σ 0) (Set.Icc 0 P.qstar) q) :
    0 < q := by
  rcases hq.1.lt_or_eq with h | h
  · exact h
  exfalso
  have hy0 : 0 < P.qstar / 2 := half_pos P.qstar_pos
  have hyq : P.qstar / 2 < P.qstar := half_lt_self P.qstar_pos
  have hval : 0 < nashObj P θ σ 0 (P.qstar / 2) := by
    unfold nashObj
    rw [u_sub_zN]
    have := Theta_pos hS h0 h1 hy0
    have := P.surplus_pos hy0 (hyq.trans P.qstar_lt_qbar)
    have : 0 < σ * (Theta P θ (P.qstar / 2) * P.surplus (P.qstar / 2)) := by positivity
    simp only [neg_zero, zero_mul, zero_add]
    exact this
  have h2 : nashObj P θ σ 0 (P.qstar / 2) ≤ nashObj P θ σ 0 q := hmax ⟨hy0.le, hyq.le⟩
  have h3 : nashObj P θ σ 0 0 = 0 := by
    unfold nashObj
    rw [zN_zero, P.u_zero]
    ring
  rw [← h, h3] at h2
  linarith

/-- Nosal and Rocheteau (2011), p. 136: at the Friedman rule, for `θ ∈ (0, 1)`, every solution of
(6.21) is strictly below `q*` (Ch 4: `u(q*) − z_θ(q*)` is decreasing near `q*`). -/
theorem nash_fr_lt_qstar (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1)
    (hσ : 0 < σ) {q : ℝ} (hq : q ∈ Set.Icc 0 P.qstar)
    (hmax : IsMaxOn (nashObj P θ σ 0) (Set.Icc 0 P.qstar) q) : q < P.qstar :=
  isMaxOn_lt_qstar hS hC h0 h1 hσ le_rfl hq hmax

/-- Nosal and Rocheteau (2011), p. 137: for `θ ∈ (0, 1)` and `i > 0`, every solution of (6.21)
at `i` is strictly below every solution at the Friedman rule. -/
theorem nash_lt_fr (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1) (hσ : 0 < σ)
    (hi : 0 < i) {q q0 : ℝ} (hq : q ∈ Set.Icc 0 P.qstar) (hq0 : q0 ∈ Set.Icc 0 P.qstar)
    (hmax : IsMaxOn (nashObj P θ σ i) (Set.Icc 0 P.qstar) q)
    (hmax0 : IsMaxOn (nashObj P θ σ 0) (Set.Icc 0 P.qstar) q0) : q < q0 := by
  have hle := nash_argmax_antitone hS h0 h1.le hi hq0 hq hmax0 hmax
  rcases hle.lt_or_eq with h | h
  · exact h
  exfalso
  subst h
  have hpos := nash_fr_pos hS h0 h1.le hσ hq0 hmax0
  have hlt := nash_fr_lt_qstar hS hC h0 h1 hσ hq0 hmax0
  have f0 := foc_432 hS hC h0.le h1.le hσ hpos hlt hmax0
  have fi := foc_432 hS hC h0.le h1.le hσ hpos hlt hmax
  rw [zero_div] at f0
  have : 0 < i / σ := div_pos hi hσ
  linarith

/-- Nosal and Rocheteau (2011), p. 137: for `θ ∈ (0, 1)` the Friedman rule is optimal: welfare
`σ [u(q) − c(q)]` at any solution for `i > 0` is strictly below welfare at any solution for
`i = 0`. -/
theorem nash_welfare_lt_fr (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1)
    (hσ : 0 < σ) (hi : 0 < i) {q q0 : ℝ} (hq : q ∈ Set.Icc 0 P.qstar)
    (hq0 : q0 ∈ Set.Icc 0 P.qstar) (hmax : IsMaxOn (nashObj P θ σ i) (Set.Icc 0 P.qstar) q)
    (hmax0 : IsMaxOn (nashObj P θ σ 0) (Set.Icc 0 P.qstar) q0) :
    σ * P.surplus q < σ * P.surplus q0 :=
  mul_lt_mul_of_pos_left
    (P.surplus_strictMonoOn hq hq0 (nash_lt_fr hS hC h0 h1 hσ hi hq hq0 hmax hmax0)) hσ

/-- Nosal and Rocheteau (2011), p. 137: for `θ ∈ (0, 1]` and `i < i'`, welfare at any solution
for `i'` is at most welfare at any solution for `i`. -/
theorem nash_welfare_antitone (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) (hσ : 0 < σ)
    {i' q q' : ℝ} (hii : i < i') (hq : q ∈ Set.Icc 0 P.qstar) (hq' : q' ∈ Set.Icc 0 P.qstar)
    (hmax : IsMaxOn (nashObj P θ σ i) (Set.Icc 0 P.qstar) q)
    (hmax' : IsMaxOn (nashObj P θ σ i') (Set.Icc 0 P.qstar) q') :
    σ * P.surplus q' ≤ σ * P.surplus q :=
  mul_le_mul_of_nonneg_left (P.surplus_strictMonoOn.monotoneOn hq' hq
    (nash_argmax_antitone hS h0 h1 hii hq hq' hmax hmax')) hσ.le

/-- Nosal and Rocheteau (2011), p. 136: for `θ ∈ (0, 1)` the Friedman rule does not attain the
first best: welfare at any solution of (6.21) at `i = 0` is strictly below `σ [u(q*) − c(q*)]`. -/
theorem nash_fr_inefficient (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1)
    (hσ : 0 < σ) {q0 : ℝ} (hq0 : q0 ∈ Set.Icc 0 P.qstar)
    (hmax0 : IsMaxOn (nashObj P θ σ 0) (Set.Icc 0 P.qstar) q0) :
    σ * P.surplus q0 < σ * P.surplus P.qstar :=
  mul_lt_mul_of_pos_left (P.surplus_strictMonoOn hq0 ⟨P.qstar_pos.le, le_rfl⟩
    (nash_fr_lt_qstar hS hC h0 h1 hσ hq0 hmax0)) hσ

/-- Nosal and Rocheteau (2011), p. 136, Fig. 6.3 (top curve): for `θ = 1` (buyers take all) the
unique solution of (6.21) at the Friedman rule is `q*`. -/
theorem nash_one_fr_iff (hS : P.Smooth) (hσ : 0 < σ) {q : ℝ} (hq : q ∈ Set.Icc 0 P.qstar) :
    IsMaxOn (nashObj P 1 σ 0) (Set.Icc 0 P.qstar) q ↔ q = P.qstar := by
  have heq : ∀ x ∈ Set.Icc 0 P.qstar, nashObj P 1 σ 0 x = σ * P.surplus x := by
    intro x hx
    unfold nashObj
    rw [zN_theta_one hS hx.1]
    unfold DMPrefs.surplus
    ring
  have hs : P.qstar ∈ Set.Icc 0 P.qstar := ⟨P.qstar_pos.le, le_rfl⟩
  constructor
  · intro hmax
    by_contra hne
    have h1 : nashObj P 1 σ 0 P.qstar ≤ nashObj P 1 σ 0 q := hmax hs
    rw [heq _ hs, heq q hq] at h1
    have := P.surplus_lt_qstar hq.1 hne
    nlinarith
  · rintro rfl x hx
    change nashObj P 1 σ 0 x ≤ nashObj P 1 σ 0 P.qstar
    rw [heq x hx, heq _ hs]
    exact mul_le_mul_of_nonneg_left (P.qstar_isMaxOn (Set.mem_Ici.mpr hx.1)) hσ.le

/-- Nosal and Rocheteau (2011), p. 136, Fig. 6.3 (middle curve), with `u = 2√q`, `c = q`,
`θ = 1/2`: at the Friedman rule (6.21) has a solution, every solution `q₀` has `0 < q₀ < q* = 1`. -/
theorem sqrtLinear_nash_fr (hσ : 0 < σ) :
    ∃ q0 ∈ Set.Icc 0 Examples.sqrtLinear.qstar,
      IsMaxOn (nashObj Examples.sqrtLinear (1 / 2) σ 0) (Set.Icc 0 Examples.sqrtLinear.qstar) q0 ∧
      0 < q0 ∧ q0 < 1 := by
  obtain ⟨q0, hq0, hmax⟩ := nashObj_exists Examples.sqrtLinear_smooth sqrtLinear_C2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) σ 0
  refine ⟨q0, hq0, hmax,
    nash_fr_pos Examples.sqrtLinear_smooth (by norm_num) (by norm_num) hσ hq0 hmax, ?_⟩
  have := nash_fr_lt_qstar Examples.sqrtLinear_smooth sqrtLinear_C2 (by norm_num) (by norm_num)
    hσ hq0 hmax
  rwa [Examples.sqrtLinear_qstar] at this

/-! ### Proportional bargaining, (6.22) -/

/-- Nosal and Rocheteau (2011), p. 137: under proportional bargaining the buyer's surplus is the
share `θ` of the match surplus, `u(q) − z_θ(q) = θ [u(q) − c(q)]`, so it increases with the match
surplus. -/
theorem prop_buyer_surplus (q : ℝ) : P.u q - zP P θ q = θ * P.surplus q :=
  u_sub_zP θ q

/-- Nosal and Rocheteau (2011), eq. (6.22), p. 137: `−i z_θ(q) + σ [u(q) − z_θ(q)]
= −i z_θ(q) + σ θ [u(q) − c(q)]`. -/
theorem prop_obj_622 (q : ℝ) :
    -i * zP P θ q + σ * (P.u q - zP P θ q) = propObj P θ σ i q :=
  propObj_eq_431 θ σ i q

/-- Nosal and Rocheteau (2011), eq. (6.22), p. 137: at the Friedman rule the unique solution of
(6.22) is `q*`. -/
theorem prop_fr_isMaxOn_iff (h0 : 0 < θ) (hσ : 0 < σ) {q : ℝ} (hq : 0 ≤ q) :
    IsMaxOn (propObj P θ σ 0) (Set.Ici 0) q ↔ q = P.qstar := by
  have hk : 0 < σ * θ := mul_pos hσ h0
  rw [isMaxOn_affine_iff (g := P.surplus) (b := 0) hk
    (fun x => by unfold propObj; ring)]
  constructor
  · intro hmax
    by_contra hne
    have h1 : P.surplus P.qstar ≤ P.surplus q := hmax (Set.mem_Ici.mpr P.qstar_pos.le)
    linarith [P.surplus_lt_qstar hq hne]
  · rintro rfl
    exact P.qstar_isMaxOn

/-- Nosal and Rocheteau (2011), p. 137: under proportional bargaining at the Friedman rule the
buyer's money-demand problem (6.6) is solved exactly by `z ≥ z_θ(q*)`. -/
theorem prop_fr_demand_iff (h0 : 0 < θ) (h1 : θ ≤ 1) (hσ : 0 < σ) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj (propSb P θ) σ 0) (Set.Ici 0) z ↔ zP P θ P.qstar ≤ z := by
  have hk : 0 < σ * θ := mul_pos hσ h0
  rw [isMaxOn_affine_iff (g := fun x => P.surplus (qP P θ x)) (b := 0) hk
    (fun x => by unfold demandObj propSb; ring)]
  constructor
  · intro hmax
    have hb : 0 ≤ zP P θ P.qstar := (zP_qstar_pos h0.le h1).le
    have h2 : P.surplus (qP P θ (zP P θ P.qstar)) ≤ P.surplus (qP P θ z) :=
      hmax (Set.mem_Ici.mpr hb)
    rw [qP_of_le h0.le h1 le_rfl] at h2
    have hq : qP P θ z = P.qstar := by
      by_contra hne
      linarith [P.surplus_lt_qstar (qP_mem θ z).1 hne]
    by_contra hlt
    push Not at hlt
    have h3 := zP_qP (P := P) h0.le h1 hz
    rw [hq, min_eq_left hlt.le] at h3
    linarith
  · intro hle x _
    change P.surplus (qP P θ x) ≤ P.surplus (qP P θ z)
    rw [qP_of_le h0.le h1 hle]
    exact P.qstar_isMaxOn (Set.mem_Ici.mpr (qP_mem θ x).1)

/-- Nosal and Rocheteau (2011), p. 137: under proportional bargaining every solution of the
buyer's problem at the Friedman rule trades `q*`: the Friedman rule attains the first best. -/
theorem prop_fr_traded (h0 : 0 < θ) (h1 : θ ≤ 1) (hσ : 0 < σ) {z : ℝ} (hz : 0 ≤ z)
    (hmax : IsMaxOn (demandObj (propSb P θ) σ 0) (Set.Ici 0) z) : qP P θ z = P.qstar :=
  qP_of_le h0.le h1 ((prop_fr_demand_iff h0 h1 hσ hz).mp hmax)

/-- Nosal and Rocheteau (2011), p. 137: the proportional quantity is strictly decreasing in `i`
over the rates at which money is valued (`0 < i`, `σθ − i(1 − θ) > 0`). -/
theorem qProp_strictAntiOn_i (hS : P.Smooth) (h0 : 0 < θ) (hσ : 0 < σ) :
    StrictAntiOn (fun i => qProp P θ σ i) {i | 0 < i ∧ 0 < σ * θ - i * (1 - θ)} := by
  intro i hi j hj hij
  have hgi : 0 < i / (σ * θ - i * (1 - θ)) := div_pos hi.1 hi.2
  have hgj : 0 < j / (σ * θ - j * (1 - θ)) := div_pos hj.1 hj.2
  refine qD_strictAntiOn hS one_pos hgi hgj ?_
  rw [div_lt_div_iff₀ hi.2 hj.2]
  nlinarith [mul_lt_mul_of_pos_right hij (mul_pos hσ h0)]

/-- Nosal and Rocheteau (2011), p. 137: "as `i` tends to `0`, `q` approaches `q*`". -/
theorem prop_tendsto (hS : P.Smooth) (h0 : 0 < θ) (hσ : 0 < σ) :
    Tendsto (fun i => qProp P θ σ i) (𝓝[>] 0) (𝓝 P.qstar) :=
  tendsto_qProp hS h0 hσ

/-- Nosal and Rocheteau (2011), p. 137: under proportional bargaining, for `i > 0` welfare at the
solution of (6.22) is strictly below the first best attained by the Friedman rule. -/
theorem prop_welfare_lt_fr (hS : P.Smooth) (h0 : 0 < θ) (hσ : 0 < σ) (hi : 0 < i) {q : ℝ}
    (hq : 0 ≤ q) (hmax : IsMaxOn (propObj P θ σ i) (Set.Ici 0) q) :
    σ * P.surplus q < σ * P.surplus P.qstar := by
  refine mul_lt_mul_of_pos_left ?_ hσ
  by_cases hA : 0 < σ * θ - i * (1 - θ)
  · rw [propObj_isMaxOn_unique hS h0 hσ hi hA hq hmax]
    have hm := qProp_mem hS hi hA
    exact P.surplus_strictMonoOn ⟨hm.1.le, hm.2.le⟩ ⟨P.qstar_pos.le, le_rfl⟩ hm.2
  · push Not at hA
    rw [(propObj_isMaxOn_zero h0 hσ hi.le hA).2 q hq hmax, P.surplus_zero]
    exact P.surplus_qstar_pos

/-! ### Walrasian pricing and competitive posting -/

/-- Nosal and Rocheteau (2011), p. 137 (Ch 4 Section 4.3): with Walrasian pricing and `i > 0`, the
equilibrium is unique and `q` is the solution `q(i)` of (6.8). -/
theorem walras_68 (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) {M p qb qs φ : ℝ} (hM : 0 < M) :
    IsWalrasEq P σ i M p qb qs φ ↔
      qb = qD P σ i ∧ qs = qD P σ i ∧ p = deriv P.c (qD P σ i) ∧ φ = phiW P σ i M :=
  isWalrasEq_iff hS hσ hi hM

/-- Nosal and Rocheteau (2011), eq. (6.8), p. 137: in a Walrasian equilibrium the traded quantity
satisfies `u'(q)/c'(q) = 1 + i/σ`. -/
theorem walras_ratio_68 (hS : P.Smooth) (hσ : 0 < σ) {M p qb qs φ : ℝ}
    (h : IsWalrasEq P σ i M p qb qs φ) : 0 < qb ∧ ratio P qb = 1 + i / σ :=
  ratio_of_isWalrasEq hS hσ h

/-- Nosal and Rocheteau (2011), p. 137: with Walrasian pricing the Friedman rule implements the
efficient allocation: at `i = 0` the Walrasian equilibrium is unique with `q = q*`,
`p = c'(q*)` and `φ = c'(q*) q*/M`. -/
theorem walras_fr_iff (hS : P.Smooth) (hσ : 0 < σ) {M p qb qs φ : ℝ} (hM : 0 < M) :
    IsWalrasEq P σ 0 M p qb qs φ ↔
      qb = P.qstar ∧ qs = P.qstar ∧ p = deriv P.c P.qstar ∧
        φ = deriv P.c P.qstar * P.qstar / M := by
  constructor
  · intro h
    obtain ⟨hqb0, hr⟩ := ratio_of_isWalrasEq hS hσ h
    rw [zero_div, add_zero] at hr
    have hd : deriv P.u qb = deriv P.c qb := by
      unfold ratio at hr
      rwa [div_eq_one_iff_eq (hS.deriv_c_pos hqb0).ne'] at hr
    have hqb := (hS.deriv_eq_iff hqb0).mp hd
    obtain ⟨_, _, hsup, _, hbs, hmon⟩ := h
    have hqs : qs = P.qstar := by rw [← hbs]; exact hqb
    have hp : p = deriv P.c P.qstar := by
      have hqs0 : 0 < qs := by rw [hqs]; exact P.qstar_pos
      rw [← hqs]
      exact (supply_isMaxOn_iff hS hqs0).mp hsup
    refine ⟨hqb, hqs, hp, ?_⟩
    rw [eq_div_iff hM.ne', ← hp, ← hqb]
    linarith [hmon]
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨P.qstar_pos.le, P.qstar_pos.le, (supply_isMaxOn_iff hS P.qstar_pos).mpr rfl,
      (buyer_isMaxOn_iff hS hσ P.qstar_pos).mpr ?_, rfl, ?_⟩
    · rw [zero_div, add_zero, one_mul, hS.deriv_u_qstar]
    · field_simp

/-- Nosal and Rocheteau (2011), p. 137 (Ch 4 Section 4.4): under competitive posting with `i > 0`
the posted quantity maximises `Ū^b`'s objective `−i c(q) + σ [u(q) − c(q)]` iff `q = q(i)`, the
solution of (6.8). -/
theorem posting_68 (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) {q : ℝ} (hq : 0 ≤ q) :
    IsMaxOn (ubarObj P σ i) (Set.Ici 0) q ↔ q = qD P σ i :=
  ubarObj_isMaxOn_iff hS hσ hi hq

/-- Nosal and Rocheteau (2011), p. 137 (Ch 4 Section 4.4, T4.19): in every competitive-posting
equilibrium with `N > 0` buyers and `i > 0`, every active seller posts `q(i)`, the solution of
(6.8), whatever the buyer/seller ratio. -/
theorem posting_eq_68 {J : Type*} [MeasurableSpace J] {μ : Measure J} [IsProbabilityMeasure μ]
    {N U n0 : ℝ} {q z n : J → ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) (hN : 0 < N)
    (h : IsPostingEq P σ i N U n0 μ q z n) {j : J} (hj : 0 < n j) : q j = qD P σ i := by
  rcases lt_trichotomy N 1 with hN1 | hN1 | hN1
  · exact ((IsPostingEq.of_lt_one hS hσ hi hN hN1 h).2.2.2 j hj).1
  · exact ((IsPostingEq.of_eq_one hS hσ hi hN1 h).2.2.2 j hj).1
  · exact ((IsPostingEq.of_one_lt hS hσ hi hN1 h).2.2 j).2.1

/-- Nosal and Rocheteau (2011), p. 137: under competitive posting at the Friedman rule the
objective `σ [u(q) − c(q)]` is maximised exactly at `q*`. -/
theorem posting_fr_iff (hσ : 0 < σ) {q : ℝ} (hq : 0 ≤ q) :
    IsMaxOn (ubarObj P σ 0) (Set.Ici 0) q ↔ q = P.qstar := by
  rw [isMaxOn_affine_iff (g := P.surplus) (b := 0) hσ
    (fun x => by unfold ubarObj DMPrefs.surplus; ring)]
  constructor
  · intro hmax
    by_contra hne
    have h1 : P.surplus P.qstar ≤ P.surplus q := hmax (Set.mem_Ici.mpr P.qstar_pos.le)
    linarith [P.surplus_lt_qstar hq hne]
  · rintro rfl
    exact P.qstar_isMaxOn

end NosalRocheteau.OptimumQuantity.Protocols

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Friedman rule is not necessary for the first best

Nosal and Rocheteau (2011), Chapter 6, Section 6.4 "Necessity of the Friedman Rule",
pp. 138–142, eqs. (6.23)–(6.25), Figs. 6.4–6.5.

**The mechanism (p. 138).** For `z ≥ c(q*)` it prescribes `q = q*`, `d = c(q*)`; for
`z < c(q*)` it prescribes `q = u⁻¹(z) < q*`, `d = z` (`mq`, `md`, `uinv`, `mech_of_le`,
`mech_of_lt`). It is a `TradingProtocol` (`mech`), so it satisfies the liquidity constraint and
both participation constraints: it is individually rational (`mech_ir`). It is pairwise Pareto
efficient for every `z ≥ 0` (`mech_pairwiseEfficient`): no `(q', d')` with `q' ≥ 0`, `d' ≤ z`
makes one party better off without making the other worse off. The buyer's surplus is the step
function `[u(q*) − c(q*)] 1{z ≥ c(q*)}` (`mech_Sb`, Fig. 6.5 top), and the seller's is
`z − c(u⁻¹(z))` below `c(q*)` and `0` above (`mech_seller`).

**The buyer's problem (6.23)** is `max_{z ≥ 0} −i z + σ [u(q*) − c(q*)] 1{z ≥ c(q*)}`
(`obj623`, `demandObj_mech`). For `i > 0`, with `Δ = −i c(q*) + σ [u(q*) − c(q*)]`, its solutions
are exactly `z = c(q*)` if `Δ > 0`, `z ∈ {0, c(q*)}` if `Δ = 0`, and `z = 0` if `Δ < 0`
(`isMaxOn_623_iff`); at `i = 0` they are `z ≥ c(q*)` (`isMaxOn_623_zero_iff`). Money is valued
iff `Δ ≥ 0` (`exists_monetary_iff`), and then the monetary solution trades `q*` whatever `i`:
**money is superneutral** (`superneutral`).

**(6.24)–(6.25).** With `i = γ/β − 1`, `Δ ≥ 0` iff `γ ≤ γ̄ = β + σ [u(q*) − c(q*)]/[(1 + r) c(q*)]`
(`gammaBar`, `delta_nonneg_iff_624`, `exists_monetary_gamma_iff`, `superneutral_gamma`), and
`γ̄ ≥ 1` iff (6.25) `c(q*) ≤ σ u(q*)/(r + σ)` (`gammaBar_ge_one_iff_625`): under (6.25) the first
best is implemented at price stability `γ = 1` (`price_stability_625`), whereas under
take-it-or-leave-it offers `γ = 1 > β` gives `q < q*` (`tioli_price_stability_lt`). Instance
`u = 2√q`, `c = q`: `γ̄ = β(1 + σ)` and (6.25) iff `r ≤ σ` (`sqrtLinear_gammaBar`,
`sqrtLinear_625`).
-/

namespace NosalRocheteau.OptimumQuantity.Necessity

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.OptimumQuantity.FriedmanRule
open NosalRocheteau.MoneyInEquilibrium.Proportional.Inverse

/-! ### The mechanism -/

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), p. 138: the inverse `u⁻¹` of the buyer's utility on
`[0, u(q*)]` (clamped to `[0, q*]`). -/
noncomputable def uinv (z : ℝ) : ℝ := invQ P.u P.qstar z

/-- Nosal and Rocheteau (2011), p. 138: the mechanism's quantity, `q* ` if `z ≥ c(q*)`,
`u⁻¹(z)` otherwise. -/
noncomputable def mq (z : ℝ) : ℝ := if P.c P.qstar ≤ z then P.qstar else uinv P z

/-- Nosal and Rocheteau (2011), p. 138: the mechanism's real payment, `c(q*)` if `z ≥ c(q*)`,
`z` otherwise. -/
noncomputable def md (z : ℝ) : ℝ := if P.c P.qstar ≤ z then P.c P.qstar else z

variable {P}

/-- Nosal and Rocheteau (2011), p. 138: `u⁻¹(z) ∈ [0, q*]`. -/
theorem uinv_mem (z : ℝ) : uinv P z ∈ Set.Icc 0 P.qstar :=
  invQ_mem P.qstar_pos (P.u_continuousOn.mono Set.Icc_subset_Ici_self) P.u_zero z

/-- Nosal and Rocheteau (2011), p. 138: `u(u⁻¹(z)) = z` for `z ∈ [0, u(q*)]`. -/
theorem u_uinv {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ P.u P.qstar) : P.u (uinv P z) = z :=
  f_invQ_of_mem P.qstar_pos (P.u_strictMonoOn.mono Set.Icc_subset_Ici_self)
    (P.u_continuousOn.mono Set.Icc_subset_Ici_self) P.u_zero ⟨hz0, hz⟩

/-- Nosal and Rocheteau (2011), p. 138: `c(q*) < u(q*)`. -/
theorem c_qstar_lt_u : P.c P.qstar < P.u P.qstar :=
  (P.c_lt_u_iff P.qstar_pos).mpr P.qstar_lt_qbar

/-- Nosal and Rocheteau (2011), p. 138: for `z ≥ c(q*)` the mechanism gives `q = q*`,
`d = c(q*)`. -/
theorem mech_of_le {z : ℝ} (h : P.c P.qstar ≤ z) : mq P z = P.qstar ∧ md P z = P.c P.qstar := by
  simp [mq, md, h]

/-- Nosal and Rocheteau (2011), p. 138: for `0 ≤ z < c(q*)` the mechanism gives
`q = u⁻¹(z) < q*` with `u(q) = z`, and `d = z`. -/
theorem mech_of_lt {z : ℝ} (hz0 : 0 ≤ z) (h : z < P.c P.qstar) :
    mq P z = uinv P z ∧ md P z = z ∧ uinv P z < P.qstar ∧ P.u (uinv P z) = z := by
  have hu := u_uinv hz0 (h.trans c_qstar_lt_u).le
  refine ⟨by simp [mq, not_le.mpr h], by simp [md, not_le.mpr h], ?_, hu⟩
  rcases (uinv_mem (P := P) z).2.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    rw [heq] at hu
    linarith [c_qstar_lt_u (P := P)]

variable (P) in
/-- Nosal and Rocheteau (2011), p. 138, Fig. 6.4: the mechanism as a trading protocol: liquidity
constraint `d ≤ z`, seller participation `c(q) ≤ d`, buyer participation `d ≤ u(q)`. -/
noncomputable def mech : TradingProtocol P where
  q := mq P
  d := md P
  q_nonneg z _ := by
    unfold mq
    split_ifs
    · exact P.qstar_pos.le
    · exact (uinv_mem z).1
  d_le z _ := by
    unfold md
    split_ifs with h
    · exact h
    · exact le_rfl
  seller_ir z hz := by
    unfold mq md
    split_ifs with h
    · exact le_rfl
    · have hm := uinv_mem (P := P) z
      have := c_le_u_of_le_qstar hm.1 hm.2
      rwa [u_uinv hz ((not_le.mp h).trans c_qstar_lt_u).le] at this
  buyer_ir z hz := by
    unfold mq md
    split_ifs with h
    · exact c_le_u_of_le_qstar P.qstar_pos.le le_rfl
    · rw [u_uinv hz ((not_le.mp h).trans c_qstar_lt_u).le]

/-- Nosal and Rocheteau (2011), p. 138: the mechanism is individually rational: for every
`z ≥ 0`, both `u^b = u(q) − d ≥ 0` and `u^s = d − c(q) ≥ 0`. -/
theorem mech_ir {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ P.u (mq P z) - md P z ∧ 0 ≤ md P z - P.c (mq P z) :=
  ⟨sub_nonneg.mpr ((mech P).buyer_ir z hz), sub_nonneg.mpr ((mech P).seller_ir z hz)⟩

/-- Nosal and Rocheteau (2011), p. 140, Fig. 6.5 (top panel): the buyer's surplus under the
mechanism is the step function `[u(q*) − c(q*)] 1{z ≥ c(q*)}`. -/
theorem mech_Sb {z : ℝ} (hz : 0 ≤ z) :
    (mech P).Sb z = if P.c P.qstar ≤ z then P.surplus P.qstar else 0 := by
  change P.u (mq P z) - md P z = _
  split_ifs with h
  · rw [(mech_of_le h).1, (mech_of_le h).2]
    rfl
  · have h' := mech_of_lt hz (not_le.mp h)
    rw [h'.1, h'.2.1, h'.2.2.2, sub_self]

/-- Nosal and Rocheteau (2011), pp. 138–140, Fig. 6.4: the seller's surplus under the mechanism:
`0` if `z ≥ c(q*)` (the buyer gets the whole match surplus), `z − c(u⁻¹(z)) = u(q) − c(q)` if
`z < c(q*)` (the seller gets the whole match surplus). -/
theorem mech_seller {z : ℝ} (hz : 0 ≤ z) :
    (P.c P.qstar ≤ z → md P z - P.c (mq P z) = 0) ∧
      (z < P.c P.qstar → md P z - P.c (mq P z) = P.surplus (mq P z)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [(mech_of_le h).1, (mech_of_le h).2, sub_self]
  · have h' := mech_of_lt hz h
    rw [h'.1, h'.2.1]
    unfold DMPrefs.surplus
    rw [h'.2.2.2]

/-- Nosal and Rocheteau (2011), p. 138: the terms `(q, d)` are feasible in a match where the
buyer holds `z`: `q ≥ 0` and the liquidity constraint `d ≤ z`. -/
def MechFeasible (z q d : ℝ) : Prop := 0 ≤ q ∧ d ≤ z

variable (P) in
/-- Nosal and Rocheteau (2011), p. 138: pairwise Pareto efficiency of `(q, d)` given `z`: it is
feasible and every feasible `(q', d')` that makes neither party worse off gives both exactly the
same payoffs (no joint defection by the matched pair is profitable). -/
def PairwiseEfficient (z q d : ℝ) : Prop :=
  MechFeasible z q d ∧ ∀ q' d', MechFeasible z q' d' → P.u q - d ≤ P.u q' - d' →
    d - P.c q ≤ d' - P.c q' → P.u q' - d' = P.u q - d ∧ d' - P.c q' = d - P.c q

/-- Nosal and Rocheteau (2011), p. 138: the mechanism is pairwise Pareto efficient for every
`z ≥ 0` (even among agreements with negative payments). -/
theorem mech_pairwiseEfficient {z : ℝ} (hz : 0 ≤ z) :
    PairwiseEfficient P z (mq P z) (md P z) := by
  refine ⟨⟨(mech P).q_nonneg z hz, (mech P).d_le z hz⟩, fun q' d' hf hb hs => ?_⟩
  by_cases h : P.c P.qstar ≤ z
  · rw [(mech_of_le h).1, (mech_of_le h).2] at hb hs ⊢
    have hmax : P.surplus q' ≤ P.surplus P.qstar := P.qstar_isMaxOn (Set.mem_Ici.mpr hf.1)
    unfold DMPrefs.surplus at hmax
    constructor <;> linarith
  · have h' := mech_of_lt hz (not_le.mp h)
    rw [h'.1, h'.2.1] at hb hs ⊢
    have hq := uinv_mem (P := P) z
    have hle : q' ≤ uinv P z := by
      by_contra hlt
      push Not at hlt
      have := P.c_strictMonoOn (Set.mem_Ici.mpr hq.1) (Set.mem_Ici.mpr hf.1) hlt
      linarith [hf.2]
    have heq : q' = uinv P z := by
      rcases hle.lt_or_eq with hlt | heq
      · exfalso
        have := P.surplus_strictMonoOn ⟨hf.1, hle.trans hq.2⟩ hq hlt
        unfold DMPrefs.surplus at this
        rw [h'.2.2.2] at this hb
        linarith
      · exact heq
    subst heq
    rw [h'.2.2.2] at hb ⊢
    constructor <;> linarith [hf.2]

/-! ### The buyer's problem (6.23) -/

variable (P) in
/-- Nosal and Rocheteau (2011), eq. (6.23), p. 140: the objective
`−i z + σ [u(q*) − c(q*)] 1{z ≥ c(q*)}`. -/
noncomputable def obj623 (σ i z : ℝ) : ℝ :=
  -i * z + σ * (if P.c P.qstar ≤ z then P.surplus P.qstar else 0)

variable (P) in
/-- Nosal and Rocheteau (2011), p. 140: the buyer's net payoff from holding `c(q*)`,
`Δ = −i c(q*) + σ [u(q*) − c(q*)]`. -/
noncomputable def delta (σ i : ℝ) : ℝ := -i * P.c P.qstar + σ * P.surplus P.qstar

variable {σ i : ℝ}

/-- Nosal and Rocheteau (2011), eq. (6.23), p. 140: under the mechanism the money-demand
objective (6.6) is (6.23). -/
theorem demandObj_mech {z : ℝ} (hz : 0 ≤ z) : demandObj (mech P).Sb σ i z = obj623 P σ i z := by
  rw [demandObj, mech_Sb hz, obj623]

/-- Nosal and Rocheteau (2011), eq. (6.23), p. 140: below `c(q*)` the objective is `−i z`. -/
theorem obj623_of_lt {z : ℝ} (h : z < P.c P.qstar) : obj623 P σ i z = -i * z := by
  simp [obj623, not_le.mpr h]

/-- Nosal and Rocheteau (2011), eq. (6.23), p. 140: from `c(q*)` on the objective is
`−i z + σ [u(q*) − c(q*)]`. -/
theorem obj623_of_le {z : ℝ} (h : P.c P.qstar ≤ z) :
    obj623 P σ i z = -i * z + σ * P.surplus P.qstar := by
  simp [obj623, h]

/-- Nosal and Rocheteau (2011), eq. (6.23), p. 140: for `i > 0` the solutions of (6.23) are
`z = c(q*)` if `Δ > 0`, `z ∈ {0, c(q*)}` if `Δ = 0`, and `z = 0` if `Δ < 0`. -/
theorem isMaxOn_623_iff (hi : 0 < i) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (obj623 P σ i) (Set.Ici 0) z ↔
      (0 < delta P σ i ∧ z = P.c P.qstar) ∨ (delta P σ i = 0 ∧ (z = 0 ∨ z = P.c P.qstar)) ∨
        (delta P σ i < 0 ∧ z = 0) := by
  have hc := zbar_pos P
  have v0 : obj623 P σ i 0 = 0 := by rw [obj623_of_lt hc]; ring
  have vc : obj623 P σ i (P.c P.qstar) = delta P σ i := by rw [obj623_of_le le_rfl, delta]
  have bound : ∀ x, 0 ≤ x → obj623 P σ i x ≤ 0 ∨ obj623 P σ i x ≤ delta P σ i := by
    intro x hx
    rcases lt_or_ge x (P.c P.qstar) with h | h
    · left; rw [obj623_of_lt h]; nlinarith
    · right; rw [obj623_of_le h, delta]; nlinarith
  constructor
  · intro hmax
    have a0 : obj623 P σ i 0 ≤ obj623 P σ i z := hmax (Set.mem_Ici.mpr le_rfl)
    have ac : obj623 P σ i (P.c P.qstar) ≤ obj623 P σ i z := hmax (Set.mem_Ici.mpr hc.le)
    rw [v0] at a0
    rw [vc] at ac
    rcases lt_or_ge z (P.c P.qstar) with h | h
    · rw [obj623_of_lt h] at a0 ac
      have hz0 : z = 0 := by nlinarith
      rcases lt_or_eq_of_le (show delta P σ i ≤ 0 by nlinarith) with hd | hd
      · exact Or.inr (Or.inr ⟨hd, hz0⟩)
      · exact Or.inr (Or.inl ⟨hd, Or.inl hz0⟩)
    · rw [obj623_of_le h] at a0 ac
      have hzc : z = P.c P.qstar := by
        rw [delta] at ac
        nlinarith
      have hd : 0 ≤ delta P σ i := by
        rw [delta]
        rw [hzc] at a0
        linarith
      rcases hd.lt_or_eq with hd | hd
      · exact Or.inl ⟨hd, hzc⟩
      · exact Or.inr (Or.inl ⟨hd.symm, Or.inr hzc⟩)
  · intro hcase x (hx : 0 ≤ x)
    change obj623 P σ i x ≤ obj623 P σ i z
    rcases hcase with ⟨hd, rfl⟩ | ⟨hd, rfl | rfl⟩ | ⟨hd, rfl⟩
    · rw [vc]; rcases bound x hx with h | h <;> linarith
    · rw [v0]; rcases bound x hx with h | h <;> linarith
    · rw [vc]; rcases bound x hx with h | h <;> linarith
    · rw [v0]; rcases bound x hx with h | h <;> linarith

/-- Nosal and Rocheteau (2011), eq. (6.23), p. 140: at `i = 0` (with `σ > 0`) the solutions of
(6.23) are exactly `z ≥ c(q*)`. -/
theorem isMaxOn_623_zero_iff (hσ : 0 < σ) {z : ℝ} :
    IsMaxOn (obj623 P σ 0) (Set.Ici 0) z ↔ P.c P.qstar ≤ z := by
  have hS := P.surplus_qstar_pos
  constructor
  · intro hmax
    by_contra h
    push Not at h
    have ac : obj623 P σ 0 (P.c P.qstar) ≤ obj623 P σ 0 z :=
      hmax (Set.mem_Ici.mpr (zbar_pos P).le)
    rw [obj623_of_le le_rfl, obj623_of_lt h] at ac
    nlinarith
  · intro h x (hx : 0 ≤ x)
    change obj623 P σ 0 x ≤ obj623 P σ 0 z
    rw [obj623_of_le h]
    rcases lt_or_ge x (P.c P.qstar) with h' | h'
    · rw [obj623_of_lt h']; nlinarith
    · rw [obj623_of_le h']; simp

/-- Nosal and Rocheteau (2011), p. 140: for `i > 0`, money is valued (some solution of (6.23)
has `z > 0`) iff `Δ = −i c(q*) + σ [u(q*) − c(q*)] ≥ 0`, and then `z = c(q*)` is a solution. -/
theorem exists_monetary_iff (hi : 0 < i) :
    (∃ z, 0 < z ∧ IsMaxOn (obj623 P σ i) (Set.Ici 0) z) ↔ 0 ≤ delta P σ i := by
  have hc := zbar_pos P
  constructor
  · rintro ⟨z, hz, hmax⟩
    rcases (isMaxOn_623_iff hi hz.le).mp hmax with ⟨hd, -⟩ | ⟨hd, -⟩ | ⟨-, rfl⟩
    · exact hd.le
    · exact hd.ge
    · exact absurd hz (lt_irrefl 0)
  · intro hd
    refine ⟨P.c P.qstar, hc, (isMaxOn_623_iff hi hc.le).mpr ?_⟩
    rcases hd.lt_or_eq with hd | hd
    · exact Or.inl ⟨hd, rfl⟩
    · exact Or.inr (Or.inl ⟨hd.symm, Or.inr rfl⟩)

/-- Nosal and Rocheteau (2011), p. 140: **superneutrality**: whenever money is valued
(`i > 0`, `Δ ≥ 0`), `z = c(q*)` solves (6.23) and every monetary solution trades `q*`,
independently of `i`; if `Δ > 0` it is the unique solution. -/
theorem superneutral (hi : 0 < i) (hd : 0 ≤ delta P σ i) :
    IsMaxOn (obj623 P σ i) (Set.Ici 0) (P.c P.qstar) ∧ mq P (P.c P.qstar) = P.qstar ∧
      (∀ z, 0 < z → IsMaxOn (obj623 P σ i) (Set.Ici 0) z → mq P z = P.qstar) ∧
      (0 < delta P σ i → ∀ z, 0 ≤ z → IsMaxOn (obj623 P σ i) (Set.Ici 0) z →
        z = P.c P.qstar) := by
  have hc := zbar_pos P
  refine ⟨(exists_monetary_iff hi).mpr hd |>.elim fun _ _ => ?_, (mech_of_le le_rfl).1,
    fun z hz hmax => ?_, fun hd' z hz hmax => ?_⟩
  · refine (isMaxOn_623_iff hi hc.le).mpr ?_
    rcases hd.lt_or_eq with hd | hd
    · exact Or.inl ⟨hd, rfl⟩
    · exact Or.inr (Or.inl ⟨hd.symm, Or.inr rfl⟩)
  · rcases (isMaxOn_623_iff hi hz.le).mp hmax with ⟨-, rfl⟩ | ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩
    · exact (mech_of_le le_rfl).1
    · exact absurd hz (lt_irrefl 0)
    · exact (mech_of_le le_rfl).1
    · exact absurd hz (lt_irrefl 0)
  · rcases (isMaxOn_623_iff hi hz).mp hmax with ⟨-, h⟩ | ⟨hd0, -⟩ | ⟨hd0, -⟩
    · exact h
    · linarith
    · linarith

/-- Nosal and Rocheteau (2011), p. 140: `Δ ≥ 0` iff `i ≤ σ [u(q*) − c(q*)]/c(q*)`. -/
theorem delta_nonneg_iff : 0 ≤ delta P σ i ↔ i ≤ σ * P.surplus P.qstar / P.c P.qstar := by
  have hc := zbar_pos P
  rw [delta, le_div_iff₀ hc]
  constructor <;> intro h <;> linarith

/-! ### The threshold `γ̄` (6.24) and condition (6.25) -/

variable (P) in
/-- Nosal and Rocheteau (2011), eq. (6.24), p. 140: the highest money growth rate compatible with
a monetary equilibrium, `γ̄ = β + σ [u(q*) − c(q*)]/[(1 + r) c(q*)]`. -/
noncomputable def gammaBar (β σ : ℝ) : ℝ :=
  β + σ * P.surplus P.qstar / ((1 + Env.rate β) * P.c P.qstar)

/-- Nosal and Rocheteau (2011), eq. (6.24), p. 140: `γ̄ = β (1 + σ [u(q*) − c(q*)]/c(q*))`. -/
theorem gammaBar_eq {β : ℝ} (hβ : 0 < β) (σ : ℝ) :
    gammaBar P β σ = β * (1 + σ * P.surplus P.qstar / P.c P.qstar) := by
  have hc := (zbar_pos P).ne'
  unfold gammaBar Env.rate
  rw [add_sub_cancel]
  field_simp

/-- Nosal and Rocheteau (2011), eq. (6.24), p. 140: with `i = γ/β − 1`, `Δ ≥ 0` iff `γ ≤ γ̄`. -/
theorem delta_nonneg_iff_624 {β γ : ℝ} (hβ : 0 < β) :
    0 ≤ delta P σ (nominalRate β γ) ↔ γ ≤ gammaBar P β σ := by
  have hc := zbar_pos P
  rw [delta_nonneg_iff, gammaBar_eq hβ, nominalRate, sub_le_iff_le_add, add_comm,
    div_le_iff₀ hβ, mul_comm]

/-- Nosal and Rocheteau (2011), eq. (6.24), p. 140: for `γ > β`, a monetary equilibrium exists
under the mechanism iff `γ ≤ γ̄`. -/
theorem exists_monetary_gamma_iff {β γ : ℝ} (hβ : 0 < β) (hγ : β < γ) :
    (∃ z, 0 < z ∧ IsMaxOn (obj623 P σ (nominalRate β γ)) (Set.Ici 0) z) ↔
      γ ≤ gammaBar P β σ := by
  rw [exists_monetary_iff ((nominalRate_pos_iff hβ).mpr hγ), delta_nonneg_iff_624 hβ]

/-- Nosal and Rocheteau (2011), pp. 140–141: superneutrality in terms of money growth: for every
`γ ∈ (β, γ̄]`, `z = c(q*)` solves (6.23) and every monetary solution trades `q*`. -/
theorem superneutral_gamma {β γ : ℝ} (hβ : 0 < β) (hγ : β < γ) (hγb : γ ≤ gammaBar P β σ) :
    IsMaxOn (obj623 P σ (nominalRate β γ)) (Set.Ici 0) (P.c P.qstar) ∧
      ∀ z, 0 < z → IsMaxOn (obj623 P σ (nominalRate β γ)) (Set.Ici 0) z → mq P z = P.qstar := by
  have h := superneutral ((nominalRate_pos_iff hβ).mpr hγ) ((delta_nonneg_iff_624 hβ).mpr hγb)
  exact ⟨h.1, h.2.2.1⟩

/-- Nosal and Rocheteau (2011), eq. (6.25), p. 140: for `0 < β < 1` (`r > 0`) and `σ > 0`,
`γ̄ ≥ 1` iff `c(q*) ≤ σ u(q*)/(r + σ)`. -/
theorem gammaBar_ge_one_iff_625 {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) :
    1 ≤ gammaBar P β σ ↔ P.c P.qstar ≤ σ / (Env.rate β + σ) * P.u P.qstar := by
  have hc := zbar_pos P
  have hr := Env.rate_pos hβ hβ1
  have hrs : 0 < Env.rate β + σ := by linarith
  have e : β = 1 / (1 + Env.rate β) := Env.beta_eq_inv hβ
  set r := Env.rate β with hr_def
  rw [gammaBar_eq hβ, e, one_div_mul_eq_div, le_div_iff₀ (by linarith),
    one_mul, div_mul_eq_mul_div, le_div_iff₀ hrs, ← sub_le_iff_le_add', add_sub_cancel_left,
    le_div_iff₀ hc]
  unfold DMPrefs.surplus
  constructor <;> intro h <;> nlinarith

/-- Nosal and Rocheteau (2011), p. 140: under (6.25) the first best is implemented under price
stability `γ = 1`: `z = c(q*)` solves (6.23) at `i = r` and every monetary solution trades `q*`. -/
theorem price_stability_625 {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ)
    (h : P.c P.qstar ≤ σ / (Env.rate β + σ) * P.u P.qstar) :
    IsMaxOn (obj623 P σ (nominalRate β 1)) (Set.Ici 0) (P.c P.qstar) ∧
      ∀ z, 0 < z → IsMaxOn (obj623 P σ (nominalRate β 1)) (Set.Ici 0) z → mq P z = P.qstar :=
  superneutral_gamma hβ hβ1 ((gammaBar_ge_one_iff_625 hβ hβ1 hσ).mpr h)

/-- Nosal and Rocheteau (2011), p. 138 (contrast): under take-it-or-leave-it offers price
stability `γ = 1 > β` gives `q < q*`: there the Friedman rule is necessary. -/
theorem tioli_price_stability_lt {β : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β)
    (hβ1 : β < 1) : qEq P σ (nominalRate β 1) < P.qstar :=
  (qEq_mem_of_pos hS hσ ((nominalRate_pos_iff hβ).mpr hβ1)).2

/-! ### Instance: `u = 2√q`, `c = q` -/

/-- Nosal and Rocheteau (2011), eq. (6.24), p. 140, with `u = 2√q`, `c = q` (`q* = 1`,
`u(q*) = 2`, `c(q*) = 1`): `γ̄ = β (1 + σ)`. -/
theorem sqrtLinear_gammaBar {β : ℝ} (hβ : 0 < β) (σ : ℝ) :
    gammaBar Examples.sqrtLinear β σ = β * (1 + σ) := by
  rw [gammaBar_eq hβ]
  have hu : Examples.sqrtLinear.u Examples.sqrtLinear.qstar = 2 := by
    rw [Examples.sqrtLinear_qstar]
    change 2 * Real.sqrt 1 = 2
    rw [Real.sqrt_one, mul_one]
  have hc : Examples.sqrtLinear.c Examples.sqrtLinear.qstar = 1 := by
    rw [Examples.sqrtLinear_qstar]
    rfl
  rw [DMPrefs.surplus, hu, hc]
  ring

/-- Nosal and Rocheteau (2011), eq. (6.25), p. 140, with `u = 2√q`, `c = q`: (6.25) holds iff
`r ≤ σ`; e.g. `β = 9/10`, `σ = 1/2` gives `γ̄ = 27/20 ≥ 1`. -/
theorem sqrtLinear_625 {r : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ) :
    (Examples.sqrtLinear.c Examples.sqrtLinear.qstar ≤
        σ / (r + σ) * Examples.sqrtLinear.u Examples.sqrtLinear.qstar ↔ r ≤ σ) ∧
      gammaBar Examples.sqrtLinear (9 / 10) (1 / 2) = 27 / 20 := by
  have hu : Examples.sqrtLinear.u Examples.sqrtLinear.qstar = 2 := by
    rw [Examples.sqrtLinear_qstar]
    change 2 * Real.sqrt 1 = 2
    rw [Real.sqrt_one, mul_one]
  have hc : Examples.sqrtLinear.c Examples.sqrtLinear.qstar = 1 := by
    rw [Examples.sqrtLinear_qstar]
    rfl
  refine ⟨?_, by rw [sqrtLinear_gammaBar (by norm_num)]; norm_num⟩
  rw [hu, hc, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

end NosalRocheteau.OptimumQuantity.Necessity

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Feasibility of the Friedman rule

Nosal and Rocheteau (2011), Chapter 6 "The Optimum Quantity of Money", Section 6.5,
pp. 142–144, equations (6.26)–(6.29).

The government can confiscate the money balances of buyers at the end of the CM but cannot force
them to produce, so a buyer pays the lump-sum tax only if (6.26)
`W^b(z) ≥ z + β V^b(0)`. With `W^b(z) = T + z + max_{z'} {−γ z' + β V^b(z')}` (6.4) this is
`T + max ≥ β V^b(0)`, and with `V^b(z) = σ [u(q(z)) − z] + z + V^b(0)` (6.5) it becomes (6.27)
(`paysTax_iff`, `isMaxOn_contValue_iff`, `paysTax_iff_627`). Under take-it-or-leave-it offers and
in equilibrium (`z = Z = c(q)`, `T = (γ − 1) c(q)`) the money growth rate `γ` cancels and the
condition is (6.28) `c(q) ≤ σ/(r + σ) u(q)` (`eqm_627_iff_628`). The Friedman rule `γ = β`
(`q = q*`) is incentive feasible iff (6.29) (`friedmanRule_feasible_iff`), which is the
condition (6.25) `γ̄ ≥ 1` of Section 6.4 (`cond629_iff_gammabar`), and holds iff `r` is small
enough (`cond629_iff_r_le`). If (6.29) fails there is a
threshold `γ̲ ∈ (β, 1)` such that a money growth rate `γ > β` is incentive feasible iff
`γ ≥ γ̲` (`exists_gamma_low`); the proof uses that `c/u` is strictly increasing, that `q(i)` is
strictly decreasing and onto `(0, q*)`, and that the buyer's value at `i = r` (`γ = 1`) is
strictly positive (`demandValue_pos`, `feasible_one_strict`).

Instance: `u = 2√q`, `c = q` (`q* = 1`): the Friedman rule is feasible iff `r ≤ σ`
(`sqrtLinear_friedmanRule_feasible_iff`), and for `r > σ` the threshold is
`γ̲ = β (1 + (r − σ)/2)` (`sqrtLinear_feasible_iff`).
-/

namespace NosalRocheteau.OptimumQuantity.Feasibility

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand

/-! ## (6.26) and (6.27): the buyer's participation constraint -/

/-- Nosal and Rocheteau (2011), p. 143, (6.4): the CM continuation objective of a buyer,
`−γ z' + β V^b(z')`. -/
def contValue (Vb : ℝ → ℝ) (γ β z' : ℝ) : ℝ := -γ * z' + β * Vb z'

/-- Nosal and Rocheteau (2011), p. 142, (6.26): a buyer with real balances `z` is willing to
pay the lump-sum tax, `W^b(z) ≥ z + β V^b(0)`. -/
def PaysTax (Wb Vb : ℝ → ℝ) (β z : ℝ) : Prop := z + β * Vb 0 ≤ Wb z

/-- Nosal and Rocheteau (2011), p. 143, (6.27): the surplus from trade net of the cost of
holding money, `−γ z + β σ [u(q(z)) − z] + β z`. -/
def netSurplus (u q : ℝ → ℝ) (σ γ β z : ℝ) : ℝ := -γ * z + β * σ * (u (q z) - z) + β * z

/-- Nosal and Rocheteau (2011), p. 143: with `W^b(z) = T + z + M`, `M` the maximal continuation
value (6.4), condition (6.26) is `T + M ≥ β V^b(0)` for every `z`. -/
theorem paysTax_iff {Wb Vb : ℝ → ℝ} {T M β : ℝ} (hW : ∀ z, Wb z = T + z + M) (z : ℝ) :
    PaysTax Wb Vb β z ↔ β * Vb 0 ≤ T + M := by
  unfold PaysTax
  rw [hW z]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 143, (6.5): when `V^b(z) = σ [u(q(z)) − z] + z + V^b(0)`,
`−γ z + β V^b(z)` and the objective of (6.27) differ by the constant `β V^b(0)`. -/
theorem contValue_eq {Vb u q : ℝ → ℝ} {σ γ β : ℝ}
    (hV : ∀ z, Vb z = σ * (u (q z) - z) + z + Vb 0) (z : ℝ) :
    contValue Vb γ β z = netSurplus u q σ γ β z + β * Vb 0 := by
  unfold contValue netSurplus
  rw [hV z]
  ring

/-- Nosal and Rocheteau (2011), p. 143: the CM choice of real balances maximises
`−γ z + β V^b(z)` iff it maximises the objective of (6.27). -/
theorem isMaxOn_contValue_iff {Vb u q : ℝ → ℝ} {σ γ β : ℝ}
    (hV : ∀ z, Vb z = σ * (u (q z) - z) + z + Vb 0) {s : Set ℝ} {z₀ : ℝ} :
    IsMaxOn (contValue Vb γ β) s z₀ ↔ IsMaxOn (netSurplus u q σ γ β) s z₀ := by
  simp only [isMaxOn_iff, contValue_eq hV]
  constructor <;> intro h x hx <;> linarith [h x hx]

/-- Nosal and Rocheteau (2011), p. 143, (6.26) ⇔ (6.27): if `z₀` is the optimal choice of real
balances (so `M = −γ z₀ + β V^b(z₀)`) then the buyer pays the tax iff
`T + [−γ z₀ + β σ (u(q(z₀)) − z₀) + β z₀] ≥ 0`. -/
theorem paysTax_iff_627 {Wb Vb u q : ℝ → ℝ} {T σ γ β z₀ : ℝ}
    (hW : ∀ z, Wb z = T + z + contValue Vb γ β z₀)
    (hV : ∀ z, Vb z = σ * (u (q z) - z) + z + Vb 0) (z : ℝ) :
    PaysTax Wb Vb β z ↔ 0 ≤ T + netSurplus u q σ γ β z₀ := by
  rw [paysTax_iff hW z, contValue_eq hV]
  constructor <;> intro h <;> linarith

/-! ## (6.28): take-it-or-leave-it offers in equilibrium -/

/-- Nosal and Rocheteau (2011), p. 143: the left side of (6.27) in a take-it-or-leave-it
equilibrium, `T = (γ − 1) c(q)`, `z = c(q)`:
`(γ − 1) c(q) − γ c(q) + β σ (u(q) − c(q)) + β c(q)`. -/
def eqmSlack (P : DMPrefs) (σ γ β q : ℝ) : ℝ :=
  (γ - 1) * P.c q + (-γ * P.c q + β * σ * (P.u q - P.c q) + β * P.c q)

/-- Nosal and Rocheteau (2011), p. 143: the money growth rate cancels,
`eqmSlack = −(1 − β) c(q) + β σ [u(q) − c(q)]`. -/
theorem eqmSlack_eq (P : DMPrefs) (σ γ β q : ℝ) :
    eqmSlack P σ γ β q = -(1 - β) * P.c q + β * σ * (P.u q - P.c q) := by
  unfold eqmSlack
  ring

/-- Nosal and Rocheteau (2011), p. 143: the equilibrium form of (6.27) does not depend on `γ`. -/
theorem eqmSlack_indep (P : DMPrefs) (σ γ γ' β q : ℝ) :
    eqmSlack P σ γ β q = eqmSlack P σ γ' β q := by
  rw [eqmSlack_eq, eqmSlack_eq]

/-- Nosal and Rocheteau (2011), p. 143, (6.27) ⇒ (6.28): with `β = 1/(1 + r)`, `r > 0`,
`σ > 0`, the equilibrium form of (6.27) holds iff `c(q) ≤ σ/(r + σ) u(q)`. -/
theorem eqm_627_iff_628 (P : DMPrefs) {σ r β : ℝ} (γ q : ℝ) (hσ : 0 < σ) (hr : 0 < r)
    (hβ : β * (1 + r) = 1) :
    0 ≤ eqmSlack P σ γ β q ↔ P.c q ≤ σ / (r + σ) * P.u q := by
  have hβ0 : 0 < β := by
    by_contra h
    push Not at h
    nlinarith
  have h1 : 1 - β = β * r := by linarith
  rw [eqmSlack_eq, h1, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  have : -(β * r) * P.c q + β * σ * (P.u q - P.c q) = β * (σ * P.u q - P.c q * (r + σ)) := by
    ring
  rw [this]
  constructor
  · intro h
    have := (mul_nonneg_iff_of_pos_left hβ0).mp h
    linarith
  · intro h
    exact mul_nonneg hβ0.le (by linarith)

/-! ## The Friedman rule and the threshold -/

open Classical in
/-- Nosal and Rocheteau (2011), p. 143: the take-it-or-leave-it equilibrium quantity at money
growth rate `γ`: `q*` at the Friedman rule `γ = β` (where the buyer holds `c(q*)`), and
`q(i)` with `i = (γ − β)/β` (6.8) for `γ > β`. -/
noncomputable def qOf (P : DMPrefs) (σ β γ : ℝ) : ℝ :=
  if γ = β then P.qstar else qD P σ ((γ - β) / β)

/-- Nosal and Rocheteau (2011), p. 143: a money growth rate `γ` is incentive feasible if the
buyers are willing to pay the tax in the take-it-or-leave-it equilibrium, (6.27). -/
def IncentiveFeasible (P : DMPrefs) (σ β γ : ℝ) : Prop := 0 ≤ eqmSlack P σ γ β (qOf P σ β γ)

/-- Nosal and Rocheteau (2011), p. 143, (6.29): the Friedman rule `γ = β` is incentive
feasible iff `c(q*) ≤ σ/(r + σ) u(q*)`. -/
theorem friedmanRule_feasible_iff (P : DMPrefs) {σ r β : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hβ : β * (1 + r) = 1) :
    IncentiveFeasible P σ β β ↔ P.c P.qstar ≤ σ / (r + σ) * P.u P.qstar := by
  unfold IncentiveFeasible qOf
  simp only [↓reduceIte]
  exact eqm_627_iff_628 P β P.qstar hσ hr hβ

/-- Nosal and Rocheteau (2011), p. 143, (6.29) = (6.25), p. 140: with `β = 1/(1 + r)`,
condition (6.29) holds iff `γ̄ = β + σ [u(q*) − c(q*)] / ((1 + r) c(q*)) ≥ 1` (6.24). -/
theorem cond629_iff_gammabar (P : DMPrefs) {σ r β : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hβ : β * (1 + r) = 1) :
    P.c P.qstar ≤ σ / (r + σ) * P.u P.qstar ↔
      1 ≤ β + σ * (P.u P.qstar - P.c P.qstar) / ((1 + r) * P.c P.qstar) := by
  have hc := P.c_pos P.qstar_pos
  have hβ' : β = 1 / (1 + r) := by field_simp; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith), hβ', div_add_div _ _ (by linarith)
    (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- Nosal and Rocheteau (2011), p. 143: "if `r` is sufficiently small, then the Friedman rule
will be incentive feasible": (6.29) holds iff `r ≤ σ [u(q*) − c(q*)]/c(q*)`, a strictly positive
bound. -/
theorem cond629_iff_r_le (P : DMPrefs) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    (P.c P.qstar ≤ σ / (r + σ) * P.u P.qstar ↔
      r ≤ σ * (P.u P.qstar - P.c P.qstar) / P.c P.qstar) ∧
      0 < σ * (P.u P.qstar - P.c P.qstar) / P.c P.qstar := by
  have hc := P.c_pos P.qstar_pos
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  refine ⟨?_, div_pos (mul_pos hσ (by linarith)) hc⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith), le_div_iff₀ hc]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 143: for `i > 0` the buyer's value
`max_z {−i z + σ S(z)}` is strictly positive (Inada); here at the take-it-or-leave-it
money demand `z(i) = c(q(i))`. -/
theorem demandValue_pos {P : DMPrefs} {σ i : ℝ} (hσ : 0 < σ) (hi : 0 < i) :
    0 < demandObj (tS P) σ i (zD (tS P) σ i) := by
  have hsh := tS_demandShape (P := P)
  obtain ⟨_, hmax⟩ := zD_spec (σ := σ) hsh hi
  have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), i / σ + 1 < tS P z / z :=
    hsh.inada.eventually (eventually_gt_atTop _)
  obtain ⟨z, hz, hzpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hzpos' : (0 : ℝ) < z := hzpos
  rw [lt_div_iff₀ hzpos'] at hz
  have hval : 0 < demandObj (tS P) σ i z := by
    unfold demandObj
    have : i * z < σ * tS P z := by
      have h1 : (i / σ) * z < tS P z := by nlinarith
      have h2 : i * z = σ * ((i / σ) * z) := by field_simp
      rw [h2]
      exact mul_lt_mul_of_pos_left h1 hσ
    linarith
  exact hval.trans_le (hmax (Set.mem_Ici.mpr hzpos'.le))

/-- Nosal and Rocheteau (2011), p. 143: the value of the take-it-or-leave-it money-demand
problem at `i > 0`, written in quantities, `−i c(q(i)) + σ [u(q(i)) − c(q(i))] > 0`. -/
theorem demandValue_pos_q {P : DMPrefs} (hS : P.Smooth) {σ i : ℝ} (hσ : 0 < σ) (hi : 0 < i) :
    0 < -i * P.c (qD P σ i) + σ * (P.u (qD P σ i) - P.c (qD P σ i)) := by
  have h := demandValue_pos (P := P) hσ hi
  have hm := zD_mem (σ := σ) tS_demandShape (tS_demandSmooth hS) hσ hi
  obtain ⟨_, hcq⟩ := qD_mem hS hσ hi
  unfold demandObj at h
  rw [tS_eq_surplus, tq_of_lt hm.2, DMPrefs.surplus, P.c_cinv hm.1.le] at h
  rw [hcq]
  exact h

/-- Nosal and Rocheteau (2011), p. 144: at price stability `γ = 1` (`i = r`) the participation
constraint holds strictly, `c(q(r)) < σ/(r + σ) u(q(r))`. -/
theorem feasible_one_strict {P : DMPrefs} (hS : P.Smooth) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    P.c (qD P σ r) < σ / (r + σ) * P.u (qD P σ r) := by
  have h := demandValue_pos_q hS hσ hr
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
  linarith

/-- Nosal and Rocheteau (2011), p. 144: if (6.29) fails there is a lower bound `γ̲ ∈ (β, 1)`:
a money growth rate `γ > β` is incentive feasible iff `γ ≥ γ̲`; the Friedman rule itself is
not. -/
theorem exists_gamma_low {P : DMPrefs} (hS : P.Smooth) {σ r β : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hβ : β * (1 + r) = 1) (hfail : ¬ P.c P.qstar ≤ σ / (r + σ) * P.u P.qstar) :
    ∃ γl, β < γl ∧ γl < 1 ∧ ¬ IncentiveFeasible P σ β β ∧
      ∀ γ, β < γ → (IncentiveFeasible P σ β γ ↔ γl ≤ γ) := by
  have hβ0 : 0 < β := by
    by_contra h
    push Not at h
    nlinarith
  set k := σ / (r + σ) with hk
  have hk0 : 0 < k := div_pos hσ (by linarith)
  have hk1 : k ≤ 1 := by rw [hk, div_le_one (by linarith)]; linarith
  have hroot := P.exists_root_of_le_one hk0 hk1
  obtain ⟨hq0, _⟩ := P.qhat_spec hroot
  have hlt : P.qhat k < P.qstar := by
    by_contra h
    push Not at h
    exact hfail ((P.c_le_mul_u_iff_le_qhat P.qstar_pos hroot).mpr h)
  obtain ⟨hil, hqil⟩ := qD_iq hS hσ hq0 hlt
  set il := iq P σ (P.qhat k)
  -- feasibility at `γ > β` in terms of `i = (γ - β)/β`
  have hfeas : ∀ γ, β < γ → (IncentiveFeasible P σ β γ ↔ il ≤ (γ - β) / β) := by
    intro γ hγ
    have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ0
    unfold IncentiveFeasible qOf
    simp only [hγ.ne', ↓reduceIte]
    rw [eqm_627_iff_628 P γ _ hσ hr hβ,
      P.c_le_mul_u_iff_le_qhat (qD_mem hS hσ hi).1.1 hroot, ← hqil]
    exact (qD_strictAntiOn hS hσ).le_iff_ge (Set.mem_Ioi.mpr hi) (Set.mem_Ioi.mpr hil)
  refine ⟨β * (1 + il), ?_, ?_, ?_, ?_⟩
  · nlinarith
  · -- `il < r`, from the strict feasibility at `γ = 1`
    have hstrict := feasible_one_strict hS hσ hr
    rw [← hk, P.c_lt_mul_u_iff_lt_qhat (qD_mem hS hσ hr).1.1 hroot, ← hqil] at hstrict
    have hilr : il < r :=
      (qD_strictAntiOn hS hσ).lt_iff_gt (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr hil) |>.mp hstrict
    nlinarith
  · rw [friedmanRule_feasible_iff P hσ hr hβ]
    exact hfail
  · intro γ hγ
    rw [hfeas γ hγ, le_div_iff₀ hβ0]
    constructor <;> intro h <;> nlinarith

/-! ## Instance: `u = 2√q`, `c = q` -/

/-- Nosal and Rocheteau (2011), p. 143, (6.29) for `u = 2√q`, `c = q` (`q* = 1`): the Friedman
rule is incentive feasible iff `r ≤ σ`. -/
theorem sqrtLinear_friedmanRule_feasible_iff {σ r β : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hβ : β * (1 + r) = 1) :
    IncentiveFeasible Examples.sqrtLinear σ β β ↔ r ≤ σ := by
  rw [friedmanRule_feasible_iff _ hσ hr hβ, Examples.sqrtLinear_qstar]
  simp only [Examples.sqrtLinear, Real.sqrt_one, mul_one]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 144, for `u = 2√q`, `c = q`: a money growth rate `γ > β` is
incentive feasible iff `γ ≥ β (1 + (r − σ)/2)`; for `r > σ` this threshold lies in `(β, 1)`. -/
theorem sqrtLinear_feasible_iff {σ r β γ : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hβ : β * (1 + r) = 1) (hγ : β < γ) :
    IncentiveFeasible Examples.sqrtLinear σ β γ ↔ β * (1 + (r - σ) / 2) ≤ γ := by
  have hβ0 : 0 < β := by
    by_contra h
    push Not at h
    nlinarith
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ0
  unfold IncentiveFeasible qOf
  simp only [hγ.ne', ↓reduceIte]
  rw [eqm_627_iff_628 _ γ _ hσ hr hβ, sqrtLinear_qD hσ hi]
  set x := σ / (σ + (γ - β) / β) with hx
  have hx0 : 0 < x := div_pos hσ (by linarith)
  simp only [Examples.sqrtLinear, Real.sqrt_sq hx0.le]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  -- `x² (r + σ) ≤ 2 σ x` iff `x (r + σ) ≤ 2 σ` iff `σ (r + σ) ≤ 2 σ (σ + i)`
  have hden : 0 < σ + (γ - β) / β := by linarith
  constructor
  · intro h
    have h1 : x * (r + σ) ≤ 2 * σ := by nlinarith
    rw [hx, div_mul_eq_mul_div, div_le_iff₀ hden] at h1
    have h2 : r + σ ≤ 2 * (σ + (γ - β) / β) := by nlinarith
    rw [div_eq_mul_inv] at h2
    have h3 : β * (r + σ) ≤ 2 * (β * σ + (γ - β)) := by
      have := mul_le_mul_of_nonneg_left h2 hβ0.le
      have hbb : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ0.ne'
      nlinarith
    nlinarith
  · intro h
    have h3 : β * (r + σ) ≤ 2 * (β * σ + (γ - β)) := by nlinarith
    have h2 : r + σ ≤ 2 * (σ + (γ - β) / β) := by
      have key : (r + σ) * β ≤ 2 * (σ + (γ - β) / β) * β := by
        have : 2 * (σ + (γ - β) / β) * β = 2 * (β * σ + (γ - β)) := by field_simp
        rw [this]
        nlinarith
      exact le_of_mul_le_mul_right key hβ0
    have h1 : x * (r + σ) ≤ 2 * σ := by
      rw [hx, div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith
    nlinarith

/-- Nosal and Rocheteau (2011), p. 144: the hypotheses of `exists_gamma_low` hold for
`u = 2√q`, `c = q` whenever `σ < r` (e.g. `σ = 1/2`, `r = 1`). -/
theorem sqrtLinear_cond629_fails {σ r : ℝ} (hσ : 0 < σ) (hr : σ < r) :
    ¬ Examples.sqrtLinear.c Examples.sqrtLinear.qstar ≤
      σ / (r + σ) * Examples.sqrtLinear.u Examples.sqrtLinear.qstar := by
  rw [Examples.sqrtLinear_qstar]
  simp only [Examples.sqrtLinear, Real.sqrt_one, mul_one]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

end NosalRocheteau.OptimumQuantity.Feasibility

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Trading frictions and the Friedman rule

Nosal and Rocheteau (2011), Chapter 6 "The Optimum Quantity of Money", Section 6.6,
pp. 144–150, equations (6.30)–(6.41).

Agents choose to be buyers (measure `n`) or sellers (`1 − n`); a buyer meets a seller with
probability `1 − n`, a seller a buyer with probability `n`, so there are `n (1 − n)` matches.
The terms of trade are a payment function `z(q)` (the real balances needed to buy `q`).
Indifference between the two roles is (6.34), equivalently (6.35)
`n = [u(q) − (1 + i) z(q)] / [u(q) − c(q)]` (`indiff_iff_635`, `wb_eq_ws_iff_634`); for given
`q` the measure of buyers falls with `i` (`nOf_strictAnti`). At the Friedman rule `i = 0` the
equilibrium is unique when `u − z` is strictly concave (`isEqm_unique_fr`), with
`u'(q) = z'(q)` at an interior solution (`foc_fr`).

Near `i = 0`, along an equilibrium path `q(i)` that is differentiable at `0` and satisfies the
first-order condition of (6.36) for all `i` near `0`, the derivatives are (6.37), (6.38) and
(6.41) (`hasDerivAt_q_637`, `hasDerivAt_n_638`, `hasDerivAt_W_641`), stated as genuine
`HasDerivAt` facts. If the protocol delivers `q*` at the Friedman rule (`u'(q*) = c'(q*)`), then
`dn/di = −z(q*)/(u(q*) − c(q*)) < 0` and `dW/di = (2n − 1) z(q*)`, so a deviation from the
Friedman rule raises welfare iff `n > 1/2` (`hasDerivAt_n_eff`, `hasDerivAt_W_eff`,
`deviation_optimal_iff`, `eventually_W_gt_of_half_lt`).

The Hosios condition: the matching function `bs/(b + s)` has elasticity `s/(b + s)` with respect
to `b` (`matching_elasticity`), which is `1 − n`, and (6.39)/(6.40) hold iff `n = 1/2`
(`hosios_iff_half`, `cond639_iff_half`); `n(1 − n)` is maximised exactly at `n = 1/2`.

Proportional bargaining (`z = θ c + (1 − θ) u`): `n = θ − i z/(u − c)` (`nOf_prop`), so `n < θ`
for `i > 0`; if `θ < 1/2` the Friedman rule is globally optimal, with no derivatives
(`prop_fr_optimal`); if `θ ∈ (1/2, 1)` welfare rises for small `i > 0`
(`prop_deviation_optimal`). The hypotheses of the derivative theorems hold for the instance
`u = 2q − q²`, `c = 0`, `z = θ c + (1 − θ) u`, where the path is `q(i) = 1`
(`toy_prop_deviation`).
-/

namespace NosalRocheteau.OptimumQuantity.TradingFrictions

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Proportional

/-! ## (6.32)–(6.35): the composition of buyers and sellers -/

/-- Nosal and Rocheteau (2011), p. 146, (6.35): the measure of buyers making agents indifferent
between the two roles, `n = [u(q) − (1 + i) z(q)] / [u(q) − c(q)]`. -/
noncomputable def nOf (u c z : ℝ → ℝ) (i q : ℝ) : ℝ := (u q - (1 + i) * z q) / (u q - c q)

/-- Nosal and Rocheteau (2011), pp. 145–146, (6.32)–(6.33): the CM values of a buyer and a seller
differ only by `β [−i z(q) + (1 − n)(u(q) − z(q))]` versus `β n [z(q) − c(q)]`, so
`W^b(z) = W^s(z)` iff (6.34) `n [z(q) − c(q)] = (1 − n)[u(q) − z(q)] − i z(q)`. -/
theorem wb_eq_ws_iff_634 (u c z : ℝ → ℝ) {β : ℝ} (hβ : 0 < β) (T x X i q n : ℝ) :
    T + x + β * (-i * z q + (1 - n) * (u q - z q)) + β * X =
        T + x + β * (n * (z q - c q)) + β * X ↔
      n * (z q - c q) = (1 - n) * (u q - z q) - i * z q := by
  constructor
  · intro h
    have h' : β * (-i * z q + (1 - n) * (u q - z q)) = β * (n * (z q - c q)) := by linarith
    have := mul_left_cancel₀ hβ.ne' h'
    linarith
  · intro h
    rw [h]
    ring

/-- Nosal and Rocheteau (2011), p. 146, (6.34) ⇔ (6.35): when `u(q) ≠ c(q)`, the indifference
condition holds iff `n = [u(q) − (1 + i) z(q)] / [u(q) − c(q)]`. -/
theorem indiff_iff_635 (u c z : ℝ → ℝ) {i q n : ℝ} (hD : u q - c q ≠ 0) :
    n * (z q - c q) = (1 - n) * (u q - z q) - i * z q ↔ n = nOf u c z i q := by
  unfold nOf
  rw [eq_div_iff hD]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 146: for given `q` (with `z(q) > 0`, `u(q) > c(q)`) an
increase in `i` reduces the measure of buyers. -/
theorem nOf_strictAnti (u c z : ℝ → ℝ) {q : ℝ} (hz : 0 < z q) (hD : c q < u q) :
    StrictAnti (fun i => nOf u c z i q) := by
  intro i j hij
  unfold nOf
  apply div_lt_div_of_pos_right _ (by linarith)
  nlinarith

/-- Nosal and Rocheteau (2011), p. 147: at the Friedman rule the measure of buyers is the
buyer's share of the match surplus, `n = [u(q) − z(q)] / [u(q) − c(q)]`. -/
theorem nOf_zero (u c z : ℝ → ℝ) (q : ℝ) : nOf u c z 0 q = (u q - z q) / (u q - c q) := by
  unfold nOf
  ring_nf

/-- Nosal and Rocheteau (2011), p. 146: a steady-state monetary equilibrium at rate `i` is a pair
`(q, n)` with `q ∈ (0, q*]` solving (6.36) `max_{q ∈ [0, q*]} {−i z(q) + (1 − n)[u(q) − z(q)]}`
and `n ∈ (0, 1)` satisfying (6.35). -/
def IsEqm (u c z : ℝ → ℝ) (qs i q n : ℝ) : Prop :=
  0 < q ∧ q ≤ qs ∧ IsMaxOn (fun x => -i * z x + (1 - n) * (u x - z x)) (Set.Icc 0 qs) q ∧
    0 < n ∧ n < 1 ∧ n = nOf u c z i q

/-- Nosal and Rocheteau (2011), p. 146: at the Friedman rule, `q` solves (6.36) iff it maximises
`u − z` on `[0, q*]` (the matching probability `1 − n > 0` does not matter). -/
theorem isMaxOn_fr_iff (u z : ℝ → ℝ) {qs q n : ℝ} (hn : n < 1) :
    IsMaxOn (fun x => -0 * z x + (1 - n) * (u x - z x)) (Set.Icc 0 qs) q ↔
      IsMaxOn (fun x => u x - z x) (Set.Icc 0 qs) q := by
  simp only [isMaxOn_iff, neg_zero, zero_mul, zero_add]
  have h1 : 0 < 1 - n := by linarith
  constructor
  · intro h x hx
    exact le_of_mul_le_mul_left (h x hx) h1
  · intro h x hx
    exact mul_le_mul_of_nonneg_left (h x hx) h1.le

/-- Nosal and Rocheteau (2011), p. 146: if `u − z` is strictly concave on `[0, q*]`, the
equilibrium at the Friedman rule is unique: `q` is the maximiser of `u − z` and `n` is then
given by (6.35). -/
theorem isEqm_unique_fr {u c z : ℝ → ℝ} {qs q₁ n₁ q₂ n₂ : ℝ}
    (hconc : StrictConcaveOn ℝ (Set.Icc 0 qs) (fun x => u x - z x))
    (h₁ : IsEqm u c z qs 0 q₁ n₁) (h₂ : IsEqm u c z qs 0 q₂ n₂) : q₁ = q₂ ∧ n₁ = n₂ := by
  obtain ⟨hp₁, hl₁, hm₁, _, hn₁, he₁⟩ := h₁
  obtain ⟨hp₂, hl₂, hm₂, _, hn₂, he₂⟩ := h₂
  rw [isMaxOn_fr_iff u z hn₁] at hm₁
  rw [isMaxOn_fr_iff u z hn₂] at hm₂
  have hx₁ : q₁ ∈ Set.Icc 0 qs := ⟨hp₁.le, hl₁⟩
  have hx₂ : q₂ ∈ Set.Icc 0 qs := ⟨hp₂.le, hl₂⟩
  have hq : q₁ = q₂ := by
    by_contra hne
    have hlt := hconc.2 hx₁ hx₂ hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have hmem : (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂ ∈ Set.Icc 0 qs :=
      hconc.1 hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
    have e1 := hm₁ hx₂
    have e2 := hm₂ hx₁
    have e3 := hm₁ hmem
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at e1 e2 e3 hlt
    linarith
  exact ⟨hq, by rw [he₁, he₂, hq]⟩

/-- Nosal and Rocheteau (2011), p. 146: at an interior solution of (6.36) at the Friedman rule,
with `u` and `z` differentiable, the first-order condition `u'(q) = z'(q)` holds. -/
theorem foc_fr {u c z : ℝ → ℝ} {qs q n : ℝ} (h : IsEqm u c z qs 0 q n) (hlt : q < qs)
    (hu : DifferentiableAt ℝ u q) (hz : DifferentiableAt ℝ z q) : deriv u q = deriv z q := by
  obtain ⟨hp, _, hm, _, hn, _⟩ := h
  rw [isMaxOn_fr_iff u z hn] at hm
  have hloc : IsLocalMax (fun x => u x - z x) q :=
    hm.isLocalMax (Icc_mem_nhds hp hlt)
  have hd := (hu.hasDerivAt.sub hz.hasDerivAt)
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-! ## (6.37), (6.38), (6.41): derivatives at the Friedman rule -/

/-- Nosal and Rocheteau (2011), p. 146, (6.36): the first-order condition of the buyer's
problem, `−i z'(q) + (1 − n)[u'(q) − z'(q)] = 0`, with `n = n(i, q)` from (6.35). -/
noncomputable def focFn (u c z : ℝ → ℝ) (i q : ℝ) : ℝ :=
  -i * deriv z q + (1 - nOf u c z i q) * (deriv u q - deriv z q)

/-- Nosal and Rocheteau (2011), p. 147: social welfare `W = n (1 − n)[u(q) − c(q)]`. -/
noncomputable def welfare (u c z : ℝ → ℝ) (i q : ℝ) : ℝ :=
  nOf u c z i q * (1 - nOf u c z i q) * (u q - c q)

/-- Nosal and Rocheteau (2011), p. 147: the derivative of `i ↦ n(i, q(i))` at `0` along a path
`q(i)` differentiable at `0` (quotient rule). -/
theorem hasDerivAt_n_path {u c z qf : ℝ → ℝ} {q' u1 c1 z1 : ℝ} (hq : HasDerivAt qf q' 0)
    (hu : HasDerivAt u u1 (qf 0)) (hc : HasDerivAt c c1 (qf 0)) (hz : HasDerivAt z z1 (qf 0))
    (hD : u (qf 0) - c (qf 0) ≠ 0) :
    HasDerivAt (fun i => nOf u c z i (qf i))
      ((-z (qf 0) + (u1 - z1) * q' - nOf u c z 0 (qf 0) * ((u1 - c1) * q')) /
        (u (qf 0) - c (qf 0))) 0 := by
  have hU : HasDerivAt (fun i => u (qf i)) (u1 * q') 0 := hu.comp 0 hq
  have hZ : HasDerivAt (fun i => z (qf i)) (z1 * q') 0 := hz.comp 0 hq
  have hC : HasDerivAt (fun i => c (qf i)) (c1 * q') 0 := hc.comp 0 hq
  have hN : HasDerivAt (fun i => u (qf i) - (1 + i) * z (qf i))
      (u1 * q' - (1 * z (qf 0) + (1 + 0) * (z1 * q'))) 0 :=
    hU.sub (((hasDerivAt_id' 0).const_add 1).mul hZ)
  have hDen : HasDerivAt (fun i => u (qf i) - c (qf i)) (u1 * q' - c1 * q') 0 := hU.sub hC
  have h := hN.div hDen hD
  refine h.congr_deriv ?_
  unfold nOf
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 146: along an equilibrium path the first-order condition at
`i = 0` gives `u'(q(0)) = z'(q(0))` when `n(0) ≠ 1`. -/
theorem deriv_eq_of_foc_zero {u c z qf : ℝ → ℝ} (hfoc : ∀ᶠ i in 𝓝 0, focFn u c z i (qf i) = 0)
    (hn1 : nOf u c z 0 (qf 0) ≠ 1) : deriv u (qf 0) = deriv z (qf 0) := by
  have h0 := hfoc.self_of_nhds
  unfold focFn at h0
  have h1 : (1 - nOf u c z 0 (qf 0)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hn1)
  have : (1 - nOf u c z 0 (qf 0)) * (deriv u (qf 0) - deriv z (qf 0)) = 0 := by
    simpa using h0
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h h1
  · linarith

/-- Nosal and Rocheteau (2011), p. 147, (6.37): along an equilibrium path `q(i)`, differentiable
at `0` and satisfying the first-order condition of (6.36) for all `i` near `0`, with
`u''(q) ≠ z''(q)`, `n(0) ≠ 1` and `u(q) ≠ c(q)` at `q = q(0)`:
`dq/di|₀ = z'(q) / ((1 − n)[u''(q) − z''(q)])`. -/
theorem hasDerivAt_q_637 {u c z qf : ℝ → ℝ} {q' u1 c1 z1 u2 z2 : ℝ}
    (hq : HasDerivAt qf q' 0) (hu : HasDerivAt u u1 (qf 0)) (hc : HasDerivAt c c1 (qf 0))
    (hz : HasDerivAt z z1 (qf 0)) (hu2 : HasDerivAt (deriv u) u2 (qf 0))
    (hz2 : HasDerivAt (deriv z) z2 (qf 0)) (hD : u (qf 0) - c (qf 0) ≠ 0)
    (hn1 : nOf u c z 0 (qf 0) ≠ 1) (h2 : u2 - z2 ≠ 0)
    (hfoc : ∀ᶠ i in 𝓝 0, focFn u c z i (qf i) = 0) :
    HasDerivAt qf (z1 / ((1 - nOf u c z 0 (qf 0)) * (u2 - z2))) 0 := by
  have hfoc0 := deriv_eq_of_foc_zero hfoc hn1
  have hNd := hasDerivAt_n_path hq hu hc hz hD
  set n' := (-z (qf 0) + (u1 - z1) * q' - nOf u c z 0 (qf 0) * ((u1 - c1) * q')) /
        (u (qf 0) - c (qf 0))
  have hU1 : HasDerivAt (fun i => deriv u (qf i)) (u2 * q') 0 := hu2.comp 0 hq
  have hZ1 : HasDerivAt (fun i => deriv z (qf i)) (z2 * q') 0 := hz2.comp 0 hq
  have hΦ : HasDerivAt (fun i => focFn u c z i (qf i))
      ((-1 * deriv z (qf 0) + -0 * (z2 * q')) +
        ((0 - n') * (deriv u (qf 0) - deriv z (qf 0)) +
          (1 - nOf u c z 0 (qf 0)) * (u2 * q' - z2 * q'))) 0 :=
    (((hasDerivAt_id' 0).neg).mul hZ1).add (((hasDerivAt_const 0 1).sub hNd).mul (hU1.sub hZ1))
  have h0 : HasDerivAt (fun i => focFn u c z i (qf i)) 0 0 :=
    (hasDerivAt_const 0 0).congr_of_eventuallyEq hfoc
  have he := hΦ.unique h0
  rw [hfoc0, sub_self, mul_zero, zero_add, hz.deriv] at he
  have h1 : (1 - nOf u c z 0 (qf 0)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hn1)
  have hq' : q' = z1 / ((1 - nOf u c z 0 (qf 0)) * (u2 - z2)) := by
    field_simp
    linarith
  rwa [← hq']

/-- Nosal and Rocheteau (2011), p. 147, (6.38): under the hypotheses of `hasDerivAt_q_637`,
`dn/di|₀ = −[u(q) − c(q)]⁻¹ (n/(1 − n) · z'(q)[u'(q) − c'(q)]/[u''(q) − z''(q)] + z(q))`. -/
theorem hasDerivAt_n_638 {u c z qf : ℝ → ℝ} {q' u1 c1 z1 u2 z2 : ℝ}
    (hq : HasDerivAt qf q' 0) (hu : HasDerivAt u u1 (qf 0)) (hc : HasDerivAt c c1 (qf 0))
    (hz : HasDerivAt z z1 (qf 0)) (hu2 : HasDerivAt (deriv u) u2 (qf 0))
    (hz2 : HasDerivAt (deriv z) z2 (qf 0)) (hD : u (qf 0) - c (qf 0) ≠ 0)
    (hn1 : nOf u c z 0 (qf 0) ≠ 1) (h2 : u2 - z2 ≠ 0)
    (hfoc : ∀ᶠ i in 𝓝 0, focFn u c z i (qf i) = 0) :
    HasDerivAt (fun i => nOf u c z i (qf i))
      (-(u (qf 0) - c (qf 0))⁻¹ *
        (nOf u c z 0 (qf 0) / (1 - nOf u c z 0 (qf 0)) * (z1 * (u1 - c1) / (u2 - z2)) +
          z (qf 0))) 0 := by
  have hq' := (hasDerivAt_q_637 hq hu hc hz hu2 hz2 hD hn1 h2 hfoc).unique hq
  have hfoc0 := deriv_eq_of_foc_zero hfoc hn1
  rw [hu.deriv, hz.deriv] at hfoc0
  refine (hasDerivAt_n_path hq hu hc hz hD).congr_deriv ?_
  rw [← hq', hfoc0, sub_self, zero_mul]
  have h1 : (1 - nOf u c z 0 (qf 0)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hn1)
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 148, (6.41): under the hypotheses of `hasDerivAt_q_637`,
`dW/di|₀ = u'(q)[u'(q) − c'(q)] n² / ([u''(q) − z''(q)](1 − n)) + (2n − 1) z(q)`
(the book's `u'(q)` in the first term equals `z'(q)` by the first-order condition). -/
theorem hasDerivAt_W_641 {u c z qf : ℝ → ℝ} {q' u1 c1 z1 u2 z2 : ℝ}
    (hq : HasDerivAt qf q' 0) (hu : HasDerivAt u u1 (qf 0)) (hc : HasDerivAt c c1 (qf 0))
    (hz : HasDerivAt z z1 (qf 0)) (hu2 : HasDerivAt (deriv u) u2 (qf 0))
    (hz2 : HasDerivAt (deriv z) z2 (qf 0)) (hD : u (qf 0) - c (qf 0) ≠ 0)
    (hn1 : nOf u c z 0 (qf 0) ≠ 1) (h2 : u2 - z2 ≠ 0)
    (hfoc : ∀ᶠ i in 𝓝 0, focFn u c z i (qf i) = 0) :
    HasDerivAt (fun i => welfare u c z i (qf i))
      (u1 * (u1 - c1) * nOf u c z 0 (qf 0) ^ 2 / ((u2 - z2) * (1 - nOf u c z 0 (qf 0))) +
        (2 * nOf u c z 0 (qf 0) - 1) * z (qf 0)) 0 := by
  have hq' := (hasDerivAt_q_637 hq hu hc hz hu2 hz2 hD hn1 h2 hfoc).unique hq
  have hfoc0 := deriv_eq_of_foc_zero hfoc hn1
  rw [hu.deriv, hz.deriv] at hfoc0
  have hN := hasDerivAt_n_path hq hu hc hz hD
  have hS : HasDerivAt (fun i => u (qf i) - c (qf i)) (u1 * q' - c1 * q') 0 :=
    (hu.comp 0 hq).sub (hc.comp 0 hq)
  set n' := (-z (qf 0) + (u1 - z1) * q' - nOf u c z 0 (qf 0) * ((u1 - c1) * q')) /
    (u (qf 0) - c (qf 0)) with hn'
  have hW : HasDerivAt (fun i => welfare u c z i (qf i))
      ((n' * (1 - nOf u c z 0 (qf 0)) + nOf u c z 0 (qf 0) * (0 - n')) * (u (qf 0) - c (qf 0)) +
        nOf u c z 0 (qf 0) * (1 - nOf u c z 0 (qf 0)) * (u1 * q' - c1 * q')) 0 :=
    (hN.mul ((hasDerivAt_const 0 1).sub hN)).mul hS
  refine hW.congr_deriv ?_
  rw [hn', ← hq', hfoc0, sub_self, zero_mul]
  have h1 : (1 - nOf u c z 0 (qf 0)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hn1)
  field_simp
  ring

/-! ## When the protocol delivers `q*` at the Friedman rule -/

/-- Nosal and Rocheteau (2011), p. 147: if `q(0) = q*` (so `u'(q) = c'(q)`), then
`dn/di|₀ = −z(q*)/(u(q*) − c(q*))`. -/
theorem hasDerivAt_n_eff {u c z qf : ℝ → ℝ} {q' u1 c1 z1 u2 z2 : ℝ}
    (hq : HasDerivAt qf q' 0) (hu : HasDerivAt u u1 (qf 0)) (hc : HasDerivAt c c1 (qf 0))
    (hz : HasDerivAt z z1 (qf 0)) (hu2 : HasDerivAt (deriv u) u2 (qf 0))
    (hz2 : HasDerivAt (deriv z) z2 (qf 0)) (hD : u (qf 0) - c (qf 0) ≠ 0)
    (hn1 : nOf u c z 0 (qf 0) ≠ 1) (h2 : u2 - z2 ≠ 0)
    (hfoc : ∀ᶠ i in 𝓝 0, focFn u c z i (qf i) = 0) (heff : u1 = c1) :
    HasDerivAt (fun i => nOf u c z i (qf i)) (-z (qf 0) / (u (qf 0) - c (qf 0))) 0 := by
  refine (hasDerivAt_n_638 hq hu hc hz hu2 hz2 hD hn1 h2 hfoc).congr_deriv ?_
  rw [heff, sub_self, mul_zero, zero_div, mul_zero, zero_add]
  ring

/-- Nosal and Rocheteau (2011), p. 147: with `q(0) = q*`, `z(q*) > 0` and `u(q*) > c(q*)`, the
measure of buyers falls with inflation near the Friedman rule (the hot potato effect). -/
theorem dn_di_neg {zq D : ℝ} (hz : 0 < zq) (hD : 0 < D) : -zq / D < 0 :=
  div_neg_of_neg_of_pos (by linarith) hD

/-- Nosal and Rocheteau (2011), p. 148: if `q(0) = q*` (`u'(q) = c'(q)`), then
`dW/di|₀ = (2n − 1) z(q*)`. -/
theorem hasDerivAt_W_eff {u c z qf : ℝ → ℝ} {q' u1 c1 z1 u2 z2 : ℝ}
    (hq : HasDerivAt qf q' 0) (hu : HasDerivAt u u1 (qf 0)) (hc : HasDerivAt c c1 (qf 0))
    (hz : HasDerivAt z z1 (qf 0)) (hu2 : HasDerivAt (deriv u) u2 (qf 0))
    (hz2 : HasDerivAt (deriv z) z2 (qf 0)) (hD : u (qf 0) - c (qf 0) ≠ 0)
    (hn1 : nOf u c z 0 (qf 0) ≠ 1) (h2 : u2 - z2 ≠ 0)
    (hfoc : ∀ᶠ i in 𝓝 0, focFn u c z i (qf i) = 0) (heff : u1 = c1) :
    HasDerivAt (fun i => welfare u c z i (qf i))
      ((2 * nOf u c z 0 (qf 0) - 1) * z (qf 0)) 0 := by
  refine (hasDerivAt_W_641 hq hu hc hz hu2 hz2 hD hn1 h2 hfoc).congr_deriv ?_
  rw [heff, sub_self, mul_zero, zero_mul, zero_div, zero_add]

/-- Nosal and Rocheteau (2011), p. 148: with `z(q*) > 0`, `dW/di|₀ = (2n − 1) z(q*) > 0` iff
`n > 1/2`. -/
theorem deviation_optimal_iff {n zq : ℝ} (hz : 0 < zq) : 0 < (2 * n - 1) * zq ↔ 1 / 2 < n := by
  rw [mul_pos_iff_of_pos_right hz]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 148: a positive derivative at `x` means the function is larger
just to the right of `x`. -/
theorem eventually_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x)
    (hd : 0 < d) : ∀ᶠ y in 𝓝[>] x, f x < f y := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp h).mono_left
    (nhdsWithin_mono _ (fun y (hy : x < y) => hy.ne'))
  filter_upwards [ht.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with y h1 (h2 : x < y)
  rw [slope_def_field] at h1
  have := (div_pos_iff_of_pos_right (sub_pos.mpr h2)).mp h1
  linarith

/-- Nosal and Rocheteau (2011), p. 148: if `q(0) = q*`, `z(q*) > 0` and `n(0) > 1/2`, then a
small deviation from the Friedman rule raises welfare: `W(i) > W(0)` for all small `i > 0`. -/
theorem eventually_W_gt_of_half_lt {u c z qf : ℝ → ℝ} {q' u1 c1 z1 u2 z2 : ℝ}
    (hq : HasDerivAt qf q' 0) (hu : HasDerivAt u u1 (qf 0)) (hc : HasDerivAt c c1 (qf 0))
    (hz : HasDerivAt z z1 (qf 0)) (hu2 : HasDerivAt (deriv u) u2 (qf 0))
    (hz2 : HasDerivAt (deriv z) z2 (qf 0)) (hD : u (qf 0) - c (qf 0) ≠ 0)
    (hn1 : nOf u c z 0 (qf 0) ≠ 1) (h2 : u2 - z2 ≠ 0)
    (hfoc : ∀ᶠ i in 𝓝 0, focFn u c z i (qf i) = 0) (heff : u1 = c1) (hzq : 0 < z (qf 0))
    (hhalf : 1 / 2 < nOf u c z 0 (qf 0)) :
    ∀ᶠ i in 𝓝[>] 0, welfare u c z 0 (qf 0) < welfare u c z i (qf i) :=
  eventually_gt_of_hasDerivAt_pos (f := fun i => welfare u c z i (qf i))
    (hasDerivAt_W_eff hq hu hc hz hu2 hz2 hD hn1 h2 hfoc heff)
    ((deviation_optimal_iff hzq).mpr hhalf)

/-! ## (6.39)–(6.40): the Hosios condition -/

/-- Nosal and Rocheteau (2011), p. 148: the matching function `ℳ(b, s) = b s/(b + s)` has
`∂ℳ/∂b = s²/(b + s)²`. -/
theorem hasDerivAt_matching {b s : ℝ} (h : b + s ≠ 0) :
    HasDerivAt (fun x => x * s / (x + s)) (s ^ 2 / (b + s) ^ 2) b := by
  have h1 := ((hasDerivAt_id' b).mul_const s).div ((hasDerivAt_id' b).add_const s) h
  refine h1.congr_deriv ?_
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 148, (6.40): the elasticity of the matching function with
respect to the measure of buyers is `(∂ℳ/∂b)(b/ℳ) = s/(b + s)`. -/
theorem matching_elasticity {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    s ^ 2 / (b + s) ^ 2 * (b / (b * s / (b + s))) = s / (b + s) := by
  field_simp

/-- Nosal and Rocheteau (2011), p. 148, (6.40): with `b = n` buyers and `s = 1 − n` sellers the
elasticity is `1 − n`. -/
theorem matching_elasticity_n {n : ℝ} (h0 : 0 < n) (h1 : n < 1) :
    (1 - n) ^ 2 / (n + (1 - n)) ^ 2 * (n / (n * (1 - n) / (n + (1 - n)))) = 1 - n := by
  rw [matching_elasticity h0 (by linarith)]
  ring

/-- Nosal and Rocheteau (2011), p. 148, (6.40): at the Friedman rule, with `n` the buyer's share
(6.35), the Hosios condition `1 − n = [u(q*) − z(q*)]/[u(q*) − c(q*)]` holds iff `n = 1/2`. -/
theorem hosios_iff_half (u c z : ℝ → ℝ) (qs : ℝ) :
    1 - nOf u c z 0 qs = (u qs - z qs) / (u qs - c qs) ↔ nOf u c z 0 qs = 1 / 2 := by
  rw [← nOf_zero]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 147, (6.39): the buyer's share of the surplus is `1/2` iff the
equilibrium measure of buyers at the Friedman rule is `n = 1/2`. -/
theorem cond639_iff_half (u c z : ℝ → ℝ) (qs : ℝ) :
    (u qs - z qs) / (u qs - c qs) = 1 / 2 ↔ nOf u c z 0 qs = 1 / 2 := by
  rw [nOf_zero]

/-- Nosal and Rocheteau (2011), p. 145: the number of matches `n (1 − n)` is at most `1/4`. -/
theorem matches_le (n : ℝ) : n * (1 - n) ≤ 1 / 4 := by nlinarith [sq_nonneg (n - 1 / 2)]

/-- Nosal and Rocheteau (2011), p. 145: the number of matches is maximised only at `n = 1/2`. -/
theorem matches_eq_iff (n : ℝ) : n * (1 - n) = 1 / 4 ↔ n = 1 / 2 := by
  constructor
  · intro h
    have : (n - 1 / 2) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro h
    rw [h]
    norm_num

/-- Nosal and Rocheteau (2011), p. 149: the number of matches `n (1 − n)` is strictly increasing
for `n ≤ 1/2`. -/
theorem matches_strictMonoOn : StrictMonoOn (fun n : ℝ => n * (1 - n)) (Set.Iic (1 / 2)) := by
  intro x (hx : x ≤ 1 / 2) y (hy : y ≤ 1 / 2) hxy
  simp only
  nlinarith

/-! ## Proportional bargaining -/

/-- Nosal and Rocheteau (2011), p. 149: under proportional bargaining,
`z(q) = θ c(q) + (1 − θ) u(q)`, the measure of buyers is `n = θ − i z(q)/(u(q) − c(q))`. -/
theorem nOf_prop (u c : ℝ → ℝ) (θ i q : ℝ) (hD : u q - c q ≠ 0) :
    nOf u c (fun x => θ * c x + (1 - θ) * u x) i q =
      θ - i * (θ * c q + (1 - θ) * u q) / (u q - c q) := by
  unfold nOf
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 149: under proportional bargaining (preferences `P`),
`n < θ` for every `i > 0` and `q ∈ (0, q*]`. -/
theorem nOf_prop_lt (P : DMPrefs) {θ i q : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hi : 0 < i)
    (hq : 0 < q) (hqs : q ≤ P.qstar) : nOf P.u P.c (zP P θ) i q < θ := by
  have hD : P.c q < P.u q := (P.c_lt_u_iff hq).mpr (hqs.trans_lt P.qstar_lt_qbar)
  have hz : 0 < zP P θ q := by
    unfold zP
    have := P.c_pos hq
    have := P.u_pos hq
    rcases h0.lt_or_eq with h | h
    · positivity
    · rw [← h]; simpa using P.u_pos hq
  have := nOf_prop P.u P.c θ i q (by linarith)
  unfold zP
  rw [this]
  have : 0 < i * (θ * P.c q + (1 - θ) * P.u q) / (P.u q - P.c q) :=
    div_pos (mul_pos hi (by simpa [zP] using hz)) (by linarith)
  linarith

/-- Nosal and Rocheteau (2011), p. 149: under proportional bargaining with `θ ∈ (0, 1)` the
Friedman rule equilibrium is `(q*, θ)`. -/
theorem prop_fr_isEqm (P : DMPrefs) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    IsEqm P.u P.c (zP P θ) P.qstar 0 P.qstar θ := by
  have hS := P.surplus_qstar_pos
  have hn : nOf P.u P.c (zP P θ) 0 P.qstar = θ := by
    rw [nOf_zero, u_sub_zP]
    unfold DMPrefs.surplus at hS ⊢
    field_simp
  refine ⟨P.qstar_pos, le_rfl, ?_, h0, h1, hn.symm⟩
  rw [isMaxOn_fr_iff _ _ h1]
  intro x hx
  simp only [Set.mem_ofPred_eq, u_sub_zP]
  exact mul_le_mul_of_nonneg_left (P.qstar_isMaxOn (Set.mem_Ici.mpr hx.1)) h0.le

/-- Nosal and Rocheteau (2011), p. 149: under proportional bargaining with `θ < 1/2` the Friedman
rule is globally optimal: in every equilibrium `(q, n)` at `i > 0`,
`n (1 − n)[u(q) − c(q)] < θ (1 − θ)[u(q*) − c(q*)]`, the welfare at the Friedman rule. -/
theorem prop_fr_optimal (P : DMPrefs) {θ i q n : ℝ} (h0 : 0 ≤ θ) (hθ : θ < 1 / 2) (hi : 0 < i)
    (h : IsEqm P.u P.c (zP P θ) P.qstar i q n) :
    n * (1 - n) * P.surplus q < θ * (1 - θ) * P.surplus P.qstar := by
  obtain ⟨hq, hqs, _, hn0, _, hne⟩ := h
  have hlt : n < θ := hne ▸ nOf_prop_lt P h0 (by linarith) hi hq hqs
  have hm : n * (1 - n) < θ * (1 - θ) :=
    matches_strictMonoOn (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr hθ.le) hlt
  have hSq : 0 ≤ P.surplus q := by
    have := P.surplus_strictMonoOn.monotoneOn ⟨le_rfl, P.qstar_pos.le⟩ ⟨hq.le, hqs⟩ hq.le
    rwa [P.surplus_zero] at this
  have hSle : P.surplus q ≤ P.surplus P.qstar := P.qstar_isMaxOn (Set.mem_Ici.mpr hq.le)
  have hS := P.surplus_qstar_pos
  have hnn : 0 < n * (1 - n) := by nlinarith
  calc n * (1 - n) * P.surplus q ≤ n * (1 - n) * P.surplus P.qstar :=
        mul_le_mul_of_nonneg_left hSle hnn.le
    _ < θ * (1 - θ) * P.surplus P.qstar := mul_lt_mul_of_pos_right hm hS

/-- Nosal and Rocheteau (2011), p. 148: under proportional bargaining with `θ ∈ (1/2, 1)`, along
an equilibrium path through `q(0) = q*` (`u'(q*) = c'(q*)`) satisfying the hypotheses of
`hasDerivAt_q_637`, welfare is higher for all small `i > 0` than at the Friedman rule. -/
theorem prop_deviation_optimal {u c qf : ℝ → ℝ} {θ q' u1 c1 z1 u2 z2 : ℝ} (hθ : 1 / 2 < θ)
    (hq : HasDerivAt qf q' 0) (hu : HasDerivAt u u1 (qf 0)) (hc : HasDerivAt c c1 (qf 0))
    (hz : HasDerivAt (fun x => θ * c x + (1 - θ) * u x) z1 (qf 0))
    (hu2 : HasDerivAt (deriv u) u2 (qf 0))
    (hz2 : HasDerivAt (deriv (fun x => θ * c x + (1 - θ) * u x)) z2 (qf 0))
    (hD : c (qf 0) < u (qf 0)) (hzq : 0 < θ * c (qf 0) + (1 - θ) * u (qf 0))
    (hθ1 : θ < 1) (h2 : u2 - z2 ≠ 0)
    (hfoc : ∀ᶠ i in 𝓝 0, focFn u c (fun x => θ * c x + (1 - θ) * u x) i (qf i) = 0)
    (heff : u1 = c1) :
    ∀ᶠ i in 𝓝[>] 0, welfare u c (fun x => θ * c x + (1 - θ) * u x) 0 (qf 0) <
      welfare u c (fun x => θ * c x + (1 - θ) * u x) i (qf i) := by
  have hn : nOf u c (fun x => θ * c x + (1 - θ) * u x) 0 (qf 0) = θ := by
    rw [nOf_prop u c θ 0 (qf 0) (by linarith)]
    ring
  exact eventually_W_gt_of_half_lt hq hu hc hz hu2 hz2 (by linarith) (by rw [hn]; linarith) h2
    hfoc heff hzq (by rw [hn]; exact hθ)

/-! ## Instance of the derivative hypotheses -/

/-- Nosal and Rocheteau (2011), p. 148: instance `u = 2q − q²`, `c = 0` of the derivative of the
utility function, `u'(q) = 2 − 2q`. -/
theorem toy_deriv_u : deriv (fun x : ℝ => 2 * x - x ^ 2) = fun x => 2 - 2 * x := by
  funext x
  have h := ((hasDerivAt_id' x).const_mul 2).sub (hasDerivAt_pow 2 x)
  refine h.deriv.trans ?_
  ring

/-- Nosal and Rocheteau (2011), p. 148: instance of the proportional payment
`z = θ c + (1 − θ) u` with `u = 2q − q²`, `c = 0`: `z'(q) = (1 − θ)(2 − 2q)`. -/
theorem toy_deriv_z (θ : ℝ) :
    deriv (fun x : ℝ => θ * (fun _ : ℝ => (0 : ℝ)) x + (1 - θ) * (2 * x - x ^ 2)) =
      fun x => (1 - θ) * (2 - 2 * x) := by
  funext x
  have h := ((((hasDerivAt_id' x).const_mul 2).sub (hasDerivAt_pow 2 x)).const_mul
    (1 - θ)).const_add (θ * 0)
  have e : (fun x : ℝ => θ * (fun _ : ℝ => (0 : ℝ)) x + (1 - θ) * (2 * x - x ^ 2)) =
      fun x => θ * 0 + (1 - θ) * (2 * x - x ^ 2) := rfl
  rw [e]
  refine h.deriv.trans ?_
  ring

/-- Nosal and Rocheteau (2011), p. 148: the hypotheses of `prop_deviation_optimal` are
satisfiable: for `u = 2q − q²`, `c = 0`, proportional bargaining with `θ ∈ (1/2, 1)` and the
equilibrium path `q(i) = 1 = q*` (`n(i) = θ − i(1 − θ)`), welfare rises for small `i > 0`. -/
theorem toy_prop_deviation {θ : ℝ} (hθ : 1 / 2 < θ) (hθ1 : θ < 1) :
    ∀ᶠ i in 𝓝[>] 0,
      welfare (fun x => 2 * x - x ^ 2) (fun _ => 0)
          (fun x => θ * (fun _ : ℝ => (0 : ℝ)) x + (1 - θ) * (2 * x - x ^ 2)) 0 1 <
        welfare (fun x => 2 * x - x ^ 2) (fun _ => 0)
          (fun x => θ * (fun _ : ℝ => (0 : ℝ)) x + (1 - θ) * (2 * x - x ^ 2)) i 1 := by
  have hu1 : HasDerivAt (fun x : ℝ => 2 * x - x ^ 2) 0 1 := by
    have h := ((hasDerivAt_id' (1 : ℝ)).const_mul 2).sub (hasDerivAt_pow 2 (1 : ℝ))
    refine h.congr_deriv ?_
    norm_num
  have hu2 : HasDerivAt (deriv (fun x : ℝ => 2 * x - x ^ 2)) (-2) 1 := by
    rw [toy_deriv_u]
    have h := ((hasDerivAt_id' (1 : ℝ)).const_mul 2).const_sub 2
    refine h.congr_deriv ?_
    norm_num
  have hz1 : HasDerivAt
      (fun x : ℝ => θ * (fun _ : ℝ => (0 : ℝ)) x + (1 - θ) * (2 * x - x ^ 2)) 0 1 := by
    have h := (hu1.const_mul (1 - θ)).const_add (θ * 0)
    refine h.congr_deriv ?_
    ring
  have hz2 : HasDerivAt
      (deriv (fun x : ℝ => θ * (fun _ : ℝ => (0 : ℝ)) x + (1 - θ) * (2 * x - x ^ 2)))
      (-2 * (1 - θ)) 1 := by
    rw [toy_deriv_z]
    have h := ((((hasDerivAt_id' (1 : ℝ)).const_mul 2).const_sub 2).const_mul (1 - θ))
    refine h.congr_deriv ?_
    ring
  have hfoc : ∀ᶠ i in 𝓝 (0 : ℝ), focFn (fun x => 2 * x - x ^ 2) (fun _ => 0)
      (fun x => θ * (fun _ : ℝ => (0 : ℝ)) x + (1 - θ) * (2 * x - x ^ 2)) i ((fun _ => 1) i) = 0 :=
    Eventually.of_forall fun i => by
      simp only [focFn, toy_deriv_u, toy_deriv_z]
      ring
  exact prop_deviation_optimal (qf := fun _ => (1 : ℝ)) hθ (hasDerivAt_const 0 1) hu1
    (hasDerivAt_const 1 0) hz1 hu2 hz2 (by norm_num) (by norm_num; linarith) hθ1
    (by linarith) hfoc rfl

/-! ## Instance with book preferences: `u = 2√q`, `c = q`, proportional bargaining -/

/-- Nosal and Rocheteau (2011), p. 146, (6.36) for `u = 2√q`, `c = q` and proportional
bargaining: with `s = √q`, `s (2 − s)` times the first-order condition is the quadratic
`A s² + B s + C`; this is `A(i) = θ (1 − θ)(1 + i)`. -/
def pathA (θ i : ℝ) : ℝ := θ * (1 - θ) * (1 + i)

/-- Nosal and Rocheteau (2011), p. 146: the linear coefficient
`B(i) = −3θ(1 − θ) + i (1 − 5θ + 3θ²)` of the first-order quadratic. -/
def pathB (θ i : ℝ) : ℝ := -3 * θ * (1 - θ) + i * (1 - 5 * θ + 3 * θ ^ 2)

/-- Nosal and Rocheteau (2011), p. 146: the constant `C(i) = 2(1 − θ)(θ − i(1 − θ))` of the
first-order quadratic. -/
def pathC (θ i : ℝ) : ℝ := 2 * (1 - θ) * (θ - i * (1 - θ))

/-- Nosal and Rocheteau (2011), p. 147: `s(i) = √q(i)`, the smaller root of the first-order
quadratic (`s(0) = 1`). -/
noncomputable def pathS (θ i : ℝ) : ℝ :=
  (-pathB θ i - Real.sqrt (pathB θ i ^ 2 - 4 * pathA θ i * pathC θ i)) / (2 * pathA θ i)

/-- Nosal and Rocheteau (2011), p. 147: the equilibrium path `q(i) = s(i)²` of (6.36) for
`u = 2√q`, `c = q` and proportional bargaining. -/
noncomputable def qPath (θ i : ℝ) : ℝ := pathS θ i ^ 2

/-- Nosal and Rocheteau (2011), p. 147: `s(0) = 1`, so `q(0) = 1 = q*`. -/
theorem pathS_zero {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : pathS θ 0 = 1 := by
  have hp : 0 < θ * (1 - θ) := mul_pos h0 (by linarith)
  have hD : pathB θ 0 ^ 2 - 4 * pathA θ 0 * pathC θ 0 = (θ * (1 - θ)) ^ 2 := by
    simp only [pathA, pathB, pathC]
    ring
  unfold pathS
  rw [hD, Real.sqrt_sq hp.le]
  simp only [pathA, pathB]
  have hne : (1 - θ) ≠ 0 := by linarith
  have hne' : θ ≠ 0 := h0.ne'
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 147: the root `s(i)` is differentiable at `i = 0`. -/
theorem pathS_differentiableAt {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    DifferentiableAt ℝ (pathS θ) 0 := by
  have hp : 0 < θ * (1 - θ) := mul_pos h0 (by linarith)
  have hD : (-3 * θ * (1 - θ) + 0 * (1 - 5 * θ + 3 * θ ^ 2)) ^ 2 -
      4 * (θ * (1 - θ) * (1 + 0)) * (2 * (1 - θ) * (θ - 0 * (1 - θ))) ≠ 0 := by
    have : (-3 * θ * (1 - θ) + 0 * (1 - 5 * θ + 3 * θ ^ 2)) ^ 2 -
        4 * (θ * (1 - θ) * (1 + 0)) * (2 * (1 - θ) * (θ - 0 * (1 - θ))) = (θ * (1 - θ)) ^ 2 := by
      ring
    rw [this]
    positivity
  have hA : 2 * (θ * (1 - θ) * (1 + 0)) ≠ 0 := by
    rw [add_zero, mul_one]
    positivity
  have h : DifferentiableAt ℝ (fun i : ℝ => (-(-3 * θ * (1 - θ) + i * (1 - 5 * θ + 3 * θ ^ 2)) -
      Real.sqrt ((-3 * θ * (1 - θ) + i * (1 - 5 * θ + 3 * θ ^ 2)) ^ 2 -
        4 * (θ * (1 - θ) * (1 + i)) * (2 * (1 - θ) * (θ - i * (1 - θ))))) /
      (2 * (θ * (1 - θ) * (1 + i)))) 0 := by
    fun_prop (disch := assumption)
  exact h

/-- Nosal and Rocheteau (2011), p. 147: wherever the discriminant is nonnegative and
`A(i) ≠ 0`, `s(i)` solves the first-order quadratic `A s² + B s + C = 0`. -/
theorem pathS_quad {θ i : ℝ} (hA : pathA θ i ≠ 0)
    (hD : 0 ≤ pathB θ i ^ 2 - 4 * pathA θ i * pathC θ i) :
    pathA θ i * pathS θ i ^ 2 + pathB θ i * pathS θ i + pathC θ i = 0 := by
  have hr := Real.sq_sqrt hD
  unfold pathS
  set r := Real.sqrt (pathB θ i ^ 2 - 4 * pathA θ i * pathC θ i)
  field_simp
  linear_combination hr

/-- Nosal and Rocheteau (2011), p. 147: `u'(q) = 1/√q` for `u = 2√q` at `q > 0`. -/
theorem sqrtLinear_hasDerivAt_u {q : ℝ} (hq : 0 < q) :
    HasDerivAt Examples.sqrtLinear.u (Real.sqrt q)⁻¹ q := by
  have h := (Real.hasDerivAt_sqrt hq.ne').const_mul 2
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  refine h.congr_deriv ?_
  field_simp

/-- Nosal and Rocheteau (2011), p. 147: the proportional payment `θ q + (1 − θ) 2√q` has
derivative `θ + (1 − θ)/√q` at `q > 0`. -/
theorem sqrtLinear_hasDerivAt_z (θ : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun x => θ * Examples.sqrtLinear.c x + (1 - θ) * Examples.sqrtLinear.u x)
      (θ + (1 - θ) * (Real.sqrt q)⁻¹) q := by
  have h := ((hasDerivAt_id' q).const_mul θ).add ((sqrtLinear_hasDerivAt_u hq).const_mul (1 - θ))
  refine h.congr_deriv ?_
  ring

/-- Nosal and Rocheteau (2011), p. 147: the second derivatives at `q* = 1`: `u''(1) = −1/2`. -/
theorem sqrtLinear_hasDerivAt_du : HasDerivAt (deriv Examples.sqrtLinear.u) (-1 / 2) 1 := by
  have h := (Real.hasDerivAt_sqrt (one_ne_zero (α := ℝ))).inv (by simp)
  have e : deriv Examples.sqrtLinear.u =ᶠ[𝓝 1] fun q => (Real.sqrt q)⁻¹ := by
    filter_upwards [Ioi_mem_nhds one_pos] with q (hq : 0 < q)
    exact (sqrtLinear_hasDerivAt_u hq).deriv
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  simp
  norm_num

/-- Nosal and Rocheteau (2011), p. 147: `z''(1) = −(1 − θ)/2` for the proportional payment. -/
theorem sqrtLinear_hasDerivAt_dz (θ : ℝ) :
    HasDerivAt
      (deriv (fun x => θ * Examples.sqrtLinear.c x + (1 - θ) * Examples.sqrtLinear.u x))
      (-(1 - θ) / 2) 1 := by
  have h := (((Real.hasDerivAt_sqrt (one_ne_zero (α := ℝ))).inv (by simp)).const_mul
    (1 - θ)).const_add θ
  have e : deriv (fun x => θ * Examples.sqrtLinear.c x + (1 - θ) * Examples.sqrtLinear.u x)
      =ᶠ[𝓝 1] fun q => θ + (1 - θ) * (Real.sqrt q)⁻¹ := by
    filter_upwards [Ioi_mem_nhds one_pos] with q (hq : 0 < q)
    exact (sqrtLinear_hasDerivAt_z θ hq).deriv
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  simp
  ring

/-- Nosal and Rocheteau (2011), pp. 146–147: for `u = 2√q`, `c = q` and proportional bargaining
with `θ ∈ (0, 1)`, `q(i) = s(i)²` is a genuine equilibrium path near the Friedman rule:
`q(0) = 1 = q*`, `q` is differentiable at `0`, and for all `i` near `0`, `q(i) > 0` and the
first-order condition of (6.36) (with `n` from (6.35)) holds. -/
theorem sqrtLinear_prop_path {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    qPath θ 0 = Examples.sqrtLinear.qstar ∧ (∃ q', HasDerivAt (qPath θ) q' 0) ∧
      ∀ᶠ i in 𝓝 0, 0 < qPath θ i ∧
        focFn Examples.sqrtLinear.u Examples.sqrtLinear.c
          (fun x => θ * Examples.sqrtLinear.c x + (1 - θ) * Examples.sqrtLinear.u x) i
          (qPath θ i) = 0 := by
  have hp : 0 < θ * (1 - θ) := mul_pos h0 (by linarith)
  have hs0 := pathS_zero h0 h1
  have hsd := pathS_differentiableAt h0 h1
  refine ⟨?_, ⟨_, hsd.hasDerivAt.pow 2⟩, ?_⟩
  · rw [qPath, hs0, Examples.sqrtLinear_qstar]
    norm_num
  -- eventually `s ∈ (1/2, 3/2)`, the discriminant is positive and `A > 0`
  have hsI : ∀ᶠ i in 𝓝 0, pathS θ i ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := by
    have := hsd.continuousAt.eventually (Ioo_mem_nhds (by rw [hs0]; norm_num : (1 / 2 : ℝ) <
      pathS θ 0) (by rw [hs0]; norm_num : pathS θ 0 < 3 / 2))
    exact this
  have hDc : ContinuousAt (fun i => pathB θ i ^ 2 - 4 * pathA θ i * pathC θ i) 0 := by
    simp only [pathA, pathB, pathC]
    fun_prop
  have hD0 : 0 < pathB θ 0 ^ 2 - 4 * pathA θ 0 * pathC θ 0 := by
    have : pathB θ 0 ^ 2 - 4 * pathA θ 0 * pathC θ 0 = (θ * (1 - θ)) ^ 2 := by
      simp only [pathA, pathB, pathC]
      ring
    rw [this]
    positivity
  have hDev := hDc.eventually (lt_mem_nhds hD0)
  have hAev : ∀ᶠ i in 𝓝 (0 : ℝ), i ∈ Set.Ioo (-1 : ℝ) 1 := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hsI, hDev, hAev] with i hsi hDi hi
  set s := pathS θ i with hsdef
  have hspos : 0 < s := by linarith [hsi.1]
  have hq : 0 < qPath θ i := by rw [qPath]; positivity
  refine ⟨hq, ?_⟩
  have hA : 0 < pathA θ i := by unfold pathA; nlinarith [hi.1]
  have hquad := pathS_quad hA.ne' hDi.le
  rw [← hsdef] at hquad
  have hsq : Real.sqrt (qPath θ i) = s := by rw [qPath, ← hsdef, Real.sqrt_sq hspos.le]
  have hdu := (sqrtLinear_hasDerivAt_u hq).deriv
  have hdz := (sqrtLinear_hasDerivAt_z θ hq).deriv
  rw [hsq] at hdu hdz
  have hu : Examples.sqrtLinear.u (qPath θ i) = 2 * s := by
    change 2 * Real.sqrt (qPath θ i) = 2 * s
    rw [hsq]
  have hc : Examples.sqrtLinear.c (qPath θ i) = s ^ 2 := by
    change qPath θ i = s ^ 2
    rw [qPath]
  have h2s : 2 - s ≠ 0 := by linarith [hsi.2]
  have hden : 2 * s - s ^ 2 ≠ 0 := by
    have : 2 * s - s ^ 2 = s * (2 - s) := by ring
    rw [this]
    exact mul_ne_zero hspos.ne' h2s
  unfold focFn nOf
  simp only
  rw [hdu, hdz, hu, hc]
  have key : -i * (θ + (1 - θ) * s⁻¹) +
      (1 - (2 * s - (1 + i) * (θ * s ^ 2 + (1 - θ) * (2 * s))) / (2 * s - s ^ 2)) *
        (s⁻¹ - (θ + (1 - θ) * s⁻¹)) =
      (pathA θ i * s ^ 2 + pathB θ i * s + pathC θ i) / (s * (2 - s)) := by
    simp only [pathA, pathB, pathC]
    field_simp
    ring
  rw [key, hquad, zero_div]

/-- Nosal and Rocheteau (2011), p. 148: for `u = 2√q`, `c = q` and proportional bargaining with
`θ ∈ (1/2, 1)`, along the equilibrium path `sqrtLinear_prop_path` welfare
`n (1 − n)[u(q) − c(q)]` is strictly higher for all small `i > 0` than at the Friedman rule:
the hypotheses of (6.37), (6.38) and (6.41) hold for the book's preferences. -/
theorem sqrtLinear_prop_deviation {θ : ℝ} (hθ : 1 / 2 < θ) (hθ1 : θ < 1) :
    ∀ᶠ i in 𝓝[>] 0,
      welfare Examples.sqrtLinear.u Examples.sqrtLinear.c
          (fun x => θ * Examples.sqrtLinear.c x + (1 - θ) * Examples.sqrtLinear.u x) 0
          (qPath θ 0) <
        welfare Examples.sqrtLinear.u Examples.sqrtLinear.c
          (fun x => θ * Examples.sqrtLinear.c x + (1 - θ) * Examples.sqrtLinear.u x) i
          (qPath θ i) := by
  have h0 : 0 < θ := by linarith
  obtain ⟨hq0, ⟨q', hq⟩, hev⟩ := sqrtLinear_prop_path h0 hθ1
  rw [Examples.sqrtLinear_qstar] at hq0
  have hu1 : HasDerivAt Examples.sqrtLinear.u 1 (qPath θ 0) := by
    have := sqrtLinear_hasDerivAt_u (q := 1) one_pos
    rw [Real.sqrt_one, inv_one] at this
    rwa [hq0]
  have hc1 : HasDerivAt Examples.sqrtLinear.c 1 (qPath θ 0) := by
    rw [hq0]
    exact hasDerivAt_id' 1
  have hz1 : HasDerivAt
      (fun x => θ * Examples.sqrtLinear.c x + (1 - θ) * Examples.sqrtLinear.u x)
      (θ + (1 - θ) * (Real.sqrt 1)⁻¹) (qPath θ 0) := by
    rw [hq0]
    exact sqrtLinear_hasDerivAt_z θ one_pos
  have hu2 : HasDerivAt (deriv Examples.sqrtLinear.u) (-1 / 2) (qPath θ 0) := by
    rw [hq0]
    exact sqrtLinear_hasDerivAt_du
  have hz2 : HasDerivAt
      (deriv (fun x => θ * Examples.sqrtLinear.c x + (1 - θ) * Examples.sqrtLinear.u x))
      (-(1 - θ) / 2) (qPath θ 0) := by
    rw [hq0]
    exact sqrtLinear_hasDerivAt_dz θ
  have hcu : Examples.sqrtLinear.c (qPath θ 0) < Examples.sqrtLinear.u (qPath θ 0) := by
    rw [hq0]
    change (1 : ℝ) < 2 * Real.sqrt 1
    rw [Real.sqrt_one]
    norm_num
  have hzq : 0 < θ * Examples.sqrtLinear.c (qPath θ 0) +
      (1 - θ) * Examples.sqrtLinear.u (qPath θ 0) := by
    rw [hq0]
    change 0 < θ * 1 + (1 - θ) * (2 * Real.sqrt 1)
    rw [Real.sqrt_one]
    linarith
  exact prop_deviation_optimal hθ hq hu1 hc1 hz1 hu2 hz2 hcu hzq hθ1 (by intro h; linarith)
    (hev.mono fun _ h => h.2) rfl

end NosalRocheteau.OptimumQuantity.TradingFrictions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Distributional effects of monetary policy

Nosal and Rocheteau (2011), Chapter 6 "The Optimum Quantity of Money", Section 6.7,
pp. 150–153, equations (6.42)–(6.50).

Agents live for three subperiods (`r = 0`). A fraction `ρ ∈ (0, 1)` of newly born buyers is
productive and accumulates money in the CM; the others cannot. Productive buyers solve (6.43)
`max_z {−(γ − 1) z + σ [u(q(z)) − c(q(z))]}` with take-it-or-leave-it offers, so
`u'(q)/c'(q) = 1 + (γ − 1)/σ` (6.44) and `q = q*` at `γ = 1` (`foc_644`, `isMaxOn_643_iff`,
`isMaxOn_643_one`). Lump-sum transfers `τ` to all newborn buyers give (6.45)–(6.48)
(`transfer_645`, `m_647`, `tau_648`), so `τ < m` (`tau_lt_m`), and unproductive buyers consume
`q̃` with `c(q̃) = ρ(γ − 1)/(1 + ρ(γ − 1)) c(q)` (6.49) (`c_qUn_649`, `c_qUn_eq_of_prices`),
`q̃ < q` (`qUn_lt_qPr`). The dispersion `[c(q) − c(q̃)]/c(q) = 1/(1 + ρ(γ − 1))` is strictly
decreasing in `γ` (`dispersion_eq`, `dispersion_strictAntiOn`).

Welfare (6.50) `W = σ ρ [u(q) − c(q)] + σ (1 − ρ)[u(q̃) − c(q̃)]`. The book differentiates
`q̃` and `W` at `γ = 1⁺` and divides by `c'(0)`, which is `0` under its own assumption
`c'(0) = 0` (printed error): under `DMPrefs.BookCost` the right difference quotient of `q̃`
tends to `+∞` (`tendsto_qUn_quot`), so `q̃` has no finite right derivative at `1`
(`not_hasDerivWithinAt_qUn`); for `c(q) = q²/2` (power family, `b = 1`) the printed value
`ρ c(q*)/c'(0)` is a division by zero (`printed_dqtilde_false`). The corrected statement, which
needs no cost assumption beyond `DMPrefs`: the right difference quotient of welfare tends to
`+∞` (`tendsto_welfare_quot`), so welfare is strictly higher than at price stability for all
`γ` slightly above `1` (`welfare_rises`), and `W` has no finite right derivative at `1`
(`not_hasDerivWithinAt_welfare`). The proof: the productive buyers' loss is at most
`ρ (γ − 1)[c(q*) − c(q(γ))] = o(γ − 1)` by their own optimality (`productive_loss`), while the
unproductive buyers' gain is `[u(q̃) − c(q̃)]` with `c(q̃) ∼ ρ (γ − 1) c(q*)` and `u/c → ∞` at `0`.
Instances: `u = 2√q`, `c = q` (`sqrtLinear_welfare_rises`).
-/

namespace NosalRocheteau.OptimumQuantity.Distribution

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand

/-! ## (6.42)–(6.44): productive buyers -/

/-- Nosal and Rocheteau (2011), p. 151, (6.42) ⇒ (6.43): with `φ_t = γ φ_{t+1}` and
`z = φ_{t+1} m`, the productive buyer's objective `−φ_t m + σ S(φ_{t+1} m) + φ_{t+1} m` equals
`−(γ − 1) z + σ S(z)`. -/
theorem obj_642_eq_643 (S : ℝ → ℝ) {φt φt1 γ σ m : ℝ} (hφ : φt = γ * φt1) :
    -φt * m + σ * S (φt1 * m) + φt1 * m = demandObj S σ (γ - 1) (φt1 * m) := by
  unfold demandObj
  rw [hφ]
  ring

open Classical in
/-- Nosal and Rocheteau (2011), p. 152: the DM consumption of productive buyers, `q*` at
`γ = 1` and the solution `q(γ − 1)` of (6.44) for `γ > 1`. -/
noncomputable def qPr (P : DMPrefs) (σ γ : ℝ) : ℝ := if γ = 1 then P.qstar else qD P σ (γ - 1)

/-- Nosal and Rocheteau (2011), p. 152, (6.48)–(6.49): the factor `ρ(γ − 1)/(1 + ρ(γ − 1))`. -/
noncomputable def kappa (ρ γ : ℝ) : ℝ := ρ * (γ - 1) / (1 + ρ * (γ - 1))

/-- Nosal and Rocheteau (2011), p. 153, (6.49): the DM consumption of unproductive buyers,
`c(q̃) = ρ(γ − 1)/(1 + ρ(γ − 1)) c(q)`. -/
noncomputable def qUn (P : DMPrefs) (σ ρ γ : ℝ) : ℝ := P.cinv (kappa ρ γ * P.c (qPr P σ γ))

/-- Nosal and Rocheteau (2011), p. 153, (6.50): social welfare
`W = σ ρ [u(q) − c(q)] + σ (1 − ρ)[u(q̃) − c(q̃)]`. -/
noncomputable def welfare (P : DMPrefs) (σ ρ γ : ℝ) : ℝ :=
  σ * ρ * P.surplus (qPr P σ γ) + σ * (1 - ρ) * P.surplus (qUn P σ ρ γ)

variable {P : DMPrefs} {σ ρ γ : ℝ}

/-- Nosal and Rocheteau (2011), p. 152: at a constant money supply productive buyers consume
`q*`. -/
theorem qPr_one : qPr P σ 1 = P.qstar := by simp [qPr]

/-- Nosal and Rocheteau (2011), p. 152: for `γ > 1`, `q = q(γ − 1)`. -/
theorem qPr_of_gt (hγ : 1 < γ) : qPr P σ γ = qD P σ (γ - 1) := by
  simp [qPr, hγ.ne']

/-- Nosal and Rocheteau (2011), p. 152, (6.44): for `γ > 1`,
`u'(q)/c'(q) = 1 + (γ − 1)/σ`. -/
theorem foc_644 (hS : P.Smooth) (hσ : 0 < σ) (hγ : 1 < γ) :
    ratio P (qPr P σ γ) = 1 + (γ - 1) / σ := by
  rw [qPr_of_gt hγ]
  exact ratio_qD hS hσ (by linarith)

/-- Nosal and Rocheteau (2011), p. 152, (6.43): for `γ > 1` the productive buyer's choice is
unique, `z = c(q)` with `q` from (6.44). -/
theorem isMaxOn_643_iff (hS : P.Smooth) (hσ : 0 < σ) (hγ : 1 < γ) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj (tS P) σ (γ - 1)) (Set.Ici 0) z ↔ z = P.c (qPr P σ γ) := by
  rw [qPr_of_gt hγ]
  exact tioli_isMaxOn_iff hS hσ (by linarith) hz

/-- Nosal and Rocheteau (2011), p. 152: at `γ = 1` every solution of (6.43) buys `q*`. -/
theorem isMaxOn_643_one (hσ : 0 < σ) {z : ℝ} (hz : 0 ≤ z)
    (h : IsMaxOn (demandObj (tS P) σ (1 - 1)) (Set.Ici 0) z) : tq P z = P.qstar := by
  rw [sub_self, tioli_isMaxOn_zero_iff hσ hz] at h
  exact tq_of_le h

/-- Nosal and Rocheteau (2011), p. 153: for `γ > 1`, `q ∈ (0, q*)`. -/
theorem qPr_mem (hS : P.Smooth) (hσ : 0 < σ) (hγ : 1 < γ) :
    qPr P σ γ ∈ Set.Ioo 0 P.qstar := by
  rw [qPr_of_gt hγ]
  exact (qD_mem hS hσ (by linarith)).1

/-- Nosal and Rocheteau (2011), p. 153: `q` decreases as `γ` increases (inflation tax). -/
theorem qPr_strictAntiOn (hS : P.Smooth) (hσ : 0 < σ) : StrictAntiOn (qPr P σ) (Set.Ioi 1) := by
  intro x (hx : 1 < x) y (hy : 1 < y) hxy
  rw [qPr_of_gt hx, qPr_of_gt hy]
  exact qD_strictAntiOn hS hσ (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith))
    (by linarith)

/-- Nosal and Rocheteau (2011), p. 152: `0 ≤ q ≤ q*` for every `γ ≥ 1`. -/
theorem qPr_mem_Icc (hS : P.Smooth) (hσ : 0 < σ) (hγ : 1 ≤ γ) :
    qPr P σ γ ∈ Set.Icc 0 P.qstar := by
  rcases hγ.lt_or_eq with h | h
  · exact ⟨(qPr_mem hS hσ h).1.le, (qPr_mem hS hσ h).2.le⟩
  · rw [← h, qPr_one]
    exact ⟨P.qstar_pos.le, le_rfl⟩

/-! ## (6.45)–(6.49): transfers and the distribution of money -/

/-- Nosal and Rocheteau (2011), p. 152, (6.45): with `M_t = γ M_{t−1}`, the transfer is
`τ = M_t − M_{t−1} = (γ − 1)/γ · M_t`. -/
theorem transfer_645 {Mt Mt1 : ℝ} (hM : Mt = γ * Mt1) (hγ : γ ≠ 0) :
    Mt - Mt1 = (γ - 1) / γ * Mt := by
  rw [hM]
  field_simp

/-- Nosal and Rocheteau (2011), p. 152, (6.46)–(6.47): money-market clearing
`ρ m + (1 − ρ) τ = M` with (6.45) gives `m = (M/ρ)(1 + ρ(γ − 1))/γ`. -/
theorem m_647 {m τ M : ℝ} (h46 : ρ * m + (1 - ρ) * τ = M) (h45 : τ = (γ - 1) / γ * M)
    (hρ : ρ ≠ 0) (hγ : γ ≠ 0) : m = M / ρ * ((1 + ρ * (γ - 1)) / γ) := by
  subst h45
  field_simp
  field_simp at h46
  linear_combination h46

/-- Nosal and Rocheteau (2011), p. 152, (6.48): `τ = ρ(γ − 1)/(1 + ρ(γ − 1)) · m`. -/
theorem tau_648 {m τ M : ℝ} (h46 : ρ * m + (1 - ρ) * τ = M) (h45 : τ = (γ - 1) / γ * M)
    (hρ : ρ ≠ 0) (hγ : γ ≠ 0) (h1 : 1 + ρ * (γ - 1) ≠ 0) : τ = kappa ρ γ * m := by
  have h1' : 1 + (γ - 1) * ρ ≠ 0 := by rwa [mul_comm]
  rw [m_647 h46 h45 hρ hγ, h45, kappa]
  field_simp

/-- Nosal and Rocheteau (2011), p. 152: for `ρ > 0` and `γ ≥ 1`,
`0 ≤ ρ(γ − 1)/(1 + ρ(γ − 1)) < 1`. -/
theorem kappa_mem (hρ : 0 < ρ) (hγ : 1 ≤ γ) : 0 ≤ kappa ρ γ ∧ kappa ρ γ < 1 := by
  have h0 : 0 ≤ ρ * (γ - 1) := mul_nonneg hρ.le (by linarith)
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [kappa, div_lt_one (by linarith)]
  linarith

/-- Nosal and Rocheteau (2011), p. 152, (6.48): `τ < m`: unproductive buyers are poorer than
productive ones. -/
theorem tau_lt_m {m τ : ℝ} (hρ : 0 < ρ) (hγ : 1 ≤ γ) (hm : 0 < m) (h48 : τ = kappa ρ γ * m) :
    τ < m := by
  rw [h48]
  have := (kappa_mem hρ hγ).2
  nlinarith

/-- Nosal and Rocheteau (2011), p. 153, (6.49): with buyer-takes-all bargaining
`c(q) = φ m` and `c(q̃) = φ τ`, so (6.48) gives `c(q̃) = ρ(γ − 1)/(1 + ρ(γ − 1)) c(q)`. -/
theorem c_qUn_eq_of_prices {q qt φ m τ : ℝ} (hq : P.c q = φ * m) (hqt : P.c qt = φ * τ)
    (h48 : τ = kappa ρ γ * m) : P.c qt = kappa ρ γ * P.c q := by
  rw [hqt, hq, h48]
  ring

/-- Nosal and Rocheteau (2011), p. 153, (6.49): `c(q̃) = ρ(γ − 1)/(1 + ρ(γ − 1)) c(q)`. -/
theorem c_qUn_649 (hρ : 0 < ρ) (hγ : 1 ≤ γ) :
    P.c (qUn P σ ρ γ) = kappa ρ γ * P.c (qPr P σ γ) := by
  unfold qUn
  rcases hγ.lt_or_eq with h | h
  · exact P.c_cinv (mul_nonneg (kappa_mem hρ hγ).1 (P.c_nonneg (by
      unfold qPr; simp only [h.ne', ↓reduceIte]; exact P.cinv_nonneg _)))
  · rw [← h, qPr_one]
    exact P.c_cinv (mul_nonneg (kappa_mem hρ le_rfl).1 (P.c_nonneg P.qstar_pos.le))

/-- Nosal and Rocheteau (2011), p. 153: unproductive buyers spend all their balances
`c(q̃) < c(q) ≤ c(q*)`: their take-it-or-leave-it quantity is `q̃`. -/
theorem tq_unproductive (hS : P.Smooth) (hσ : 0 < σ) (hρ : 0 < ρ) (hγ : 1 ≤ γ) :
    tq P (kappa ρ γ * P.c (qPr P σ γ)) = qUn P σ ρ γ := by
  have hq := qPr_mem_Icc hS hσ hγ
  have hk := kappa_mem hρ hγ
  have hc : P.c (qPr P σ γ) ≤ P.c P.qstar :=
    P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq.1) (Set.mem_Ici.mpr P.qstar_pos.le) hq.2
  have hcs := P.c_pos P.qstar_pos
  have h0 := P.c_nonneg hq.1
  apply tq_of_lt
  nlinarith

/-- Nosal and Rocheteau (2011), p. 153: `q̃ < q` for every `γ ≥ 1`. -/
theorem qUn_lt_qPr (hS : P.Smooth) (hσ : 0 < σ) (hρ : 0 < ρ) (hγ : 1 ≤ γ) :
    qUn P σ ρ γ < qPr P σ γ := by
  have hq := qPr_mem_Icc hS hσ hγ
  have hqpos : 0 < qPr P σ γ := by
    rcases hγ.lt_or_eq with h | h
    · exact (qPr_mem hS hσ h).1
    · rw [← h, qPr_one]; exact P.qstar_pos
  have hc := c_qUn_649 (P := P) (σ := σ) hρ hγ
  have hk := kappa_mem hρ hγ
  have hcp := P.c_pos hqpos
  have hlt : P.c (qUn P σ ρ γ) < P.c (qPr P σ γ) := by rw [hc]; nlinarith
  by_contra hle
  push Not at hle
  have := P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hqpos.le)
    (Set.mem_Ici.mpr (hqpos.le.trans hle)) hle
  linarith

/-- Nosal and Rocheteau (2011), p. 153: the dispersion of real balances
`[c(q) − c(q̃)]/c(q) = 1/(1 + ρ(γ − 1))`. -/
theorem dispersion_eq {cq cqt : ℝ} (hc : cq ≠ 0) (h49 : cqt = kappa ρ γ * cq)
    (h1 : 1 + ρ * (γ - 1) ≠ 0) : (cq - cqt) / cq = 1 / (1 + ρ * (γ - 1)) := by
  rw [h49, kappa]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 153: the dispersion `1/(1 + ρ(γ − 1))` strictly decreases as
`γ ≥ 1` increases. -/
theorem dispersion_strictAntiOn (hρ : 0 < ρ) :
    StrictAntiOn (fun γ : ℝ => 1 / (1 + ρ * (γ - 1))) (Set.Ici 1) := by
  intro x (hx : 1 ≤ x) y (hy : 1 ≤ y) hxy
  have h1 : 0 < 1 + ρ * (x - 1) := by nlinarith
  apply one_div_lt_one_div_of_lt h1
  nlinarith

/-! ## (6.50): welfare near price stability -/

/-- Nosal and Rocheteau (2011), p. 153: at price stability unproductive buyers do not consume. -/
theorem qUn_one : qUn P σ ρ 1 = 0 := by
  simp [qUn, kappa, P.cinv_zero]

/-- Nosal and Rocheteau (2011), p. 153: welfare at price stability, `W(1) = σ ρ [u(q*) − c(q*)]`. -/
theorem welfare_one : welfare P σ ρ 1 = σ * ρ * P.surplus P.qstar := by
  simp [welfare, qPr_one, qUn_one, P.surplus_zero]

/-- Nosal and Rocheteau (2011), p. 153: the productive buyers' loss is second order: by their
optimality in (6.43), `σ [S(q*) − S(q)] ≤ (γ − 1)[c(q*) − c(q)]`. -/
theorem productive_loss (hS : P.Smooth) (hσ : 0 < σ) (hγ : 1 < γ) :
    σ * (P.surplus P.qstar - P.surplus (qPr P σ γ)) ≤
      (γ - 1) * (P.c P.qstar - P.c (qPr P σ γ)) := by
  have hi : 0 < γ - 1 := by linarith
  obtain ⟨_, hmax⟩ := zD_spec (σ := σ) (tS_demandShape (P := P)) hi
  have hm := zD_mem (σ := σ) tS_demandShape (tS_demandSmooth hS) hσ hi
  have h := hmax (Set.mem_Ici.mpr (zbar_pos P).le)
  simp only [Set.mem_ofPred_eq, demandObj] at h
  rw [tS_of_le le_rfl, tS_eq_surplus, tq_of_lt hm.2] at h
  rw [qPr_of_gt hγ, (qD_mem hS hσ hi).2]
  have : qD P σ (γ - 1) = P.cinv (zD (tS P) σ (γ - 1)) := rfl
  rw [this]
  linarith

/-- Nosal and Rocheteau (2011), p. 153: `γ ↦ γ − 1` maps `γ → 1⁺` to `i → 0⁺`. -/
theorem tendsto_sub_one : Tendsto (fun γ : ℝ => γ - 1) (𝓝[>] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := ((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 1 < γ)
    exact sub_pos.mpr hγ

/-- Nosal and Rocheteau (2011), p. 153: `c(q(γ)) → c(q*)` as `γ → 1⁺`. -/
theorem tendsto_c_qPr (hS : P.Smooth) (hσ : 0 < σ) :
    Tendsto (fun γ => P.c (qPr P σ γ)) (𝓝[>] 1) (𝓝 (P.c P.qstar)) := by
  have h := (tendsto_zD (σ := σ) tS_demandShape (tS_demandSmooth hS) tS_strictMonoOn hσ).comp
    (tendsto_sub_one)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 1 < γ)
  simp only [Function.comp]
  rw [qPr_of_gt hγ, (qD_mem hS hσ (by linarith)).2]

/-- Nosal and Rocheteau (2011), p. 153: `c(q̃)/(γ − 1) → ρ c(q*)` as `γ → 1⁺`. -/
theorem tendsto_y_quot (hS : P.Smooth) (hσ : 0 < σ) :
    Tendsto (fun γ => kappa ρ γ * P.c (qPr P σ γ) / (γ - 1)) (𝓝[>] 1)
      (𝓝 (ρ * P.c P.qstar)) := by
  have hden : Tendsto (fun γ : ℝ => 1 + ρ * (γ - 1)) (𝓝[>] 1) (𝓝 (1 + ρ * (1 - 1))) :=
    ((continuous_const.add (continuous_const.mul (continuous_sub_right 1))).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have h := (tendsto_const_nhds (x := ρ)).mul (tendsto_c_qPr hS hσ) |>.div hden (by simp)
  simp only [sub_self, mul_zero, add_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 1 < γ)
  have h1 : γ - 1 ≠ 0 := by linarith
  simp only [Pi.div_apply]
  rw [kappa]
  field_simp

/-- Nosal and Rocheteau (2011), p. 153: `c(q̃) → 0⁺` as `γ → 1⁺`. -/
theorem tendsto_y (hS : P.Smooth) (hσ : 0 < σ) (hρ : 0 < ρ) :
    Tendsto (fun γ => kappa ρ γ * P.c (qPr P σ γ)) (𝓝[>] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h := (tendsto_y_quot (ρ := ρ) hS hσ).mul
      ((continuous_sub_right (1 : ℝ)).tendsto 1 |>.mono_left nhdsWithin_le_nhds)
    simp only [sub_self, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 1 < γ)
    have h1 : γ - 1 ≠ 0 := by linarith
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 1 < γ)
    have hk : 0 < kappa ρ γ := div_pos (mul_pos hρ (by linarith)) (by nlinarith)
    exact mul_pos hk (P.c_pos (qPr_mem hS hσ hγ).1)

/-- Nosal and Rocheteau (2011), p. 153: the unproductive buyers' gain is first order and more:
`[u(q̃) − c(q̃)]/(γ − 1) → +∞` as `γ → 1⁺` (`u/c → ∞` at `0`). -/
theorem tendsto_unproductive_quot (hS : P.Smooth) (hσ : 0 < σ) (hρ : 0 < ρ) :
    Tendsto (fun γ => P.surplus (qUn P σ ρ γ) / (γ - 1)) (𝓝[>] 1) atTop := by
  have hy := tendsto_y (P := P) hS hσ hρ
  have hratio : Tendsto (fun γ => P.u (qUn P σ ρ γ) / (kappa ρ γ * P.c (qPr P σ γ)) + -1)
      (𝓝[>] 1) atTop :=
    (P.tendsto_u_cinv_div.comp hy).atTop_add tendsto_const_nhds
  have hprod := hratio.atTop_mul_pos (mul_pos hρ (P.c_pos P.qstar_pos)) (tendsto_y_quot hS hσ)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hy self_mem_nhdsWithin] with γ (hγ : 1 < γ)
    (hy0 : 0 < kappa ρ γ * P.c (qPr P σ γ))
  have h1 : γ - 1 ≠ 0 := by linarith
  have hcU : P.c (qUn P σ ρ γ) = kappa ρ γ * P.c (qPr P σ γ) := c_qUn_649 hρ hγ.le
  rw [DMPrefs.surplus, hcU]
  set y := kappa ρ γ * P.c (qPr P σ γ)
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 153, corrected: the right difference quotient of welfare
(6.50) at price stability tends to `+∞`, `[W(γ) − W(1)]/(γ − 1) → +∞` as `γ → 1⁺`. -/
theorem tendsto_welfare_quot (hS : P.Smooth) (hσ : 0 < σ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun γ => (welfare P σ ρ γ - welfare P σ ρ 1) / (γ - 1)) (𝓝[>] 1) atTop := by
  have hlow : Tendsto (fun γ => σ * (1 - ρ) * (P.surplus (qUn P σ ρ γ) / (γ - 1)) +
      -ρ * (P.c P.qstar - P.c (qPr P σ γ))) (𝓝[>] 1) atTop := by
    refine ((tendsto_unproductive_quot hS hσ hρ).const_mul_atTop
      (mul_pos hσ (by linarith))).atTop_add (C := -ρ * (P.c P.qstar - P.c P.qstar)) ?_
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_c_qPr hS hσ))
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 1 < γ)
  have h1 : 0 < γ - 1 := by linarith
  have hl := productive_loss hS hσ hγ
  rw [welfare_one, welfare]
  rw [le_div_iff₀ h1]
  have e : σ * (1 - ρ) * (P.surplus (qUn P σ ρ γ) / (γ - 1)) * (γ - 1) =
      σ * (1 - ρ) * P.surplus (qUn P σ ρ γ) := by field_simp
  have hl' : ρ * (σ * (P.surplus P.qstar - P.surplus (qPr P σ γ))) ≤
      ρ * ((γ - 1) * (P.c P.qstar - P.c (qPr P σ γ))) := mul_le_mul_of_nonneg_left hl hρ.le
  nlinarith [e]

/-- Nosal and Rocheteau (2011), p. 153, corrected: welfare is strictly higher than at price
stability for every `γ` slightly above `1`. -/
theorem welfare_rises (hS : P.Smooth) (hσ : 0 < σ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ᶠ γ in 𝓝[>] 1, welfare P σ ρ 1 < welfare P σ ρ γ := by
  filter_upwards [(tendsto_welfare_quot hS hσ hρ hρ1).eventually_gt_atTop 0,
    self_mem_nhdsWithin] with γ h (hγ : 1 < γ)
  have := (div_pos_iff_of_pos_right (sub_pos.mpr hγ)).mp h
  linarith

/-- Nosal and Rocheteau (2011), p. 153: a function whose right difference quotient at `x` tends
to `+∞` has no finite right derivative at `x`. -/
theorem not_hasDerivWithinAt_of_quot {f : ℝ → ℝ} {x : ℝ}
    (h : Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[>] x) atTop) (d : ℝ) :
    ¬ HasDerivWithinAt f d (Set.Ioi x) x := by
  intro hd
  rw [hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi x) (by simp)] at hd
  have hs : slope f x = fun y => (f y - f x) / (y - x) := by
    funext y
    rw [slope_def_field]
  rw [hs] at hd
  exact not_tendsto_nhds_of_tendsto_atTop h d hd

/-- Nosal and Rocheteau (2011), p. 153, printed error: `dW/dγ|_{γ=1⁺}` is not a real number;
welfare has no finite right derivative at price stability, whatever value `d` (such as the
printed `σ(1 − ρ)[u'(0)/c'(0) − 1] ρ c(q*)`) is proposed. -/
theorem not_hasDerivWithinAt_welfare (hS : P.Smooth) (hσ : 0 < σ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (d : ℝ) : ¬ HasDerivWithinAt (welfare P σ ρ) d (Set.Ioi 1) 1 :=
  not_hasDerivWithinAt_of_quot (tendsto_welfare_quot hS hσ hρ hρ1) d

/-- Nosal and Rocheteau (2011), p. 153: under the book's cost assumptions (`DMPrefs.BookCost`,
`c(q)/q → 0 = c'(0)`) the right difference quotient of `q̃` tends to `+∞`. -/
theorem tendsto_qUn_quot (hS : P.Smooth) (hB : P.BookCost) (hσ : 0 < σ) (hρ : 0 < ρ) :
    Tendsto (fun γ => (qUn P σ ρ γ - qUn P σ ρ 1) / (γ - 1)) (𝓝[>] 1) atTop := by
  have hy := tendsto_y (P := P) hS hσ hρ
  -- `c(q)/q → 0⁺`, hence `q/c(q) → ∞`, hence `c⁻¹(y)/y → ∞`
  have hslope : Tendsto (fun q => P.c q / q) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hB.c_slope_tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    exact div_pos (P.c_pos hq) hq
  have hinv : Tendsto (fun y => P.cinv y / y) (𝓝[>] 0) atTop := by
    have h := (hslope.comp P.tendsto_cinv_nhdsGT).inv_tendsto_nhdsGT_zero
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    simp only [Pi.inv_apply, Function.comp, P.c_cinv hy.le, inv_div]
  have hprod := (hinv.comp hy).atTop_mul_pos (mul_pos hρ (P.c_pos P.qstar_pos))
    (tendsto_y_quot hS hσ)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hy self_mem_nhdsWithin] with γ (hγ : 1 < γ)
    (hy0 : 0 < kappa ρ γ * P.c (qPr P σ γ))
  have h1 : γ - 1 ≠ 0 := by linarith
  simp only [Function.comp, qUn_one, sub_zero]
  unfold qUn
  set y := kappa ρ γ * P.c (qPr P σ γ)
  field_simp

/-- Nosal and Rocheteau (2011), p. 153, printed error: under `c'(0) = 0` (`DMPrefs.BookCost`)
`q̃` has no finite right derivative at `γ = 1`; the printed `dq̃/dγ = ρ c(q*)/c'(0)` divides by
zero. -/
theorem not_hasDerivWithinAt_qUn (hS : P.Smooth) (hB : P.BookCost) (hσ : 0 < σ) (hρ : 0 < ρ)
    (d : ℝ) : ¬ HasDerivWithinAt (qUn P σ ρ) d (Set.Ioi 1) 1 :=
  not_hasDerivWithinAt_of_quot (tendsto_qUn_quot hS hB hσ hρ) d

/-! ## Instances -/

/-- Nosal and Rocheteau (2011), p. 153: for the power cost `c(q) = q^(1+b)/(1+b)` with `b > 0`,
`c'(0) = 0`. -/
theorem powerPrefs_deriv_c_zero {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) :
    deriv (Examples.powerPrefs a b ha0 ha1 hb.le).c 0 = 0 := by
  have h := (Real.hasDerivAt_rpow_const (x := 0) (p := 1 + b) (Or.inr (by linarith))).const_mul
    (1 + b)⁻¹
  have e : (Examples.powerPrefs a b ha0 ha1 hb.le).c = fun q => (1 + b)⁻¹ * q ^ (1 + b) := rfl
  rw [e, h.deriv, add_sub_cancel_left, Real.zero_rpow hb.ne', mul_zero, mul_zero]

/-- Nosal and Rocheteau (2011), p. 153, printed error: for `u = q^(1−a)/(1−a)`,
`c = q^(1+b)/(1+b)` with `b > 0` (e.g. `c = q²/2`), the printed derivative
`dq̃/dγ = ρ c(q*)/c'(0)` is false: `c'(0) = 0`, and `q̃` has no finite right derivative. -/
theorem printed_dqtilde_false {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hσ : 0 < σ)
    (hρ : 0 < ρ) :
    deriv (Examples.powerPrefs a b ha0 ha1 hb.le).c 0 = 0 ∧
      ¬ HasDerivWithinAt (qUn (Examples.powerPrefs a b ha0 ha1 hb.le) σ ρ)
        (ρ * (Examples.powerPrefs a b ha0 ha1 hb.le).c
          (Examples.powerPrefs a b ha0 ha1 hb.le).qstar /
          deriv (Examples.powerPrefs a b ha0 ha1 hb.le).c 0) (Set.Ioi 1) 1 :=
  ⟨powerPrefs_deriv_c_zero ha0 ha1 hb,
    not_hasDerivWithinAt_qUn (Examples.powerPrefs_smooth a b ha0 ha1 hb.le)
      (Examples.powerPrefs_bookCost a b ha0 ha1 hb) hσ hρ _⟩

/-- Nosal and Rocheteau (2011), p. 153: for `u = 2√q`, `c = q`, welfare rises for `γ` slightly
above `1`. -/
theorem sqrtLinear_welfare_rises (hσ : 0 < σ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ᶠ γ in 𝓝[>] 1, welfare Examples.sqrtLinear σ ρ 1 < welfare Examples.sqrtLinear σ ρ γ :=
  welfare_rises Examples.sqrtLinear_smooth hσ hρ hρ1

end NosalRocheteau.OptimumQuantity.Distribution

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The welfare cost of inflation

Nosal and Rocheteau (2011), Chapter 6 "The Optimum Quantity of Money", Section 6.8,
pp. 154–158 (Figures 6.8–6.9).

The area under the inverse money-demand curve equals the change in the buyer's surplus. A
generic version (`area_eq_of_concave`): if `g` is concave on `[a, b]` with derivative `f`,
then `∫_a^b f = g(b) − g(a)` (the derivative of a concave function is antitone, hence
integrable). Take-it-or-leave-it: with `i(z) = σ [u'(q(z))/c'(q(z)) − 1]` and `q(z) = c⁻¹(z)`
(6.8), `∫_{z_{1.1}}^{z_1} i(z) dz = σ [S(q(z_1)) − S(q(z_{1.1}))]`, the change in society's
welfare (`area_tioli`, `area_tioli_qD`), and the same number is `∫ σ [u'(q) − c'(q)] dq` over
`[q(z_{1.1}), q(z_1)]` (change of variables, `area_tioli_eq_q`). A general protocol with
payment `z(q)` and inverse `q(z)`: `i(z) = σ [u'(q(z))/z'(q(z)) − 1]` and the area is
`σ [u(q(z_1)) − z_1] − σ [u(q(z_{1.1})) − z_{1.1}]` (`area_general`). Proportional bargaining
satisfies the hypotheses (`area_prop_general`), and since `u(q) − z(q) = θ [u(q) − c(q)]` the
private loss is `θ` times the social loss (`area_prop`); pointwise, the private return of real
balances is `θ` times their social return `σ [u' − c']/z'` (`hasDerivAt_social_prop`,
`private_eq_theta_social`).

Printed error (p. 156): both integrals have lower limit `z_0`; it must be `z_{1.1}` (the right
sides use `z_{1.1}`). With `z_0 ≠ z_{1.1}` the printed identity is false
(`printed_area_lower_limit_false`, instance `sqrtLinear_printed_area_false`). Table 6.1 and the
calibrated welfare-cost numbers are not formalised.
-/

namespace NosalRocheteau.OptimumQuantity.WelfareCost

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.Proportional

/-! ## The area under a demand curve -/

/-- Nosal and Rocheteau (2011), p. 154: the area under a demand curve `f = g'` with `g` concave
equals the change in `g`: `∫_a^b f = g(b) − g(a)` (FTC; `f` is antitone, hence integrable). -/
theorem area_eq_of_concave {g f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ConcaveOn ℝ (Set.Icc a b) g) (hd : ∀ z ∈ Set.Icc a b, HasDerivAt g (f z) z) :
    ∫ z in a..b, f z = g b - g a := by
  have hanti : AntitoneOn f (Set.Icc a b) := by
    intro x hx y hy hxy
    have h := hg.antitoneOn_deriv (fun z hz => (hd z hz).differentiableAt) hx hy hxy
    rwa [(hd x hx).deriv, (hd y hy).deriv] at h
  rw [← Set.uIcc_of_le hab] at hanti hd
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hanti.intervalIntegrable

/-! ## Take-it-or-leave-it -/

/-- Nosal and Rocheteau (2011), p. 154: the inverse (individual) money-demand function under
take-it-or-leave-it offers, `i(z) = σ [u'(q(z))/c'(q(z)) − 1]` with `q(z) = c⁻¹(z)` (6.8). -/
noncomputable def iInv (P : DMPrefs) (σ z : ℝ) : ℝ := σ * (ratio P (P.cinv z) - 1)

variable {P : DMPrefs} {σ : ℝ}

/-- Nosal and Rocheteau (2011), p. 155: `i(z(i)) = i`: `i(·)` inverts the money demand. -/
theorem iInv_zD (hS : P.Smooth) (hσ : 0 < σ) {i : ℝ} (hi : 0 < i) :
    iInv P σ (P.c (qD P σ i)) = i := by
  rw [iInv, P.cinv_c (qD_mem hS hσ hi).1.1.le, ratio_qD hS hσ hi]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 154: `σ [u(c⁻¹(z)) − z]` is concave on `[a, b] ⊆ (0, ∞)`. -/
theorem tioli_value_concaveOn (hσ : 0 ≤ σ) {a b : ℝ} (ha : 0 < a) :
    ConcaveOn ℝ (Set.Icc a b) (fun z => σ * (P.u (P.cinv z) - z)) := by
  have h1 : ConcaveOn ℝ (Set.Ici 0) (fun z => P.u (P.cinv z) - z) :=
    P.u_cinv_strictConcaveOn.concaveOn.sub (convexOn_id (convex_Ici 0))
  have h2 : ConcaveOn ℝ (Set.Ici 0) (fun z => σ * (P.u (P.cinv z) - z)) := h1.smul hσ
  exact h2.subset (fun z hz => Set.mem_Ici.mpr (ha.le.trans hz.1)) (convex_Icc a b)

/-- Nosal and Rocheteau (2011), p. 154: `σ [u(c⁻¹(z)) − z]` has derivative `i(z)` at `z > 0`. -/
theorem hasDerivAt_tioli_value (hS : P.Smooth) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun z => σ * (P.u (P.cinv z) - z)) (iInv P σ z) z :=
  ((hS.hasDerivAt_u_cinv hz).sub (hasDerivAt_id z)).const_mul σ

/-- Nosal and Rocheteau (2011), pp. 154–155: the area under the take-it-or-leave-it money-demand
curve between `a ≤ b` (both positive) is the change in the match surplus,
`∫_a^b i(z) dz = σ [S(q(b)) − S(q(a))]`. -/
theorem area_tioli_le (hS : P.Smooth) (hσ : 0 ≤ σ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ z in a..b, iInv P σ z = σ * (P.surplus (P.cinv b) - P.surplus (P.cinv a)) := by
  rw [area_eq_of_concave hab (tioli_value_concaveOn hσ ha)
    (fun z hz => hasDerivAt_tioli_value hS (ha.trans_le hz.1))]
  unfold DMPrefs.surplus
  rw [P.c_cinv (ha.le.trans hab), P.c_cinv ha.le]
  ring

/-- Nosal and Rocheteau (2011), pp. 154–155: the area identity for any two positive real
balances `a`, `b`, `∫_a^b i(z) dz = σ [S(q(b)) − S(q(a))]`. -/
theorem area_tioli (hS : P.Smooth) (hσ : 0 ≤ σ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ z in a..b, iInv P σ z = σ * (P.surplus (P.cinv b) - P.surplus (P.cinv a)) := by
  rcases le_total a b with h | h
  · exact area_tioli_le hS hσ ha h
  · rw [intervalIntegral.integral_symm, area_tioli_le hS hσ hb h]
    ring

/-- Nosal and Rocheteau (2011), pp. 154–155: with `z_1 = z(i)` and `z_{1.1} = z(i')` the real
balances at two nominal rates, `∫_{z_{1.1}}^{z_1} i(z) dz = σ [S(q(i)) − S(q(i'))]`. -/
theorem area_tioli_qD (hS : P.Smooth) (hσ : 0 < σ) {i i' : ℝ} (hi : 0 < i) (hi' : 0 < i') :
    ∫ z in P.c (qD P σ i')..P.c (qD P σ i), iInv P σ z =
      σ * (P.surplus (qD P σ i) - P.surplus (qD P σ i')) := by
  rw [area_tioli hS hσ.le (P.c_pos (qD_mem hS hσ hi').1.1) (P.c_pos (qD_mem hS hσ hi).1.1),
    P.cinv_c (qD_mem hS hσ hi).1.1.le, P.cinv_c (qD_mem hS hσ hi').1.1.le]

/-- Nosal and Rocheteau (2011), p. 155: in quantities, the welfare change is
`∫_{q_a}^{q_b} σ [u'(q) − c'(q)] dq = σ [S(q_b) − S(q_a)]` for `0 < q_a ≤ q_b`. -/
theorem area_q (hS : P.Smooth) (hσ : 0 ≤ σ) {qa qb : ℝ} (ha : 0 < qa) (hab : qa ≤ qb) :
    ∫ q in qa..qb, σ * (deriv P.u q - deriv P.c q) =
      σ * (P.surplus qb - P.surplus qa) := by
  have hconc : ConcaveOn ℝ (Set.Icc qa qb) (fun q => σ * P.surplus q) :=
    (P.surplus_strictConcaveOn.concaveOn.smul hσ).subset
      (fun q hq => Set.mem_Ici.mpr (ha.le.trans hq.1)) (convex_Icc qa qb)
  rw [area_eq_of_concave hab hconc]
  · ring
  · intro q hq
    have hq0 : 0 < q := ha.trans_le hq.1
    exact (((hS.u_differentiableAt q hq0).hasDerivAt).sub
      ((hS.c_differentiableAt q hq0).hasDerivAt)).const_mul σ

/-- Nosal and Rocheteau (2011), p. 155, change of variables `z = c(q)`: the area under money
demand equals the area between `u'` and `c'`,
`∫_a^b i(z) dz = ∫_{q(a)}^{q(b)} σ [u'(q) − c'(q)] dq` for `0 < a ≤ b`. -/
theorem area_tioli_eq_q (hS : P.Smooth) (hσ : 0 ≤ σ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ z in a..b, iInv P σ z = ∫ q in P.cinv a..P.cinv b, σ * (deriv P.u q - deriv P.c q) := by
  rw [area_tioli_le hS hσ ha hab, area_q hS hσ (P.cinv_pos ha)
    (P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr ha.le) (Set.mem_Ici.mpr (ha.le.trans hab))
      hab)]

/-! ## A general protocol and proportional bargaining -/

/-- Nosal and Rocheteau (2011), p. 156: for a protocol with payment `Z(q)`, strictly
monotone with local inverse `Q` (`Z(Q(y)) = y` near `z`, `Q` continuous at `z`, `Z'(Q(z)) ≠ 0`),
the buyer's value `u(Q(z)) − z` has derivative `u'(Q(z))/Z'(Q(z)) − 1`. -/
theorem hasDerivAt_value_general {u Z Q : ℝ → ℝ} {u1 Z1 z : ℝ} (hQ : ContinuousAt Q z)
    (hZ : HasDerivAt Z Z1 (Q z)) (hZ1 : Z1 ≠ 0) (hZQ : ∀ᶠ y in 𝓝 z, Z (Q y) = y)
    (hu : HasDerivAt u u1 (Q z)) :
    HasDerivAt (fun y => u (Q y) - y) (u1 / Z1 - 1) z := by
  have hQd := HasDerivAt.of_local_left_inverse hQ hZ hZ1 hZQ
  have h := (hu.comp z hQd).sub (hasDerivAt_id z)
  rw [div_eq_mul_inv]
  exact h

/-- Nosal and Rocheteau (2011), p. 156: for a general protocol with inverse money demand
`i(z) = σ [u'(q(z))/z'(q(z)) − 1]`, if the buyer's value `u(q(z)) − z` is concave on `[a, b]`
with that derivative, `∫_a^b i(z) dz = σ [u(q(b)) − b] − σ [u(q(a)) − a]` (corrected lower
limit). -/
theorem area_general {u Q iz : ℝ → ℝ} (hσ : 0 ≤ σ) {a b : ℝ} (hab : a ≤ b)
    (hconc : ConcaveOn ℝ (Set.Icc a b) (fun y => u (Q y) - y))
    (hd : ∀ z ∈ Set.Icc a b, HasDerivAt (fun y => u (Q y) - y) (iz z) z) :
    ∫ z in a..b, σ * iz z = σ * (u (Q b) - b) - σ * (u (Q a) - a) := by
  have hconc' : ConcaveOn ℝ (Set.Icc a b) (fun y => σ * (u (Q y) - y)) := hconc.smul hσ
  rw [area_eq_of_concave hab hconc' (fun z hz => (hd z hz).const_mul σ)]

/-- Nosal and Rocheteau (2011), p. 156: proportional bargaining: the derivative of `z_θ` is
`θ c' + (1 − θ) u'`. -/
theorem hasDerivAt_zP (hS : P.Smooth) (θ : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (zP P θ) (θ * deriv P.c q + (1 - θ) * deriv P.u q) q :=
  ((hS.c_differentiableAt q hq).hasDerivAt.const_mul θ).add
    ((hS.u_differentiableAt q hq).hasDerivAt.const_mul (1 - θ))

/-- Nosal and Rocheteau (2011), p. 156: for `θ ∈ [0, 1]`, `z_θ'(q) > 0` at `q > 0`. -/
theorem deriv_zP_pos (hS : P.Smooth) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    0 < θ * deriv P.c q + (1 - θ) * deriv P.u q := by
  have hc := hS.deriv_c_pos hq
  have hu := hS.deriv_u_pos hq
  rcases h0.lt_or_eq with h | h
  · have := mul_pos h hc
    have := mul_nonneg (sub_nonneg.mpr h1) hu.le
    linarith
  · rw [← h]
    simpa using hu

/-- Nosal and Rocheteau (2011), p. 156: under proportional bargaining `q(z) > 0` for `z > 0`. -/
theorem qP_pos {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {z : ℝ} (hz : 0 < z)
    (hzb : z ≤ zP P θ P.qstar) : 0 < qP P θ z := by
  rcases (qP_mem (P := P) θ z).1.lt_or_eq with h | h
  · exact h
  · have := zP_qP_of_le (P := P) h0 h1 hz.le hzb
    rw [← h, zP_zero] at this
    linarith

/-- Nosal and Rocheteau (2011), p. 156: under proportional bargaining, at `z ∈ (0, z_θ(q*))` the
buyer's value `u(q(z)) − z` has derivative `u'(q(z))/z_θ'(q(z)) − 1`. -/
theorem hasDerivAt_value_prop (hS : P.Smooth) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {z : ℝ}
    (hz : 0 < z) (hzb : z < zP P θ P.qstar) :
    HasDerivAt (fun y => P.u (qP P θ y) - y)
      (deriv P.u (qP P θ z) / (θ * deriv P.c (qP P θ z) + (1 - θ) * deriv P.u (qP P θ z)) - 1)
      z := by
  have hq := qP_pos (P := P) h0 h1 hz hzb.le
  refine hasDerivAt_value_general (qP_continuous h0 h1).continuousAt (hasDerivAt_zP hS θ hq)
    (deriv_zP_pos hS h0 h1 hq).ne' ?_ (hS.u_differentiableAt _ hq).hasDerivAt
  filter_upwards [Ioo_mem_nhds hz hzb] with y hy
  exact zP_qP_of_le h0 h1 hy.1.le hy.2.le

/-- Nosal and Rocheteau (2011), p. 156: under proportional bargaining (`θ ∈ (0, 1]`) the buyer's
value `u(q(z)) − z` is concave on `[a, b] ⊆ [0, z_θ(q*)]`. -/
theorem value_prop_concaveOn {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ zP P θ P.qstar) :
    ConcaveOn ℝ (Set.Icc a b) (fun y => P.u (qP P θ y) - y) := by
  have h := (propSb_strictConcaveOn (P := P) h0 h1).concaveOn.subset
    (Set.Icc_subset_Icc ha hb) (convex_Icc a b)
  refine h.congr ?_
  intro y hy
  exact propSb_eq h0.le h1 (ha.trans hy.1) (hy.2.trans hb)

/-- Nosal and Rocheteau (2011), p. 156: proportional bargaining is an instance of the general
protocol: for `0 < a ≤ b < z_θ(q*)`,
`∫_a^b σ [u'(q(z))/z'(q(z)) − 1] dz = σ [u(q(b)) − b] − σ [u(q(a)) − a]`. -/
theorem area_prop_general (hS : P.Smooth) (hσ : 0 ≤ σ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < zP P θ P.qstar) :
    ∫ z in a..b, σ * (deriv P.u (qP P θ z) /
        (θ * deriv P.c (qP P θ z) + (1 - θ) * deriv P.u (qP P θ z)) - 1) =
      σ * (P.u (qP P θ b) - b) - σ * (P.u (qP P θ a) - a) :=
  area_general hσ hab (value_prop_concaveOn h0 h1 ha.le hb.le)
    (fun _ hz => hasDerivAt_value_prop hS h0.le h1 (ha.trans_le hz.1) (hz.2.trans_lt hb))

/-- Nosal and Rocheteau (2011), p. 156: under proportional bargaining the area under money demand
(the private loss) is `θ` times the change in society's welfare,
`∫_a^b i(z) dz = θ σ [S(q(b)) − S(q(a))]`. -/
theorem area_prop (hS : P.Smooth) (hσ : 0 ≤ σ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < zP P θ P.qstar) :
    ∫ z in a..b, σ * (deriv P.u (qP P θ z) /
        (θ * deriv P.c (qP P θ z) + (1 - θ) * deriv P.u (qP P θ z)) - 1) =
      θ * (σ * (P.surplus (qP P θ b) - P.surplus (qP P θ a))) := by
  rw [area_prop_general hS hσ h0 h1 ha hab hb, ← propSb_eq h0.le h1 (ha.le.trans hab) hb.le,
    ← propSb_eq h0.le h1 ha.le ((hab.trans hb.le)), propSb, propSb]
  ring

/-- Nosal and Rocheteau (2011), p. 157: the marginal social return of real balances under
proportional bargaining, `d/dz σ [u(q(z)) − c(q(z))] = σ [u'(q) − c'(q)]/z'(q)`. -/
theorem hasDerivAt_social_prop (hS : P.Smooth) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {z : ℝ}
    (hz : 0 < z) (hzb : z < zP P θ P.qstar) :
    HasDerivAt (fun y => σ * P.surplus (qP P θ y))
      (σ * (deriv P.u (qP P θ z) - deriv P.c (qP P θ z)) /
        (θ * deriv P.c (qP P θ z) + (1 - θ) * deriv P.u (qP P θ z))) z := by
  have hq := qP_pos (P := P) h0 h1 hz hzb.le
  have hQ := HasDerivAt.of_local_left_inverse (qP_continuous (P := P) h0 h1).continuousAt
    (hasDerivAt_zP hS θ hq) (deriv_zP_pos hS h0 h1 hq).ne'
    (by filter_upwards [Ioo_mem_nhds hz hzb] with y hy; exact zP_qP_of_le h0 h1 hy.1.le hy.2.le)
  have hSd : HasDerivAt P.surplus (deriv P.u (qP P θ z) - deriv P.c (qP P θ z)) (qP P θ z) :=
    (hS.u_differentiableAt _ hq).hasDerivAt.sub (hS.c_differentiableAt _ hq).hasDerivAt
  have h := (hSd.comp z hQ).const_mul σ
  refine h.congr_deriv ?_
  rw [div_eq_mul_inv]
  ring

/-- Nosal and Rocheteau (2011), p. 157: the private return `σ [u'/z' − 1]` is `θ` times the
social return `σ [u' − c']/z'` when `z' = θ c' + (1 − θ) u' ≠ 0`. -/
theorem private_eq_theta_social {θ u1 c1 : ℝ} (hz : θ * c1 + (1 - θ) * u1 ≠ 0) :
    σ * (u1 / (θ * c1 + (1 - θ) * u1) - 1) =
      θ * (σ * (u1 - c1) / (θ * c1 + (1 - θ) * u1)) := by
  rw [div_sub_one hz, mul_div_assoc', mul_div_assoc']
  congr 1
  ring

/-! ## The printed lower limit `z_0` -/

/-- Nosal and Rocheteau (2011), p. 156: `z ↦ S(c⁻¹(z))` is strictly increasing on `[0, c(q*)]`. -/
theorem surplus_cinv_strictMonoOn :
    StrictMonoOn (fun z => P.surplus (P.cinv z)) (Set.Icc 0 (P.c P.qstar)) := by
  intro x hx y hy hxy
  have hle : ∀ w ∈ Set.Icc 0 (P.c P.qstar), P.cinv w ∈ Set.Icc 0 P.qstar := fun w hw =>
    ⟨P.cinv_nonneg w, by
      have := P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hw.1)
        (Set.mem_Ici.mpr (zbar_pos P).le) hw.2
      rwa [P.cinv_c P.qstar_pos.le] at this⟩
  exact P.surplus_strictMonoOn (hle x hx) (hle y hy)
    (P.cinv_strictMonoOn (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) hxy)

/-- Nosal and Rocheteau (2011), p. 156, printed error: the printed lower limit `z_0` is wrong:
whenever `z_0 ≠ z_{1.1}` (both in `(0, c(q*)]`) and `σ > 0`,
`∫_{z_0}^{z_1} i(z) dz ≠ σ [S(q(z_1)) − S(q(z_{1.1}))]`. -/
theorem printed_area_lower_limit_false (hS : P.Smooth) (hσ : 0 < σ) {z0 z11 z1 : ℝ}
    (h0 : 0 < z0) (h0' : z0 ≤ P.c P.qstar) (h11 : 0 < z11) (h11' : z11 ≤ P.c P.qstar)
    (h1 : 0 < z1) (hne : z0 ≠ z11) :
    ∫ z in z0..z1, iInv P σ z ≠ σ * (P.surplus (P.cinv z1) - P.surplus (P.cinv z11)) := by
  rw [area_tioli hS hσ.le h0 h1]
  intro h
  have : P.surplus (P.cinv z0) = P.surplus (P.cinv z11) := by
    have := mul_left_cancel₀ hσ.ne' h
    linarith
  exact hne (surplus_cinv_strictMonoOn.injOn ⟨h0.le, h0'⟩ ⟨h11.le, h11'⟩ this)

/-- Nosal and Rocheteau (2011), p. 156, printed error, instance `u = 2√q`, `c = q`, `σ = 1`,
`z_0 = 1/4`, `z_{1.1} = 1/2`, `z_1 = 1`: the printed identity fails. -/
theorem sqrtLinear_printed_area_false :
    ∫ z in (1 / 4 : ℝ)..1, iInv Examples.sqrtLinear 1 z ≠
      1 * (Examples.sqrtLinear.surplus (Examples.sqrtLinear.cinv 1) -
        Examples.sqrtLinear.surplus (Examples.sqrtLinear.cinv (1 / 2))) := by
  have hq : Examples.sqrtLinear.c Examples.sqrtLinear.qstar = 1 := by
    rw [Examples.sqrtLinear_qstar]
    rfl
  exact printed_area_lower_limit_false Examples.sqrtLinear_smooth one_pos (by norm_num)
    (by rw [hq]; norm_num) (by norm_num) (by rw [hq]; norm_num) one_pos (by norm_num)

end NosalRocheteau.OptimumQuantity.WelfareCost

set_option linter.style.longLine false
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.transfer
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.transfer_eq
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.phi_eq_of_steady
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.return_eq_of_steady
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.cm_objective_eq
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.dm_value_eq
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.nominalRate
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.one_add_nominalRate
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.nominalRate_eq_one_add_rate_mul_sub
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.nominalRate_eq_div
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.bondPrice
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.bondPrice_spec
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.eq_bondPrice
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.nominalRate_eq_bondPrice
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.printed_nominalRate_false
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.nominalRate_nonneg_iff
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.nominalRate_pos_iff
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.nominalRate_strictMono
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.inner_eq_demandObj
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.isMaxOn_affine_iff
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.isMaxOn_inner_iff
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.not_exists_of_gamma_lt
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.not_exists_inner_of_gamma_lt
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.obj67
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.demandObj_c_eq
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.obj67_isMaxOn_iff
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.existsUnique_obj67
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.ratio_qD_68
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.existsUnique_68
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.ratio_gamma
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.nominalRate_one
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.qEq
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.zD_zero_spec
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.tq_of_isMaxOn_zero
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.qEq_zero
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.qEq_of_pos
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.qEq_mem_of_pos
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.eq_qEq_iff
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.qEq_mem
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.qEq_strictAntiOn
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.tendsto_qEq_nhdsGT
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.tendsto_qEq
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.tendsto_qEq_gamma
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.welfare
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.welfare_zero
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.welfare_strictAntiOn
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.friedman_rule_optimal
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.friedman_rule_gamma
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.welfareGamma
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.welfareGamma_strictAntiOn
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.efficient_iff_gamma
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.sqrtLinear_qEq
#print axioms NosalRocheteau.OptimumQuantity.FriedmanRule.sqrtLinear_welfare
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.transfer_ioc
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.transfer_zero_iff
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.cm_objective_ioc
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.dm_value_ioc
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.obj615
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.obj616
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.iEff
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.obj615_eq
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.isMaxOn_obj615_iff
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.obj616_eq_demandObj
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.isMaxOn_comp_mul_iff
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.isMaxOn_obj616_iff
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.iEff_nonneg_iff
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.iEff_pos_iff
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.iEff_eq_zero_iff
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.not_exists_of_lt
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.isMaxOn_obj616_iff_of_lt
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.ratio_617
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.eq_617_iff
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.printedRatio617
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.printed_617_false
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.sqrtLinear_617
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.efficient_iff_618
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.traded_eq_qstar_iff
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.im_zero_618
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.gamma_one_618
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.returnOnCurrency
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.returnOnCurrency_618
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.iEff_T_zero
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.ratio_T_zero
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.traded_T_zero
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.ratio_T_zero_eq_one_add_r_iff
#print axioms NosalRocheteau.OptimumQuantity.InterestOnCurrency.printed_T_zero_false
#print axioms NosalRocheteau.OptimumQuantity.Protocols.zN_eq_620
#print axioms NosalRocheteau.OptimumQuantity.Protocols.nash_619
#print axioms NosalRocheteau.OptimumQuantity.Protocols.demandObj_eq_621
#print axioms NosalRocheteau.OptimumQuantity.Protocols.nash_exists
#print axioms NosalRocheteau.OptimumQuantity.Protocols.nash_argmax_antitone
#print axioms NosalRocheteau.OptimumQuantity.Protocols.nash_fr_pos
#print axioms NosalRocheteau.OptimumQuantity.Protocols.nash_fr_lt_qstar
#print axioms NosalRocheteau.OptimumQuantity.Protocols.nash_lt_fr
#print axioms NosalRocheteau.OptimumQuantity.Protocols.nash_welfare_lt_fr
#print axioms NosalRocheteau.OptimumQuantity.Protocols.nash_welfare_antitone
#print axioms NosalRocheteau.OptimumQuantity.Protocols.nash_fr_inefficient
#print axioms NosalRocheteau.OptimumQuantity.Protocols.nash_one_fr_iff
#print axioms NosalRocheteau.OptimumQuantity.Protocols.sqrtLinear_nash_fr
#print axioms NosalRocheteau.OptimumQuantity.Protocols.prop_buyer_surplus
#print axioms NosalRocheteau.OptimumQuantity.Protocols.prop_obj_622
#print axioms NosalRocheteau.OptimumQuantity.Protocols.prop_fr_isMaxOn_iff
#print axioms NosalRocheteau.OptimumQuantity.Protocols.prop_fr_demand_iff
#print axioms NosalRocheteau.OptimumQuantity.Protocols.prop_fr_traded
#print axioms NosalRocheteau.OptimumQuantity.Protocols.qProp_strictAntiOn_i
#print axioms NosalRocheteau.OptimumQuantity.Protocols.prop_tendsto
#print axioms NosalRocheteau.OptimumQuantity.Protocols.prop_welfare_lt_fr
#print axioms NosalRocheteau.OptimumQuantity.Protocols.walras_68
#print axioms NosalRocheteau.OptimumQuantity.Protocols.walras_ratio_68
#print axioms NosalRocheteau.OptimumQuantity.Protocols.walras_fr_iff
#print axioms NosalRocheteau.OptimumQuantity.Protocols.posting_68
#print axioms NosalRocheteau.OptimumQuantity.Protocols.posting_eq_68
#print axioms NosalRocheteau.OptimumQuantity.Protocols.posting_fr_iff
#print axioms NosalRocheteau.OptimumQuantity.Necessity.uinv
#print axioms NosalRocheteau.OptimumQuantity.Necessity.mq
#print axioms NosalRocheteau.OptimumQuantity.Necessity.md
#print axioms NosalRocheteau.OptimumQuantity.Necessity.uinv_mem
#print axioms NosalRocheteau.OptimumQuantity.Necessity.u_uinv
#print axioms NosalRocheteau.OptimumQuantity.Necessity.c_qstar_lt_u
#print axioms NosalRocheteau.OptimumQuantity.Necessity.mech_of_le
#print axioms NosalRocheteau.OptimumQuantity.Necessity.mech_of_lt
#print axioms NosalRocheteau.OptimumQuantity.Necessity.mech
#print axioms NosalRocheteau.OptimumQuantity.Necessity.mech_ir
#print axioms NosalRocheteau.OptimumQuantity.Necessity.mech_Sb
#print axioms NosalRocheteau.OptimumQuantity.Necessity.mech_seller
#print axioms NosalRocheteau.OptimumQuantity.Necessity.MechFeasible
#print axioms NosalRocheteau.OptimumQuantity.Necessity.PairwiseEfficient
#print axioms NosalRocheteau.OptimumQuantity.Necessity.mech_pairwiseEfficient
#print axioms NosalRocheteau.OptimumQuantity.Necessity.obj623
#print axioms NosalRocheteau.OptimumQuantity.Necessity.delta
#print axioms NosalRocheteau.OptimumQuantity.Necessity.demandObj_mech
#print axioms NosalRocheteau.OptimumQuantity.Necessity.obj623_of_lt
#print axioms NosalRocheteau.OptimumQuantity.Necessity.obj623_of_le
#print axioms NosalRocheteau.OptimumQuantity.Necessity.isMaxOn_623_iff
#print axioms NosalRocheteau.OptimumQuantity.Necessity.isMaxOn_623_zero_iff
#print axioms NosalRocheteau.OptimumQuantity.Necessity.exists_monetary_iff
#print axioms NosalRocheteau.OptimumQuantity.Necessity.superneutral
#print axioms NosalRocheteau.OptimumQuantity.Necessity.delta_nonneg_iff
#print axioms NosalRocheteau.OptimumQuantity.Necessity.gammaBar
#print axioms NosalRocheteau.OptimumQuantity.Necessity.gammaBar_eq
#print axioms NosalRocheteau.OptimumQuantity.Necessity.delta_nonneg_iff_624
#print axioms NosalRocheteau.OptimumQuantity.Necessity.exists_monetary_gamma_iff
#print axioms NosalRocheteau.OptimumQuantity.Necessity.superneutral_gamma
#print axioms NosalRocheteau.OptimumQuantity.Necessity.gammaBar_ge_one_iff_625
#print axioms NosalRocheteau.OptimumQuantity.Necessity.price_stability_625
#print axioms NosalRocheteau.OptimumQuantity.Necessity.tioli_price_stability_lt
#print axioms NosalRocheteau.OptimumQuantity.Necessity.sqrtLinear_gammaBar
#print axioms NosalRocheteau.OptimumQuantity.Necessity.sqrtLinear_625
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.contValue
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.PaysTax
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.netSurplus
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.paysTax_iff
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.contValue_eq
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.isMaxOn_contValue_iff
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.paysTax_iff_627
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.eqmSlack
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.eqmSlack_eq
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.eqmSlack_indep
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.eqm_627_iff_628
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.qOf
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.IncentiveFeasible
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.friedmanRule_feasible_iff
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.cond629_iff_gammabar
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.cond629_iff_r_le
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.demandValue_pos
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.demandValue_pos_q
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.feasible_one_strict
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.exists_gamma_low
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.sqrtLinear_friedmanRule_feasible_iff
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.sqrtLinear_feasible_iff
#print axioms NosalRocheteau.OptimumQuantity.Feasibility.sqrtLinear_cond629_fails
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.nOf
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.wb_eq_ws_iff_634
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.indiff_iff_635
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.nOf_strictAnti
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.nOf_zero
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.IsEqm
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.isMaxOn_fr_iff
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.isEqm_unique_fr
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.foc_fr
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.focFn
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.welfare
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.hasDerivAt_n_path
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.deriv_eq_of_foc_zero
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.hasDerivAt_q_637
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.hasDerivAt_n_638
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.hasDerivAt_W_641
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.hasDerivAt_n_eff
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.dn_di_neg
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.hasDerivAt_W_eff
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.deviation_optimal_iff
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.eventually_gt_of_hasDerivAt_pos
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.eventually_W_gt_of_half_lt
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.hasDerivAt_matching
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.matching_elasticity
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.matching_elasticity_n
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.hosios_iff_half
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.cond639_iff_half
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.matches_le
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.matches_eq_iff
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.matches_strictMonoOn
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.nOf_prop
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.nOf_prop_lt
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.prop_fr_isEqm
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.prop_fr_optimal
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.prop_deviation_optimal
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.toy_deriv_u
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.toy_deriv_z
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.toy_prop_deviation
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.pathA
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.pathB
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.pathC
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.pathS
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.qPath
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.pathS_zero
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.pathS_differentiableAt
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.pathS_quad
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.sqrtLinear_hasDerivAt_u
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.sqrtLinear_hasDerivAt_z
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.sqrtLinear_hasDerivAt_du
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.sqrtLinear_hasDerivAt_dz
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.sqrtLinear_prop_path
#print axioms NosalRocheteau.OptimumQuantity.TradingFrictions.sqrtLinear_prop_deviation
#print axioms NosalRocheteau.OptimumQuantity.Distribution.obj_642_eq_643
#print axioms NosalRocheteau.OptimumQuantity.Distribution.qPr
#print axioms NosalRocheteau.OptimumQuantity.Distribution.kappa
#print axioms NosalRocheteau.OptimumQuantity.Distribution.qUn
#print axioms NosalRocheteau.OptimumQuantity.Distribution.welfare
#print axioms NosalRocheteau.OptimumQuantity.Distribution.qPr_one
#print axioms NosalRocheteau.OptimumQuantity.Distribution.qPr_of_gt
#print axioms NosalRocheteau.OptimumQuantity.Distribution.foc_644
#print axioms NosalRocheteau.OptimumQuantity.Distribution.isMaxOn_643_iff
#print axioms NosalRocheteau.OptimumQuantity.Distribution.isMaxOn_643_one
#print axioms NosalRocheteau.OptimumQuantity.Distribution.qPr_mem
#print axioms NosalRocheteau.OptimumQuantity.Distribution.qPr_strictAntiOn
#print axioms NosalRocheteau.OptimumQuantity.Distribution.qPr_mem_Icc
#print axioms NosalRocheteau.OptimumQuantity.Distribution.transfer_645
#print axioms NosalRocheteau.OptimumQuantity.Distribution.m_647
#print axioms NosalRocheteau.OptimumQuantity.Distribution.tau_648
#print axioms NosalRocheteau.OptimumQuantity.Distribution.kappa_mem
#print axioms NosalRocheteau.OptimumQuantity.Distribution.tau_lt_m
#print axioms NosalRocheteau.OptimumQuantity.Distribution.c_qUn_eq_of_prices
#print axioms NosalRocheteau.OptimumQuantity.Distribution.c_qUn_649
#print axioms NosalRocheteau.OptimumQuantity.Distribution.tq_unproductive
#print axioms NosalRocheteau.OptimumQuantity.Distribution.qUn_lt_qPr
#print axioms NosalRocheteau.OptimumQuantity.Distribution.dispersion_eq
#print axioms NosalRocheteau.OptimumQuantity.Distribution.dispersion_strictAntiOn
#print axioms NosalRocheteau.OptimumQuantity.Distribution.qUn_one
#print axioms NosalRocheteau.OptimumQuantity.Distribution.welfare_one
#print axioms NosalRocheteau.OptimumQuantity.Distribution.productive_loss
#print axioms NosalRocheteau.OptimumQuantity.Distribution.tendsto_sub_one
#print axioms NosalRocheteau.OptimumQuantity.Distribution.tendsto_c_qPr
#print axioms NosalRocheteau.OptimumQuantity.Distribution.tendsto_y_quot
#print axioms NosalRocheteau.OptimumQuantity.Distribution.tendsto_y
#print axioms NosalRocheteau.OptimumQuantity.Distribution.tendsto_unproductive_quot
#print axioms NosalRocheteau.OptimumQuantity.Distribution.tendsto_welfare_quot
#print axioms NosalRocheteau.OptimumQuantity.Distribution.welfare_rises
#print axioms NosalRocheteau.OptimumQuantity.Distribution.not_hasDerivWithinAt_of_quot
#print axioms NosalRocheteau.OptimumQuantity.Distribution.not_hasDerivWithinAt_welfare
#print axioms NosalRocheteau.OptimumQuantity.Distribution.tendsto_qUn_quot
#print axioms NosalRocheteau.OptimumQuantity.Distribution.not_hasDerivWithinAt_qUn
#print axioms NosalRocheteau.OptimumQuantity.Distribution.powerPrefs_deriv_c_zero
#print axioms NosalRocheteau.OptimumQuantity.Distribution.printed_dqtilde_false
#print axioms NosalRocheteau.OptimumQuantity.Distribution.sqrtLinear_welfare_rises
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.area_eq_of_concave
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.iInv
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.iInv_zD
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.tioli_value_concaveOn
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.hasDerivAt_tioli_value
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.area_tioli_le
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.area_tioli
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.area_tioli_qD
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.area_q
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.area_tioli_eq_q
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.hasDerivAt_value_general
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.area_general
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.hasDerivAt_zP
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.deriv_zP_pos
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.qP_pos
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.hasDerivAt_value_prop
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.value_prop_concaveOn
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.area_prop_general
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.area_prop
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.hasDerivAt_social_prop
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.private_eq_theta_social
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.surplus_cinv_strictMonoOn
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.printed_area_lower_limit_false
#print axioms NosalRocheteau.OptimumQuantity.WelfareCost.sqrtLinear_printed_area_false
