/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.MoneyDemand
import NREnvironment.Env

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
