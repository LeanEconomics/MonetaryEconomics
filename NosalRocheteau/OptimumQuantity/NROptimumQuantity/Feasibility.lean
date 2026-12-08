/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.MoneyDemand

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
