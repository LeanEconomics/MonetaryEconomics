/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBOptimalPolicy.ExogRate

/-!
# Optimal policy with endogenous transfers: the separation principle

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 8, "Optimal Policy with Endogenous Transfers:
Separation Principles", pp. 17–19. With both the interest rate and transfers chosen under
discretion, the Euler equation does not bind (the rate implements any consumption level) and
transfers set inequality freely: two instruments for two targets (Tinbergen).

## Main results

* `sep_period_iff` (necessary and sufficient): the period problem is solved iff `γ = 0`
  (perfect insurance) and `κπ + α_y c = 0` (the RANK targeting rule); `sep_iff_foc`: the
  discretionary equilibrium is the Phillips curve, the Euler equation and these two rules;
  `sep_transfer_rule`: `γ = 0` iff `c + z/(χ-1) f = 0` (p. 18).
* `sep_solution` (**existence and uniqueness**): with a bounded AR(1) cost-push shock the
  unique bounded solution is the RANK one, `c = -θ/(θκ + 1 - βp) u`, `π = u/(θκ + 1 - βp)`,
  and `f = (χ-1)/z · θ/(θκ + 1 - βp) u` (p. 18).
* `sep_rate`: given perfect insurance, the Euler equation holds iff
  `i_t = E_t π_{t+1} + σ⁻¹(E_t c_{t+1} - c_t) = E_t π_{t+1} + σ⁻¹ z/(χ-1)(f_t - E_t f_{t+1})`:
  the RANK instrument rule, free of distributional terms; `sep_rate_ar1`: it equals
  `(p + σ⁻¹θ(1-p))/(θκ + 1 - βp) u` (p. 18).
* `sep_transfer_sign`: for `χ > 1` a positive cost-push shock calls for a positive transfer to the
  hand-to-mouth (p. 18).
-/

namespace Bilbiie.OptimalPolicy

open Gali.DiscretionCommitment Gali.DiscretionCommitment.LossAndCostPush
  Gali.DiscretionCommitment.Discretion Bilbiie.TANK

/-- Bilbiie, Ch 8, pp. 17–18 (**the period problem with two instruments**, necessary and
sufficient): with `A, B > 0` and `z ≠ 0`, `(π, c, f)` minimises
`π² + A c² + B((1-χ)/(1-λ)c - z/(1-λ)f)²` over the Phillips-curve line `π = κc + υ` (with `f`
free) iff it is on the line, `γ = 0` and `κπ + A c = 0`. -/
theorem sep_period_iff {A B κ υ lam χ z infl c f : ℝ} (hA : 0 < A) (hB : 0 < B) (hz : z ≠ 0)
    (hl1 : 1 - lam ≠ 0) :
    (infl = κ * c + υ ∧ ∀ infl' c' f', infl' = κ * c' + υ →
        fiscalLoss A B lam χ z infl c f ≤ fiscalLoss A B lam χ z infl' c' f') ↔
      (infl = κ * c + υ ∧ (1 - χ) / (1 - lam) * c - z / (1 - lam) * f = 0 ∧
        κ * infl + A * c = 0) := by
  have hγ0 : ∀ c', (1 - χ) / (1 - lam) * c' - z / (1 - lam) * ((1 - χ) * c' / z) = 0 := by
    intro c'; field_simp; ring
  have hL0 : ∀ p' c', fiscalLoss A B lam χ z p' c' ((1 - χ) * c' / z) = p' ^ 2 + A * c' ^ 2 := by
    intro p' c'; unfold fiscalLoss; rw [hγ0]; ring
  have hge : ∀ p' c' f', p' ^ 2 + A * c' ^ 2 ≤ fiscalLoss A B lam χ z p' c' f' := by
    intro p' c' f'; unfold fiscalLoss
    have := mul_nonneg hB.le (sq_nonneg ((1 - χ) / (1 - lam) * c' - z / (1 - lam) * f'))
    linarith
  have hgal := @period_problem_iff κ A υ infl c hA
  constructor
  · rintro ⟨hp, hmin⟩
    have hγ : (1 - χ) / (1 - lam) * c - z / (1 - lam) * f = 0 := by
      have h1 := hmin infl c ((1 - χ) * c / z) hp
      rw [hL0] at h1
      unfold fiscalLoss at h1
      have h2 : B * ((1 - χ) / (1 - lam) * c - z / (1 - lam) * f) ^ 2 ≤ 0 := by linarith
      have h3 : ((1 - χ) / (1 - lam) * c - z / (1 - lam) * f) ^ 2 ≤ 0 := by
        by_contra hc
        have := mul_pos hB (lt_of_not_ge hc)
        linarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h3 (sq_nonneg _))
    have hg := (hgal.mp ⟨hp, fun p' c' hp' => by
      have h1 := hmin p' c' ((1 - χ) * c' / z) hp'
      rw [hL0] at h1
      unfold fiscalLoss at h1
      rw [hγ] at h1
      linarith⟩).2
    refine ⟨hp, hγ, ?_⟩
    field_simp at hg
    linarith
  · rintro ⟨hp, hγ, hf⟩
    have hg := (hgal.mpr ⟨hp, by field_simp; linarith⟩).2
    refine ⟨hp, fun p' c' f' hp' => ?_⟩
    calc fiscalLoss A B lam χ z infl c f = infl ^ 2 + A * c ^ 2 := by
          unfold fiscalLoss; rw [hγ]; ring
      _ ≤ p' ^ 2 + A * c' ^ 2 := hg p' c' hp'
      _ ≤ _ := hge p' c' f'

/-- Bilbiie, Ch 8, p. 18 (the targeting rule for transfers): `γ = 0` iff `c + z/(χ-1) f = 0`
(`χ ≠ 1`, `λ ≠ 1`). -/
theorem sep_transfer_rule {lam χ z c f : ℝ} (hlam : lam ≠ 1) (hχ : χ ≠ 1) :
    (1 - χ) / (1 - lam) * c - z / (1 - lam) * f = 0 ↔ c + z / (χ - 1) * f = 0 := by
  rw [tr_perfect_insurance hlam hχ]
  constructor <;> intro h <;> linarith

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 8, pp. 17–18: a **joint discretionary equilibrium**: the Phillips curve and the
aggregate Euler equation (with rate `i` and transfers `f`) hold and, at each date and state,
`(π, c, f)` minimises the loss over the Phillips-curve line, `c` and `f` being free because the
rate is (taking expectations as given). -/
def JointDiscretionEq (β κ A B σ lam χ z : ℝ) (u i c infl f : ℕ → Ω → ℝ) : Prop :=
  NKPC 𝔼 β κ c u infl ∧
  (∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • (i t - 𝔼.E t (infl (t + 1))) +
    (lam * z / (1 - lam * χ)) • (f t - 𝔼.E t (f (t + 1)))) ∧
  ∀ t ω, ∀ infl' c' f' : ℝ, infl' = κ * c' + (β * 𝔼.E t (infl (t + 1)) ω + u t ω) →
    fiscalLoss A B lam χ z (infl t ω) (c t ω) (f t ω) ≤ fiscalLoss A B lam χ z infl' c' f'

/-- Bilbiie, Ch 8, p. 18 (**the separation principle**, necessary and sufficient): a joint
discretionary equilibrium is exactly the Phillips curve, the Euler equation, perfect insurance
`γ_t = 0` and the RANK targeting rule `κπ_t + A c_t = 0` at every date. -/
theorem sep_iff_foc {β κ A B σ lam χ z : ℝ} (hA : 0 < A) (hB : 0 < B) (hz : z ≠ 0)
    (hl1 : 1 - lam ≠ 0) {u i c infl f : ℕ → Ω → ℝ} :
    JointDiscretionEq 𝔼 β κ A B σ lam χ z u i c infl f ↔
      NKPC 𝔼 β κ c u infl ∧
      (∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • (i t - 𝔼.E t (infl (t + 1))) +
        (lam * z / (1 - lam * χ)) • (f t - 𝔼.E t (f (t + 1)))) ∧
      (∀ t, ((1 - χ) / (1 - lam)) • c t - (z / (1 - lam)) • f t = 0) ∧
      ∀ t, κ • infl t + A • c t = 0 := by
  have hpt : ∀ (hn : NKPC 𝔼 β κ c u infl) t ω,
      infl t ω = κ * c t ω + (β * 𝔼.E t (infl (t + 1)) ω + u t ω) := fun hn t ω => by
    have := congrFun (hn t) ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  constructor
  · rintro ⟨hn, he, hmin⟩
    have h := fun t ω => (sep_period_iff hA hB hz hl1).mp ⟨hpt hn t ω, hmin t ω⟩
    refine ⟨hn, he, fun t => funext fun ω => ?_, fun t => funext fun ω => ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact (h t ω).2.1
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact (h t ω).2.2
  · rintro ⟨hn, he, hγ, hf⟩
    refine ⟨hn, he, fun t ω => ((sep_period_iff hA hB hz hl1).mpr ⟨hpt hn t ω, ?_, ?_⟩).2⟩
    · have := congrFun (hγ t) ω
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
    · have := congrFun (hf t) ω
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this

/-- Bilbiie, Ch 8, p. 18: with `κ = θ A`, Galí's discretionary coefficients at the RANK weight
`A` are `Ψ_π = 1/(θκ + 1 - βp)` and `Ψ_x = -θ/(θκ + 1 - βp)`. -/
theorem sep_psi_eq {β κ A θ p : ℝ} (hA : 0 < A) (hκ : κ = θ * A) (hβp : β * p < 1)
    (hθκ : 0 ≤ θ * κ) :
    psiPi β κ A p = 1 / (θ * κ + 1 - β * p) ∧ psiX β κ A p = -(θ / (θ * κ + 1 - β * p)) := by
  have hD : 0 < θ * κ + 1 - β * p := by linarith
  unfold psiPi psiX
  rw [hκ] at hD ⊢
  constructor
  · field_simp; ring
  · field_simp; ring

/-- Bilbiie, Ch 8, p. 18 (**the equilibrium is the RANK one**, existence and uniqueness): with
`A > 0`, `κ = θA`, `θκ ≥ 0`, `0 ≤ β < 1`, a bounded AR(1) cost-push shock (`p < 1`) and bounded
`(c, π)`, the Phillips curve and `κπ + A c = 0` hold iff `c = -θ/(θκ + 1 - βp) u` and
`π = u/(θκ + 1 - βp)`. -/
theorem sep_solution {β κ A θ p : ℝ} (hA : 0 < A) (hκ : κ = θ * A) (hθκ : 0 ≤ θ * κ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hp1 : p < 1) {u c infl : ℕ → Ω → ℝ} (hu : 𝔼.IsAR1 p u)
    (hub : BoundedProc u) (hcb : BoundedProc c) (hpb : BoundedProc infl) :
    (NKPC 𝔼 β κ c u infl ∧ ∀ t, κ • infl t + A • c t = 0) ↔
      c = (fun t => (-(θ / (θ * κ + 1 - β * p))) • u t) ∧
        infl = (fun t => (1 / (θ * κ + 1 - β * p)) • u t) := by
  have hβp : β * p < 1 := by nlinarith
  obtain ⟨e1, e2⟩ := sep_psi_eq hA hκ hβp hθκ
  have hT : (∀ t, κ • infl t + A • c t = 0) ↔ TargetingRule κ A c infl := by
    refine forall_congr' fun t => ?_
    rw [funext_iff, funext_iff]
    refine forall_congr' fun ω => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    constructor
    · intro h; field_simp; linarith
    · intro h; field_simp at h; linarith
  rw [hT, ← discretionEq_iff 𝔼 hA, discretionEq_iff_msv 𝔼 hA hβ0 hβ1 hp1 hu hub hcb hpb, e1, e2]
  exact and_comm

/-- Bilbiie, Ch 8, p. 18: with perfect insurance (`γ = 0`, so `z f = (1-χ) c`), optimal
transfers are `f = (χ-1)/z · θ/(θκ + 1 - βp) u` when `c = -θ/(θκ + 1 - βp) u` (`z ≠ 0`). -/
theorem sep_transfers {θ κ β p χ z c f u : ℝ} (hz : z ≠ 0) (hγ : z * f = (1 - χ) * c)
    (hc : c = -(θ / (θ * κ + 1 - β * p)) * u) :
    f = (χ - 1) / z * (θ / (θ * κ + 1 - β * p)) * u := by
  have hf : f = (1 - χ) * c / z := by field_simp; linarith
  rw [hf, hc]
  field_simp
  ring

/-- Bilbiie, Ch 8, p. 18 ("when `χ > 1` … it is optimal to introduce a positive transfer"): for
`χ > 1`, `z, θ > 0`, `θκ + 1 - βp > 0`, a positive cost-push shock calls for `f > 0`. -/
theorem sep_transfer_sign {θ κ β p χ z u : ℝ} (hχ : 1 < χ) (hz : 0 < z) (hθ : 0 < θ)
    (hD : 0 < θ * κ + 1 - β * p) (hu : 0 < u) :
    0 < (χ - 1) / z * (θ / (θ * κ + 1 - β * p)) * u := by
  have : 0 < χ - 1 := by linarith
  positivity

/-- Bilbiie, Ch 8, p. 18 (**the instrument rule is the RANK one**): under perfect insurance
`z f_t = (1-χ) c_t` at every date, the aggregate Euler equation holds iff
`i_t = E_t π_{t+1} + σ⁻¹(E_t c_{t+1} - c_t)`, which also equals
`E_t π_{t+1} + σ⁻¹ z/(χ-1)(f_t - E_t f_{t+1})` (`σ ≠ 0`, `λ ≠ 1`, `λχ ≠ 1`, `χ ≠ 1`). -/
theorem sep_rate {σ lam χ z : ℝ} (hσ : σ ≠ 0) (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0)
    (hχ : χ ≠ 1) {i c infl f : ℕ → Ω → ℝ} (hγ : ∀ t, z • f t = (1 - χ) • c t) :
    ((∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • (i t - 𝔼.E t (infl (t + 1))) +
        (lam * z / (1 - lam * χ)) • (f t - 𝔼.E t (f (t + 1)))) ↔
      ∀ t, i t = 𝔼.E t (infl (t + 1)) + σ⁻¹ • (𝔼.E t (c (t + 1)) - c t)) ∧
    ∀ t, σ⁻¹ • (𝔼.E t (c (t + 1)) - c t) = (σ⁻¹ * (z / (χ - 1))) • (f t - 𝔼.E t (f (t + 1))) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have h2 : χ - 1 ≠ 0 := sub_ne_zero.mpr hχ
  have hfE : ∀ t, z • 𝔼.E t (f (t + 1)) = (1 - χ) • 𝔼.E t (c (t + 1)) := by
    intro t; rw [← map_smul, hγ (t + 1), map_smul]
  have hinv : (1 - lam * χ) * (1 - lam * χ)⁻¹ = 1 := mul_inv_cancel₀ hlc
  have hs : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ
  have h2inv : (χ - 1) * (χ - 1)⁻¹ = 1 := mul_inv_cancel₀ h2
  refine ⟨forall_congr' fun t => ?_, fun t => ?_⟩
  · rw [funext_iff, funext_iff]
    refine forall_congr' fun ω => ?_
    have a := congrFun (hγ t) ω
    have b := congrFun (hfE t) ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eulerCoef] at a b ⊢
    set C := c t ω
    set EC := 𝔼.E t (c (t + 1)) ω
    set EP := 𝔼.E t (infl (t + 1)) ω
    set F := f t ω
    set EF := 𝔼.E t (f (t + 1)) ω
    set I := i t ω
    constructor
    · intro e
      have h3 : (1 - lam) * (σ * (I - EP) - (EC - C)) = 0 := by
        linear_combination (1 - lam * χ) * e + lam * a - lam * b -
          (σ * (1 - lam) * (I - EP) - lam * z * (F - EF)) * hinv
      have h4 : σ * (I - EP) - (EC - C) = 0 := (mul_eq_zero.mp h3).resolve_left h1
      have h5 : I = EP + σ⁻¹ * (σ * (I - EP)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hσ, one_mul]; ring
      rw [h5]
      linear_combination σ⁻¹ * h4
    · intro e
      linear_combination σ * (1 - lam) / (1 - lam * χ) * e +
        (1 - lam) / (1 - lam * χ) * (EC - C) * hs - lam / (1 - lam * χ) * a +
        lam / (1 - lam * χ) * b - (C - EC) * hinv
  · funext ω
    have a := congrFun (hγ t) ω
    have b := congrFun (hfE t) ω
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at a b ⊢
    linear_combination (-(σ⁻¹ * (𝔼.E t (c (t + 1)) ω - c t ω))) * h2inv -
      σ⁻¹ * (χ - 1)⁻¹ * a + σ⁻¹ * (χ - 1)⁻¹ * b

/-- Bilbiie, Ch 8, p. 18: with `c = c_u u`, `π = π_u u` and `u` AR(1) of persistence `p`, the
instrument `i_t = E_t π_{t+1} + σ⁻¹(E_t c_{t+1} - c_t)` equals `(p π_u + σ⁻¹(p - 1)c_u) u_t`;
with the coefficients of `sep_solution` this is `(p + σ⁻¹θ(1-p))/(θκ + 1 - βp) u_t`. -/
theorem sep_rate_ar1 {σ θ κ β p : ℝ} {u : ℕ → Ω → ℝ} (hu : 𝔼.IsAR1 p u) (t : ℕ) :
    𝔼.E t ((fun t => (1 / (θ * κ + 1 - β * p)) • u t) (t + 1)) +
        σ⁻¹ • (𝔼.E t ((fun t => (-(θ / (θ * κ + 1 - β * p))) • u t) (t + 1)) -
          (-(θ / (θ * κ + 1 - β * p))) • u t) =
      ((p + σ⁻¹ * θ * (1 - p)) / (θ * κ + 1 - β * p)) • u t := by
  simp only [map_smul, hu.2 t, smul_smul, ← sub_smul, ← add_smul]
  congr 1
  ring

end Bilbiie.OptimalPolicy
