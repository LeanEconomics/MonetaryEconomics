/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FiscalConstraints.TidyR8OUDebtExplosive
import FiscalConstraints.TidyR9OURgEqualAS
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# With `r > g`: the discounted debt limit `L` and the exact probability of explosion

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 6, §6.4.1, p. 197 ("So at some
point the future debt-to-GDP ratio following (6.5) will eventually exceed any bound"), with the
debt equation (6.4)–(6.5), p. 196, `ḃ = ab − s`, `a = r − g > 0`, and the OU surplus
`ds = −η(s − s̄)dt + σ dW`.

TidyR8OUDebtExplosive shows that for `r > g` debt stays bounded with probability at least `1/2`
for a large mean surplus. This module computes the probability exactly, for every parameter.
Debt is `b_t = e^{at}(b_0 − ∫_0^t e^{−au}s_u du)`, so `e^{−at}b_t` converges almost surely to
`L = b_0 − ∫_0^∞ e^{−au}s_u du` (`debtLimit`; the discounted surplus integral converges
absolutely a.s. because `E∫_0^∞ e^{−au}|σY_u|du < ∞`,
`TidyR8OUDebtExplosive.lintegral_ouNoiseTail_le`). On `{L > 0}` debt tends to `+∞`, on
`{L < 0}` to `−∞`, and `L` is Gaussian, so `{L = 0}` is null.

## Main results (`a > 0`, `η > 0`, `σ ≠ 0` where stated, any `s̄`, `s_0`, `b_0`)

* `exp_mul_debtG`: the scaled Wiener kernel of debt, `e^{−at}G_t(r) = scaledG a η t r
  = (e^{−ar} − e^{−(a+η)t}e^{ηr})/(a + η)`.
* **`tendsto_exp_mul_ouDebtProc`**: `e^{−at}b_t → L` almost surely.
* **`debtLimit_hasLaw`**: `L ~ N(m, v)` with `m = b_0 − s̄/a − (s_0 − s̄)/(a + η)` (`limMean`)
  and `v = σ²/(2a(a + η)²)` (`limVar`); `prob_debtLimit_eq_zero`: `P(L = 0) = 0`.
* **`ae_tendsto_atTop_or_atBot`**: almost surely `b_t → +∞` or `b_t → −∞`.
* **`prob_not_bddAbove_eq`**: `P(sup_{t ≥ 0} b_t = ∞) = P(L > 0) = Φ(m/√v)`, with
  `Φ(z) = N(0,1)(−∞, z]` and `√v = |σ|/((a + η)√(2a))` (`sqrt_limVar`,
  `prob_not_bddAbove_eq_explicit`); **`prob_not_bddBelow_eq`**:
  `P(inf_{t ≥ 0} b_t = −∞) = P(L < 0) = Φ(−m/√v)`.
* **`prob_not_bddAbove_pos_lt_one`**: `0 < P(sup b = ∞) < 1`: for `r > g` the book's
  "eventually exceed any bound" is neither almost sure nor null.
* Non-vacuity on bmPath: `bmPath_prob_not_bddAbove`, `bmPath_prob_not_bddAbove_pos_lt_one`.
-/

namespace Cochrane.FiscalConstraints.TidyR9OUDebtLimit

open Real MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.FiscalConstraints.TidyR7OUPath Cochrane.FiscalConstraints.TidyR7OrnsteinUhlenbeck
open Cochrane.FiscalConstraints.TidyR7BrownianTools Cochrane.FiscalConstraints.LinearODE
open Cochrane.FiscalConstraints.TidyR8OUDebtExplosive Cochrane.FiscalConstraints.TidyR8OUDebtRgEqual
open Cochrane.FiscalConstraints.TidyR9OURgEqualAS
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Deterministic algebra -/

/-- Cochrane (2023), (6.5), p. 197: the mean `b_0 − s̄/a − (s_0 − s̄)/(a + η)` of the discounted
debt limit `L`. -/
noncomputable def limMean (a η sbar s0 b0 : ℝ) : ℝ := b0 - (sbar / a + (s0 - sbar) / (a + η))

/-- Cochrane (2023), (6.5), p. 197: the variance `σ²/(2a(a + η)²)` of the discounted debt limit
`L`. -/
noncomputable def limVar (a η σ : ℝ) : ℝ≥0 := (σ ^ 2 / (2 * a * (a + η) ^ 2)).toNNReal

/-- Cochrane (2023), (6.5), p. 197: the scaled Wiener kernel of debt,
`(e^{−ar} − e^{−(a+η)t}e^{ηr})/(a + η)`. -/
noncomputable def scaledG (a η t r : ℝ) : ℝ :=
  (exp (-a * r) - exp (-(a + η) * t) * exp (η * r)) / (a + η)

/-- Cochrane (2023), (6.5), p. 197: the variance of `L` is positive when `a > 0`, `η > 0`,
`σ ≠ 0`. -/
theorem limVar_ne_zero {a η σ : ℝ} (ha : 0 < a) (hη : 0 < η) (hσ : σ ≠ 0) :
    limVar a η σ ≠ 0 := by
  have h1 : 0 < σ ^ 2 := pow_pos (abs_pos.2 hσ) 2 |>.trans_eq (sq_abs σ)
  have : 0 < σ ^ 2 / (2 * a * (a + η) ^ 2) := div_pos h1 (by positivity)
  exact (Real.toNNReal_pos.2 this).ne'

/-- Cochrane (2023), (6.5), p. 197: `√v = |σ|/((a + η)√(2a))`. -/
theorem sqrt_limVar {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (σ : ℝ) :
    √(limVar a η σ : ℝ) = |σ| / ((a + η) * √(2 * a)) := by
  rw [limVar, Real.coe_toNNReal _ (div_nonneg (sq_nonneg σ) (by positivity)),
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq_eq_abs, Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq (by linarith : 0 ≤ a + η), mul_comm (√(2 * a))]

/-- Cochrane (2023), (6.5), p. 196: discounting the variation-of-constants solution,
`e^{−at}b_t = b_0 − ∫_0^t e^{−au}s_u du`. -/
theorem exp_mul_vocFrom (a : ℝ) (f : ℝ → ℝ) (b0 t : ℝ) :
    exp (-a * t) * vocFrom a f 0 b0 t = b0 - ∫ u in (0 : ℝ)..t, exp (-a * u) * f u := by
  have he : exp (-a * t) * exp (a * t) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  simp only [vocFrom, mul_zero, exp_zero, one_mul]
  rw [← mul_assoc, he, one_mul]

/-- Cochrane (2023), p. 197: the discounted mean surplus,
`e^{−au}(s̄ + e^{−ηu}(s_0 − s̄)) = s̄e^{−au} + (s_0 − s̄)e^{−(a+η)u}`. -/
theorem exp_mul_ouMean (a η sbar s0 u : ℝ) :
    exp (-a * u) * ouMean η sbar s0 u = sbar * exp (-a * u) + (s0 - sbar) * exp (-(a + η) * u) := by
  have : exp (-(a + η) * u) = exp (-a * u) * exp (-η * u) := by rw [← exp_add]; ring_nf
  rw [this, ouMean]
  ring

/-- Cochrane (2023), (6.5), p. 197: `∫_0^t e^{−au}·mean_u du = s̄F_a(t) + (s_0 − s̄)F_{a+η}(t)`. -/
theorem integral_exp_mul_ouMean (a η sbar s0 t : ℝ) :
    ∫ u in (0 : ℝ)..t, exp (-a * u) * ouMean η sbar s0 u
      = sbar * debtF a t + (s0 - sbar) * debtF (a + η) t := by
  simp_rw [exp_mul_ouMean]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun u => sbar * exp (-a * u)).intervalIntegrable 0 t)
    ((by fun_prop : Continuous fun u => (s0 - sbar) * exp (-(a + η) * u)).intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

/-- Cochrane (2023), (6.5), p. 197: `F_c(t) = ∫_0^t e^{−cu}du → 1/c` for `c > 0`. -/
theorem tendsto_debtF {c : ℝ} (hc : 0 < c) : Tendsto (debtF c) atTop (𝓝 (1 / c)) := by
  have h : Tendsto (fun t => exp (-c * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have h2 := (h.const_sub 1).div_const c
  rw [sub_zero] at h2
  exact h2.congr fun t => (debtF_eq hc.ne' t).symm

/-- Cochrane (2023), (6.5), p. 197: the discounted mean of debt converges,
`e^{−at}·debtMean_t → b_0 − s̄/a − (s_0 − s̄)/(a + η)` (`a > 0`, `η > 0`). -/
theorem tendsto_exp_mul_debtMean {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (sbar s0 b0 : ℝ) :
    Tendsto (fun t => exp (-a * t) * debtMean a η sbar s0 b0 t) atTop
      (𝓝 (limMean a η sbar s0 b0)) := by
  have h := (((tendsto_debtF ha).const_mul sbar).add
    ((tendsto_debtF (by linarith : 0 < a + η)).const_mul (s0 - sbar))).const_sub b0
  have e : limMean a η sbar s0 b0 = b0 - (sbar * (1 / a) + (s0 - sbar) * (1 / (a + η))) := by
    simp only [limMean]
    ring
  rw [e]
  refine h.congr fun t => ?_
  rw [debtMean, exp_mul_vocFrom, integral_exp_mul_ouMean]

/-- **Cochrane (2023), (6.5), p. 197: the scaled Wiener kernel of debt.** For `a + η ≠ 0`,
`e^{−at}G_t(r) = (e^{−ar} − e^{−(a+η)t}e^{ηr})/(a + η)` (`TidyR7OUPath.debtG`). -/
theorem exp_mul_debtG {a η : ℝ} (hc : a + η ≠ 0) (t r : ℝ) :
    exp (-a * t) * debtG a η t r = scaledG a η t r := by
  have hd : ∀ u, HasDerivAt
      (fun u => exp (a * t) * (exp (-(a + η) * t) * exp (η * u) - exp (-a * u)) / (a + η))
      (debtKernel a η t u) u := by
    intro u
    have h := ((((hasDerivAt_expMul η u).const_mul (exp (-(a + η) * t))).sub
      (hasDerivAt_expMul (-a) u)).const_mul (exp (a * t))).div_const (a + η)
    refine h.congr_deriv ?_
    have key : exp (-(a + η) * u) * exp (η * u) = exp (-a * u) := by rw [← exp_add]; ring_nf
    simp only [debtKernel, debtF_eq hc]
    generalize exp (-(a + η) * u) = E1 at key ⊢
    generalize exp (η * u) = E2 at key ⊢
    generalize exp (-a * u) = E3 at key ⊢
    generalize exp (a * t) = Et
    generalize exp (-(a + η) * t) = Ec
    field_simp
    linear_combination (Et * η) * key
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((continuous_debtKernel a η t).intervalIntegrable t r)
  have k1 : exp (-(a + η) * t) * exp (η * t) = exp (-a * t) := by rw [← exp_add]; ring_nf
  have k2 : exp (-a * t) * exp (a * t) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  rw [debtG, hint, k1, sub_self, mul_zero, zero_div, sub_zero, scaledG]
  linear_combination ((exp (-a * r) - exp (-(a + η) * t) * exp (η * r)) / (a + η)) * k2

/-- Cochrane (2023), (6.5), p. 197: for `a + η > 0` and `r ≤ t`, `0 ≤ scaledG a η t r`. -/
theorem scaledG_nonneg {a η t r : ℝ} (hc : 0 < a + η) (hr : r ≤ t) : 0 ≤ scaledG a η t r := by
  have : exp (-(a + η) * t) * exp (η * r) ≤ exp (-a * r) := by
    rw [← exp_add]
    exact exp_le_exp.2 (by nlinarith)
  exact div_nonneg (by linarith) hc.le

/-- Cochrane (2023), (6.5), p. 197: `scaledG a η t r ≤ e^{−ar}/(a + η)` for `a + η > 0`. -/
theorem scaledG_le {a η : ℝ} (hc : 0 < a + η) (t r : ℝ) :
    scaledG a η t r ≤ exp (-a * r) / (a + η) := by
  have : 0 ≤ exp (-(a + η) * t) * exp (η * r) := by positivity
  exact div_le_div_of_nonneg_right (by linarith) hc.le

/-- Cochrane (2023), (6.5), p. 197: `n + 1 → ∞` along the natural numbers. -/
theorem tendsto_natCast_add_one : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- **Cochrane (2023), (6.5), p. 197: the scaled variance of debt converges.** For `a > 0`,
`η > 0`, `∫_0^{t} scaledG(t, r)² dr → 1/(2a(a + η)²)` along `t = n + 1` (dominated by
`e^{−2ar}/(a + η)²`). -/
theorem tendsto_integral_scaledG_sq {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    Tendsto (fun n : ℕ => ∫ r in (0 : ℝ)..((n : ℝ) + 1), scaledG a η ((n : ℝ) + 1) r ^ 2) atTop
      (𝓝 (1 / (2 * a * (a + η) ^ 2))) := by
  have hc : 0 < a + η := by linarith
  have e1 : ∀ n : ℕ, ∫ r in (0 : ℝ)..((n : ℝ) + 1), scaledG a η ((n : ℝ) + 1) r ^ 2
      = ∫ r in Set.Ioi 0, (Set.Iic ((n : ℝ) + 1)).indicator
          (fun r => scaledG a η ((n : ℝ) + 1) r ^ 2) r := by
    intro n
    rw [intervalIntegral.integral_of_le (by positivity), setIntegral_indicator measurableSet_Iic,
      Set.Ioi_inter_Iic]
  have e2 : ∫ r in Set.Ioi (0 : ℝ), exp (-(2 * a) * r) / (a + η) ^ 2
      = 1 / (2 * a * (a + η) ^ 2) := by
    rw [integral_div, integral_exp_mul_Ioi (by linarith : -(2 * a) < 0)]
    simp only [mul_zero, exp_zero]
    field_simp
  simp_rw [e1]
  rw [← e2]
  have hcont : ∀ t, Continuous fun r => scaledG a η t r ^ 2 := fun t => by
    unfold scaledG
    fun_prop
  refine tendsto_integral_of_dominated_convergence (fun r => exp (-(2 * a) * r) / (a + η) ^ 2)
    (fun n => ((hcont _).aestronglyMeasurable).indicator measurableSet_Iic)
    ((exp_neg_integrableOn_Ioi 0 (by positivity : 0 < 2 * a)).div_const _)
    (fun n => ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_) (ae_of_all _ fun r => ?_)
  · have hb : exp (-a * r) ^ 2 / (a + η) ^ 2 = exp (-(2 * a) * r) / (a + η) ^ 2 := by
      rw [sq (exp (-a * r)), ← exp_add]
      ring_nf
    rw [← hb]
    by_cases hrn : r ∈ Set.Iic ((n : ℝ) + 1)
    · rw [Set.indicator_of_mem hrn, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_pow]
      exact pow_le_pow_left₀ (scaledG_nonneg hc hrn) (scaledG_le hc _ r) 2
    · rw [Set.indicator_of_notMem hrn, norm_zero]
      positivity
  · have hE : Tendsto (fun n : ℕ => exp (-(a + η) * ((n : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_natCast_add_one.const_mul_atTop_of_neg (by linarith))
    have hG : Tendsto (fun n : ℕ => scaledG a η ((n : ℝ) + 1) r ^ 2) atTop
        (𝓝 (exp (-(2 * a) * r) / (a + η) ^ 2)) := by
      have h := (((hE.mul_const (exp (η * r))).const_sub (exp (-a * r))).div_const (a + η)).pow 2
      have hl : ((exp (-a * r) - 0 * exp (η * r)) / (a + η)) ^ 2
          = exp (-(2 * a) * r) / (a + η) ^ 2 := by
        rw [zero_mul, sub_zero, div_pow, sq (exp (-a * r)), ← exp_add]
        ring_nf
      rw [hl] at h
      exact h
    refine hG.congr' ?_
    filter_upwards [tendsto_natCast_add_one.eventually (eventually_ge_atTop r)] with n hn
    rw [Set.indicator_of_mem (Set.mem_Iic.2 hn)]

/-! ### Almost-sure convergence of the discounted debt -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Cochrane (2023), (6.5), p. 197: the discounted debt limit
`L = b_0 − ∫_0^∞ e^{−au}s_u du` (a Bochner integral over `(0, ∞)`; it is a genuine, absolutely
convergent integral almost surely by `integrableOn_exp_mul_ouProc` and
`ae_ouNoiseTail_lt_top`). -/
noncomputable def debtLimit (a η sbar s0 σ b0 : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  b0 - ∫ u in Set.Ioi 0, exp (-a * u) * ouProc η sbar s0 σ W u ω

/-- Cochrane (2023), (6.5), p. 197: the discounted debt limit is measurable. -/
theorem measurable_debtLimit (hW : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous fun t => W t ω)
    (a η sbar s0 σ b0 : ℝ) : Measurable (debtLimit a η sbar s0 σ b0 W) := by
  have hj : Measurable fun p : Ω × ℝ => exp (-a * p.2) * ouProc η sbar s0 σ W p.2 p.1 := by
    have h1 := measurable_ouNoise_uncurry hW hcont η
    have h2 : Measurable fun p : Ω × ℝ => ouMean η sbar s0 p.2 :=
      (continuous_ouMean η sbar s0).measurable.comp measurable_snd
    change Measurable fun p : Ω × ℝ => exp (-a * p.2)
      * (ouMean η sbar s0 p.2 + σ * ouNoise η (fun u => bmReal W u p.1) p.2)
    exact (by fun_prop : Measurable fun p : Ω × ℝ => exp (-a * p.2)).mul (h2.add (h1.const_mul σ))
  exact measurable_const.sub
    (hj.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioi 0))).measurable

/-- Cochrane (2023), (6.5), p. 197: on `{R < ∞}` (`TidyR8OUDebtExplosive.ouNoiseTail`), the
discounted surplus `u ↦ e^{−au}s_u` is integrable on `(0, ∞)` (`a > 0`, `η > 0`). -/
theorem integrableOn_exp_mul_ouProc (hcont : ∀ ω, Continuous fun t => W t ω) {a η : ℝ}
    (ha : 0 < a) (hη : 0 < η) (sbar s0 σ : ℝ) {ω : Ω} (hR : ouNoiseTail a η σ W ω ≠ ∞) :
    IntegrableOn (fun u => exp (-a * u) * ouProc η sbar s0 σ W u ω) (Set.Ioi 0) := by
  have hw := continuous_bmReal (hcont ω)
  have hY := continuous_ouNoise η hw
  have hN : IntegrableOn (fun u => exp (-a * u) * (σ * ouNoise η (fun v => bmReal W v ω) u))
      (Set.Ioi 0) := by
    refine ⟨(by fun_prop : Continuous fun u =>
      exp (-a * u) * (σ * ouNoise η (fun v => bmReal W v ω) u)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (le_of_eq ?_) hR.lt_top
    simp only [ouNoiseTail]
    congr 1
    funext u
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  have hM : IntegrableOn (fun u => exp (-a * u) * ouMean η sbar s0 u) (Set.Ioi 0) := by
    simp_rw [exp_mul_ouMean]
    exact ((exp_neg_integrableOn_Ioi 0 ha).const_mul sbar).add
      ((exp_neg_integrableOn_Ioi 0 (by linarith : 0 < a + η)).const_mul _)
  refine (hM.add hN).congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [ouProc, ouPath, Pi.add_apply]
  ring

/-- Cochrane (2023), (6.5), p. 197: `R = ∫_0^∞ e^{−au}|σY_u|du < ∞` almost surely (`a > 0`,
`η > 0`), from `E R ≤ (1 + σ²/(2η))/(2a)`. -/
theorem ae_ouNoiseTail_lt_top (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {a η : ℝ} (ha : 0 < a)
    (hη : 0 < η) (σ : ℝ) : ∀ᵐ ω ∂P, ouNoiseTail a η σ W ω < ∞ :=
  ae_lt_top (measurable_ouNoiseTail hW hcont a η σ)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_ouNoiseTail_le hB hW hcont hW0 ha hη σ))

/-- **Cochrane (2023), (6.5), p. 197: discounted debt converges almost surely.** For `a > 0`,
`η > 0` and any `σ`, `s̄`, `s_0`, `b_0`: almost surely `e^{−at}b_t → L` as `t → ∞`. -/
theorem tendsto_exp_mul_ouDebtProc (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {a η : ℝ} (ha : 0 < a)
    (hη : 0 < η) (sbar s0 σ b0 : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t => exp (-a * t) * ouDebtProc a η sbar s0 σ b0 W t ω) atTop
      (𝓝 (debtLimit a η sbar s0 σ b0 W ω)) := by
  filter_upwards [ae_ouNoiseTail_lt_top hB hW hcont hW0 ha hη σ] with ω hω
  have hI := intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_exp_mul_ouProc hcont ha hη sbar s0 σ hω.ne) tendsto_id
  refine (hI.const_sub b0).congr fun t => ?_
  rw [show ouDebtProc a η sbar s0 σ b0 W t ω
    = vocFrom a (ouPath η sbar s0 σ (fun u => bmReal W u ω)) 0 b0 t from rfl, exp_mul_vocFrom]
  rfl

/-! ### Path consequences -/

/-- Cochrane (2023), p. 197 (tool): if `a > 0` and `e^{−at}b_t → L > 0`, then `b_t → +∞`. -/
theorem tendsto_atTop_of_exp_mul {b : ℝ → ℝ} {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : Tendsto (fun t => exp (-a * t) * b t) atTop (𝓝 L)) : Tendsto b atTop atTop := by
  have he : Tendsto (fun t => exp (a * t)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
  refine (he.atTop_mul_pos hL h).congr fun t => ?_
  have : exp (a * t) * exp (-a * t) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  rw [← mul_assoc, this, one_mul]

/-- Cochrane (2023), p. 197 (tool): if `a > 0` and `e^{−at}b_t → L < 0`, then `b_t → −∞`. -/
theorem tendsto_atBot_of_exp_mul {b : ℝ → ℝ} {a L : ℝ} (ha : 0 < a) (hL : L < 0)
    (h : Tendsto (fun t => exp (-a * t) * b t) atTop (𝓝 L)) : Tendsto b atTop atBot := by
  have he : Tendsto (fun t => exp (a * t)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
  refine (he.atTop_mul_neg hL h).congr fun t => ?_
  have : exp (a * t) * exp (-a * t) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  rw [← mul_assoc, this, one_mul]

/-- Cochrane (2023), p. 197 (tool): a path tending to `+∞` is not bounded above on `[0, ∞)`. -/
theorem not_bddAbove_of_tendsto_atTop {b : ℝ → ℝ} (h : Tendsto b atTop atTop) :
    ¬ BddAbove (b '' Set.Ici 0) := by
  rintro ⟨M, hM⟩
  obtain ⟨t, ht1, ht2⟩ := ((h.eventually (eventually_gt_atTop M)).and
    (eventually_ge_atTop 0)).exists
  exact absurd (hM ⟨t, ht2, rfl⟩) (not_le.2 ht1)

/-- Cochrane (2023), p. 197 (tool): a path tending to `−∞` is not bounded below on `[0, ∞)`. -/
theorem not_bddBelow_of_tendsto_atBot {b : ℝ → ℝ} (h : Tendsto b atTop atBot) :
    ¬ BddBelow (b '' Set.Ici 0) := by
  rintro ⟨M, hM⟩
  obtain ⟨t, ht1, ht2⟩ := ((h.eventually (eventually_lt_atBot M)).and
    (eventually_ge_atTop 0)).exists
  exact absurd (hM ⟨t, ht2, rfl⟩) (not_le.2 ht1)

/-! ### The law of `L` -/

/-- Cochrane (2023), (6.5), p. 197: the law of discounted debt,
`e^{−at}b_t ~ N(e^{−at}·debtMean_t, e^{−2at}·debtVar_t)` for `t > 0`. -/
theorem exp_mul_ouDebtProc_hasLaw (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) (a η sbar s0 σ b0 : ℝ)
    {t : ℝ} (ht : 0 < t) :
    P.map (fun ω => exp (-a * t) * ouDebtProc a η sbar s0 σ b0 W t ω)
      = gaussianReal (exp (-a * t) * debtMean a η sbar s0 b0 t)
          (NNReal.mk (exp (-a * t) ^ 2) (sq_nonneg _) * debtVar a η σ t) := by
  have hm := aemeasurable_ouDebtProc (P := P) hB hW hcont hW0 a η sbar s0 σ b0 ht
  have e : (fun ω => exp (-a * t) * ouDebtProc a η sbar s0 σ b0 W t ω)
      = (fun x => exp (-a * t) * x) ∘ ouDebtProc a η sbar s0 σ b0 W t := rfl
  rw [e, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm,
    ouDebtProc_hasLaw hB hW hcont hW0 a η sbar s0 σ b0 ht, gaussianReal_map_const_mul]

/-- Cochrane (2023), (6.5), p. 197: the discounted variance is `σ²∫_0^t scaledG(t, r)²dr`. -/
theorem coe_scaled_debtVar {a η : ℝ} (hc : a + η ≠ 0) (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((NNReal.mk (exp (-a * t) ^ 2) (sq_nonneg _) * debtVar a η σ t : ℝ≥0) : ℝ)
      = σ ^ 2 * ∫ r in (0 : ℝ)..t, scaledG a η t r ^ 2 := by
  have hpos : 0 ≤ ∫ r in (0 : ℝ)..t, debtG a η t r ^ 2 :=
    intervalIntegral.integral_nonneg ht fun r _ => sq_nonneg _
  rw [NNReal.coe_mul, NNReal.coe_mk, debtVar, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) hpos)]
  have e : ∀ r, scaledG a η t r ^ 2 = exp (-a * t) ^ 2 * debtG a η t r ^ 2 := fun r => by
    rw [← exp_mul_debtG hc, mul_pow]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Cochrane (2023), p. 197 (tool): `∫ f dN(m, v) = ∫ f(m + √v x) dN(0, 1)`. -/
theorem integral_gaussianReal_eq (f : ℝ →ᵇ ℝ) (m : ℝ) (v : ℝ≥0) :
    ∫ x, f x ∂gaussianReal m v = ∫ x, f (m + √(v : ℝ) * x) ∂gaussianReal 0 1 := by
  rw [gaussianReal_eq_map m v, integral_map (by fun_prop) (by fun_prop)]

/-- Cochrane (2023), p. 197 (tool): Gaussian laws depend continuously on their parameters:
if `m_n → m` and `v_n → v` then `∫ f dN(m_n, v_n) → ∫ f dN(m, v)` for bounded continuous `f`. -/
theorem tendsto_integral_gaussianReal {m : ℕ → ℝ} {v : ℕ → ℝ≥0} {m0 : ℝ} {v0 : ℝ≥0}
    (hm : Tendsto m atTop (𝓝 m0)) (hv : Tendsto (fun n => (v n : ℝ)) atTop (𝓝 (v0 : ℝ)))
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f x ∂gaussianReal (m n) (v n)) atTop
      (𝓝 (∫ x, f x ∂gaussianReal m0 v0)) := by
  simp only [integral_gaussianReal_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => by fun_prop)
    (integrable_const _) (fun n => ae_of_all _ fun x => f.norm_coe_le_norm _)
    (ae_of_all _ fun x => ?_)
  exact (f.continuous.tendsto _).comp (hm.add (((continuous_sqrt.tendsto _).comp hv).mul_const x))

/-- **Cochrane (2023), (6.5), p. 197: the law of the discounted debt limit.** For `a > 0`,
`η > 0` and any `σ`, `s̄`, `s_0`, `b_0`:
`L ~ N(b_0 − s̄/a − (s_0 − s̄)/(a + η), σ²/(2a(a + η)²))`. -/
theorem debtLimit_hasLaw (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {a η : ℝ} (ha : 0 < a)
    (hη : 0 < η) (sbar s0 σ b0 : ℝ) :
    P.map (debtLimit a η sbar s0 σ b0 W)
      = gaussianReal (limMean a η sbar s0 b0) (limVar a η σ) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hc : 0 < a + η := by linarith
  have hL := measurable_debtLimit hW hcont a η sbar s0 σ b0
  set X : ℕ → Ω → ℝ := fun n ω =>
    exp (-a * ((n : ℝ) + 1)) * ouDebtProc a η sbar s0 σ b0 W ((n : ℝ) + 1) ω with hXdef
  have hX : ∀ n, AEMeasurable (X n) P := fun n =>
    (aemeasurable_ouDebtProc hB hW hcont hW0 a η sbar s0 σ b0
      (by positivity : (0 : ℝ) < n + 1)).const_mul _
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (debtLimit a η sbar s0 σ b0 W ω)) := by
    filter_upwards [tendsto_exp_mul_ouDebtProc hB hW hcont hW0 ha hη sbar s0 σ b0] with ω hω
    exact hω.comp tendsto_natCast_add_one
  have hm : Tendsto (fun n : ℕ => exp (-a * ((n : ℝ) + 1)) * debtMean a η sbar s0 b0 ((n : ℝ) + 1))
      atTop (𝓝 (limMean a η sbar s0 b0)) :=
    (tendsto_exp_mul_debtMean ha hη sbar s0 b0).comp tendsto_natCast_add_one
  have hv : Tendsto (fun n : ℕ => ((NNReal.mk (exp (-a * ((n : ℝ) + 1)) ^ 2) (sq_nonneg _)
      * debtVar a η σ ((n : ℝ) + 1) : ℝ≥0) : ℝ)) atTop (𝓝 (limVar a η σ : ℝ)) := by
    have h := (tendsto_integral_scaledG_sq ha hη).const_mul (σ ^ 2)
    rw [limVar, Real.coe_toNNReal _ (div_nonneg (sq_nonneg σ) (by positivity))]
    rw [show σ ^ 2 * (1 / (2 * a * (a + η) ^ 2)) = σ ^ 2 / (2 * a * (a + η) ^ 2) by ring] at h
    refine h.congr fun n => ?_
    rw [coe_scaled_debtVar hc.ne' σ (by positivity)]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have h1 : Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop
      (𝓝 (∫ ω, f (debtLimit a η sbar s0 σ b0 W ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => f.continuous.comp_aestronglyMeasurable (hX n).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => f.norm_coe_le_norm _)
      (hconv.mono fun ω hω => (f.continuous.tendsto _).comp hω)
  have h2 : Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop
      (𝓝 (∫ x, f x ∂gaussianReal (limMean a η sbar s0 b0) (limVar a η σ))) := by
    refine (tendsto_integral_gaussianReal hm hv f).congr fun n => ?_
    rw [← exp_mul_ouDebtProc_hasLaw hB hW hcont hW0 a η sbar s0 σ b0
      (by positivity : (0 : ℝ) < n + 1), integral_map (hX n) f.continuous.aestronglyMeasurable]
  rw [integral_map hL.aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique h1 h2

/-- **Cochrane (2023), (6.5), p. 197: `P(L = 0) = 0`** (`a > 0`, `η > 0`, `σ ≠ 0`). -/
theorem prob_debtLimit_eq_zero (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {a η σ : ℝ} (ha : 0 < a)
    (hη : 0 < η) (hσ : σ ≠ 0) (sbar s0 b0 : ℝ) :
    P {ω | debtLimit a η sbar s0 σ b0 W ω = 0} = 0 := by
  have hL := measurable_debtLimit hW hcont a η sbar s0 σ b0
  rw [show {ω | debtLimit a η sbar s0 σ b0 W ω = 0} = debtLimit a η sbar s0 σ b0 W ⁻¹' {0}
    from rfl, ← Measure.map_apply hL (measurableSet_singleton 0),
    debtLimit_hasLaw hB hW hcont hW0 ha hη sbar s0 σ b0]
  exact gaussianReal_absolutelyContinuous _ (limVar_ne_zero ha hη hσ) (Real.volume_singleton)

/-! ### The probability of explosion -/

/-- Cochrane (2023), p. 197 (tool): for `v ≠ 0`, `N(m, v)(−∞, 0) = Φ(−m/√v)` with
`Φ(z) = N(0, 1)(−∞, z]`. -/
theorem gaussianReal_Iio_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v (Set.Iio 0) = gaussianReal 0 1 (Set.Iic (-m / √(v : ℝ))) := by
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  have hpre : (fun x => m + √(v : ℝ) * x) ⁻¹' Set.Iio 0 = Set.Iio (-m / √(v : ℝ)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio]
    rw [lt_div_iff₀ hs]
    constructor <;> intro h <;> linarith
  rw [gaussianReal_eq_map m v, Measure.map_apply (by fun_prop) measurableSet_Iio, hpre]
  have h0 : gaussianReal 0 1 {(-m / √(v : ℝ))} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
  refine le_antisymm (measure_mono Set.Iio_subset_Iic_self) ?_
  calc gaussianReal 0 1 (Set.Iic (-m / √(v : ℝ)))
      = gaussianReal 0 1 (Set.Iio (-m / √(v : ℝ)) ∪ {(-m / √(v : ℝ))}) := by
        rw [Set.Iio_union_right]
    _ ≤ gaussianReal 0 1 (Set.Iio (-m / √(v : ℝ))) + gaussianReal 0 1 {(-m / √(v : ℝ))} :=
        measure_union_le _ _
    _ = gaussianReal 0 1 (Set.Iio (-m / √(v : ℝ))) := by rw [h0, add_zero]

/-- Cochrane (2023), p. 197 (tool): for `v ≠ 0`, `N(m, v)(0, ∞) = Φ(m/√v)`. -/
theorem gaussianReal_Ioi_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v (Set.Ioi 0) = gaussianReal 0 1 (Set.Iic (m / √(v : ℝ))) := by
  have h := gaussianReal_Iio_zero (-m) hv
  rw [neg_neg] at h
  rw [← h, ← gaussianReal_map_neg, Measure.map_apply measurable_neg measurableSet_Iio]
  congr 1
  ext x
  simp

/-- Cochrane (2023), p. 197: almost surely `L ≠ 0` (`σ ≠ 0`). -/
theorem ae_debtLimit_ne_zero (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {a η σ : ℝ} (ha : 0 < a)
    (hη : 0 < η) (hσ : σ ≠ 0) (sbar s0 b0 : ℝ) :
    ∀ᵐ ω ∂P, debtLimit a η sbar s0 σ b0 W ω ≠ 0 := by
  rw [ae_iff]
  simpa only [ne_eq, not_not] using prob_debtLimit_eq_zero hB hW hcont hW0 ha hη hσ sbar s0 b0

/-- **Cochrane (2023), p. 197, for `r > g`: almost surely debt explodes to `+∞` or to `−∞`**,
according to the sign of `L` (`a > 0`, `η > 0`, `σ ≠ 0`, any `s̄`, `s_0`, `b_0`). -/
theorem ae_tendsto_atTop_or_atBot (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {a η σ : ℝ} (ha : 0 < a)
    (hη : 0 < η) (hσ : σ ≠ 0) (sbar s0 b0 : ℝ) :
    ∀ᵐ ω ∂P, (0 < debtLimit a η sbar s0 σ b0 W ω ∧
        Tendsto (fun t => ouDebtProc a η sbar s0 σ b0 W t ω) atTop atTop) ∨
      (debtLimit a η sbar s0 σ b0 W ω < 0 ∧
        Tendsto (fun t => ouDebtProc a η sbar s0 σ b0 W t ω) atTop atBot) := by
  filter_upwards [tendsto_exp_mul_ouDebtProc hB hW hcont hW0 ha hη sbar s0 σ b0,
    ae_debtLimit_ne_zero hB hW hcont hW0 ha hη hσ sbar s0 b0] with ω hω hL0
  rcases lt_or_gt_of_ne hL0 with hneg | hpos
  · exact Or.inr ⟨hneg, tendsto_atBot_of_exp_mul ha hneg hω⟩
  · exact Or.inl ⟨hpos, tendsto_atTop_of_exp_mul ha hpos hω⟩

/-- Cochrane (2023), p. 197: almost surely, `sup_{t ≥ 0} b_t = ∞` exactly when `L > 0`. -/
theorem ae_not_bddAbove_iff (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {a η σ : ℝ} (ha : 0 < a)
    (hη : 0 < η) (hσ : σ ≠ 0) (sbar s0 b0 : ℝ) :
    ∀ᵐ ω ∂P, (¬ BddAbove ((fun t => ouDebtProc a η sbar s0 σ b0 W t ω) '' Set.Ici 0) ↔
      0 < debtLimit a η sbar s0 σ b0 W ω) := by
  filter_upwards [ae_tendsto_atTop_or_atBot hB hW hcont hW0 ha hη hσ sbar s0 b0] with ω hω
  rcases hω with ⟨hpos, htop⟩ | ⟨hneg, hbot⟩
  · exact ⟨fun _ => hpos, fun _ => not_bddAbove_of_tendsto_atTop htop⟩
  · refine ⟨fun hnb => absurd (bddAbove_image_Ici_of_tendsto_atBot
      (continuous_ouDebtProc hcont a η sbar s0 σ b0 ω) hbot) hnb, fun hp => ?_⟩
    linarith

/-- Cochrane (2023), p. 197: almost surely, `inf_{t ≥ 0} b_t = −∞` exactly when `L < 0`. -/
theorem ae_not_bddBelow_iff (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {a η σ : ℝ} (ha : 0 < a)
    (hη : 0 < η) (hσ : σ ≠ 0) (sbar s0 b0 : ℝ) :
    ∀ᵐ ω ∂P, (¬ BddBelow ((fun t => ouDebtProc a η sbar s0 σ b0 W t ω) '' Set.Ici 0) ↔
      debtLimit a η sbar s0 σ b0 W ω < 0) := by
  filter_upwards [ae_tendsto_atTop_or_atBot hB hW hcont hW0 ha hη hσ sbar s0 b0] with ω hω
  rcases hω with ⟨hpos, htop⟩ | ⟨hneg, hbot⟩
  · refine ⟨fun hnb => absurd (bddBelow_image_Ici_of_tendsto_atTop
      (continuous_ouDebtProc hcont a η sbar s0 σ b0 ω) htop) hnb, fun hp => ?_⟩
    linarith
  · exact ⟨fun _ => hneg, fun _ => not_bddBelow_of_tendsto_atBot hbot⟩

/-- **Cochrane (2023), p. 197, for `r > g`: the exact probability that debt exceeds every
bound.** For `a = r − g > 0`, `η > 0`, `σ ≠ 0` and any `s̄`, `s_0`, `b_0`:
`P(sup_{t ≥ 0} b_t = ∞) = P(L > 0) = Φ(m/√v)`, `m = limMean`, `v = limVar`,
`Φ(z) = N(0, 1)(−∞, z]`. -/
theorem prob_not_bddAbove_eq (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {a η σ : ℝ} (ha : 0 < a)
    (hη : 0 < η) (hσ : σ ≠ 0) (sbar s0 b0 : ℝ) :
    P {ω | ¬ BddAbove ((fun t => ouDebtProc a η sbar s0 σ b0 W t ω) '' Set.Ici 0)}
        = P {ω | 0 < debtLimit a η sbar s0 σ b0 W ω} ∧
      P {ω | ¬ BddAbove ((fun t => ouDebtProc a η sbar s0 σ b0 W t ω) '' Set.Ici 0)}
        = gaussianReal 0 1 (Set.Iic (limMean a η sbar s0 b0 / √(limVar a η σ : ℝ))) := by
  have hL := measurable_debtLimit hW hcont a η sbar s0 σ b0
  have h1 : P {ω | ¬ BddAbove ((fun t => ouDebtProc a η sbar s0 σ b0 W t ω) '' Set.Ici 0)}
      = P {ω | 0 < debtLimit a η sbar s0 σ b0 W ω} :=
    measure_congr (Filter.eventuallyEqSet_iff.2 (ae_not_bddAbove_iff hB hW hcont hW0 ha hη hσ
      sbar s0 b0))
  refine ⟨h1, ?_⟩
  rw [h1, show {ω | 0 < debtLimit a η sbar s0 σ b0 W ω} = debtLimit a η sbar s0 σ b0 W ⁻¹'
    Set.Ioi 0 from rfl, ← Measure.map_apply hL measurableSet_Ioi,
    debtLimit_hasLaw hB hW hcont hW0 ha hη sbar s0 σ b0,
    gaussianReal_Ioi_zero _ (limVar_ne_zero ha hη hσ)]

/-- **Cochrane (2023), p. 197, for `r > g`: the exact probability that debt falls below every
bound.** Under the hypotheses of `prob_not_bddAbove_eq`:
`P(inf_{t ≥ 0} b_t = −∞) = P(L < 0) = Φ(−m/√v)`. -/
theorem prob_not_bddBelow_eq (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {a η σ : ℝ} (ha : 0 < a)
    (hη : 0 < η) (hσ : σ ≠ 0) (sbar s0 b0 : ℝ) :
    P {ω | ¬ BddBelow ((fun t => ouDebtProc a η sbar s0 σ b0 W t ω) '' Set.Ici 0)}
        = P {ω | debtLimit a η sbar s0 σ b0 W ω < 0} ∧
      P {ω | ¬ BddBelow ((fun t => ouDebtProc a η sbar s0 σ b0 W t ω) '' Set.Ici 0)}
        = gaussianReal 0 1 (Set.Iic (-limMean a η sbar s0 b0 / √(limVar a η σ : ℝ))) := by
  have hL := measurable_debtLimit hW hcont a η sbar s0 σ b0
  have h1 : P {ω | ¬ BddBelow ((fun t => ouDebtProc a η sbar s0 σ b0 W t ω) '' Set.Ici 0)}
      = P {ω | debtLimit a η sbar s0 σ b0 W ω < 0} :=
    measure_congr (Filter.eventuallyEqSet_iff.2 (ae_not_bddBelow_iff hB hW hcont hW0 ha hη hσ
      sbar s0 b0))
  refine ⟨h1, ?_⟩
  rw [h1, show {ω | debtLimit a η sbar s0 σ b0 W ω < 0} = debtLimit a η sbar s0 σ b0 W ⁻¹'
    Set.Iio 0 from rfl, ← Measure.map_apply hL measurableSet_Iio,
    debtLimit_hasLaw hB hW hcont hW0 ha hη sbar s0 σ b0,
    gaussianReal_Iio_zero _ (limVar_ne_zero ha hη hσ)]

/-- **Cochrane (2023), p. 197, for `r > g`: the explicit formula.**
`P(sup_{t ≥ 0} b_t = ∞) = Φ((b_0 − s̄/a − (s_0 − s̄)/(a + η))(a + η)√(2a)/|σ|)`. -/
theorem prob_not_bddAbove_eq_explicit (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {a η σ : ℝ} (ha : 0 < a)
    (hη : 0 < η) (hσ : σ ≠ 0) (sbar s0 b0 : ℝ) :
    P {ω | ¬ BddAbove ((fun t => ouDebtProc a η sbar s0 σ b0 W t ω) '' Set.Ici 0)}
      = gaussianReal 0 1 (Set.Iic ((b0 - (sbar / a + (s0 - sbar) / (a + η)))
          * ((a + η) * √(2 * a)) / |σ|)) := by
  rw [(prob_not_bddAbove_eq hB hW hcont hW0 ha hη hσ sbar s0 b0).2, sqrt_limVar ha hη σ, limMean,
    div_div_eq_mul_div]

/-- **Cochrane (2023), p. 197, for `r > g`: explosion is neither almost sure nor null.**
`0 < P(sup_{t ≥ 0} b_t = ∞) < 1` (`a > 0`, `η > 0`, `σ ≠ 0`, every `s̄`, `s_0`, `b_0`). -/
theorem prob_not_bddAbove_pos_lt_one (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {a η σ : ℝ} (ha : 0 < a)
    (hη : 0 < η) (hσ : σ ≠ 0) (sbar s0 b0 : ℝ) :
    0 < P {ω | ¬ BddAbove ((fun t => ouDebtProc a η sbar s0 σ b0 W t ω) '' Set.Ici 0)} ∧
      P {ω | ¬ BddAbove ((fun t => ouDebtProc a η sbar s0 σ b0 W t ω) '' Set.Ici 0)} < 1 := by
  have hL := measurable_debtLimit hW hcont a η sbar s0 σ b0
  have hv := limVar_ne_zero ha hη hσ
  set μ := gaussianReal (limMean a η sbar s0 b0) (limVar a η σ)
  have e : P {ω | ¬ BddAbove ((fun t => ouDebtProc a η sbar s0 σ b0 W t ω) '' Set.Ici 0)}
      = μ (Set.Ioi 0) := by
    rw [(prob_not_bddAbove_eq hB hW hcont hW0 ha hη hσ sbar s0 b0).1,
      show {ω | 0 < debtLimit a η sbar s0 σ b0 W ω} = debtLimit a η sbar s0 σ b0 W ⁻¹'
        Set.Ioi 0 from rfl, ← Measure.map_apply hL measurableSet_Ioi,
      debtLimit_hasLaw hB hW hcont hW0 ha hη sbar s0 σ b0]
  rw [e]
  have hpos : 0 < μ (Set.Ioi 0) := gaussianReal_open_pos _ hv isOpen_Ioi Set.nonempty_Ioi
  have hneg : 0 < μ (Set.Iio 0) := gaussianReal_open_pos _ hv isOpen_Iio Set.nonempty_Iio
  refine ⟨hpos, ?_⟩
  calc μ (Set.Ioi 0) ≤ μ (Set.Iio 0)ᶜ := measure_mono fun x (hx : 0 < x) => not_lt.2 hx.le
    _ = 1 - μ (Set.Iio 0) := prob_compl_eq_one_sub measurableSet_Iio
    _ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hneg.ne'

/-! ### Non-vacuity on the constructed Brownian motion -/

open Cochrane.FiscalConstraints.TidyR7BrownianExist
  Cochrane.FiscalConstraints.TidyR7BrownianSchauder

/-- Cochrane (2023), p. 197 (non-vacuity): on bmPath, with `r − g = 1`, `η = σ = 1`, the
probability that debt exceeds every bound is `Φ(2√2·(b_0 − s̄ − (s_0 − s̄)/2))`. -/
theorem bmPath_prob_not_bddAbove (sbar s0 b0 : ℝ) :
    gaussSeq {ω | ¬ BddAbove ((fun t => ouDebtProc 1 1 sbar s0 1 b0 bmPath t ω) '' Set.Ici 0)}
      = gaussianReal 0 1 (Set.Iic ((b0 - (sbar / 1 + (s0 - sbar) / (1 + 1)))
          * ((1 + 1) * √(2 * 1)) / |(1 : ℝ)|)) :=
  prob_not_bddAbove_eq_explicit isPreBrownianReal_bmPath measurable_bmPath continuous_bmPath
    bmPath_zero one_pos one_pos one_ne_zero sbar s0 b0

/-- Cochrane (2023), p. 197 (non-vacuity): on bmPath, with `r − g = 1`, `η = σ = 1`, debt
exceeds every bound with probability strictly between `0` and `1`. -/
theorem bmPath_prob_not_bddAbove_pos_lt_one (sbar s0 b0 : ℝ) :
    0 < gaussSeq {ω | ¬ BddAbove ((fun t => ouDebtProc 1 1 sbar s0 1 b0 bmPath t ω) ''
        Set.Ici 0)} ∧
      gaussSeq {ω | ¬ BddAbove ((fun t => ouDebtProc 1 1 sbar s0 1 b0 bmPath t ω) ''
        Set.Ici 0)} < 1 :=
  prob_not_bddAbove_pos_lt_one isPreBrownianReal_bmPath measurable_bmPath continuous_bmPath
    bmPath_zero one_pos one_pos one_ne_zero sbar s0 b0

end Cochrane.FiscalConstraints.TidyR9OUDebtLimit
