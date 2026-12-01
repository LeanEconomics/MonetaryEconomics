/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic

/-!
# Gaussian tails: two-sided exponential bounds and the summability criterion

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, p. 474 ("do not
explode as time increases"), under uncertainty (tools).

The boundedness of the equilibrium paths turns on whether `Σ_n P(|δ_n| > K)` is finite, for
independent centred Gaussian innovations `δ_n ~ N(0, v_n)`. This module turns that into a
condition on the variances alone, with the term `swpTerm K v = exp(−K²/v)` (and `0` for
`v ≤ 0`):

* **`swpt_lower`**: `P(|N(0, v)| > K) ≥ e^{−1}(2π)^{−1/2} exp(−K²/v)` for `K ≥ 0`;
* **`swpt_upper`**: `P(|N(0, v)| > K) ≤ 2exp(−K²/(2v))` (Chernoff bound with the Gaussian moment
  generating function);
* **`swpt_tsum_ne_top`**, **`swpt_tsum_eq_top`**: for laws `N(0, v_n)`,
  `Σ_n exp(−K²/v_n) < ∞ ⇒ Σ_n P(|δ_n| > √2 K) < ∞` and
  `Σ_n exp(−K²/v_n) = ∞ ⇒ Σ_n P(|δ_n| > K) = ∞`.

So "`Σ_n P(|δ_n| > K) < ∞` for some `K`" holds iff "`Σ_n exp(−K²/v_n) < ∞` for some `K > 0`",
and likewise with "every" in place of "some".
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningPathsTail

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal

/-- Cochrane (2023), §20.2.2, p. 474: the Gaussian tail term `exp(−K²/v)` for `v > 0`, and `0`
for `v ≤ 0` (a degenerate innovation never exceeds a positive level). -/
noncomputable def swpTerm (K v : ℝ) : ℝ := if 0 < v then Real.exp (-(K ^ 2 / v)) else 0

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the term is nonnegative. -/
theorem swpTerm_nonneg (K v : ℝ) : 0 ≤ swpTerm K v := by
  unfold swpTerm; split_ifs <;> positivity

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the term is increasing in the variance. -/
theorem swpTerm_mono (K : ℝ) {v w : ℝ} (hvw : v ≤ w) : swpTerm K v ≤ swpTerm K w := by
  unfold swpTerm
  by_cases hv : 0 < v
  · have hw : 0 < w := hv.trans_le hvw
    simp only [hv, hw, ↓reduceIte]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact div_le_div_of_nonneg_left (sq_nonneg K) hv hvw
  · simp only [hv, ↓reduceIte]
    split_ifs <;> positivity

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the term is decreasing in the level `|K|`. -/
theorem swpTerm_anti {K K' : ℝ} (hK : 0 ≤ K) (hKK : K ≤ K') (v : ℝ) :
    swpTerm K' v ≤ swpTerm K v := by
  unfold swpTerm
  split_ifs with hv
  · refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hK hKK 2) hv.le
  · exact le_rfl

/-- Cochrane (2023), §20.2.2, p. 474 (tool): rescaling the variance rescales the level,
`swpTerm K (α v) = swpTerm (K/√α) v` for `α > 0`. -/
theorem swpTerm_scale (K : ℝ) {α : ℝ} (hα : 0 < α) (v : ℝ) :
    swpTerm K (α * v) = swpTerm (K / Real.sqrt α) v := by
  unfold swpTerm
  by_cases hv : 0 < v
  · have hav : 0 < α * v := mul_pos hα hv
    simp only [hv, hav, ↓reduceIte]
    congr 2
    rw [div_pow, Real.sq_sqrt hα.le]
    field_simp
  · have hav : ¬ 0 < α * v := fun h => hv (pos_of_mul_pos_right h hα.le)
    simp only [hv, hav, ↓reduceIte]

/-- Cochrane (2023), §20.2.2, p. 474 (tool): for nonnegative `f`, `Σ ofReal(f_n) < ∞` iff `f` is
summable. -/
theorem swpt_tsum_ofReal_ne_top_iff {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    (∑' n, ENNReal.ofReal (f n)) ≠ ∞ ↔ Summable f := by
  change (∑' n, ((f n).toNNReal : ℝ≥0∞)) ≠ ∞ ↔ Summable f
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  simp only [Real.coe_toNNReal _ (hf _)]

/-- **Cochrane (2023), §20.2.2, p. 474 (tool): the Gaussian lower tail bound.** For `K ≥ 0`,
`P(|N(0, v)| > K) ≥ e^{−1}(2π)^{−1/2} exp(−K²/v)` (`0` on the right for `v = 0`): the density on
`(K, K + √v)` is at least `(2πv)^{−1/2}exp(−K²/v − 1)`. -/
theorem swpt_lower (v : ℝ≥0) {K : ℝ} (hK : 0 ≤ K) :
    ENNReal.ofReal (Real.exp (-1) / Real.sqrt (2 * π) * swpTerm K v) ≤
      gaussianReal 0 v {y | K < |y|} := by
  by_cases hv : (v : ℝ) = 0
  · have : ¬ (0 : ℝ) < v := by rw [hv]; exact lt_irrefl 0
    simp [swpTerm, this]
  have hv0 : (0 : ℝ) < v := lt_of_le_of_ne v.coe_nonneg (Ne.symm hv)
  have hvne : v ≠ 0 := fun h => hv (by rw [h]; rfl)
  set r := Real.sqrt v with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hv0
  have hrr : r ^ 2 = v := Real.sq_sqrt hv0.le
  set c' : ℝ := (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(K ^ 2 / v) - 1) with hc'
  have hc'0 : 0 ≤ c' := by positivity
  have hsub : Set.Ioo K (K + r) ⊆ {y | K < |y|} := fun y hy => by
    simp only [Set.mem_ofPred_eq]
    exact hy.1.trans_le (le_abs_self y)
  have hpdf : ∀ y ∈ Set.Ioo K (K + r), ENNReal.ofReal c' ≤ gaussianPDF 0 v y := by
    intro y hy
    rw [gaussianPDF_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal_def]
    simp only [sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hy0 : 0 ≤ y := hK.trans hy.1.le
    have h1 : y ^ 2 ≤ 2 * K ^ 2 + 2 * v := by
      have : y ^ 2 ≤ (K + r) ^ 2 := pow_le_pow_left₀ hy0 hy.2.le 2
      nlinarith [sq_nonneg (K - r)]
    have h2 : y ^ 2 / (2 * v) ≤ K ^ 2 / v + 1 := by
      rw [div_le_iff₀ (by positivity)]
      have e : (K ^ 2 / v + 1) * (2 * v) = 2 * K ^ 2 + 2 * v := by
        field_simp
      linarith
    have e3 : -y ^ 2 / (2 * (v : ℝ)) = -(y ^ 2 / (2 * v)) := neg_div _ _
    rw [e3]
    linarith
  rw [gaussianReal_apply 0 hvne]
  calc ENNReal.ofReal (Real.exp (-1) / Real.sqrt (2 * π) * swpTerm K v)
      = ENNReal.ofReal c' * volume (Set.Ioo K (K + r)) := by
        rw [Real.volume_Ioo, add_sub_cancel_left, ← ENNReal.ofReal_mul hc'0]
        congr 1
        simp only [swpTerm, hv0, ↓reduceIte, hc']
        rw [Real.sqrt_mul (by positivity) (v : ℝ), ← hr, Real.exp_sub]
        field_simp
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ = ∫⁻ y in Set.Ioo K (K + r), ENNReal.ofReal c' := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in Set.Ioo K (K + r), gaussianPDF 0 v y :=
        setLIntegral_mono (measurable_gaussianPDF 0 v) hpdf
    _ ≤ ∫⁻ y in {y | K < |y|}, gaussianPDF 0 v y := lintegral_mono_set hsub

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the one-sided Chernoff bound
`P(N(0, v) ≥ K) ≤ exp(−K²/(2v))` for `v > 0`, `K ≥ 0` (take `t = K/v` in
`ProbabilityTheory.measure_ge_le_exp_mul_mgf`). -/
theorem swpt_upper_one (v : ℝ≥0) (hv : (0 : ℝ) < v) {K : ℝ} (hK : 0 ≤ K) :
    gaussianReal 0 v {y | K ≤ y} ≤ ENNReal.ofReal (Real.exp (-(K ^ 2 / (2 * v)))) := by
  have hc := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) K
    (t := K / v) (by positivity) (integrable_exp_mul_gaussianReal _)
  rw [mgf_id_gaussianReal] at hc
  have e : Real.exp (-(K / v) * K) * Real.exp (0 * (K / v) + v * (K / v) ^ 2 / 2) =
      Real.exp (-(K ^ 2 / (2 * v))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [e] at hc
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hc

/-- **Cochrane (2023), §20.2.2, p. 474 (tool): the Gaussian upper tail bound.** For `K ≥ 0`,
`P(|N(0, v)| ≥ K) ≤ 2 swpTerm(K/√2, v)`, i.e. `≤ 2exp(−K²/(2v))` for `v > 0`, and `= 0` for
`v = 0 < K`. -/
theorem swpt_upper (v : ℝ≥0) {K : ℝ} (hK : 0 < K) :
    gaussianReal 0 v {y | K < |y|} ≤ ENNReal.ofReal (2 * swpTerm (K / Real.sqrt 2) v) := by
  by_cases hv : (v : ℝ) = 0
  · have hv' : v = 0 := NNReal.coe_eq_zero.1 hv
    rw [hv', gaussianReal_zero_var, Measure.dirac_apply' _
      (measurableSet_lt measurable_const continuous_abs.measurable)]
    simp [Set.indicator, not_lt.2 hK.le]
  have hv0 : (0 : ℝ) < v := lt_of_le_of_ne v.coe_nonneg (Ne.symm hv)
  have hsplit : {y : ℝ | K < |y|} ⊆ {y | K ≤ y} ∪ (fun y => -y) ⁻¹' {y | K ≤ y} := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    rcases le_or_gt 0 y with h | h
    · left; rw [abs_of_nonneg h] at hy; exact hy.le
    · right; rw [abs_of_neg h] at hy; exact hy.le
  have hneg : gaussianReal 0 v ((fun y => -y) ⁻¹' {y | K ≤ y}) = gaussianReal 0 v {y | K ≤ y} := by
    have hm : MeasurableSet {y : ℝ | K ≤ y} := measurableSet_Ici
    rw [← Measure.map_apply (measurable_neg : Measurable fun y : ℝ => -y) hm,
      gaussianReal_map_neg, neg_zero]
  have e : swpTerm (K / Real.sqrt 2) v = Real.exp (-(K ^ 2 / (2 * v))) := by
    simp only [swpTerm, hv0, ↓reduceIte, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    congr 2
    field_simp
  rw [e, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, two_mul]
  calc gaussianReal 0 v {y | K < |y|}
      ≤ gaussianReal 0 v ({y | K ≤ y} ∪ (fun y => -y) ⁻¹' {y | K ≤ y}) := measure_mono hsplit
    _ ≤ gaussianReal 0 v {y | K ≤ y} + gaussianReal 0 v ((fun y => -y) ⁻¹' {y | K ≤ y}) :=
        measure_union_le _ _
    _ ≤ _ := by
        rw [hneg]
        exact add_le_add (swpt_upper_one v hv0 hK.le) (swpt_upper_one v hv0 hK.le)

/-! ## The criterion for a sequence of Gaussian innovations -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Cochrane (2023), §20.2.2, p. 474 (tool): summable Gaussian tail terms give summable tail
probabilities.** If `δ_n ~ N(0, v_n)` (`v_n ≥ 0`), `K > 0` and `Σ_n exp(−K²/v_n) < ∞`, then
`Σ_n P(|δ_n| > √2 K) < ∞`. -/
theorem swpt_tsum_ne_top {δ : ℕ → Ω → ℝ} (hδ : ∀ n, Measurable (δ n)) {v : ℕ → ℝ}
    (hlaw : ∀ n, P.map (δ n) = gaussianReal 0 (v n).toNNReal) (hv : ∀ n, 0 ≤ v n) {K : ℝ}
    (hK : 0 < K) (hs : Summable fun n => swpTerm K (v n)) :
    ∑' n, P {ω | Real.sqrt 2 * K < |δ n ω|} ≠ ∞ := by
  have hA : MeasurableSet {y : ℝ | Real.sqrt 2 * K < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hle : ∀ n, P {ω | Real.sqrt 2 * K < |δ n ω|} ≤ ENNReal.ofReal (2 * swpTerm K (v n)) := by
    intro n
    have h := swpt_upper (v n).toNNReal (K := Real.sqrt 2 * K) (by positivity)
    rw [← hlaw n, Measure.map_apply (hδ n) hA] at h
    have e : Real.sqrt 2 * K / Real.sqrt 2 = K := by
      field_simp
    rw [e, Real.coe_toNNReal _ (hv n)] at h
    exact h
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  exact (swpt_tsum_ofReal_ne_top_iff fun n => by positivity [swpTerm_nonneg K (v n)]).2
    (hs.mul_left 2)

/-- **Cochrane (2023), §20.2.2, p. 474 (tool): non-summable Gaussian tail terms give
non-summable tail probabilities.** If `δ_n ~ N(0, v_n)` (`v_n ≥ 0`), `K ≥ 0` and
`Σ_n exp(−K²/v_n) = ∞`, then `Σ_n P(|δ_n| > K) = ∞`. -/
theorem swpt_tsum_eq_top {δ : ℕ → Ω → ℝ} (hδ : ∀ n, Measurable (δ n)) {v : ℕ → ℝ}
    (hlaw : ∀ n, P.map (δ n) = gaussianReal 0 (v n).toNNReal) (hv : ∀ n, 0 ≤ v n) {K : ℝ}
    (hK : 0 ≤ K) (hs : ¬ Summable fun n => swpTerm K (v n)) :
    ∑' n, P {ω | K < |δ n ω|} = ∞ := by
  have hA : MeasurableSet {y : ℝ | K < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  set c := Real.exp (-1) / Real.sqrt (2 * π) with hc
  have hc0 : 0 < c := by positivity
  have hle : ∀ n, ENNReal.ofReal (c * swpTerm K (v n)) ≤ P {ω | K < |δ n ω|} := by
    intro n
    have h := swpt_lower (v n).toNNReal hK
    rw [← hlaw n, Measure.map_apply (hδ n) hA, Real.coe_toNNReal _ (hv n)] at h
    exact h
  by_contra hne
  refine hs ?_
  have h2 : (∑' n, ENNReal.ofReal (c * swpTerm K (v n))) ≠ ∞ :=
    ne_top_of_le_ne_top hne (ENNReal.tsum_le_tsum hle)
  have h3 := (swpt_tsum_ofReal_ne_top_iff fun n =>
    mul_nonneg hc0.le (swpTerm_nonneg K (v n))).1 h2
  have h4 := h3.mul_left c⁻¹
  refine h4.congr fun n => ?_
  field_simp

end Cochrane.ZeroBound.TidyR11StochWerningPathsTail
