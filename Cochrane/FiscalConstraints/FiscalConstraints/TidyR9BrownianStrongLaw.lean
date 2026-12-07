/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FiscalConstraints.TidyR10DoobContinuous
import FiscalConstraints.TidyR7ItoSums
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Doob's inequality for Brownian motion and the strong law `W_t / t → 0`

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 6, §6.4.1, p. 197 (the
continuous-time AR(1) surplus `ds_t = −η(s_t − s̄) + σ_s dz_s`, driven by a Brownian motion
`z`). The almost-sure behaviour of debt (6.5) at `r = g` needs path control of the driving
motion: `W_t = o(t)`. This module proves it from Doob's `L²` maximal inequality
(`TidyR10DoobContinuous.doob_sq_pathSup`, copied from the Monetarism project).

## Main results

* `doob_sq_bm` (restated from the Monetarism project): `E[(sup_{[s,T]}|W|)²] ≤ 4E[W_T²]`.
* `doob_sq_bm_zero`: with `W_0 = 0`, `E[(sup_{[0,T]}|W|)²] ≤ 4T`.
* `prob_pathSup_gt_le`: Chebyshev, `P(sup_{[0,T]}|W| > c) ≤ 4T/c²`.
* `ae_eventually_pathSup_dyadic_le`: Borel–Cantelli on the dyadic blocks `[0, 2^{k+1}]`: almost
  surely, for every `ε > 0`, eventually `sup_{[0,2^{k+1}]}|W| ≤ ε2^k`.
* **`tendsto_bmReal_div`** (**the strong law for Brownian motion**): almost surely
  `W_t / t → 0` as `t → ∞`.
* Non-vacuity on the constructed motion: `bmPath_tendsto_div`.
-/

namespace Cochrane.FiscalConstraints.TidyR9BrownianStrongLaw

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.FiscalConstraints.TidyR7BrownianTools Cochrane.FiscalConstraints.TidyR7BrownianQV
  Cochrane.FiscalConstraints.TidyR7ItoSums Cochrane.FiscalConstraints.TidyR7CondDominated
  Cochrane.FiscalConstraints.TidyR10DoobContinuous
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ} {s T : ℝ}

/-- Cochrane (2023), A1 §1.6, p. 567: a path continuous on `[s, T]` is right-continuous on
`[s, T]` in the sense of `TidyR10DoobContinuous.doob_sq_pathSup`.
Restated from the Cochrane Monetarism project
(Cochrane.Monetarism.TidyR10DoobIto.rightCont_of_continuousOn). -/
theorem rightCont_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc s T)) :
    ∀ x ∈ Set.Icc s T, ContinuousWithinAt f (Set.Icc x T) x := fun x hx =>
  (hf x hx).mono (Set.Icc_subset_Icc_left hx.1)

/-- **Cochrane (2023), p. 197 and A1 §1.6, pp. 567–568: Doob's `L²` inequality for Brownian
motion.** For a pre-Brownian `W` with measurable values and a.s. continuous paths, any
admissible filtration and `s < T`, `(sup_{[s,T]}|W|)²` is integrable and
`E[(sup_{[s,T]}|W|)²] ≤ 4E[W_T²]`.
Restated from the Cochrane Monetarism project (Cochrane.Monetarism.TidyR10DoobIto.doob_sq_bm). -/
theorem doob_sq_bm (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω) (hsT : s < T) :
    Integrable (fun ω => pathSup s T (bmReal W) ω ^ 2) P ∧
      ∫ ω, pathSup s T (bmReal W) ω ^ 2 ∂P ≤ 4 * ∫ ω, bmReal W T ω ^ 2 ∂P := by
  have hmem : ∀ u, MemLp (bmReal W u) 2 P := fun u =>
    (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
  refine doob_sq_pathSup (𝓕 := 𝓕) hsT (fun u _ => h𝓕.adapted u) (fun u _ => hmem u)
    (fun u hu G hG _ => ?_) (fun _ _ => ae_of_all _ fun _ => rfl) ?_
  · exact integral_mul_incr hB hW h𝓕 hu.2 hG
  · filter_upwards [hcont] with ω hω
    exact rightCont_of_continuousOn (continuous_bmReal hω).continuousOn

/-- Cochrane (2023), p. 197: for a pre-Brownian `W` started at `0`, `E[W_T²] = T` (`T ≥ 0`). -/
theorem integral_bmReal_sq (hB : IsPreBrownianReal W P) (hW0 : ∀ ω, W 0 ω = 0) {T : ℝ}
    (hT : 0 ≤ T) : ∫ ω, bmReal W T ω ^ 2 ∂P = T := by
  have h2 := integral_incr_sq (W := W) (P := P) hB le_rfl hT
  simpa [incr, bmReal, hW0] using h2

/-- **Cochrane (2023), p. 197: Doob's inequality from `0`.** For a pre-Brownian `W` with
measurable values, a.s. continuous paths and `W_0 = 0`, and `T > 0`:
`(sup_{[0,T]}|W|)²` is integrable and `E[(sup_{[0,T]}|W|)²] ≤ 4T`. -/
theorem doob_sq_bm_zero (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {T : ℝ} (hT : 0 < T) :
    Integrable (fun ω => pathSup 0 T (bmReal W) ω ^ 2) P ∧
      ∫ ω, pathSup 0 T (bmReal W) ω ^ 2 ∂P ≤ 4 * T := by
  have h := doob_sq_bm hB hW (bmFiltrationReal_isBM hB hW) hcont hT
  rw [integral_bmReal_sq hB hW0 hT.le] at h
  exact h

/-- **Cochrane (2023), p. 197: the maximal tail bound.** Under the hypotheses of
`doob_sq_bm_zero`, for `c > 0`, `P(sup_{[0,T]}|W| > c) ≤ 4T/c²`. -/
theorem prob_pathSup_gt_le (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {T : ℝ} (hT : 0 < T)
    {c : ℝ} (hc : 0 < c) :
    P {ω | c < pathSup 0 T (bmReal W) ω} ≤ ENNReal.ofReal (4 * T / c ^ 2) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hint, hle⟩ := doob_sq_bm_zero hB hW hcont hW0 hT
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg
    (pathSup 0 T (bmReal W) ω)) hint (c ^ 2)
  have hsub : {ω | c < pathSup 0 T (bmReal W) ω} ⊆ {ω | c ^ 2 ≤ pathSup 0 T (bmReal W) ω ^ 2} :=
    fun ω hω => pow_le_pow_left₀ hc.le (le_of_lt hω) 2
  have hc2 : 0 < c ^ 2 := by positivity
  have hreal : P.real {ω | c ^ 2 ≤ pathSup 0 T (bmReal W) ω ^ 2} ≤ 4 * T / c ^ 2 := by
    rw [le_div_iff₀ hc2]
    linarith
  calc P {ω | c < pathSup 0 T (bmReal W) ω}
      ≤ P {ω | c ^ 2 ≤ pathSup 0 T (bmReal W) ω ^ 2} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | c ^ 2 ≤ pathSup 0 T (bmReal W) ω ^ 2}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (4 * T / c ^ 2) := ENNReal.ofReal_le_ofReal hreal

/-- **Cochrane (2023), p. 197: Borel–Cantelli on dyadic blocks.** Under the hypotheses of
`doob_sq_bm_zero`, for every `ε > 0`, almost surely `sup_{[0,2^{k+1}]}|W| ≤ ε2^k` for all large
`k` (the bounds `P(sup > ε2^k) ≤ (8/ε²)2^{−k}` are summable). -/
theorem ae_eventually_pathSup_dyadic_le (hB : IsPreBrownianReal W P)
    (hW : ∀ t, Measurable (W t)) (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω)
    (hW0 : ∀ ω, W 0 ω = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, pathSup 0 (2 ^ (k + 1)) (bmReal W) ω ≤ ε * 2 ^ k := by
  set A : ℕ → Set Ω := fun k => {ω | ε * 2 ^ k < pathSup 0 (2 ^ (k + 1)) (bmReal W) ω}
  have hA : ∀ k, P (A k) ≤ ENNReal.ofReal (8 / ε ^ 2 * (1 / 2) ^ k) := by
    intro k
    refine (prob_pathSup_gt_le hB hW hcont hW0 (by positivity) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [pow_succ, mul_pow, one_div, inv_pow]
    field_simp
    ring
  have hsum : Summable fun k : ℕ => 8 / ε ^ 2 * (1 / 2 : ℝ) ^ k :=
    summable_geometric_two.mul_left _
  have hfin : ∑' k, P (A k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hA)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  exact hω.mono fun k hk => not_lt.1 hk

/-- Cochrane (2023), p. 197 (deterministic step): if `w` is continuous and, for every
`m : ℕ`, `sup_{[0,2^{k+1}]}|w| ≤ 2^k/(m+1)` for all large `k`, then `w_t / t → 0`. -/
theorem tendsto_div_of_dyadic {X : ℝ → Ω → ℝ} {ω : Ω} (hc : Continuous fun t => X t ω)
    (h : ∀ m : ℕ, ∀ᶠ k : ℕ in atTop, pathSup 0 (2 ^ (k + 1)) X ω ≤ 1 / (m + 1) * 2 ^ k) :
    Tendsto (fun t => X t ω / t) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨K, hK⟩ := (h m).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ K)] with t ht
  have ht1 : 1 ≤ t := le_trans (one_le_pow₀ (by norm_num)) ht
  have ht0 : 0 < t := by linarith
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ht1 (by norm_num : (1 : ℝ) < 2)
  have hKk : K ≤ k := by
    by_contra hlt
    have : (2 : ℝ) ^ (k + 1) ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hmem : t ∈ Set.Icc (0 : ℝ) (2 ^ (k + 1)) := ⟨ht0.le, hk2.le⟩
  have habs := abs_le_pathSup_of_continuousOn (X := X) (ω := ω) hc.continuousOn hmem
  have hb := (habs.trans (hK k hKk)).trans
    (mul_le_mul_of_nonneg_left hk1 (by positivity : (0 : ℝ) ≤ 1 / (m + 1)))
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht0, div_lt_iff₀ ht0]
  calc |X t ω| ≤ 1 / (m + 1) * t := hb
    _ < ε * t := by
      have : (1 : ℝ) / ((m : ℝ) + 1) < ε := hm
      nlinarith

/-- **Cochrane (2023), p. 197: the strong law for Brownian motion.** For a pre-Brownian `W`
with measurable values, a.s. continuous paths and `W_0 = 0`, almost surely `W_t / t → 0` as
`t → ∞` (Doob's inequality on the dyadic blocks `[0, 2^{k+1}]` and Borel–Cantelli). -/
theorem tendsto_bmReal_div (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun t => bmReal W t ω / t) atTop (𝓝 0) := by
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ k : ℕ in atTop,
      pathSup 0 (2 ^ (k + 1)) (bmReal W) ω ≤ 1 / (m + 1) * 2 ^ k := by
    rw [ae_all_iff]
    intro m
    exact ae_eventually_pathSup_dyadic_le hB hW hcont hW0 (by positivity)
  filter_upwards [hall, hcont] with ω hω hcω
  exact tendsto_div_of_dyadic (continuous_bmReal hcω) hω

open Cochrane.FiscalConstraints.TidyR7BrownianExist
  Cochrane.FiscalConstraints.TidyR7BrownianSchauder

/-- **Cochrane (2023), p. 197 (non-vacuity): the strong law on the constructed motion.** For
`TidyR7BrownianExist.bmPath` on `TidyR7BrownianSchauder.gaussSeq`, almost surely `W_t / t → 0`. -/
theorem bmPath_tendsto_div :
    ∀ᵐ ω ∂gaussSeq, Tendsto (fun t => bmReal bmPath t ω / t) atTop (𝓝 0) :=
  tendsto_bmReal_div isPreBrownianReal_bmPath measurable_bmPath (ae_of_all _ continuous_bmPath)
    bmPath_zero

end Cochrane.FiscalConstraints.TidyR9BrownianStrongLaw
