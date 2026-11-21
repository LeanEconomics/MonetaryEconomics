/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR11StochWerningPathsCriterion
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor

/-!
# Loadings that die out: bounded and unbounded equilibria on bmPath

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, p. 474 ("do not
explode as time increases"), under uncertainty: instances of the exact criterion of
TidyR11StochWerningPathsCriterion on the constructed Brownian motion `bmPath`, at the book's
calibration (`ρ = 0.05`, `σ = κ = 1`, `T = 5`, `u_r = −2%`, `g = 0`).

* `swpiSqrt u = (1 + |u|)^{−1/2}`: tends to `0`, is NOT square integrable on `(0, ∞)`
  (`swpi_sqrt_not_summable`: the news `c_n ≈ 1/n` is not summable, so Doob's `L²` inequality does
  not apply), yet `SwpcVanish` holds (`exp(−K²(n+1))` is summable): **`bmPath_swpi_sqrt`**, the
  equilibrium inflation path is a.s. bounded and `π − wPi → 0`.
* `swpiLog u = (1 + log(1 + |u|))^{−1/4}`: tends to `0`, but `c_n ≥ (1 + log(n+2))^{−1/2}` dies
  out so slowly that `Σ exp(−K²/c_n) ≥ Σ 1/(n+2) = ∞` for every `K`: **`bmPath_swpi_log`**, the
  inflation path is a.s. unbounded above and below although the news vanishes; even the
  variance `V_t = E[ζ_t²]` tends to `0` (`swpi_var_tendsto`, `swpi_log_var_tendsto`), so the
  conjecture "unbounded iff `V_n ↛ 0`" is false.
* `swpiWindow = 1` where the fractional part of `u` is below `1/2`, else `0` (news on
  `[n, n + 1/2)` every period): measurable, not continuous (`swpi_window_not_continuousAt`),
  `c_n ≥ 1/2`: **`bmPath_swpi_window`**, a.s. unbounded above and below (the measurable,
  non-continuous case of TidyR10StochWerningUnboundedLoading's theorem).
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningPathsInstances

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR7StochWerningTrap
open Cochrane.ZeroBound.TidyR8StochWerningMartingale
open Cochrane.ZeroBound.TidyR9StochWerningInnovations
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR10DoobAugment Cochrane.ZeroBound.TidyR13MRepIntegral
open Cochrane.ZeroBound.TidyR7BrownianExist Cochrane.ZeroBound.TidyR7BrownianSchauder
open Cochrane.ZeroBound.TidyR11StochWerningPathsTail
  Cochrane.ZeroBound.TidyR11StochWerningPathsCriterion
open scoped NNReal ENNReal

/-! ## Tools -/

/-- Cochrane (2023), §20.2.2, p. 474 (tool): a pointwise upper bound `b² ≤ c` on `(n, n+1]`
bounds the news, `c_n ≤ c`. -/
theorem swpi_news_le {b : ℝ → ℝ} (hbm : Measurable b) (hb1 : ∀ u, |b u| ≤ 1) (n : ℕ) {c : ℝ}
    (hc : ∀ u ∈ Set.Ioc (n : ℝ) (n + 1), b u ^ 2 ≤ c) : swpcNews b n ≤ c := by
  have hi : IntegrableOn (fun u => b u ^ 2) (Set.Ioc (n : ℝ) (n + 1)) :=
    (MemLp.of_bound (p := 2) hbm.aestronglyMeasurable 1 (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs]; exact hb1 u)).integrable_sq
  have h := setIntegral_mono_on hi (integrableOn_const (C := c) (by simp)) measurableSet_Ioc hc
  rwa [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left,
    one_smul] at h

/-- Cochrane (2023), §20.2.2, p. 474 (tool): a pointwise lower bound `c ≤ b²` on `(n, n+1]`
bounds the news from below, `c ≤ c_n`. -/
theorem swpi_news_ge {b : ℝ → ℝ} (hbm : Measurable b) (hb1 : ∀ u, |b u| ≤ 1) (n : ℕ) {c : ℝ}
    (hc : ∀ u ∈ Set.Ioc (n : ℝ) (n + 1), c ≤ b u ^ 2) : c ≤ swpcNews b n := by
  have hi : IntegrableOn (fun u => b u ^ 2) (Set.Ioc (n : ℝ) (n + 1)) :=
    (MemLp.of_bound (p := 2) hbm.aestronglyMeasurable 1 (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs]; exact hb1 u)).integrable_sq
  have h := setIntegral_mono_on (integrableOn_const (C := c) (by simp)) hi measurableSet_Ioc hc
  rwa [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left,
    one_smul] at h

/-- Cochrane (2023), §20.2.2, p. 474 (tool): a sequence eventually at least `1/(n + 2)` is not
summable. -/
theorem swpi_not_summable_of_ge {f : ℕ → ℝ} {N : ℕ}
    (hf : ∀ n, N ≤ n → 1 / ((n : ℝ) + 2) ≤ f n) : ¬ Summable f := by
  intro hs
  have h1 : Summable fun n => f (n + N) := (summable_nat_add_iff N).2 hs
  have h2 : Summable fun n : ℕ => 1 / ((n + (N + 2) : ℕ) : ℝ) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
    have := hf (n + N) (by omega)
    push_cast at this ⊢
    rwa [show (n : ℝ) + (N + 2) = (n : ℝ) + N + 2 by ring]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (N + 2)).1 h2)

/-- Cochrane (2023), §20.2.2, p. 474 (tool): a criterion that holds for every `K` holds for
some `K`. -/
theorem swpi_bounded_of_vanish {b : ℝ → ℝ} (hb : SwpcVanish b) : SwpcBounded b :=
  ⟨1, one_pos, hb 1 one_pos⟩

/-! ## A loading that dies out like `u^{−1/2}`: bounded paths beyond `L²` -/

/-- Cochrane (2023), §20.2.2, p. 474: the loading `b(u) = (1 + |u|)^{−1/2}`. -/
noncomputable def swpiSqrt (u : ℝ) : ℝ := Real.sqrt (1 + |u|)⁻¹

/-- Cochrane (2023), §20.2.2, p. 474 (tool): `b² = (1 + |u|)^{−1}`. -/
theorem swpiSqrt_sq (u : ℝ) : swpiSqrt u ^ 2 = (1 + |u|)⁻¹ :=
  Real.sq_sqrt (inv_nonneg.2 (by positivity))

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the loading is continuous, `0 ≤ b ≤ 1`, and tends
to `0`. -/
theorem swpiSqrt_props : Continuous swpiSqrt ∧ (∀ u, |swpiSqrt u| ≤ 1) ∧
    Tendsto swpiSqrt atTop (𝓝 0) := by
  refine ⟨by unfold swpiSqrt; fun_prop (disch := intro x; positivity), fun u => ?_, ?_⟩
  · rw [swpiSqrt, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 (inv_le_one_of_one_le₀ (by linarith [abs_nonneg u]))
  · have h1 : Tendsto (fun u : ℝ => 1 + |u|) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop
    have h2 := (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero.comp h1)
    rw [Real.sqrt_zero] at h2
    exact h2

/-- **Cochrane (2023), §20.2.2, p. 474: the loading `(1 + |u|)^{−1/2}` is not square integrable
on `(0, ∞)`**: its news `c_n ≥ 1/(n+2)` is not summable. -/
theorem swpi_sqrt_not_summable : ¬ Summable (swpcNews swpiSqrt) := by
  obtain ⟨hc, hb1, -⟩ := swpiSqrt_props
  refine swpi_not_summable_of_ge (N := 0) fun n _ => swpi_news_ge hc.measurable hb1 n
    fun u hu => ?_
  rw [swpiSqrt_sq, abs_of_pos (lt_of_le_of_lt (Nat.cast_nonneg n) hu.1), one_div]
  exact inv_anti₀ (by linarith [hu.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by linarith [hu.2])

/-- **Cochrane (2023), §20.2.2, p. 474: the loading `(1 + |u|)^{−1/2}` satisfies the convergence
criterion**: `c_n ≤ 1/(n+1)`, so `exp(−K²/c_n) ≤ exp(−K²)^{n+1}`. -/
theorem swpi_sqrt_vanish : SwpcVanish swpiSqrt := by
  obtain ⟨hc, hb1, -⟩ := swpiSqrt_props
  intro K hK
  have hle : ∀ n : ℕ, swpcNews swpiSqrt n ≤ 1 / ((n : ℝ) + 1) := fun n =>
    swpi_news_le hc.measurable hb1 n fun u hu => by
      rw [swpiSqrt_sq, abs_of_pos (lt_of_le_of_lt (Nat.cast_nonneg n) hu.1), one_div]
      exact inv_anti₀ (by positivity) (by linarith [hu.1])
  have hgeo : Summable fun n : ℕ => Real.exp (-K ^ 2) ^ n * Real.exp (-K ^ 2) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by nlinarith))).mul_right _
  refine Summable.of_nonneg_of_le (fun n => swpTerm_nonneg _ _) (fun n => ?_) hgeo
  refine (swpTerm_mono K (hle n)).trans (le_of_eq ?_)
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  simp only [swpTerm, hpos, ↓reduceIte]
  rw [← pow_succ, ← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- **Cochrane (2023), §20.2.2, p. 474 (non-vacuity): news that dies out like `u^{−1/2}` gives
bounded paths converging to the perfect-foresight path.** On bmPath at the book's calibration,
the loading `b(u) = (1 + |u|)^{−1/2}` (`b → 0`, `b ∉ L²(0, ∞)`) gives a mean-square bounded
equilibrium for the completed filtration whose inflation path is almost surely bounded on
`[0, ∞)`, with `π_t − wPi(0)_t → 0`. -/
theorem bmPath_swpi_sqrt :
    Tendsto swpiSqrt atTop (𝓝 0) ∧ ¬ Summable (swpcNews swpiSqrt) ∧
    ∃ M : ℝ → (ℕ → ℝ) → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[gaussSeq]
        mrepInt gaussSeq (bmFiltrationReal bmPath measurable_bmPath) bmPath
          (fun v _ => loadH (lamb (1 / 20) 1 1) swpiSqrt v) 0 t) ∧
      IsStochEqm 1 (1 / 20) 1 gaussSeq (augment gaussSeq
          (bmFiltrationReal bmPath measurable_bmPath)) (fun _ => 0) (trapStep (-2 / 100) 5)
        (trapStep 0 5) (fun _ _ => 0)
        (zX 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M))
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      BddL2 gaussSeq (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      ∀ᵐ ω ∂gaussSeq,
        (BddAbove ((fun t => zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0
          (innovZeta (lamb (1 / 20) 1 1) M) t ω) '' Set.Ici 0) ∧
        BddBelow ((fun t => zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0
          (innovZeta (lamb (1 / 20) 1 1) M) t ω) '' Set.Ici 0)) ∧
        Tendsto (fun t => zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0
          (innovZeta (lamb (1 / 20) 1 1) M) t ω - wPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 t)
          atTop (𝓝 0) := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  obtain ⟨hc, hb1, hlim⟩ := swpiSqrt_props
  obtain ⟨M, hMI, -, heq, hbπ, -, h1, -, h3, -⟩ := swpc_loading_dichotomy hB measurable_bmPath
    h𝓕 (ae_of_all _ continuous_bmPath) one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0
    hc.measurable (B := 1) fun v _ => hb1 v
  refine ⟨hlim, swpi_sqrt_not_summable, M, hMI, heq, hbπ, ?_⟩
  filter_upwards [h1 (swpi_bounded_of_vanish swpi_sqrt_vanish), h3 swpi_sqrt_vanish]
    with ω hω1 hω3
  exact ⟨hω1.1, hω3⟩

/-! ## A loading that dies out like `(log u)^{−1/4}`: unbounded paths -/

/-- Cochrane (2023), §20.2.2, p. 474: the loading `b(u) = (1 + log(1 + |u|))^{−1/4}`. -/
noncomputable def swpiLog (u : ℝ) : ℝ := Real.sqrt (Real.sqrt (1 + Real.log (1 + |u|)))⁻¹

/-- Cochrane (2023), §20.2.2, p. 474 (tool): `1 ≤ 1 + log(1 + |u|)`. -/
theorem swpiLog_one_le (u : ℝ) : 1 ≤ 1 + Real.log (1 + |u|) := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + |u| by linarith [abs_nonneg u])
  linarith

/-- Cochrane (2023), §20.2.2, p. 474 (tool): `b² = (1 + log(1 + |u|))^{−1/2}`. -/
theorem swpiLog_sq (u : ℝ) : swpiLog u ^ 2 = (Real.sqrt (1 + Real.log (1 + |u|)))⁻¹ :=
  Real.sq_sqrt (inv_nonneg.2 (Real.sqrt_nonneg _))

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the loading is continuous, `0 ≤ b ≤ 1`, and tends
to `0`. -/
theorem swpiLog_props : Continuous swpiLog ∧ (∀ u, |swpiLog u| ≤ 1) ∧
    Tendsto swpiLog atTop (𝓝 0) := by
  have hpos : ∀ u : ℝ, 0 < 1 + |u| := fun u => by positivity
  have hlogc : Continuous fun u : ℝ => Real.log (1 + |u|) :=
    Continuous.log (by fun_prop) fun u => (hpos u).ne'
  have hsq1 : ∀ u, 1 ≤ Real.sqrt (1 + Real.log (1 + |u|)) := fun u =>
    Real.one_le_sqrt.2 (swpiLog_one_le u)
  refine ⟨?_, fun u => ?_, ?_⟩
  · unfold swpiLog
    refine Real.continuous_sqrt.comp (Continuous.inv₀ (by fun_prop) fun u => ?_)
    exact (lt_of_lt_of_le one_pos (hsq1 u)).ne'
  · rw [swpiLog, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 (inv_le_one_of_one_le₀ (hsq1 u))
  · have h1 : Tendsto (fun u : ℝ => 1 + Real.log (1 + |u|)) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop))
    have h2 := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1))
    rw [Real.sqrt_zero] at h2
    exact h2

/-- Cochrane (2023), §20.2.2, p. 474 (tool): `K²√(1 + y) ≤ y` once `y ≥ K⁴ + 1`. -/
theorem swpi_sqrt_le {K y : ℝ} (hy : (K ^ 2) ^ 2 + 1 ≤ y) :
    K ^ 2 * Real.sqrt (1 + y) ≤ y := by
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  have hK4 : 0 ≤ (K ^ 2) ^ 2 := by positivity
  have h1 : (K ^ 2) ^ 2 * (1 + y) ≤ y ^ 2 := by nlinarith
  calc K ^ 2 * Real.sqrt (1 + y) = Real.sqrt ((K ^ 2) ^ 2) * Real.sqrt (1 + y) := by
        rw [Real.sqrt_sq (by positivity)]
    _ = Real.sqrt ((K ^ 2) ^ 2 * (1 + y)) := (Real.sqrt_mul hK4 _).symm
    _ ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt h1
    _ = y := Real.sqrt_sq hy0

/-- **Cochrane (2023), §20.2.2, p. 474: the loading `(1 + log(1 + |u|))^{−1/4}` violates the
boundedness criterion**: `c_n ≥ (1 + log(n+2))^{−1/2}`, so `exp(−K²/c_n) ≥ 1/(n+2)` for large
`n`, for every `K`. -/
theorem swpi_log_not_bounded : ¬ SwpcBounded swpiLog := by
  obtain ⟨hc, hb1, -⟩ := swpiLog_props
  rintro ⟨K, hK, hs⟩
  have hge : ∀ n : ℕ, (Real.sqrt (1 + Real.log ((n : ℝ) + 2)))⁻¹ ≤ swpcNews swpiLog n :=
    fun n => swpi_news_ge hc.measurable hb1 n fun u hu => by
      have hu0 : 0 < u := lt_of_le_of_lt (Nat.cast_nonneg n) hu.1
      have h1 : 1 ≤ 1 + Real.log (1 + u) := by
        have := swpiLog_one_le u
        rwa [abs_of_pos hu0] at this
      rw [swpiLog_sq, abs_of_pos hu0]
      refine inv_anti₀ (lt_of_lt_of_le one_pos (Real.one_le_sqrt.2 h1)) (Real.sqrt_le_sqrt ?_)
      have := Real.log_le_log (by positivity : (0 : ℝ) < 1 + u)
        (by linarith [hu.2] : 1 + u ≤ (n : ℝ) + 2)
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp ((K ^ 2) ^ 2 + 1))
  refine swpi_not_summable_of_ge (f := fun n => swpTerm K (swpcNews swpiLog n)) (N := N)
    (fun n hn => ?_) hs
  have hm : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hsq : 0 < Real.sqrt (1 + Real.log ((n : ℝ) + 2)) :=
    lt_of_lt_of_le one_pos (Real.one_le_sqrt.2 (by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith); linarith))
  have h1 := swpTerm_mono K (hge n)
  have h2 : swpTerm K (Real.sqrt (1 + Real.log ((n : ℝ) + 2)))⁻¹ =
      Real.exp (-(K ^ 2 * Real.sqrt (1 + Real.log ((n : ℝ) + 2)))) := by
    simp only [swpTerm, inv_pos.2 hsq, ↓reduceIte, div_inv_eq_mul]
  have hlog : (K ^ 2) ^ 2 + 1 ≤ Real.log ((n : ℝ) + 2) := by
    rw [Real.le_log_iff_exp_le hm]
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h3 : 1 / ((n : ℝ) + 2) ≤
      Real.exp (-(K ^ 2 * Real.sqrt (1 + Real.log ((n : ℝ) + 2)))) := by
    rw [one_div, ← Real.exp_log hm, ← Real.exp_neg]
    rw [Real.exp_log hm]
    exact Real.exp_le_exp.2 (neg_le_neg (swpi_sqrt_le hlog))
  rw [h2] at h1
  exact h3.trans h1

/-- **Cochrane (2023), §20.2.2, p. 474 (non-vacuity): news that dies out too slowly still gives
unbounded paths.** On bmPath at the book's calibration, the loading
`b(u) = (1 + log(1 + |u|))^{−1/4}` (`b → 0`) gives a mean-square bounded equilibrium for the
completed filtration whose inflation path is almost surely unbounded above and below on
`[0, ∞)`. So `b → 0`, and even `∫_n^{n+1} b² → 0`, does not make the paths bounded. -/
theorem bmPath_swpi_log :
    Tendsto swpiLog atTop (𝓝 0) ∧
    ∃ M : ℝ → (ℕ → ℝ) → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[gaussSeq]
        mrepInt gaussSeq (bmFiltrationReal bmPath measurable_bmPath) bmPath
          (fun v _ => loadH (lamb (1 / 20) 1 1) swpiLog v) 0 t) ∧
      IsStochEqm 1 (1 / 20) 1 gaussSeq (augment gaussSeq
          (bmFiltrationReal bmPath measurable_bmPath)) (fun _ => 0) (trapStep (-2 / 100) 5)
        (trapStep 0 5) (fun _ _ => 0)
        (zX 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M))
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      BddL2 gaussSeq (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      ∀ᵐ ω ∂gaussSeq,
        ¬ BddAbove ((fun t => zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0
          (innovZeta (lamb (1 / 20) 1 1) M) t ω) '' Set.Ici 0) ∧
        ¬ BddBelow ((fun t => zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0
          (innovZeta (lamb (1 / 20) 1 1) M) t ω) '' Set.Ici 0) := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  obtain ⟨hc, hb1, hlim⟩ := swpiLog_props
  obtain ⟨M, hMI, -, heq, hbπ, -, -, h2, -, -⟩ := swpc_loading_dichotomy hB measurable_bmPath
    h𝓕 (ae_of_all _ continuous_bmPath) one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0
    hc.measurable (B := 1) fun v _ => hb1 v
  refine ⟨hlim, M, hMI, heq, hbπ, ?_⟩
  filter_upwards [h2 swpi_log_not_bounded] with ω hω
  exact hω.1

/-! ## The variance of the innovation can vanish while the paths are unbounded -/

/-- **Cochrane (2023), §20.2.2, p. 474: a loading tending to zero makes the variance of the
innovation vanish.** For measurable `b` with `|b| ≤ 1` and `b(u) → 0`, and `λ > 0`,
`V_t = e^{−2λt}∫_0^t e^{2λu}b(u)² du → 0`. (`V_t = E[ζ_t²]`,
`TidyR10StochWerningLocLoading.swloc_loading`.) -/
theorem swpi_var_tendsto {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hb1 : ∀ u, |b u| ≤ 1) (hlim : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun t => Real.exp (-(lam * t)) ^ 2 * ∫ u in (0 : ℝ)..t, loadH lam b u ^ 2)
      atTop (𝓝 0) := by
  have hint : ∀ a c : ℝ, IntervalIntegrable (fun u => loadH lam b u ^ 2) volume a c := by
    intro a c
    refine ((by fun_prop : Continuous fun u => Real.exp (lam * u) ^ 2).intervalIntegrable a c
      ).mono_fun ((by unfold loadH; fun_prop : Measurable fun u => loadH lam b u ^ 2)
        |>.aestronglyMeasurable) (ae_of_all _ fun u => ?_)
    simp only [loadH, mul_pow, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have : b u ^ 2 ≤ 1 := by nlinarith [hb1 u, abs_nonneg (b u), sq_abs (b u)]
    nlinarith [sq_nonneg (Real.exp (lam * u))]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hb2 : Tendsto (fun u => b u ^ 2) atTop (𝓝 0) := by simpa using hlim.pow 2
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hb2.eventually (gt_mem_nhds
    (show (0 : ℝ) < lam * ε by positivity)))
  set N := max N0 0 with hN
  have hN0' : 0 ≤ N := le_max_right _ _
  set A := N * Real.exp (lam * N) ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have hdec : Tendsto (fun t => Real.exp (-(lam * t)) ^ 2 * A) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => Real.exp (-(lam * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop hlam))
    simpa using (h1.pow 2).mul_const A
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 (hdec.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max T1 N, fun t ht => ?_⟩
  have htN : N ≤ t := le_trans (le_max_right _ _) ht
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 0 N) (hint N t)
  have hI1 : ∫ u in (0 : ℝ)..N, loadH lam b u ^ 2 ≤ A := by
    have h := intervalIntegral.integral_mono_on hN0' (hint 0 N)
      (intervalIntegrable_const (c := Real.exp (lam * N) ^ 2)) fun u hu => by
        simp only [loadH, mul_pow]
        have hb : b u ^ 2 ≤ 1 := by nlinarith [hb1 u, abs_nonneg (b u), sq_abs (b u)]
        have he : Real.exp (lam * u) ^ 2 ≤ Real.exp (lam * N) ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by nlinarith [hu.2])) 2
        nlinarith [sq_nonneg (Real.exp (lam * u))]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    exact h
  have hI2 : ∫ u in N..t, loadH lam b u ^ 2 ≤ ε / 2 * Real.exp (lam * t) ^ 2 * 2 / 2 := by
    have h := intervalIntegral.integral_mono_on htN (hint N t)
      (((by fun_prop : Continuous fun u => lam * ε * Real.exp (lam * u) ^ 2)).intervalIntegrable
        N t) fun u hu => by
        simp only [loadH, mul_pow]
        have hb := (hN0 u (le_trans (le_max_left _ _) hu.1)).le
        nlinarith [sq_nonneg (Real.exp (lam * u))]
    rw [intervalIntegral.integral_const_mul,
      Cochrane.ZeroBound.TidyR7OrnsteinUhlenbeck.integral_exp_sq hlam.ne'] at h
    refine h.trans ?_
    have he : Real.exp (2 * lam * t) = Real.exp (lam * t) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [he]
    have hpos : 0 < Real.exp (2 * lam * N) := Real.exp_pos _
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h5 := mul_pos (mul_pos hlam hε) hpos
    have e5 : ε / 2 * Real.exp (lam * t) ^ 2 * 2 / 2 * (2 * lam) =
        lam * ε * Real.exp (lam * t) ^ 2 := by ring
    rw [e5]
    nlinarith [h5]
  have hV0 : 0 ≤ Real.exp (-(lam * t)) ^ 2 * ∫ u in (0 : ℝ)..t, loadH lam b u ^ 2 :=
    mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg (le_trans hN0' htN)
      fun _ _ => sq_nonneg _)
  rw [Real.dist_0_eq_abs, abs_of_nonneg hV0, ← hsplit, mul_add]
  have hc : Real.exp (-(lam * t)) ^ 2 * Real.exp (lam * t) ^ 2 = 1 := by
    rw [← mul_pow, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_pow]
  have h3 : Real.exp (-(lam * t)) ^ 2 * ∫ u in N..t, loadH lam b u ^ 2 ≤ ε / 2 := by
    calc Real.exp (-(lam * t)) ^ 2 * ∫ u in N..t, loadH lam b u ^ 2
        ≤ Real.exp (-(lam * t)) ^ 2 * (ε / 2 * Real.exp (lam * t) ^ 2 * 2 / 2) :=
          mul_le_mul_of_nonneg_left hI2 (sq_nonneg _)
      _ = ε / 2 * (Real.exp (-(lam * t)) ^ 2 * Real.exp (lam * t) ^ 2) := by ring
      _ = ε / 2 := by rw [hc, mul_one]
  have h4 : Real.exp (-(lam * t)) ^ 2 * ∫ u in (0 : ℝ)..N, loadH lam b u ^ 2 < ε / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hI1 (sq_nonneg _))
      (hT1 t (le_trans (le_max_left _ _) ht))
  linarith

/-- **Cochrane (2023), §20.2.2, p. 474: the variance of the innovation is no guide to
boundedness (correction to our earlier conjecture "unbounded iff `V_n ↛ 0`").** For the loading
`swpiLog`, `V_t = E[ζ_t²] = e^{−2λt}∫_0^t e^{2λu}b² → 0` (`swpi_var_tendsto`), yet the paths
are almost surely unbounded above and below (`bmPath_swpi_log`, `swpi_log_not_bounded`). -/
theorem swpi_log_var_tendsto {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t => Real.exp (-(lam * t)) ^ 2 * ∫ u in (0 : ℝ)..t, loadH lam swpiLog u ^ 2)
      atTop (𝓝 0) ∧ ¬ SwpcBounded swpiLog := by
  obtain ⟨hc, hb1, hlim⟩ := swpiLog_props
  exact ⟨swpi_var_tendsto hlam hc.measurable hb1 hlim, swpi_log_not_bounded⟩

/-! ## A measurable, non-continuous loading: news on half of every period -/

/-- Cochrane (2023), §20.2.2, p. 474 and p. 476 (news that switches on and off): the loading
`b(u) = 1` when the fractional part of `u` is below `1/2`, else `0`. -/
noncomputable def swpiWindow (u : ℝ) : ℝ :=
  Set.indicator {v : ℝ | Int.fract v < 1 / 2} (fun _ => 1) u

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the window loading is measurable with
`0 ≤ b ≤ 1`. -/
theorem swpiWindow_props : Measurable swpiWindow ∧ ∀ u, |swpiWindow u| ≤ 1 := by
  refine ⟨measurable_const.indicator (measurableSet_lt measurable_fract measurable_const),
    fun u => ?_⟩
  unfold swpiWindow Set.indicator
  split_ifs <;> simp

/-- Cochrane (2023), §20.2.2, p. 474 (tool): on `(n, n + 1/2)` the window loading is `1`. -/
theorem swpiWindow_eq_one (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (n : ℝ) (n + 1 / 2)) :
    swpiWindow u = 1 := by
  have hfl : ⌊u⌋ = (n : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hu.1, hu.2]
  have hfr : Int.fract u < 1 / 2 := by
    rw [Int.fract, hfl]; push_cast; linarith [hu.2]
  rw [swpiWindow, Set.indicator_of_mem (show u ∈ {v : ℝ | Int.fract v < 1 / 2} from hfr)]

/-- **Cochrane (2023), §20.2.2, p. 474: the window loading violates the boundedness
criterion**: `c_n ≥ 1/2` for every `n`. -/
theorem swpi_window_not_bounded : ¬ SwpcBounded swpiWindow := by
  obtain ⟨hm, hb1⟩ := swpiWindow_props
  refine swpc_not_bounded_of_frequently (c := 1 / 2) (by norm_num)
    (Frequently.of_forall fun n => ?_)
  have hi : IntegrableOn (fun u => swpiWindow u ^ 2) (Set.Ioc (n : ℝ) (n + 1)) :=
    (MemLp.of_bound (p := 2) hm.aestronglyMeasurable 1 (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs]; exact hb1 u)).integrable_sq
  have h1 : ∫ u in Set.Ioo (n : ℝ) (n + 1 / 2), swpiWindow u ^ 2 ≤ swpcNews swpiWindow n :=
    setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall fun u hu => ⟨hu.1, by linarith [hu.2]⟩)
  have h2 : ∫ u in Set.Ioo (n : ℝ) (n + 1 / 2), swpiWindow u ^ 2 = 1 / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (1 : ℝ)) fun u hu => by
        simp only [swpiWindow_eq_one n hu, one_pow],
      setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul, mul_one]
    ring
  linarith

/-- Cochrane (2023), §20.2.2, p. 474 (non-vacuity, tool): the window loading jumps at `1/2`, so
it is not continuous. -/
theorem swpi_window_not_continuousAt : ¬ ContinuousAt swpiWindow (1 / 2) := by
  intro h
  have hv : swpiWindow (1 / 2) = 0 := by
    have : ¬ Int.fract (1 / 2 : ℝ) < 1 / 2 := by
      rw [Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩]; exact lt_irrefl _
    rw [swpiWindow, Set.indicator_of_notMem (show (1 / 2 : ℝ) ∉ {v : ℝ | Int.fract v < 1 / 2}
      from this)]
  have h1 : Tendsto swpiWindow (𝓝[<] (1 / 2)) (𝓝 0) := by
    have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 / 2)))
    rwa [hv] at this
  have h0 : Tendsto swpiWindow (𝓝[<] (1 / 2)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    have := swpiWindow_eq_one 0 (u := x) (by simpa using hx)
    exact this.symm
  exact one_ne_zero (tendsto_nhds_unique h0 h1)

/-- **Cochrane (2023), §20.2.2, p. 474 (non-vacuity): a measurable, non-continuous loading that
keeps delivering news.** On bmPath at the book's calibration, the window loading (news on
`[n, n + 1/2)` every period) gives a mean-square bounded equilibrium for the completed filtration
whose inflation path is almost surely unbounded above and below on `[0, ∞)`. -/
theorem bmPath_swpi_window :
    ¬ ContinuousAt swpiWindow (1 / 2) ∧
    ∃ M : ℝ → (ℕ → ℝ) → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[gaussSeq]
        mrepInt gaussSeq (bmFiltrationReal bmPath measurable_bmPath) bmPath
          (fun v _ => loadH (lamb (1 / 20) 1 1) swpiWindow v) 0 t) ∧
      IsStochEqm 1 (1 / 20) 1 gaussSeq (augment gaussSeq
          (bmFiltrationReal bmPath measurable_bmPath)) (fun _ => 0) (trapStep (-2 / 100) 5)
        (trapStep 0 5) (fun _ _ => 0)
        (zX 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M))
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      BddL2 gaussSeq (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      ∀ᵐ ω ∂gaussSeq,
        ¬ BddAbove ((fun t => zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0
          (innovZeta (lamb (1 / 20) 1 1) M) t ω) '' Set.Ici 0) ∧
        ¬ BddBelow ((fun t => zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0
          (innovZeta (lamb (1 / 20) 1 1) M) t ω) '' Set.Ici 0) := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  obtain ⟨hm, hb1⟩ := swpiWindow_props
  obtain ⟨M, hMI, -, heq, hbπ, -, -, h2, -, -⟩ := swpc_loading_dichotomy hB measurable_bmPath
    h𝓕 (ae_of_all _ continuous_bmPath) one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0
    hm (B := 1) fun v _ => hb1 v
  refine ⟨swpi_window_not_continuousAt, M, hMI, heq, hbπ, ?_⟩
  filter_upwards [h2 swpi_window_not_bounded] with ω hω
  exact hω.1

end Cochrane.ZeroBound.TidyR11StochWerningPathsInstances
