/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR13MRepIntegral
import ZeroBound.TidyR10DoobAugment

/-!
# The conditional Itô isometry on the extended integrand class

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, pp. 474–476
("multiple forward-stable equilibrium inflation paths, indexed by the free constant `C`",
p. 475). Tools for localising the representation `M_t = M_0 + ∫_0^t H dW` of the martingales
that index the equilibria of the trap experiment (TidyR11StochWerningLocalRep): the integrals
of the extended class of `TidyR13MRepIntegral` over `[a, b]` are orthogonal to the past in the
strong sense that, for every event `A` known at `a`,
`E[1_A (∫_a^b K dW)²] = E[1_A ∫_a^b K² du]`.

## Main results

* `swlisom_L2Tendsto_mul`: mean-square convergence survives multiplication by a bounded
  measurable factor (on any measure space).
* `swlisom_ms_mul`, `swlisom_itoInt_mul`: for `Z` bounded and `𝓕_a`-measurable, `Z G` is a
  mean-square continuous integrand on `[a, b]` and `∫_a^b Z G dW = Z ∫_a^b G dW` a.s.
* `swlisom_mrep_mul`: the same on the extended class (`mrepInt`).
* **`swlisom_cond_isometry`**: `∫_A (∫_a^b K dW)² dP = ∫ K² d(Leb_{(a, b]} ⊗ P|_A)` for
  `A ∈ 𝓕_a`; `swlisom_cond_isometry_augment`: the same for `A` in the completed filtration.
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningLocalIsom

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.TidyR7StieltjesSums
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR7ItoL2 Cochrane.ZeroBound.TidyR7ItoSums
  Cochrane.ZeroBound.TidyR7ItoIntegral Cochrane.ZeroBound.TidyR7ItoUnbounded
  Cochrane.ZeroBound.TidyR10DoobAugment Cochrane.ZeroBound.TidyR13MRepIntegral
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-- Cochrane (2023), §20.2.2, p. 475 (tool): **a bounded factor preserves mean-square
convergence**: if `X_k → Y` in `L²(μ)` and `Z` is measurable with `|Z| ≤ C`, then
`Z X_k → Z Y` in `L²(μ)`. -/
theorem swlisom_L2Tendsto_mul {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {X : ℕ → α → ℝ} {Y : α → ℝ} (h : L2Tendsto μ X Y) {Z : α → ℝ}
    (hZm : AEStronglyMeasurable Z μ) {C : ℝ} (hC : ∀ x, |Z x| ≤ C) :
    L2Tendsto μ (fun k x => Z x * X k x) (fun x => Z x * Y x) := by
  have hmem : ∀ {f : α → ℝ}, MemLp f 2 μ → MemLp (fun x => Z x * f x) 2 μ := fun hf =>
    (hf.const_mul C).of_le (hZm.mul hf.aestronglyMeasurable) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) (abs_nonneg _))
  refine ⟨fun k => hmem (h.1 k), hmem h.2.1, ?_⟩
  have hle : ∀ k, ∫ x, (Z x * X k x - Z x * Y x) ^ 2 ∂μ ≤
      C ^ 2 * ∫ x, (X k x - Y x) ^ 2 ∂μ := fun k => by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (((h.1 k).sub h.2.1).integrable_sq.const_mul _) (Eventually.of_forall fun x => ?_)
    have hZ2 : Z x ^ 2 ≤ C ^ 2 := by
      have := hC x
      nlinarith [abs_nonneg (Z x), sq_abs (Z x)]
    simp only
    rw [show Z x * X k x - Z x * Y x = Z x * (X k x - Y x) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_right hZ2 (sq_nonneg _)
  have hlim : Tendsto (fun k => C ^ 2 * ∫ x, (X k x - Y x) ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa using h.2.2.const_mul (C ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k => integral_nonneg fun _ => sq_nonneg _) hle

/-- Cochrane (2023), §20.2.2, p. 475 (tool): for `Z` bounded and `𝓕_a`-measurable, `Z G` is a
mean-square continuous integrand on `[a, b]` when `G` is. -/
theorem swlisom_ms_mul {G : ℝ → Ω → ℝ} {a b : ℝ} (hG : MSIntegrand P 𝓕 G a b) {Z : Ω → ℝ}
    (hZ : StronglyMeasurable[𝓕 a] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C) :
    MSIntegrand P 𝓕 (fun u ω => Z ω * G u ω) a b where
  adapted u hu := (hZ.mono (𝓕.mono hu.1)).mul (hG.adapted u hu)
  memLp u hu := ((hG.memLp u hu).const_mul C).of_le
    ((hZ.mono (𝓕.le a)).aestronglyMeasurable.mul (hG.memLp u hu).aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) (abs_nonneg _))
  cont ε hε := by
    obtain ⟨δ, hδ, hδε⟩ := hG.cont (ε / (C ^ 2 + 1)) (by positivity)
    refine ⟨δ, hδ, fun u hu v hv huv => ?_⟩
    have hint := ((hG.memLp u hu).sub (hG.memLp v hv)).integrable_sq
    calc ∫ ω, (Z ω * G u ω - Z ω * G v ω) ^ 2 ∂P
        ≤ ∫ ω, (C ^ 2 + 1) * (G u ω - G v ω) ^ 2 ∂P := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
            (hint.const_mul _) (Eventually.of_forall fun ω => ?_)
          have hZ2 : Z ω ^ 2 ≤ C ^ 2 + 1 := by
            have := hC ω
            nlinarith [abs_nonneg (Z ω), sq_abs (Z ω)]
          simp only
          rw [show Z ω * G u ω - Z ω * G v ω = Z ω * (G u ω - G v ω) by ring, mul_pow]
          exact mul_le_mul_of_nonneg_right hZ2 (sq_nonneg _)
      _ = (C ^ 2 + 1) * ∫ ω, (G u ω - G v ω) ^ 2 ∂P := integral_const_mul _ _
      _ ≤ (C ^ 2 + 1) * (ε / (C ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left (hδε u hu v hv huv) (by positivity)
      _ = ε := by field_simp

/-- Cochrane (2023), §20.2.2, p. 475 (tool): **`∫_a^b Z G dW = Z ∫_a^b G dW`** a.s. for `Z`
bounded and `𝓕_a`-measurable and `G` mean-square continuous on `[a, b]`, `0 ≤ a`. -/
theorem swlisom_itoInt_mul (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {G : ℝ → Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hG : MSIntegrand P 𝓕 G a b) {Z : Ω → ℝ} (hZ : StronglyMeasurable[𝓕 a] Z) {C : ℝ}
    (hC : ∀ ω, |Z ω| ≤ C) :
    itoInt P 𝓕 W (fun u ω => Z ω * G u ω) a b =ᵐ[P] fun ω => Z ω * itoInt P 𝓕 W G a b ω := by
  rcases le_or_gt b a with hba | hab
  · rw [itoInt_of_le hba, itoInt_of_le hba]
    exact Eventually.of_forall fun ω => by simp
  have h1 := L2Tendsto_dyadic_ms hB hW h𝓕 ha hab (swlisom_ms_mul hG hZ hC)
  have h2 := swlisom_L2Tendsto_mul (L2Tendsto_dyadic_ms hB hW h𝓕 ha hab hG)
    (hZ.mono (𝓕.le a)).aestronglyMeasurable hC
  have e : ∀ k, itoSum W (fun u ω => Z ω * G u ω) (dyadic hab k) =
      fun ω => Z ω * itoSum W G (dyadic hab k) ω := fun k => by
    funext ω
    simp only [itoSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e] at h1
  exact ae_eq_of_L2Tendsto h1 h2

/-- **Cochrane (2023), §20.2.2, p. 475 (tool): a bounded factor known at `a` comes out of the
extended integral.** For `K` in the extended class on `[a, b]`, `0 ≤ a`, and `Z` bounded and
`𝓕_a`-measurable, `Z K` is in the class and `∫_a^b Z K dW = Z ∫_a^b K dW` a.s. -/
theorem swlisom_mrep_mul (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {K : ℝ → Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hK : MRepIntegrand P 𝓕 K a b) {Z : Ω → ℝ} (hZ : StronglyMeasurable[𝓕 a] Z) {C : ℝ}
    (hC : ∀ ω, |Z ω| ≤ C) :
    MRepIntegrand P 𝓕 (fun u ω => Z ω * K u ω) a b ∧
      mrepInt P 𝓕 W (fun u ω => Z ω * K u ω) a b =ᵐ[P] fun ω => Z ω * mrepInt P 𝓕 W K a b ω := by
  obtain ⟨G, hGms, hGm, hGL⟩ := hK
  have hZm : Measurable Z := (hZ.mono (𝓕.le a)).measurable
  have hApp : MRepApprox P 𝓕 (fun u ω => Z ω * K u ω) a b (fun n u ω => Z ω * G n u ω) := by
    refine ⟨fun n => swlisom_ms_mul (hGms n) hZ hC, fun n => ?_, ?_⟩
    · exact (hZm.comp measurable_snd).mul (hGm n)
    · exact swlisom_L2Tendsto_mul (Z := fun x : ℝ × Ω => Z x.2) hGL
        (hZm.comp measurable_snd).aestronglyMeasurable (fun x => hC x.2)
  refine ⟨⟨_, hApp⟩, ?_⟩
  have h1 := (mrep_spec hB hW h𝓕 ha hApp).2
  have h2 := swlisom_L2Tendsto_mul (mrep_spec hB hW h𝓕 ha ⟨hGms, hGm, hGL⟩).2
    hZm.aestronglyMeasurable hC
  exact ae_eq_of_L2Tendsto h1 (h2.congr_seq fun n =>
    (swlisom_itoInt_mul hB hW h𝓕 ha (hGms n) hZ hC).symm)

/-- **Cochrane (2023), §20.2.2, p. 475 (tool): the conditional Itô isometry.** For `K` in the
extended class on `[a, b]`, `0 ≤ a`, and `B ∈ 𝓕_a`,
`∫_B (∫_a^b K dW)² dP = ∫ K² d(Leb_{(a, b]} ⊗ P|_B)`. -/
theorem swlisom_cond_isometry (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {K : ℝ → Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hK : MRepIntegrand P 𝓕 K a b) {B : Set Ω} (hBm : MeasurableSet[𝓕 a] B) :
    ∫ ω in B, mrepInt P 𝓕 W K a b ω ^ 2 ∂P =
      ∫ x, Function.uncurry K x ^ 2 ∂((volume.restrict (Set.Ioc a b)).prod (P.restrict B)) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hZ : StronglyMeasurable[𝓕 a] (B.indicator fun _ => (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hBm
  have hC : ∀ ω, |B.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := fun ω => by
    by_cases h : ω ∈ B <;> simp [h]
  obtain ⟨hZK, hrep⟩ := swlisom_mrep_mul hB hW h𝓕 ha hK hZ hC
  have hiso := mrep_isometry hB hW h𝓕 ha hZK
  have hB' : MeasurableSet B := 𝓕.le a _ hBm
  have hl : ∫ ω, mrepInt P 𝓕 W (fun u ω => B.indicator (fun _ => (1 : ℝ)) ω * K u ω) a b ω ^ 2
      ∂P = ∫ ω in B, mrepInt P 𝓕 W K a b ω ^ 2 ∂P := by
    rw [integral_congr_ae (hrep.mono fun ω hω => by rw [hω]), ← integral_indicator hB']
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ B <;> simp [h]
  have hS : MeasurableSet (Set.univ ×ˢ B : Set (ℝ × Ω)) := MeasurableSet.univ.prod hB'
  have hr : ∫ x, Function.uncurry (fun u ω => B.indicator (fun _ => (1 : ℝ)) ω * K u ω) x ^ 2
      ∂mrepMeasure P a b =
      ∫ x, Function.uncurry K x ^ 2 ∂((volume.restrict (Set.Ioc a b)).prod (P.restrict B)) := by
    have e : (volume.restrict (Set.Ioc a b)).prod (P.restrict B) =
        (mrepMeasure P a b).restrict (Set.univ ×ˢ B) := by
      rw [mrepMeasure, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [e, ← integral_indicator hS]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h : x.2 ∈ B
    · have hx : x ∈ (Set.univ ×ˢ B : Set (ℝ × Ω)) := ⟨trivial, h⟩
      simp [Function.uncurry, h, hx]
    · have hx : x ∉ (Set.univ ×ˢ B : Set (ℝ × Ω)) := fun hx => h hx.2
      simp [Function.uncurry, h, hx]
  rw [← hl, hiso, hr]

/-- **Cochrane (2023), §20.2.2, p. 475 (tool): the conditional Itô isometry for the completed
filtration.** `swlisom_cond_isometry` for `A` in `(augment P 𝓕)_a` (an `𝓕_a`-set up to a null
set). -/
theorem swlisom_cond_isometry_augment (hB : IsPreBrownianReal W P)
    (hW : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration P W 𝓕) {K : ℝ → Ω → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hK : MRepIntegrand P 𝓕 K a b) {A : Set Ω}
    (hAm : MeasurableSet[augment P 𝓕 a] A) :
    ∫ ω in A, mrepInt P 𝓕 W K a b ω ^ 2 ∂P =
      ∫ x, Function.uncurry K x ^ 2 ∂((volume.restrict (Set.Ioc a b)).prod (P.restrict A)) := by
  obtain ⟨-, B, hBm, hAB⟩ := hAm
  rw [setIntegral_congr_set hAB, Measure.restrict_congr_set hAB]
  exact swlisom_cond_isometry hB hW h𝓕 ha hK hBm

end Cochrane.ZeroBound.TidyR11StochWerningLocalIsom
