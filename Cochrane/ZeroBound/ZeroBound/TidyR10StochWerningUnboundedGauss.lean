/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR7OUSampled

/-!
# Wiener integrals of continuous deterministic integrands are jointly Gaussian

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, p. 474 ("do not
explode as time increases"), under uncertainty: the tools for the innovations of the
equilibria with a time-varying deterministic loading `b(u)`.

TidyR7WienerGaussian proves that Wiener integrals `∫_s^t h dW` of `C¹` integrands are Gaussian
(through their pathwise by-parts form). Here the integrand `h` is only continuous and the
integral is the Itô integral `TidyR7ItoIntegral.itoInt` for any admissible filtration. The
dyadic left-point sums of a deterministic integrand are finite linear combinations of values of
`W`, hence centred Gaussian; they converge in mean square, hence almost surely along a
subsequence; and an almost-sure limit of centred Gaussians is centred Gaussian
(`TidyR7WienerGaussian.exists_gaussianReal_of_tendsto`).

## Main results

* `swub_exists_map_sum`: every finite linear combination `Σ c_i ∫_{s_i}^{t_i} h_i dW` of Wiener
  integrals of continuous `h_i` is centred Gaussian;
* `swub_map_itoInt`: `∫_s^t h dW ~ N(0, ∫_s^t h²)`;
* `swub_integral_mul_innov`: the unit-interval integrals `ε_n = ∫_n^{n+1} h dW` are
  uncorrelated;
* **`swub_iIndepFun_innov`**: the `ε_n` are independent (jointly Gaussian and uncorrelated).
-/

namespace Cochrane.ZeroBound.TidyR10StochWerningUnboundedGauss

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.TidyR7StieltjesSums Cochrane.ZeroBound.TidyR7BrownianTools
open Cochrane.ZeroBound.TidyR7BrownianQV Cochrane.ZeroBound.TidyR7ItoL2
open Cochrane.ZeroBound.TidyR7ItoSums Cochrane.ZeroBound.TidyR7ItoIntegral
open Cochrane.ZeroBound.TidyR7ItoBridge Cochrane.ZeroBound.TidyR7WienerGaussian
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-- Cochrane (2023), §20.2.2, p. 474 (tool): a continuous deterministic integrand is admissible
on every interval, with some bound. -/
theorem swub_itoIntegrand_det {h : ℝ → ℝ} (hc : Continuous h) (s t : ℝ) :
    ∃ C, ItoIntegrand P 𝓕 (fun u _ => h u) s t C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc s t) hc.continuousOn
  exact ⟨C, itoIntegrand_deterministic hc.continuousOn fun u hu => by
    simpa [Real.norm_eq_abs] using hC u hu⟩

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the dyadic left-point sums of a finite linear
combination of Wiener integrals converge to it in mean square. -/
theorem swub_L2Tendsto_sum (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {ι : Type*} (I : Finset ι) (c : ι → ℝ) {h : ι → ℝ → ℝ}
    (hc : ∀ i, Continuous (h i)) {s t : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (hst : ∀ i, s i < t i) :
    L2Tendsto P (fun k ω => ∑ i ∈ I, c i * itoSum W (fun u _ => h i u) (dyadic (hst i) k) ω)
      (fun ω => ∑ i ∈ I, c i * itoInt P 𝓕 W (fun u _ => h i u) (s i) (t i) ω) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  classical
  choose C hC using fun i => swub_itoIntegrand_det (P := P) (𝓕 := 𝓕) (hc i) (s i) (t i)
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => memLp_const 0, memLp_const 0, by simp⟩
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((L2Tendsto_dyadic hB hW h𝓕 (hs a) (hst a) (hC a)).const_mul (c a)).add ih

/-- **Cochrane (2023), §20.2.2, p. 474 (tool): finite linear combinations of Wiener integrals
of continuous deterministic integrands are centred Gaussian.** For continuous `h_i` and
`0 ≤ s_i < t_i`, `Σ_i c_i ∫_{s_i}^{t_i} h_i dW ~ N(0, v)` for some `v`. Generalises
`TidyR7WienerGaussian.exists_map_sum_wienerBP` (`C¹` integrands). -/
theorem swub_exists_map_sum (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {ι : Type*} (I : Finset ι) (c : ι → ℝ) {h : ι → ℝ → ℝ}
    (hc : ∀ i, Continuous (h i)) {s t : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (hst : ∀ i, s i < t i) :
    ∃ v : ℝ≥0, P.map (fun ω => ∑ i ∈ I, c i * itoInt P 𝓕 W (fun u _ => h i u) (s i) (t i) ω)
      = gaussianReal 0 v := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set X : ℕ → Ω → ℝ := fun k ω =>
    ∑ i ∈ I, c i * itoSum W (fun u _ => h i u) (dyadic (hst i) k) ω with hX
  have hL := swub_L2Tendsto_sum hB hW h𝓕 I c hc hs hst
  have hmeasure := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero hL.tendsto_eLpNorm
  obtain ⟨ns, -, hns⟩ := hmeasure.exists_seq_tendsto_ae
  have hlin : ∀ k, IsLinW W (X k) := by
    intro k
    have e : X k = ∑ i ∈ I, c i • itoSum W (fun u _ => h i u) (dyadic (hst i) k) := by
      funext ω
      simp [X, Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (isLinW_itoSum _ _)
  choose v hv using fun k => (hlin (ns k)).exists_map_eq hB
  have hmeas : ∀ k, AEMeasurable (X (ns k)) P := by
    intro k
    refine (Finset.measurable_sum _ fun i _ => ?_).aemeasurable
    refine (Finset.measurable_sum _ fun j _ => ?_).const_mul _
    exact measurable_const.mul ((hW _).sub (hW _))
  exact exists_gaussianReal_of_tendsto hmeas hv hns

/-- **Cochrane (2023), §20.2.2, p. 474 (tool): the Wiener integral of a continuous deterministic
integrand is Gaussian**, `∫_s^t h dW ~ N(0, ∫_s^t h²)` for `0 ≤ s < t`. Generalises
`TidyR7WienerGaussian.map_wienerBP`. -/
theorem swub_map_itoInt (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {h : ℝ → ℝ} (hc : Continuous h) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) :
    P.map (itoInt P 𝓕 W (fun u _ => h u) s t) =
      gaussianReal 0 (∫ u in s..t, h u ^ 2).toNNReal := by
  obtain ⟨v, hv⟩ := swub_exists_map_sum (P := P) hB hW h𝓕 {()} (fun _ => 1) (h := fun _ => h)
    (fun _ => hc) (s := fun _ => s) (t := fun _ => t) (fun _ => hs) (fun _ => hst)
  simp only [Finset.sum_singleton, one_mul] at hv
  obtain ⟨C, hC⟩ := swub_itoIntegrand_det (P := P) (𝓕 := 𝓕) hc s t
  have hY : AEMeasurable (itoInt P 𝓕 W (fun u _ => h u) s t) P :=
    (memLp_itoInt hB hW h𝓕 hs hC).aestronglyMeasurable.aemeasurable
  have hsq : ∫ ω, itoInt P 𝓕 W (fun u _ => h u) s t ω ^ 2 ∂P = v := by
    rw [← integral_sq_gaussianReal v, ← hv, integral_map hY (by fun_prop)]
  obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc s t)
    hc.continuousOn
  have e : (∫ u in s..t, h u ^ 2) = v := by
    rw [← integral_itoInt_deterministic_sq hB hW h𝓕 hs hst.le hc.continuousOn
      (fun u hu => by simpa [Real.norm_eq_abs] using hC' u hu), hsq]
  rw [hv, e, Real.toNNReal_coe]

/-! ## The unit-interval innovations -/

/-- Cochrane (2023), §20.2.2, p. 474: the innovation `ε_n = ∫_n^{n+1} h dW` over the `n`-th unit
interval. -/
noncomputable def swubInnov (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (W : ℝ≥0 → Ω → ℝ)
    (h : ℝ → ℝ) (n : ℕ) : Ω → ℝ :=
  itoInt P 𝓕 W (fun u _ => h u) n ((n : ℝ) + 1)

/-- Cochrane (2023), §20.2.2, p. 474: the innovations are measurable. -/
theorem measurable_swubInnov (h : ℝ → ℝ) (n : ℕ) : Measurable (swubInnov P 𝓕 W h n) :=
  (stronglyMeasurable_itoInt.mono (𝓕.le _)).measurable

/-- Cochrane (2023), §20.2.2, p. 474: the innovations are square integrable. -/
theorem memLp_swubInnov (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {h : ℝ → ℝ} (hc : Continuous h) (n : ℕ) :
    MemLp (swubInnov P 𝓕 W h n) 2 P := by
  obtain ⟨C, hC⟩ := swub_itoIntegrand_det (P := P) (𝓕 := 𝓕) hc (n : ℝ) ((n : ℝ) + 1)
  exact memLp_itoInt hB hW h𝓕 (Nat.cast_nonneg n) hC

/-- Cochrane (2023), §20.2.2, p. 474: the innovations have mean zero. -/
theorem integral_swubInnov (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {h : ℝ → ℝ} (hc : Continuous h) (n : ℕ) :
    ∫ ω, swubInnov P 𝓕 W h n ω ∂P = 0 := by
  obtain ⟨C, hC⟩ := swub_itoIntegrand_det (P := P) (𝓕 := 𝓕) hc (n : ℝ) ((n : ℝ) + 1)
  exact integral_itoInt hB hW h𝓕 (Nat.cast_nonneg n) hC

/-- **Cochrane (2023), §20.2.2, p. 474: innovations over non-overlapping unit intervals are
uncorrelated**: `E[ε_m ε_n] = 0` for `m < n` (`ε_n` has conditional mean zero given `𝓕_n`). -/
theorem swub_integral_mul_innov (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {h : ℝ → ℝ} (hc : Continuous h) {m n : ℕ} (hmn : m < n) :
    ∫ ω, swubInnov P 𝓕 W h m ω * swubInnov P 𝓕 W h n ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨C, hC⟩ := swub_itoIntegrand_det (P := P) (𝓕 := 𝓕) hc (n : ℝ) ((n : ℝ) + 1)
  set X := swubInnov P 𝓕 W h m
  set Y := swubInnov P 𝓕 W h n
  have hX2 : MemLp X 2 P := memLp_swubInnov hB hW h𝓕 hc m
  have hY2 : MemLp Y 2 P := memLp_swubInnov hB hW h𝓕 hc n
  have hXY : Integrable (X * Y) P := hX2.integrable_mul hY2
  have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have hXm : StronglyMeasurable[𝓕 n] X :=
    (stronglyMeasurable_itoInt (P := P) (W := W) (H := fun u _ => h u) (s := (m : ℝ))).mono
      (𝓕.mono hmn')
  have hce : P[Y | 𝓕 n] =ᵐ[P] 0 := by
    have := condExp_itoInt hB hW h𝓕 (Nat.cast_nonneg n) le_rfl (by linarith) hC
    rwa [itoInt_of_le le_rfl] at this
  have hpull := condExp_mul_of_stronglyMeasurable_left hXm hXY (hY2.integrable one_le_two)
  have h0 : ∫ ω, (X * Y) ω ∂P = 0 := by
    rw [← integral_condExp (𝓕.le n)]
    refine (integral_congr_ae (hpull.trans ?_)).trans (integral_zero _ _)
    filter_upwards [hce] with ω hω
    simp [hω]
  exact h0

/-- **Cochrane (2023), §20.2.2, p. 474: the innovations are jointly Gaussian**
(`swub_exists_map_sum`). -/
theorem swub_isGaussianProcess_innov (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {h : ℝ → ℝ} (hc : Continuous h) :
    IsGaussianProcess (fun (p : (_ : ℕ) × Unit) ω => swubInnov P 𝓕 W h p.1 ω) P where
  hasGaussianLaw I := by
    have hV : AEMeasurable
        (fun ω => I.restrict (fun p : (_ : ℕ) × Unit => swubInnov P 𝓕 W h p.1 ω)) P :=
      AEMeasurable.of_eval fun i => (measurable_swubInnov h i.1.1).aemeasurable
    refine ⟨hV, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hV]
    set d : I → ℝ := fun i => L (fun j => if i = j then 1 else 0)
    obtain ⟨v, hv⟩ := swub_exists_map_sum (P := P) hB hW h𝓕 Finset.univ d
      (h := fun _ => h) (fun _ => hc)
      (s := fun i => ((i : (_ : ℕ) × Unit).1 : ℝ)) (t := fun i => ((i : (_ : ℕ) × Unit).1 : ℝ) + 1)
      (fun _ => Nat.cast_nonneg _) (fun _ => by linarith)
    refine ⟨0, v, ?_⟩
    rw [← hv]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    rw [show L (I.restrict fun p : (_ : ℕ) × Unit => swubInnov P 𝓕 W h p.1 ω)
      = L.toLinearMap (I.restrict fun p : (_ : ℕ) × Unit => swubInnov P 𝓕 W h p.1 ω) from rfl,
      LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.restrict, smul_eq_mul, d, swubInnov, ContinuousLinearMap.coe_coe]
    ring

/-- **Cochrane (2023), §20.2.2, p. 474: the unit-interval innovations `∫_n^{n+1} h dW` of a
continuous deterministic integrand are independent.** Jointly Gaussian and uncorrelated
(`ProbabilityTheory.IsGaussianProcess.iIndepFun_of_covariance_eq_zero`). Generalises
`TidyR7OUSampled.iIndepFun_ouInnov` (`h(u) = e^{ηu}`). -/
theorem swub_iIndepFun_innov (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {h : ℝ → ℝ} (hc : Continuous h) :
    iIndepFun (fun n => swubInnov P 𝓕 W h n) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hcov : ∀ m n : ℕ, m ≠ n →
      cov[swubInnov P 𝓕 W h m, swubInnov P 𝓕 W h n; P] = 0 := by
    intro m n hmn
    rw [covariance_eq_sub (memLp_swubInnov hB hW h𝓕 hc m) (memLp_swubInnov hB hW h𝓕 hc n),
      integral_swubInnov hB hW h𝓕 hc m, integral_swubInnov hB hW h𝓕 hc n, mul_zero, sub_zero]
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · exact swub_integral_mul_innov hB hW h𝓕 hc hlt
    · have := swub_integral_mul_innov hB hW h𝓕 hc hlt
      simp_rw [mul_comm (swubInnov P 𝓕 W h n _)] at this
      exact this
  have h := IsGaussianProcess.iIndepFun_of_covariance_eq_zero
    (X := fun (n : ℕ) (_ : Unit) ω => swubInnov P 𝓕 W h n ω)
    (swub_isGaussianProcess_innov hB hW h𝓕 hc)
    (fun n _ => (measurable_swubInnov h n).aemeasurable)
    (fun m n hmn _ _ => hcov m n hmn)
  exact h.comp (fun _ f => f ()) (fun _ => measurable_pi_apply ())

end Cochrane.ZeroBound.TidyR10StochWerningUnboundedGauss
