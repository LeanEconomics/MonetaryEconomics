/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR10StochWerningUnboundedGauss
import ZeroBound.TidyR10StochWerningLocLoading

/-!
# Wiener integrals of measurable square-integrable deterministic integrands are Gaussian

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, p. 474 ("do not
explode as time increases"), under uncertainty: the tools for the innovations of the
equilibria whose deterministic loading `b(u)` is only measurable and locally square integrable.

TidyR10StochWerningUnboundedGauss proves that Wiener integrals `∫_s^t h dW` of CONTINUOUS
deterministic integrands are Gaussian and that integrals over disjoint unit intervals are
independent. Here `h` is any measurable function in `L²((s, t])` and the integral is the
extended integral `TidyR13MRepIntegral.mrepInt`. Bounded continuous functions are dense in
`L²((s, t])`; the extended integral is the `L²(P)` limit of the Wiener integrals of the
approximants (`TidyR13MRepIntegral.mrep_spec`), which are centred Gaussian, and an almost-sure
limit (along a subsequence) of centred Gaussians is centred Gaussian
(`TidyR7WienerGaussian.exists_gaussianReal_of_tendsto`).

## Main results

* `swpg_exists_approx`: bounded continuous approximating sequences of a deterministic
  `h ∈ L²((s, t])`;
* `swpg_exists_map_sum`: every finite linear combination `Σ c_i ∫_{s_i}^{t_i} h_i dW` is centred
  Gaussian;
* **`swpg_map_mrepInt`**: `∫_s^t h dW ~ N(0, ∫_{(s,t]} h²)`;
* **`swpg_iIndepFun`**: the integrals of one `h` over pairwise non-overlapping intervals
  `(s_i, t_i]` (any index set) are independent.
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningPathsGauss

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR7ItoL2 Cochrane.ZeroBound.TidyR7ItoIntegral
  Cochrane.ZeroBound.TidyR7WienerGaussian Cochrane.ZeroBound.TidyR13MRepIntegral
  Cochrane.ZeroBound.TidyR9StochWerningInnovations
  Cochrane.ZeroBound.TidyR10StochWerningUnboundedGauss
  Cochrane.ZeroBound.TidyR10StochWerningLocLoading
open scoped ENNReal NNReal BoundedContinuousFunction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-- Cochrane (2023), §20.2.2, p. 474 (tool): a measurable deterministic `h ∈ L²((s, t])` has an
approximating sequence of bounded continuous deterministic integrands (in the sense of
`TidyR13MRepIntegral.MRepApprox`), for any filtration. -/
theorem swpg_exists_approx [IsProbabilityMeasure P] (𝓕 : Filtration ℝ mΩ) {h : ℝ → ℝ}
    {s t : ℝ} (hL : MemLp h 2 (volume.restrict (Set.Ioc s t))) :
    ∃ g : ℕ → ℝ →ᵇ ℝ, MRepApprox P 𝓕 (fun u _ => h u) s t (fun n u _ => g n u) := by
  have hL' : MemLp h (ENNReal.ofReal 2) (volume.restrict (Set.Ioc s t)) := by
    rwa [ENNReal.ofReal_ofNat]
  have hex : ∀ n : ℕ, ∃ g : ℝ →ᵇ ℝ,
      (∫ x, ‖h x - g x‖ ^ (2 : ℝ) ∂(volume.restrict (Set.Ioc s t))) ≤ 1 / ((n : ℝ) + 1) ∧
        MemLp g (ENNReal.ofReal 2) (volume.restrict (Set.Ioc s t)) :=
    fun n => hL'.exists_boundedContinuous_integral_rpow_sub_le two_pos (by positivity)
  choose g hg using hex
  have hms : ∀ n, TidyR7ItoUnbounded.MSIntegrand P 𝓕 (fun u _ => g n u) s t := fun n =>
    swinnov_msIntegrand_det 𝓕 (g n).continuous s t
  have hmeas : ∀ n, Measurable (Function.uncurry fun (u : ℝ) (_ : Ω) => g n u) := fun n =>
    (g n).continuous.measurable.comp measurable_fst
  refine ⟨g, hms, hmeas, fun n => mrep_memLp_uncurry (hms n) (hmeas n),
    hL.comp_measurePreserving (measurePreserving_fst (μ := volume.restrict (Set.Ioc s t))
      (ν := P)), ?_⟩
  have e : ∀ n, ∫ x, (Function.uncurry (fun (u : ℝ) (_ : Ω) => g n u) x -
      Function.uncurry (fun (u : ℝ) (_ : Ω) => h u) x) ^ 2 ∂mrepMeasure P s t =
      ∫ x, ‖h x - g n x‖ ^ (2 : ℝ) ∂(volume.restrict (Set.Ioc s t)) := fun n => by
    have e0 := integral_fun_fst (μ := volume.restrict (Set.Ioc s t)) (ν := P)
      (fun u => (g n u - h u) ^ 2)
    rw [probReal_univ, one_smul] at e0
    refine e0.trans (integral_congr_ae (Eventually.of_forall fun u => ?_))
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    ring
  simp only [e]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => integral_nonneg fun _ => by positivity)
    fun n => (hg n).1

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the extended integral of a measurable
deterministic `h ∈ L²((s, t])` is the `L²(P)` limit of the Wiener integrals of bounded
continuous approximants. -/
theorem swpg_L2Tendsto (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {h : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s)
    (hL : MemLp h 2 (volume.restrict (Set.Ioc s t))) :
    ∃ g : ℕ → ℝ →ᵇ ℝ, L2Tendsto P (fun n => itoInt P 𝓕 W (fun u _ => g n u) s t)
      (mrepInt P 𝓕 W (fun u _ => h u) s t) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨g, hg⟩ := swpg_exists_approx (P := P) 𝓕 hL
  exact ⟨g, (mrep_spec hB hW h𝓕 hs hg).2⟩

/-- Cochrane (2023), §20.2.2, p. 474 (tool): finite linear combinations of `L²(P)` limits are
`L²(P)` limits of the linear combinations. -/
theorem swpg_L2Tendsto_sum [IsProbabilityMeasure P] {ι : Type*} (I : Finset ι) (c : ι → ℝ)
    {X : ι → ℕ → Ω → ℝ} {Y : ι → Ω → ℝ} (hX : ∀ i, L2Tendsto P (X i) (Y i)) :
    L2Tendsto P (fun n ω => ∑ i ∈ I, c i * X i n ω) (fun ω => ∑ i ∈ I, c i * Y i ω) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => memLp_const 0, memLp_const 0, by simp⟩
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((hX a).const_mul (c a)).add ih

/-- **Cochrane (2023), §20.2.2, p. 474 (tool): finite linear combinations of extended Wiener
integrals of measurable square-integrable deterministic integrands are centred Gaussian.** For
measurable `h_i ∈ L²((s_i, t_i])` and `0 ≤ s_i < t_i`,
`Σ_i c_i ∫_{s_i}^{t_i} h_i dW ~ N(0, v)` for some `v`. Extends
`TidyR10StochWerningUnboundedGauss.swub_exists_map_sum` (continuous integrands). -/
theorem swpg_exists_map_sum (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {ι : Type*} (I : Finset ι) (c : ι → ℝ) {h : ι → ℝ → ℝ}
    {s t : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (hst : ∀ i, s i < t i)
    (hL : ∀ i, MemLp (h i) 2 (volume.restrict (Set.Ioc (s i) (t i)))) :
    ∃ v : ℝ≥0, P.map (fun ω => ∑ i ∈ I, c i * mrepInt P 𝓕 W (fun u _ => h i u) (s i) (t i) ω)
      = gaussianReal 0 v := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  choose g hg using fun i => swpg_L2Tendsto (P := P) hB hW h𝓕 (hs i) (hL i)
  have hLX := swpg_L2Tendsto_sum (P := P) I c hg
  have hmeasure := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero hLX.tendsto_eLpNorm
  obtain ⟨ns, -, hns⟩ := hmeasure.exists_seq_tendsto_ae
  have hv : ∀ k, ∃ v : ℝ≥0, P.map (fun ω => ∑ i ∈ I, c i *
      itoInt P 𝓕 W (fun u _ => g i (ns k) u) (s i) (t i) ω) = gaussianReal 0 v := fun k =>
    swub_exists_map_sum hB hW h𝓕 I c (h := fun i => g i (ns k))
      (fun i => (g i (ns k)).continuous) hs hst
  choose v hv using hv
  exact exists_gaussianReal_of_tendsto (fun k => (hLX.1 (ns k)).aestronglyMeasurable.aemeasurable)
    hv hns

/-- **Cochrane (2023), §20.2.2, p. 474 (tool): the extended Wiener integral of a measurable
square-integrable deterministic integrand is Gaussian**, `∫_s^t h dW ~ N(0, ∫_{(s,t]} h²)` for
`0 ≤ s < t`. Extends `TidyR10StochWerningUnboundedGauss.swub_map_itoInt` (continuous `h`). -/
theorem swpg_map_mrepInt (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {h : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hL : MemLp h 2 (volume.restrict (Set.Ioc s t))) :
    P.map (mrepInt P 𝓕 W (fun u _ => h u) s t) =
      gaussianReal 0 (∫ u in Set.Ioc s t, h u ^ 2).toNNReal := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨v, hv⟩ := swpg_exists_map_sum (P := P) hB hW h𝓕 {()} (fun _ => 1) (h := fun _ => h)
    (s := fun _ => s) (t := fun _ => t) (fun _ => hs) (fun _ => hst) (fun _ => hL)
  simp only [Finset.sum_singleton, one_mul] at hv
  have hH := swloc_mrepIntegrand_det (P := P) 𝓕 hL
  have hY : AEMeasurable (mrepInt P 𝓕 W (fun u _ => h u) s t) P :=
    (memLp_mrepInt hB hW h𝓕 hs hH).aestronglyMeasurable.aemeasurable
  have hsq : ∫ ω, mrepInt P 𝓕 W (fun u _ => h u) s t ω ^ 2 ∂P = v := by
    rw [← integral_sq_gaussianReal v, ← hv, integral_map hY (by fun_prop)]
  have e : (∫ u in Set.Ioc s t, h u ^ 2) = v := by
    rw [← swloc_integral_sq (P := P), ← mrep_isometry hB hW h𝓕 hs hH, hsq]
  rw [hv, e, Real.toNNReal_coe]

/-- Cochrane (2023), §20.2.2, p. 474 (tool): integrals over non-overlapping intervals are
uncorrelated: `E[(∫_{s_i}^{t_i} h dW)(∫_{s_j}^{t_j} h dW)] = 0` when `t_i ≤ s_j`. -/
theorem swpg_integral_mul (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {h : ℝ → ℝ} {s t s' t' : ℝ} (hs : 0 ≤ s) (hts : t ≤ s')
    (hL : MemLp h 2 (volume.restrict (Set.Ioc s t)))
    (hL' : MemLp h 2 (volume.restrict (Set.Ioc s' t'))) :
    ∫ ω, mrepInt P 𝓕 W (fun u _ => h u) s t ω * mrepInt P 𝓕 W (fun u _ => h u) s' t' ω ∂P
      = 0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hH := swloc_mrepIntegrand_det (P := P) 𝓕 hL
  have hH' := swloc_mrepIntegrand_det (P := P) 𝓕 hL'
  rcases le_or_gt s t with hst | hst
  · exact mrepInt_integral_mul_eq_zero hB hW h𝓕 (hs.trans (hst.trans hts)) hH'
      ((stronglyMeasurable_mrepInt hB hW h𝓕 hs hH).mono (𝓕.mono hts))
      (memLp_mrepInt hB hW h𝓕 hs hH)
  · have h0 : mrepInt P 𝓕 W (fun u _ => h u) s t =ᵐ[P] 0 := by
      have hi := mrep_isometry hB hW h𝓕 hs hH
      rw [mrepMeasure_of_le hst.le, integral_zero_measure] at hi
      have hm := memLp_mrepInt hB hW h𝓕 hs hH
      have h2 : (fun ω => mrepInt P 𝓕 W (fun u _ => h u) s t ω ^ 2) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hm.integrable_sq).1 hi
      filter_upwards [h2] with ω hω
      simpa using hω
    have hz : (fun ω => mrepInt P 𝓕 W (fun u _ => h u) s t ω *
        mrepInt P 𝓕 W (fun u _ => h u) s' t' ω) =ᵐ[P] fun _ => 0 := by
      filter_upwards [h0] with ω hω
      simp [hω]
    rw [integral_congr_ae hz, integral_zero]

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the extended integrals of one measurable
deterministic `h` over intervals `(s_i, t_i]`, `0 ≤ s_i < t_i`, are jointly Gaussian. -/
theorem swpg_isGaussianProcess (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {ι : Type*} {h : ℝ → ℝ} {s t : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hst : ∀ i, s i < t i) (hL : ∀ i, MemLp h 2 (volume.restrict (Set.Ioc (s i) (t i)))) :
    IsGaussianProcess (fun (p : (_ : ι) × Unit) ω =>
      mrepInt P 𝓕 W (fun u _ => h u) (s p.1) (t p.1) ω) P where
  hasGaussianLaw I := by
    classical
    have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
    have hm : ∀ i, Measurable (mrepInt P 𝓕 W (fun u _ => h u) (s i) (t i)) := fun i =>
      ((stronglyMeasurable_mrepInt hB hW h𝓕 (hs i)
        (swloc_mrepIntegrand_det (P := P) 𝓕 (hL i))).mono (𝓕.le _)).measurable
    have hV : AEMeasurable (fun ω => I.restrict (fun p : (_ : ι) × Unit =>
        mrepInt P 𝓕 W (fun u _ => h u) (s p.1) (t p.1) ω)) P :=
      AEMeasurable.of_eval fun i => (hm i.1.1).aemeasurable
    refine ⟨hV, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hV]
    set d : I → ℝ := fun i => L (fun j => if i = j then 1 else 0)
    obtain ⟨v, hv⟩ := swpg_exists_map_sum (P := P) hB hW h𝓕 Finset.univ d
      (h := fun _ => h) (s := fun i => s (i : (_ : ι) × Unit).1)
      (t := fun i => t (i : (_ : ι) × Unit).1) (fun _ => hs _) (fun _ => hst _)
      (fun _ => hL _)
    refine ⟨0, v, ?_⟩
    rw [← hv]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    rw [show L (I.restrict fun p : (_ : ι) × Unit =>
        mrepInt P 𝓕 W (fun u _ => h u) (s p.1) (t p.1) ω)
      = L.toLinearMap (I.restrict fun p : (_ : ι) × Unit =>
        mrepInt P 𝓕 W (fun u _ => h u) (s p.1) (t p.1) ω) from rfl,
      LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.restrict, smul_eq_mul, d, ContinuousLinearMap.coe_coe]
    ring

/-- **Cochrane (2023), §20.2.2, p. 474 (tool): extended Wiener integrals over non-overlapping
intervals are independent.** For a measurable deterministic `h` and intervals `(s_i, t_i]`,
`0 ≤ s_i < t_i`, pairwise non-overlapping (`t_i ≤ s_j` or `t_j ≤ s_i` for `i ≠ j`), with
`h ∈ L²((s_i, t_i])`, the integrals `∫_{s_i}^{t_i} h dW` are independent (jointly Gaussian and
uncorrelated). Extends `TidyR10StochWerningUnboundedGauss.swub_iIndepFun_innov` (continuous
`h`, unit intervals). -/
theorem swpg_iIndepFun (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {ι : Type*} {h : ℝ → ℝ} {s t : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hst : ∀ i, s i < t i) (hdisj : ∀ i j, i ≠ j → t i ≤ s j ∨ t j ≤ s i)
    (hL : ∀ i, MemLp h 2 (volume.restrict (Set.Ioc (s i) (t i)))) :
    iIndepFun (fun i => mrepInt P 𝓕 W (fun u _ => h u) (s i) (t i)) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set Y : ι → Ω → ℝ := fun i => mrepInt P 𝓕 W (fun u _ => h u) (s i) (t i) with hY
  have hH : ∀ i, MRepIntegrand P 𝓕 (fun u _ => h u) (s i) (t i) := fun i =>
    swloc_mrepIntegrand_det (P := P) 𝓕 (hL i)
  have hm : ∀ i, Measurable (Y i) := fun i =>
    ((stronglyMeasurable_mrepInt hB hW h𝓕 (hs i) (hH i)).mono (𝓕.le _)).measurable
  have h2 : ∀ i, MemLp (Y i) 2 P := fun i => memLp_mrepInt hB hW h𝓕 (hs i) (hH i)
  have h0 : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i => mrepInt_integral_eq_zero hB hW h𝓕 (hs i) (hH i)
  have hcov : ∀ i j : ι, i ≠ j → cov[Y i, Y j; P] = 0 := by
    intro i j hij
    rw [covariance_eq_sub (h2 i) (h2 j), h0 i, h0 j, mul_zero, sub_zero]
    rcases hdisj i j hij with hle | hle
    · exact swpg_integral_mul hB hW h𝓕 (hs i) hle (hL i) (hL j)
    · have := swpg_integral_mul hB hW h𝓕 (hs j) hle (hL j) (hL i)
      rw [← this]
      exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  have hI := IsGaussianProcess.iIndepFun_of_covariance_eq_zero
    (X := fun (i : ι) (_ : Unit) ω => Y i ω)
    (swpg_isGaussianProcess hB hW h𝓕 hs hst hL)
    (fun i _ => (hm i).aemeasurable)
    (fun i j hij _ _ => hcov i j hij)
  exact hI.comp (fun _ f => f ()) (fun _ => measurable_pi_apply ())

end Cochrane.ZeroBound.TidyR11StochWerningPathsGauss
