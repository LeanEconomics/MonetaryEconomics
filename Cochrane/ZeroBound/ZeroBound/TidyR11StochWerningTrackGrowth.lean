/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR11StochWerningTrackGeneral
import ZeroBound.TidyR10StochWerningLocLoading
import ZeroBound.TidyR10StochWerningUnboundedGauss

/-!
# Deterministic loadings: the growth condition is necessary and sufficient, in `L¹` and `L²`

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, pp. 474–476 (the
selection "do not explode as time increases", p. 474; the innovations `dπ`, p. 476), under
uncertainty, with the expectational model (20.5)–(20.6).

TidyR10StochWerningLocLoading (`TidyR10StochWerningLocLoading.swloc_loading`) gives an
equilibrium for every measurable locally square-integrable deterministic loading `b` with the
growth condition `V_t := ∫_0^t e^{2λu}b(u)² du ≤ K e^{2λt}`, and
`TidyR9StochWerningInnovations.swinnov_growth_of_rep` shows the condition is necessary for
mean-square bounded equilibria. The equilibrium definition, however, only asks for `L¹`
bounds (`TidyR7StochWerning.BddL1`). Here we show that for deterministic loadings the `L¹` and
`L²` selections coincide: the innovation `∫_0^t e^{λu}b(u) dW_u` is centred Gaussian with
variance `V_t`, so `E|e^{−λt}∫_0^t e^{λu}b dW| = m₁ e^{−λt}√V_t` with `m₁ = E|N(0,1)| > 0`, and
`L¹`-boundedness forces `V_t = O(e^{2λt})`. (The classical value `m₁ = √(2/π)` is not needed
and not proved here.)

## Main results

* **`swgr_map_mrepInt`**: for measurable deterministic `h ∈ L²((s, t])`, the extended integral
  `∫_s^t h dW` is `N(0, ∫_s^t h²)` (limit of Wiener integrals of bounded continuous
  approximations, `TidyR10StochWerningUnboundedGauss.swub_map_itoInt` and
  `TidyR7WienerGaussian.exists_gaussianReal_of_tendsto`): no continuity of `h` is needed.
* `swgrAbsMoment`, `swgr_absMoment_pos`, `swgr_integral_abs_gaussianReal`
  (`E|N(0, v)| = √v·m₁`), `swgr_abs_mrepInt` (`E|∫_0^t e^{λu}b dW| = √V_t·m₁`).
* **`swgr_bddL1_iff`**, **`swgr_bddL2_iff`**: for every process
  `π_t = R_t + e^{−λt}(c + ∫_0^t e^{λu}b(u) dW_u)` (a.s., `t ≥ 0`) with `R` bounded in `L¹`
  (resp. `L²`), `π` is bounded in `L¹` (resp. `L²`) iff `V_t ≤ K e^{2λt}`.
* `swgr_trap_iff` (the trap experiment, `R = wPi(π_T)`) and `swgr_track_iff` (the tracking model,
  `R = trackPi(π_T)`, any filtration): `BddL1 ⇔ growth ⇔ BddL2`.
* **The instance** `swgr_exp_not_growth`: `b(u) = e^u` violates the growth condition (and is
  continuous, so in `L²_loc`, `swgr_memLp_exp`); `bmPath_swgr_exp`: at the book's calibration no
  process of the trap form with this loading is `L¹`-bounded, so there is no equilibrium with
  this innovation loading (`bmPath_swgr_no_eqm`).
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningTrackGrowth

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR7StochWerningTrap
open Cochrane.ZeroBound.TidyR7StochWerningExist Cochrane.ZeroBound.TidyR7StochWerningNaturalExist
open Cochrane.ZeroBound.TidyR8StochWerningNaturalMean
open Cochrane.ZeroBound.TidyR8StochWerningMartingale
open Cochrane.ZeroBound.TidyR8StochWerningNaturalTrack
open Cochrane.ZeroBound.TidyR9StochWerningInnovations
open Cochrane.ZeroBound.TidyR10StochWerningLocLoading
open Cochrane.ZeroBound.TidyR10StochWerningUnboundedGauss
open Cochrane.ZeroBound.TidyR11StochWerningTrackGeneral
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR7ItoIntegral Cochrane.ZeroBound.TidyR7ItoUnbounded
  Cochrane.ZeroBound.TidyR7WienerGaussian
  Cochrane.ZeroBound.TidyR10DoobAugment Cochrane.ZeroBound.TidyR13MRepIntegral
  Cochrane.ZeroBound.TidyR13MRepTheorem
open scoped NNReal BoundedContinuousFunction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-! ## Gaussian law of the extended integral of a deterministic integrand -/

/-- **Cochrane (2023), §20.2.2, p. 476 (tool): the extended Itô integral of a deterministic
`L²` integrand is Gaussian**, `∫_s^t h dW ~ N(0, ∫_{(s,t]} h²)` for measurable `h ∈ L²((s, t])`
and `0 ≤ s < t`, on any Brownian filtration. Extends
`TidyR10StochWerningUnboundedGauss.swub_map_itoInt` (continuous `h`). -/
theorem swgr_map_mrepInt (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {h : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hL : MemLp h 2 (volume.restrict (Set.Ioc s t))) :
    P.map (mrepInt P 𝓕 W (fun u _ => h u) s t) =
      gaussianReal 0 (∫ u in Set.Ioc s t, h u ^ 2).toNNReal := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hL' : MemLp h (ENNReal.ofReal 2) (volume.restrict (Set.Ioc s t)) := by
    rwa [ENNReal.ofReal_ofNat]
  have hex : ∀ n : ℕ, ∃ g : ℝ →ᵇ ℝ,
      (∫ x, ‖h x - g x‖ ^ (2 : ℝ) ∂(volume.restrict (Set.Ioc s t))) ≤ 1 / ((n : ℝ) + 1) ∧
        MemLp g (ENNReal.ofReal 2) (volume.restrict (Set.Ioc s t)) :=
    fun n => hL'.exists_boundedContinuous_integral_rpow_sub_le two_pos (by positivity)
  choose g hg using hex
  have hms : ∀ n, MSIntegrand P 𝓕 (fun u _ => g n u) s t := fun n =>
    swinnov_msIntegrand_det 𝓕 (g n).continuous s t
  have hmeas : ∀ n, Measurable (Function.uncurry fun (u : ℝ) (_ : Ω) => g n u) := fun n =>
    (g n).continuous.measurable.comp measurable_fst
  have e : ∀ n, ∫ x, (Function.uncurry (fun (u : ℝ) (_ : Ω) => g n u) x -
      Function.uncurry (fun (u : ℝ) (_ : Ω) => h u) x) ^ 2 ∂mrepMeasure P s t =
      ∫ x, ‖h x - g n x‖ ^ (2 : ℝ) ∂(volume.restrict (Set.Ioc s t)) := fun n => by
    have e0 := integral_fun_fst (μ := volume.restrict (Set.Ioc s t)) (ν := P)
      (fun u => (g n u - h u) ^ 2)
    rw [probReal_univ, one_smul] at e0
    refine e0.trans (integral_congr_ae (Eventually.of_forall fun u => ?_))
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    ring
  have hA : MRepApprox P 𝓕 (fun u _ => h u) s t (fun n u _ => g n u) := by
    refine ⟨hms, hmeas, fun n => mrep_memLp_uncurry (hms n) (hmeas n),
      hL.comp_measurePreserving (measurePreserving_fst (μ := volume.restrict (Set.Ioc s t))
        (ν := P)), ?_⟩
    simp only [e]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => integral_nonneg fun _ => by positivity)
      fun n => (hg n).1
  have hL2 := (mrep_spec hB hW h𝓕 hs hA).2
  have hmeasure := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero hL2.tendsto_eLpNorm
  obtain ⟨ns, -, hns⟩ := hmeasure.exists_seq_tendsto_ae
  have hlaw : ∀ k, P.map (itoInt P 𝓕 W (fun u _ => g (ns k) u) s t) =
      gaussianReal 0 (∫ u in s..t, g (ns k) u ^ 2).toNNReal := fun k =>
    swub_map_itoInt hB hW h𝓕 (g (ns k)).continuous hs hst
  have hXm : ∀ k, AEMeasurable (itoInt P 𝓕 W (fun u _ => g (ns k) u) s t) P := fun k =>
    (stronglyMeasurable_itoInt.mono (𝓕.le t)).measurable.aemeasurable
  obtain ⟨w, hw⟩ := exists_gaussianReal_of_tendsto hXm hlaw hns
  have hH : MRepIntegrand P 𝓕 (fun u _ => h u) s t := ⟨_, hA⟩
  have hY := memLp_mrepInt hB hW h𝓕 hs hH
  have hsq : ∫ ω, mrepInt P 𝓕 W (fun u _ => h u) s t ω ^ 2 ∂P = w := by
    rw [← integral_sq_gaussianReal w, ← hw,
      integral_map hY.aestronglyMeasurable.aemeasurable (by fun_prop)]
  have hiso := mrep_isometry hB hW h𝓕 hs hH
  rw [swloc_integral_sq] at hiso
  have hwv : (w : ℝ) = ∫ u in Set.Ioc s t, h u ^ 2 := by rw [← hsq, hiso]
  rw [hw, ← hwv, Real.toNNReal_coe]

/-! ## The first absolute moment of a Gaussian -/

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the first absolute moment `m₁ = E|Z|` of a
standard normal `Z`. -/
noncomputable def swgrAbsMoment : ℝ := ∫ x, |x| ∂gaussianReal 0 1

/-- Cochrane (2023), §20.2.2, p. 474 (tool): `m₁ = E|N(0, 1)| > 0` (otherwise `Z = 0` a.s., but
`E Z² = 1`). -/
theorem swgr_absMoment_pos : 0 < swgrAbsMoment := by
  have hi : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
    simpa using ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top).integrable
      le_rfl).abs
  refine lt_of_le_of_ne (integral_nonneg fun _ => abs_nonneg _) fun h0 => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg x) hi).1 h0.symm
  have h2 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (h1.mono fun x hx => by
      have : |x| = 0 := hx
      simp [abs_eq_zero.1 this])]
    simp
  rw [integral_sq_gaussianReal] at h2
  simp at h2

/-- **Cochrane (2023), §20.2.2, p. 474 (tool): `E|N(0, v)| = √v · m₁`** (scaling of the
standard normal, Mathlib `gaussianReal_map_const_mul`). -/
theorem swgr_integral_abs_gaussianReal (v : ℝ≥0) :
    ∫ x, |x| ∂gaussianReal 0 v = Real.sqrt v * swgrAbsMoment := by
  have hmap : (gaussianReal 0 1).map (fun x => Real.sqrt v * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [← hmap, integral_map (by fun_prop : Measurable fun x : ℝ => Real.sqrt v * x).aemeasurable
    continuous_abs.aestronglyMeasurable]
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [integral_const_mul]
  rfl

/-- Cochrane (2023), §20.2.2, p. 474 (tool): if `P.map Y = N(0, v)` then `E|Y| = √v · m₁`. -/
theorem swgr_integral_abs_of_map {Y : Ω → ℝ} (hY : AEMeasurable Y P) {v : ℝ≥0}
    (hlaw : P.map Y = gaussianReal 0 v) : ∫ ω, |Y ω| ∂P = Real.sqrt v * swgrAbsMoment := by
  rw [← swgr_integral_abs_gaussianReal, ← hlaw,
    integral_map hY continuous_abs.aestronglyMeasurable]

/-- **Cochrane (2023), §20.2.2, p. 476: the mean absolute innovation of a deterministic
loading.** For measurable `b ∈ L²((0, t])`, `λ ≥ 0`, `t ≥ 0`:
`E|∫_0^t e^{λu}b(u) dW_u| = m₁ √V_t`, `V_t = ∫_0^t e^{2λu}b(u)² du`. -/
theorem swgr_abs_mrepInt (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 ≤ lam) {b : ℝ → ℝ} (hbm : Measurable b)
    {t : ℝ} (ht : 0 ≤ t) (hbL : MemLp b 2 (volume.restrict (Set.Ioc 0 t))) :
    ∫ ω, |mrepInt P 𝓕 W (fun v _ => loadH lam b v) 0 t ω| ∂P =
      Real.sqrt (∫ v in (0 : ℝ)..t, loadH lam b v ^ 2) * swgrAbsMoment := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hL := swloc_memLp_loadH hlam hbm hbL
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    have hz := mrepInt_self hB hW h𝓕 le_rfl (swloc_mrepIntegrand_det (P := P) 𝓕 hL)
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hz.mono fun ω hω => by
      change |mrepInt P 𝓕 W (fun v _ => loadH lam b v) 0 0 ω| = 0
      rw [hω]
      simp)]
    simp
  · have hlaw := swgr_map_mrepInt hB hW h𝓕 le_rfl hpos hL
    have hm := (memLp_mrepInt hB hW h𝓕 le_rfl
      (swloc_mrepIntegrand_det (P := P) 𝓕 hL)).aestronglyMeasurable.aemeasurable
    rw [swgr_integral_abs_of_map hm hlaw, Real.coe_toNNReal _
      (setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _),
      intervalIntegral.integral_of_le ht]

/-! ## The growth condition is necessary and sufficient -/

/-- **Cochrane (2023), §20.2.2, p. 474: for deterministic loadings `L¹`-boundedness is the
growth condition.** On a Brownian filtration, let `b` be measurable and locally square
integrable, `λ ≥ 0`, `c ∈ ℝ`, `R` bounded in `L¹`, and
`π_t = R_t + e^{−λt}(c + ∫_0^t e^{λu}b(u) dW_u)` almost surely for every `t ≥ 0`. Then `π` is
bounded in `L¹` **iff** `∫_0^t e^{2λu}b(u)² du ≤ K e^{2λt}` for some `K` and all `t ≥ 0`.
For deterministic loadings, strengthens `TidyR9StochWerningInnovations.swinnov_growth_of_rep` from
mean-square to `L¹` boundedness. -/
theorem swgr_bddL1_iff (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam c : ℝ} (hlam : 0 ≤ lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) {R π : ℝ → Ω → ℝ} (hR : BddL1 P R)
    (hrep : ∀ t, 0 ≤ t → π t =ᵐ[P] fun ω => R t ω + Real.exp (-(lam * t)) *
      (c + mrepInt P 𝓕 W (fun v _ => loadH lam b v) 0 t ω)) :
    BddL1 P π ↔ ∃ K, ∀ t, 0 ≤ t → ∫ v in (0 : ℝ)..t, loadH lam b v ^ 2
      ≤ K * Real.exp (2 * lam * t) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set I : ℝ → Ω → ℝ := fun t => mrepInt P 𝓕 W (fun v _ => loadH lam b v) 0 t with hIdef
  have hH : ∀ t, MRepIntegrand P 𝓕 (fun v _ => loadH lam b v) 0 t := fun t =>
    swloc_mrepIntegrand_det 𝓕 (swloc_memLp_loadH hlam hbm (hbL t))
  have hI1 : ∀ t, Integrable (I t) P := fun t =>
    (memLp_mrepInt hB hW h𝓕 le_rfl (hH t)).integrable one_le_two
  have habs : ∀ t, 0 ≤ t → ∫ ω, |I t ω| ∂P =
      Real.sqrt (∫ v in (0 : ℝ)..t, loadH lam b v ^ 2) * swgrAbsMoment := fun t ht =>
    swgr_abs_mrepInt hB hW h𝓕 hlam hbm ht (hbL t)
  have hm := swgr_absMoment_pos
  have hexp1 : ∀ t, 0 ≤ t → Real.exp (-(lam * t)) ≤ 1 := fun t ht =>
    Real.exp_le_one_iff.2 (by nlinarith)
  have hinv : ∀ t, Real.exp (lam * t) * Real.exp (-(lam * t)) = 1 := fun t => by
    rw [← Real.exp_add]; simp
  have hsq : ∀ t, Real.exp (lam * t) ^ 2 = Real.exp (2 * lam * t) := fun t => by
    rw [sq, ← Real.exp_add]; ring_nf
  obtain ⟨KR, hKR⟩ := hR
  constructor
  · rintro ⟨Kπ, hKπ⟩
    set A := Kπ + KR + |c|
    refine ⟨(A / swgrAbsMoment) ^ 2, fun t ht => ?_⟩
    set V := ∫ v in (0 : ℝ)..t, loadH lam b v ^ 2
    have hV0 : 0 ≤ V := intervalIntegral.integral_nonneg ht fun _ _ => sq_nonneg _
    have hb : ∀ᵐ ω ∂P, |Real.exp (-(lam * t)) * I t ω| ≤ |π t ω| + |R t ω| + |c| := by
      filter_upwards [hrep t ht] with ω hω
      have e : Real.exp (-(lam * t)) * I t ω = π t ω - R t ω - Real.exp (-(lam * t)) * c := by
        rw [hω]; ring
      rw [e]
      have h1 : |Real.exp (-(lam * t)) * c| ≤ |c| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hexp1 t ht)
      calc |π t ω - R t ω - Real.exp (-(lam * t)) * c|
          ≤ |π t ω - R t ω| + |Real.exp (-(lam * t)) * c| := abs_sub _ _
        _ ≤ |π t ω| + |R t ω| + |c| := by linarith [abs_sub (π t ω) (R t ω)]
    have hint : Integrable (fun ω => |π t ω| + |R t ω| + |c|) P :=
      (((hKπ t ht).1.abs.add (hKR t ht).1.abs).add (integrable_const _))
    have hle : Real.exp (-(lam * t)) * (Real.sqrt V * swgrAbsMoment) ≤ A := by
      calc Real.exp (-(lam * t)) * (Real.sqrt V * swgrAbsMoment)
          = ∫ ω, |Real.exp (-(lam * t)) * I t ω| ∂P := by
            rw [← habs t ht, ← integral_const_mul]
            congr 1
            funext ω
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ ∫ ω, (|π t ω| + |R t ω| + |c|) ∂P :=
            integral_mono_ae ((hI1 t).const_mul _).abs hint hb
        _ = ∫ ω, |π t ω| ∂P + ∫ ω, |R t ω| ∂P + |c| := by
            have i1 : Integrable (fun ω => |π t ω| + |R t ω|) P :=
              (hKπ t ht).1.abs.add (hKR t ht).1.abs
            rw [integral_add i1 (integrable_const _),
              integral_add (hKπ t ht).1.abs (hKR t ht).1.abs, integral_const, smul_eq_mul,
              probReal_univ, one_mul]
        _ ≤ A := by linarith [(hKπ t ht).2, (hKR t ht).2]
    have hle2 : Real.sqrt V ≤ A / swgrAbsMoment * Real.exp (lam * t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      have := mul_le_mul_of_nonneg_left hle (Real.exp_pos (lam * t)).le
      rw [← mul_assoc, hinv, one_mul] at this
      linarith
    calc V = Real.sqrt V ^ 2 := (Real.sq_sqrt hV0).symm
      _ ≤ (A / swgrAbsMoment * Real.exp (lam * t)) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hle2 2
      _ = (A / swgrAbsMoment) ^ 2 * Real.exp (2 * lam * t) := by rw [mul_pow, hsq]
  · rintro ⟨K, hK⟩
    have hK0 : 0 ≤ K := by
      have := hK 0 le_rfl
      simpa using this
    refine ⟨KR + |c| + Real.sqrt K * swgrAbsMoment, fun t ht => ?_⟩
    set V := ∫ v in (0 : ℝ)..t, loadH lam b v ^ 2
    have hπi : Integrable (π t) P :=
      ((hKR t ht).1.add (((integrable_const c).add (hI1 t)).const_mul _)).congr (hrep t ht).symm
    refine ⟨hπi, ?_⟩
    have hb : ∀ᵐ ω ∂P, |π t ω| ≤ |R t ω| + |c| + Real.exp (-(lam * t)) * |I t ω| := by
      filter_upwards [hrep t ht] with ω hω
      rw [hω]
      have h1 : |Real.exp (-(lam * t)) * (c + I t ω)| ≤ |c| + Real.exp (-(lam * t)) * |I t ω| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(lam * t)) * |c + I t ω|
            ≤ Real.exp (-(lam * t)) * (|c| + |I t ω|) :=
              mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le
          _ = Real.exp (-(lam * t)) * |c| + Real.exp (-(lam * t)) * |I t ω| := by ring
          _ ≤ |c| + Real.exp (-(lam * t)) * |I t ω| := by
              linarith [mul_le_of_le_one_left (abs_nonneg c) (hexp1 t ht)]
      linarith [abs_add_le (R t ω) (Real.exp (-(lam * t)) * (c + I t ω))]
    have hint : Integrable (fun ω => |R t ω| + |c| + Real.exp (-(lam * t)) * |I t ω|) P :=
      ((hKR t ht).1.abs.add (integrable_const _)).add ((hI1 t).abs.const_mul _)
    have hsV : Real.sqrt V ≤ Real.sqrt K * Real.exp (lam * t) := by
      calc Real.sqrt V ≤ Real.sqrt (K * Real.exp (2 * lam * t)) := Real.sqrt_le_sqrt (hK t ht)
        _ = Real.sqrt K * Real.exp (lam * t) := by
            rw [Real.sqrt_mul hK0, ← hsq, Real.sqrt_sq (Real.exp_pos _).le]
    calc ∫ ω, |π t ω| ∂P ≤ ∫ ω, (|R t ω| + |c| + Real.exp (-(lam * t)) * |I t ω|) ∂P :=
          integral_mono_ae hπi.abs hint hb
      _ = ∫ ω, |R t ω| ∂P + |c| + Real.exp (-(lam * t)) * (Real.sqrt V * swgrAbsMoment) := by
          have i1 : Integrable (fun ω => |R t ω| + |c|) P :=
            (hKR t ht).1.abs.add (integrable_const _)
          have i2 : Integrable (fun ω => Real.exp (-(lam * t)) * |I t ω|) P :=
            (hI1 t).abs.const_mul _
          rw [integral_add i1 i2, integral_add (hKR t ht).1.abs (integrable_const _),
            integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul, habs t ht]
      _ ≤ KR + |c| + Real.sqrt K * swgrAbsMoment := by
          have h1 : Real.exp (-(lam * t)) * (Real.sqrt V * swgrAbsMoment) ≤
              Real.sqrt K * swgrAbsMoment := by
            have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsV hm.le)
              (Real.exp_pos (-(lam * t))).le
            calc Real.exp (-(lam * t)) * (Real.sqrt V * swgrAbsMoment)
                ≤ Real.exp (-(lam * t)) * (Real.sqrt K * Real.exp (lam * t) * swgrAbsMoment) :=
                  this
              _ = Real.sqrt K * swgrAbsMoment := by
                  linear_combination (Real.sqrt K * swgrAbsMoment) * hinv t
          linarith [(hKR t ht).2]

/-- **Cochrane (2023), §20.2.2, p. 474: for deterministic loadings `L²`-boundedness is the
growth condition.** Under the hypotheses of `swgr_bddL1_iff` with `R` bounded in `L²`, `π` is
bounded in `L²` iff `∫_0^t e^{2λu}b(u)² du ≤ K e^{2λt}` for some `K` and all `t ≥ 0`. -/
theorem swgr_bddL2_iff (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam c : ℝ} (hlam : 0 ≤ lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) {R π : ℝ → Ω → ℝ} (hR : BddL2 P R)
    (hrep : ∀ t, 0 ≤ t → π t =ᵐ[P] fun ω => R t ω + Real.exp (-(lam * t)) *
      (c + mrepInt P 𝓕 W (fun v _ => loadH lam b v) 0 t ω)) :
    BddL2 P π ↔ ∃ K, ∀ t, 0 ≤ t → ∫ v in (0 : ℝ)..t, loadH lam b v ^ 2
      ≤ K * Real.exp (2 * lam * t) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  constructor
  · intro h
    exact (swgr_bddL1_iff hB hW h𝓕 hlam hbm hbL hR.bddL1 hrep).1 h.bddL1
  · rintro ⟨K, hK⟩
    obtain ⟨KR, hKR⟩ := hR
    refine ⟨2 * KR + 2 * (c ^ 2 + K), fun t ht => ?_⟩
    have hH : MRepIntegrand P 𝓕 (fun v _ => loadH lam b v) 0 t :=
      swloc_mrepIntegrand_det 𝓕 (swloc_memLp_loadH hlam hbm (hbL t))
    set I := mrepInt P 𝓕 W (fun v _ => loadH lam b v) 0 t with hIdef
    have hI2 : MemLp I 2 P := memLp_mrepInt hB hW h𝓕 le_rfl hH
    set ζ : Ω → ℝ := fun ω => Real.exp (-(lam * t)) * (c + I ω) with hζ
    have hζ2 : MemLp ζ 2 P := ((memLp_const c).add hI2).const_mul _
    have hπ2 : MemLp (π t) 2 P := ((hKR t ht).1.add hζ2).ae_eq (hrep t ht).symm
    refine ⟨hπ2, ?_⟩
    have hI1 : Integrable I P := hI2.integrable one_le_two
    have hζsq : ∫ ω, ζ ω ^ 2 ∂P = Real.exp (-(lam * t)) ^ 2 *
        (c ^ 2 + ∫ v in (0 : ℝ)..t, loadH lam b v ^ 2) := by
      have e : (fun ω => ζ ω ^ 2) = fun ω => Real.exp (-(lam * t)) ^ 2 *
          (c ^ 2 + 2 * c * I ω + I ω ^ 2) := funext fun ω => by simp only [hζ]; ring
      have i1 : Integrable (fun ω => c ^ 2 + 2 * c * I ω) P :=
        (integrable_const _).add (hI1.const_mul _)
      rw [e, integral_const_mul, integral_add i1 hI2.integrable_sq,
        integral_add (integrable_const _) (hI1.const_mul _), integral_const_mul,
        mrepInt_integral_eq_zero hB hW h𝓕 le_rfl hH, mrep_isometry hB hW h𝓕 le_rfl hH,
        swloc_integral_sq, integral_const, smul_eq_mul, probReal_univ,
        ← intervalIntegral.integral_of_le ht]
      ring
    have hexp : Real.exp (-(lam * t)) ^ 2 * Real.exp (2 * lam * t) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
    have he1 : Real.exp (-(lam * t)) ^ 2 ≤ 1 := by
      have : Real.exp (-(lam * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      nlinarith [Real.exp_pos (-(lam * t))]
    have hζb : ∫ ω, ζ ω ^ 2 ∂P ≤ c ^ 2 + K := by
      rw [hζsq]
      have hpos : 0 ≤ Real.exp (-(lam * t)) ^ 2 := by positivity
      calc Real.exp (-(lam * t)) ^ 2 * (c ^ 2 + ∫ v in (0 : ℝ)..t, loadH lam b v ^ 2)
          ≤ Real.exp (-(lam * t)) ^ 2 * (c ^ 2 + K * Real.exp (2 * lam * t)) :=
            mul_le_mul_of_nonneg_left (by linarith [hK t ht]) hpos
        _ = Real.exp (-(lam * t)) ^ 2 * c ^ 2 + K := by linear_combination K * hexp
        _ ≤ c ^ 2 + K := by nlinarith [sq_nonneg c]
    have hbd : ∀ᵐ ω ∂P, π t ω ^ 2 ≤ 2 * R t ω ^ 2 + 2 * ζ ω ^ 2 := by
      filter_upwards [hrep t ht] with ω hω
      rw [hω]
      nlinarith [sq_nonneg (R t ω - ζ ω)]
    have hint : Integrable (fun ω => 2 * R t ω ^ 2 + 2 * ζ ω ^ 2) P :=
      ((hKR t ht).1.integrable_sq.const_mul _).add (hζ2.integrable_sq.const_mul _)
    calc ∫ ω, π t ω ^ 2 ∂P ≤ ∫ ω, (2 * R t ω ^ 2 + 2 * ζ ω ^ 2) ∂P :=
          integral_mono_ae hπ2.integrable_sq hint hbd
      _ = 2 * ∫ ω, R t ω ^ 2 ∂P + 2 * ∫ ω, ζ ω ^ 2 ∂P := by
          rw [integral_add ((hKR t ht).1.integrable_sq.const_mul _)
            (hζ2.integrable_sq.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ 2 * KR + 2 * (c ^ 2 + K) := by linarith [(hKR t ht).2]

/-! ## The trap experiment and the tracking model -/

/-- **Cochrane (2023), §20.2.2, pp. 474–476: deterministic loadings in the trap experiment.**
On a Brownian filtration, `σ, κ > 0`, for measurable `b ∈ L²_loc` and every process
`π_t = wPi(π_T)_t + e^{−λ^b t}(c + ∫_0^t e^{λ^b u}b(u) dW_u)` (a.s., `t ≥ 0`): `π` is bounded in
`L¹` iff `V_t = ∫_0^t e^{2λ^b u}b² ≤ K e^{2λ^b t}` iff `π` is bounded in `L²`. -/
theorem swgr_trap_iff (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (T u g πT c : ℝ)
    {b : ℝ → ℝ} (hbm : Measurable b) (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t)))
    {π : ℝ → Ω → ℝ}
    (hrep : ∀ t, 0 ≤ t → π t =ᵐ[P] fun ω => wPi σ κ ρ T u g πT t +
      Real.exp (-(lamb ρ κ σ * t)) *
        (c + mrepInt P 𝓕 W (fun v _ => loadH (lamb ρ κ σ) b v) 0 t ω)) :
    (BddL1 P π ↔ ∃ K, ∀ t, 0 ≤ t → ∫ v in (0 : ℝ)..t, loadH (lamb ρ κ σ) b v ^ 2
      ≤ K * Real.exp (2 * lamb ρ κ σ * t)) ∧
    (BddL2 P π ↔ ∃ K, ∀ t, 0 ≤ t → ∫ v in (0 : ℝ)..t, loadH (lamb ρ κ σ) b v ^ 2
      ≤ K * Real.exp (2 * lamb ρ κ σ * t)) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hl := (lamb_pos (ρ := ρ) hκ hσ).le
  have hR2 : BddL2 P (fun t (_ : Ω) => wPi σ κ ρ T u g πT t) :=
    bddL2_det (wPath_bdd (ρ := ρ) hκ hσ T u g πT).2
  exact ⟨swgr_bddL1_iff hB hW h𝓕 hl hbm hbL hR2.bddL1 hrep,
    swgr_bddL2_iff hB hW h𝓕 hl hbm hbL hR2 hrep⟩

/-- **Cochrane (2023), §20.2.2, p. 474, under the tracking rule: deterministic stable
loadings.** On a Brownian filtration `𝓕`, with a shock `ν` with continuous paths, measurable
sections and bounded in `L²`, `η ≥ 0`, for measurable `b ∈ L²_loc` and every process
`π_t = trackPi(π_T)_t + e^{−λ^b t}(c + ∫_0^t e^{λ^b u}b(u) dW_u)` (a.s., `t ≥ 0`): `π` is bounded
in `L¹` iff the growth condition holds iff `π` is bounded in `L²`. -/
theorem swgr_track_iff (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {σ ρ κ η : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hη : 0 ≤ η)
    (T u g πT c : ℝ) {ν : ℝ → Ω → ℝ} (hνc : ∀ ω, Continuous fun t => ν t ω)
    (hνm : ∀ t, Measurable (ν t)) (hνb : BddL2 P ν)
    {b : ℝ → ℝ} (hbm : Measurable b) (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t)))
    {π : ℝ → Ω → ℝ}
    (hrep : ∀ t, 0 ≤ t → π t =ᵐ[P] fun ω => trackPi σ κ ρ η T u g πT ν t ω +
      Real.exp (-(lamb ρ κ σ * t)) *
        (c + mrepInt P 𝓕 W (fun v _ => loadH (lamb ρ κ σ) b v) 0 t ω)) :
    (BddL1 P π ↔ ∃ K, ∀ t, 0 ≤ t → ∫ v in (0 : ℝ)..t, loadH (lamb ρ κ σ) b v ^ 2
      ≤ K * Real.exp (2 * lamb ρ κ σ * t)) ∧
    (BddL2 P π ↔ ∃ K, ∀ t, 0 ≤ t → ∫ v in (0 : ℝ)..t, loadH (lamb ρ κ σ) b v ^ 2
      ≤ K * Real.exp (2 * lamb ρ κ σ * t)) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hl := (lamb_pos (ρ := ρ) hκ hσ).le
  have hR2 := (swtg_bddL2_trackPi (P := P) (ρ := ρ) hσ hκ hη T u g πT hνc hνm hνb).1
  exact ⟨swgr_bddL1_iff hB hW h𝓕 hl hbm hbL hR2.bddL1 hrep,
    swgr_bddL2_iff hB hW h𝓕 hl hbm hbL hR2 hrep⟩

/-! ## A loading violating the growth condition -/

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the loading `b(u) = e^u` is in `L²((0, t])` for
every `t`. -/
theorem swgr_memLp_exp (t : ℝ) : MemLp Real.exp 2 (volume.restrict (Set.Ioc 0 t)) :=
  MemLp.of_bound Real.continuous_exp.measurable.aestronglyMeasurable (Real.exp t)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun v hv => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 hv.2))

/-- **Cochrane (2023), §20.2.2, p. 474: a loading violating the growth condition.** For
`λ ≥ 0` the loading `b(u) = e^u` has `∫_0^t e^{2λu}b(u)² du = (e^{2(λ+1)t} − 1)/(2(λ + 1))`, which
is not `O(e^{2λt})`. -/
theorem swgr_exp_not_growth {lam : ℝ} (hlam : 0 ≤ lam) :
    ¬ ∃ K, ∀ t, 0 ≤ t → ∫ v in (0 : ℝ)..t, loadH lam Real.exp v ^ 2
      ≤ K * Real.exp (2 * lam * t) := by
  rintro ⟨K, hK⟩
  have hl1 : 0 < lam + 1 := by linarith
  have e : ∀ t, ∫ v in (0 : ℝ)..t, loadH lam Real.exp v ^ 2 =
      (Real.exp (2 * (lam + 1) * t) - 1) / (2 * (lam + 1)) := fun t => by
    have h := Cochrane.ZeroBound.TidyR7OrnsteinUhlenbeck.integral_exp_sq hl1.ne' 0 t
    rw [mul_zero, Real.exp_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [loadH]
    rw [← Real.exp_add]
    ring_nf
  set t := (lam + 1) * |K| + 1 with ht
  have ht0 : 0 ≤ t := by positivity
  have h1 := hK t ht0
  rw [e t] at h1
  set E := Real.exp (2 * lam * t)
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hsplit : Real.exp (2 * (lam + 1) * t) = E * Real.exp (2 * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsplit, div_le_iff₀ (by positivity)] at h1
  have h2 : 2 * t + 1 ≤ Real.exp (2 * t) := Real.add_one_le_exp _
  have h3 : Real.exp (2 * t) - 2 * (lam + 1) * K ≤ 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have h4 : K ≤ |K| := le_abs_self K
  nlinarith

open Cochrane.ZeroBound.TidyR7BrownianExist Cochrane.ZeroBound.TidyR7BrownianSchauder

/-- **Cochrane (2023), §20.2.2, p. 474 (instance): no `L¹`-bounded process with the loading
`e^u`.** On bmPath at the book's calibration (`ρ = 0.05`, `σ = κ = 1`, `T = 5`, `u_r = −2%`,
`g = 0`), for every `π_T` and `c`, the process
`π_t = wPi(π_T)_t + e^{−λ^b t}(c + ∫_0^t e^{λ^b u}e^u dW_u)` is not bounded in `L¹` (nor in
`L²`): the loading `e^u` is in `L²_loc` but violates the growth condition. -/
theorem bmPath_swgr_exp (πT c : ℝ) :
    ¬ BddL1 gaussSeq (fun t ω => wPi 1 1 (1 / 20) 5 (-2 / 100) 0 πT t +
      Real.exp (-(lamb (1 / 20) 1 1 * t)) * (c + mrepInt gaussSeq
        (bmFiltrationReal bmPath measurable_bmPath) bmPath
          (fun v _ => loadH (lamb (1 / 20) 1 1) Real.exp v) 0 t ω)) ∧
    ¬ BddL2 gaussSeq (fun t ω => wPi 1 1 (1 / 20) 5 (-2 / 100) 0 πT t +
      Real.exp (-(lamb (1 / 20) 1 1 * t)) * (c + mrepInt gaussSeq
        (bmFiltrationReal bmPath measurable_bmPath) bmPath
          (fun v _ => loadH (lamb (1 / 20) 1 1) Real.exp v) 0 t ω)) := by
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  have h := swgr_trap_iff hB measurable_bmPath h𝓕 one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0
    πT c Real.continuous_exp.measurable swgr_memLp_exp (fun _ _ => EventuallyEq.rfl)
  have hng := swgr_exp_not_growth (lamb_pos (ρ := 1 / 20) one_pos one_pos).le
  exact ⟨fun h1 => hng (h.1.1 h1), fun h2 => hng (h.2.1 h2)⟩

/-- **Cochrane (2023), §20.2.2, pp. 474–476 (instance): no equilibrium with the loading `e^u`.**
On bmPath at the book's calibration, with `𝓖` the completed natural filtration, there is no
regular `L¹`-bounded equilibrium `(x, π)` of the trap experiment whose inflation has the
representation `π_t = wPi(π_T)_t + e^{−λ^b t}(c + ∫_0^t e^{λ^b u}e^u dW_u)` a.s. (`t ≥ 0`), for
any `π_T`, `c`. -/
theorem bmPath_swgr_no_eqm (πT c : ℝ) :
    ¬ ∃ x π : ℝ → (ℕ → ℝ) → ℝ,
      Regular (augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath)) x ∧
      BddL1 gaussSeq x ∧
      Regular (augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath)) π ∧
      BddL1 gaussSeq π ∧
      IsStochEqm 1 (1 / 20) 1 gaussSeq (augment gaussSeq
          (bmFiltrationReal bmPath measurable_bmPath)) (fun _ => 0) (trapStep (-2 / 100) 5)
        (trapStep 0 5) (fun _ _ => 0) x π ∧
      ∀ t, 0 ≤ t → π t =ᵐ[gaussSeq] fun ω => wPi 1 1 (1 / 20) 5 (-2 / 100) 0 πT t +
        Real.exp (-(lamb (1 / 20) 1 1 * t)) * (c + mrepInt gaussSeq
          (bmFiltrationReal bmPath measurable_bmPath) bmPath
            (fun v _ => loadH (lamb (1 / 20) 1 1) Real.exp v) 0 t ω) := by
  rintro ⟨x, π, -, -, -, hπb, -, hrep⟩
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  have h := swgr_trap_iff hB measurable_bmPath h𝓕 one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0
    πT c Real.continuous_exp.measurable swgr_memLp_exp hrep
  exact swgr_exp_not_growth (lamb_pos (ρ := 1 / 20) one_pos one_pos).le (h.1.1 hπb)

end Cochrane.ZeroBound.TidyR11StochWerningTrackGrowth
