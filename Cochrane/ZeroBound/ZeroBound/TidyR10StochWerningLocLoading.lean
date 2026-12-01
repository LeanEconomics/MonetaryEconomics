/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR10StochWerningTrackMart
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Deterministic innovation loadings that are only locally square integrable

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, pp. 474–476
(equations (20.5)–(20.6), "the fiscal innovation", p. 476), under uncertainty.

TidyR8StochWerningMartingale (`isStochEqm_loading`) builds the equilibria with innovation
`dπ_t = b(t) dW_t` for `C¹` loadings and TidyR9StochWerningInnovations
(`swinnov_loading_continuous`) for continuous bounded ones. Here the loading `b` is any
measurable deterministic function with `∫_0^t b² < ∞` for every `t` (`L²_loc`), e.g. a step
`b = 1_{[1,2)}` that switches on at a news date.

## Main results

* **`swloc_mrepIntegrand_det`**: a measurable deterministic `h ∈ L²((s, t])` is in the extended
  integrand class `TidyR13MRepIntegral.MRepIntegrand` on `[s, t]` — bounded continuous functions
  are dense in `L²` (Mathlib `MemLp.exists_boundedContinuous_integral_rpow_sub_le`), and a
  continuous deterministic integrand is mean-square continuous
  (`TidyR9StochWerningInnovations.swinnov_msIntegrand_det`).
* `swloc_integral_sq`: `E∫_0^t h² = ∫_0^t h²` for deterministic `h`;
  `swloc_memLp_loadH`: `e^{λu}b(u)` is in `L²((0, t])` when `b` is.
* **`swloc_loading`**: for every measurable `b ∈ L²_loc` with the growth condition
  `∫_0^t e^{2λ^b u}b(u)² du ≤ K e^{2λ^b t}`, the innovation `M_t = ∫_0^t e^{λ^b u}b(u) dW_u`
  (continuous version) gives a regular mean-square bounded equilibrium of the trap experiment for
  the completed filtration, with `E[(π_t − wPi(0)_t)²] = e^{−2λ^b t}∫_0^t e^{2λ^b u}b(u)² du`;
  **`swloc_loading_bdd`**: every bounded measurable `b` satisfies the growth condition.
* `swloc_track_loading`: the same loadings in the tracking model (natural-rate shocks).
* Non-vacuity: `swloc_step_not_continuousAt` (the step `1_{[1,2)}` jumps at the news date `1`)
  and `bmPath_swloc_step` (its equilibrium on bmPath at the book's calibration).
-/

namespace Cochrane.ZeroBound.TidyR10StochWerningLocLoading

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR7StochWerningTrap
open Cochrane.ZeroBound.TidyR8StochWerningNaturalMean
open Cochrane.ZeroBound.TidyR8StochWerningMartingale
open Cochrane.ZeroBound.TidyR8StochWerningNaturalTrack
open Cochrane.ZeroBound.TidyR9StochWerningInnovations
open Cochrane.ZeroBound.TidyR10StochWerningTrackMart
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR10DoobAugment Cochrane.ZeroBound.TidyR13MRepIntegral
open scoped NNReal BoundedContinuousFunction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-! ## Deterministic `L²` integrands are in the extended class -/

/-- Cochrane (2023), §20.2.2, p. 475 (tool): for a deterministic integrand,
`∫ h² d(dt × dP)` on `(s, t]` is `∫_{(s,t]} h²`. -/
theorem swloc_integral_sq [IsProbabilityMeasure P] (h : ℝ → ℝ) (s t : ℝ) :
    ∫ x, Function.uncurry (fun (u : ℝ) (_ : Ω) => h u) x ^ 2 ∂mrepMeasure P s t =
      ∫ u in Set.Ioc s t, h u ^ 2 := by
  have e := integral_fun_fst (μ := volume.restrict (Set.Ioc s t)) (ν := P) (fun u => h u ^ 2)
  rw [probReal_univ, one_smul] at e
  exact e

/-- **Cochrane (2023), §20.2.2, p. 475: deterministic locally square-integrable loadings are
admissible integrands.** On a probability space, for any filtration, a measurable deterministic
`h` with `h ∈ L²((s, t])` lies in the extended integrand class on `[s, t]` (the
`L²(dt × dP)`-closure of the mean-square continuous integrands): bounded continuous functions
are dense in `L²((s, t])`. -/
theorem swloc_mrepIntegrand_det [IsProbabilityMeasure P] (𝓕 : Filtration ℝ mΩ) {h : ℝ → ℝ}
    {s t : ℝ} (hL : MemLp h 2 (volume.restrict (Set.Ioc s t))) :
    MRepIntegrand P 𝓕 (fun u _ => h u) s t := by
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
  refine ⟨fun n u _ => g n u, hms, hmeas, fun n => mrep_memLp_uncurry (hms n) (hmeas n),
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

/-- Cochrane (2023), §20.2.2, p. 475 (tool): if `b ∈ L²((0, t])` is measurable then so is the
Wiener-integral integrand `e^{λu}b(u)` (`λ ≥ 0`). -/
theorem swloc_memLp_loadH {lam : ℝ} (hlam : 0 ≤ lam) {b : ℝ → ℝ} (hbm : Measurable b) {t : ℝ}
    (hb : MemLp b 2 (volume.restrict (Set.Ioc 0 t))) :
    MemLp (loadH lam b) 2 (volume.restrict (Set.Ioc 0 t)) := by
  refine hb.of_le_mul (c := Real.exp (lam * t))
    (((by fun_prop : Continuous fun u => Real.exp (lam * u)).measurable.mul
      hbm).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
  simp only [loadH, norm_mul, Real.norm_eq_abs, Real.abs_exp]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.2 hlam))
    (abs_nonneg _)

/-! ## Equilibria with `L²_loc` loadings -/

/-- **Cochrane (2023), (20.5)–(20.6), p. 474: equilibria with locally square-integrable
deterministic innovation loadings.** Let `W` be pre-Brownian with measurable values and a.s.
continuous paths, `𝓕` admissible, `σ, κ > 0`, and `b` measurable with `b ∈ L²((0, t])` for every
`t` and `∫_0^t e^{2λ^b u}b(u)² du ≤ K e^{2λ^b t}` for `t ≥ 0`. There is `M` with every path
continuous and `M_t = ∫_0^t e^{λ^b u}b(u) dW_u` a.s. (the extended integral) such that
`π = wPi(0) + e^{−λ^b t}M`, `x = wX(0) + (λ^f/κ)e^{−λ^b t}M` (innovation `dπ_t = b(t)dW_t`) is a
stochastic equilibrium of the trap experiment for the completed filtration, regular and bounded
in mean square, with `E[(e^{−λ^b t}M_t)²] = e^{−2λ^b t}∫_0^t e^{2λ^b u}b(u)² du`. Extends
`TidyR9StochWerningInnovations.swinnov_loading_continuous` (continuous bounded loadings). -/
theorem swloc_loading (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    {𝓕 : Filtration ℝ mΩ} (h𝓕 : BMFiltration P W 𝓕)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω) {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (T u g : ℝ) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) {K : ℝ}
    (hK : ∀ t, 0 ≤ t → ∫ v in (0 : ℝ)..t, loadH (lamb ρ κ σ) b v ^ 2
      ≤ K * Real.exp (2 * lamb ρ κ σ * t)) :
    ∃ M : ℝ → Ω → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[P]
        mrepInt P 𝓕 W (fun v _ => loadH (lamb ρ κ σ) b v) 0 t) ∧
      (∀ ω, Continuous fun t => M t ω) ∧
      IsStochEqm σ ρ κ P (augment P 𝓕) (fun _ => 0) (trapStep u T) (trapStep g T)
        (fun _ _ => 0) (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M))
        (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      Regular (augment P 𝓕) (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      Regular (augment P 𝓕) (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      BddL2 P (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      BddL2 P (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      ∀ t, 0 ≤ t → ∫ ω, innovZeta (lamb ρ κ σ) M t ω ^ 2 ∂P =
        Real.exp (-(lamb ρ κ σ * t)) ^ 2 * ∫ v in (0 : ℝ)..t, loadH (lamb ρ κ σ) b v ^ 2 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set lam := lamb ρ κ σ with hlam
  have hlam0 : 0 < lam := lamb_pos hκ hσ
  have hH : ∀ T', MRepIntegrand P 𝓕 (fun v _ => loadH lam b v) 0 T' := fun T' =>
    swloc_mrepIntegrand_det 𝓕 (swloc_memLp_loadH hlam0.le hbm (hbL T'))
  have hsq : ∀ t, 0 ≤ t → ∫ x, Function.uncurry (fun (v : ℝ) (_ : Ω) => loadH lam b v) x ^ 2
      ∂mrepMeasure P 0 t = ∫ v in (0 : ℝ)..t, loadH lam b v ^ 2 := fun t ht => by
    rw [swloc_integral_sq, intervalIntegral.integral_of_le ht]
  obtain ⟨M, hMI, hMc, heq, hrx, hrπ, hbx, hbπ⟩ := swinnov_eqm_of_integrand hB hW h𝓕 hcont hσ hκ
    T u g 0 hH (K := K) fun t ht => by rw [hsq t ht]; exact hK t ht
  refine ⟨M, fun t ht => ?_, hMc, heq, hrx, hrπ, hbx, hbπ, fun t ht => ?_⟩
  · filter_upwards [hMI t ht] with ω hω
    rw [hω, zero_add]
  · have hz : (fun ω => innovZeta lam M t ω ^ 2) =ᵐ[P] fun ω =>
        Real.exp (-(lam * t)) ^ 2 * mrepInt P 𝓕 W (fun v _ => loadH lam b v) 0 t ω ^ 2 := by
      filter_upwards [hMI t ht] with ω hω
      simp only [innovZeta, hω, zero_add]
      ring
    rw [integral_congr_ae hz, integral_const_mul, mrep_isometry hB hW h𝓕 le_rfl (hH t),
      hsq t ht]

/-- **Cochrane (2023), (20.5)–(20.6), p. 474: bounded measurable loadings.** Under the
hypotheses of `swloc_loading` on `W` and `𝓕`, every measurable loading `b` with `|b(u)| ≤ B` for
`u ≥ 0` satisfies `b ∈ L²_loc` and the growth condition with `K = B²/(2λ^b)`, so it gives a
regular mean-square bounded equilibrium for the completed filtration with
`M_t = ∫_0^t e^{λ^b u}b(u) dW_u` a.s. -/
theorem swloc_loading_bdd (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    {𝓕 : Filtration ℝ mΩ} (h𝓕 : BMFiltration P W 𝓕)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω) {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (T u g : ℝ) {b : ℝ → ℝ} (hbm : Measurable b) {B : ℝ} (hbB : ∀ v, 0 ≤ v → |b v| ≤ B) :
    (∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) ∧
    (∀ t, 0 ≤ t → ∫ v in (0 : ℝ)..t, loadH (lamb ρ κ σ) b v ^ 2
      ≤ B ^ 2 / (2 * lamb ρ κ σ) * Real.exp (2 * lamb ρ κ σ * t)) ∧
    ∃ M : ℝ → Ω → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[P]
        mrepInt P 𝓕 W (fun v _ => loadH (lamb ρ κ σ) b v) 0 t) ∧
      IsStochEqm σ ρ κ P (augment P 𝓕) (fun _ => 0) (trapStep u T) (trapStep g T)
        (fun _ _ => 0) (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M))
        (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      Regular (augment P 𝓕) (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      BddL2 P (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) := by
  set lam := lamb ρ κ σ with hlam
  have hlam0 : 0 < lam := lamb_pos hκ hσ
  have hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t)) := fun t =>
    MemLp.of_bound hbm.aestronglyMeasurable B ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun v hv => by rw [Real.norm_eq_abs]; exact hbB v hv.1.le))
  have hK : ∀ t, 0 ≤ t → ∫ v in (0 : ℝ)..t, loadH lam b v ^ 2
      ≤ B ^ 2 / (2 * lam) * Real.exp (2 * lam * t) := by
    intro t ht
    have hi : IntervalIntegrable (fun v => loadH lam b v ^ 2) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      exact (swloc_memLp_loadH hlam0.le hbm (hbL t)).integrable_sq
    have e2 : ∫ v in (0 : ℝ)..t, loadH lam b v ^ 2 ≤
        ∫ v in (0 : ℝ)..t, B ^ 2 * Real.exp (lam * v) ^ 2 := by
      refine intervalIntegral.integral_mono_ae_restrict ht hi
        ((by fun_prop : Continuous fun v => B ^ 2 * Real.exp (lam * v) ^ 2).intervalIntegrable
          0 t) ?_
      refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun v hv => ?_)
      simp only [loadH, mul_pow]
      rw [mul_comm]
      have : b v ^ 2 ≤ B ^ 2 := by
        have := hbB v hv.1
        nlinarith [abs_nonneg (b v), sq_abs (b v)]
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul,
      Cochrane.ZeroBound.TidyR7OrnsteinUhlenbeck.integral_exp_sq hlam0.ne', mul_zero,
      Real.exp_zero] at e2
    calc ∫ v in (0 : ℝ)..t, loadH lam b v ^ 2
        ≤ B ^ 2 * ((Real.exp (2 * lam * t) - 1) / (2 * lam)) := e2
      _ ≤ B ^ 2 / (2 * lam) * Real.exp (2 * lam * t) := by
          rw [show B ^ 2 * ((Real.exp (2 * lam * t) - 1) / (2 * lam)) =
            B ^ 2 / (2 * lam) * Real.exp (2 * lam * t) - B ^ 2 / (2 * lam) by ring]
          have : 0 ≤ B ^ 2 / (2 * lam) := by positivity
          linarith
  obtain ⟨M, hMI, -, heq, -, hrπ, -, hbπ, -⟩ := swloc_loading hB hW h𝓕 hcont hσ hκ T u g hbm
    hbL hK
  exact ⟨hbL, hK, M, hMI, heq, hrπ, hbπ⟩

/-- **Cochrane (2023), §20.2.2, p. 474, under the tracking rule: locally square-integrable
stable innovation loadings.** On the completed Brownian filtration, with a regular `L²`-bounded
natural-rate shock `ν` (`E_t dν = −ην dt`, `η ≥ 0`) and a measurable `b ∈ L²_loc` with the
growth condition of `swloc_loading`, the processes `trackPi(π_T) + e^{−λ^b t}M`,
`trackX(π_T) + (λ^f/κ)e^{−λ^b t}M`, `M_t = ∫_0^t e^{λ^b u}b(u) dW_u`, are a regular tracking
equilibrium bounded in mean square. -/
theorem swloc_track_loading (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) {σ ρ κ η : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hη : 0 ≤ η) (T u g πT : ℝ) {ν : ℝ → Ω → ℝ} (hν : Regular (bmFiltrationReal W hW) ν)
    (hνb : BddL2 P ν) (hνd : ExpDrift P (bmFiltrationReal W hW) ν (fun r ω => -(η * ν r ω)))
    {b : ℝ → ℝ} (hbm : Measurable b) (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t)))
    {K : ℝ} (hK : ∀ t, 0 ≤ t → ∫ v in (0 : ℝ)..t, loadH (lamb ρ κ σ) b v ^ 2
      ≤ K * Real.exp (2 * lamb ρ κ σ * t)) :
    ∃ M : ℝ → Ω → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[P]
        mrepInt P (bmFiltrationReal W hW) W (fun v _ => loadH (lamb ρ κ σ) b v) 0 t) ∧
      IsStochEqmTrack σ ρ κ P (augment P (bmFiltrationReal W hW)) T u g ν
        (fun t ω => trackX σ κ ρ η T u g πT ν t ω +
          lamf ρ κ σ / κ * innovZeta (lamb ρ κ σ) M t ω)
        (fun t ω => trackPi σ κ ρ η T u g πT ν t ω + innovZeta (lamb ρ κ σ) M t ω) ∧
      BddL2 P (fun t ω => trackPi σ κ ρ η T u g πT ν t ω + innovZeta (lamb ρ κ σ) M t ω) ∧
      BddL2 P (fun t ω => trackX σ κ ρ η T u g πT ν t ω +
          lamf ρ κ σ / κ * innovZeta (lamb ρ κ σ) M t ω) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hlam0 : 0 < lamb ρ κ σ := lamb_pos hκ hσ
  have hH : ∀ T', MRepIntegrand P (bmFiltrationReal W hW)
      (fun v _ => loadH (lamb ρ κ σ) b v) 0 T' := fun T' =>
    swloc_mrepIntegrand_det _ (swloc_memLp_loadH hlam0.le hbm (hbL T'))
  obtain ⟨M, hMI, -, heq, -, -, bπ, bx⟩ := swtrack_eqm_of_integrand hB hW hcont hσ hκ hη T u g
    πT 0 hν hνb hνd hH (K := K) fun t ht => by
      rw [swloc_integral_sq, ← intervalIntegral.integral_of_le ht]
      exact hK t ht
  refine ⟨M, fun t ht => ?_, heq, bπ, bx⟩
  filter_upwards [hMI t ht] with ω hω
  rw [hω, zero_add]

/-! ## Non-vacuity: a loading that switches on at a news date -/

/-- Cochrane (2023), §20.2.2, p. 476 (non-vacuity, tool): the step loading `1_{[1,2)}` (news
from date `1` to date `2`) jumps at the news date `1`, so it is not continuous and is not
covered by `TidyR9StochWerningInnovations.swinnov_loading_continuous`. -/
theorem swloc_step_not_continuousAt :
    ¬ ContinuousAt (Set.indicator (Set.Ico (1 : ℝ) 2) fun _ => (1 : ℝ)) 1 := by
  intro h
  have h1 : Tendsto (Set.indicator (Set.Ico (1 : ℝ) 2) fun _ => (1 : ℝ)) (𝓝[<] 1) (𝓝 1) := by
    have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    rwa [Set.indicator_of_mem (show (1 : ℝ) ∈ Set.Ico 1 2 by norm_num)] at this
  have h0 : Tendsto (Set.indicator (Set.Ico (1 : ℝ) 2) fun _ => (1 : ℝ)) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ∉ Set.Ico (1 : ℝ) 2 := fun hm => absurd hm.1 (not_le.2 hx)
    simp only [Set.indicator, hx', ↓reduceIte]
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

open Cochrane.ZeroBound.TidyR7BrownianExist Cochrane.ZeroBound.TidyR7BrownianSchauder

/-- **Cochrane (2023), (20.5)–(20.6), p. 474, and p. 476 (non-vacuity): news that switches on at
a date.** On bmPath at the book's calibration (`ρ = 0.05`, `σ = κ = 1`, `T = 5`, `u_r = −2%`,
`g = 0`), the step loading `b = 1_{[1,2)}` (innovation `dπ_t = dW_t` for `1 ≤ t < 2` only;
not continuous, `swloc_step_not_continuousAt`) gives a regular mean-square bounded equilibrium
for the completed filtration, with `M_t = ∫_0^t e^{λ^b u}1_{[1,2)}(u) dW_u` a.s. -/
theorem bmPath_swloc_step :
    ∃ M : ℝ → (ℕ → ℝ) → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[gaussSeq]
        mrepInt gaussSeq (bmFiltrationReal bmPath measurable_bmPath) bmPath
          (fun v _ => loadH (lamb (1 / 20) 1 1)
            (Set.indicator (Set.Ico (1 : ℝ) 2) fun _ => (1 : ℝ)) v) 0 t) ∧
      IsStochEqm 1 (1 / 20) 1 gaussSeq (augment gaussSeq
          (bmFiltrationReal bmPath measurable_bmPath)) (fun _ => 0) (trapStep (-2 / 100) 5)
        (trapStep 0 5) (fun _ _ => 0)
        (zX 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M))
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      Regular (augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath))
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      BddL2 gaussSeq (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  obtain ⟨-, -, hM⟩ := swloc_loading_bdd hB measurable_bmPath h𝓕
    (ae_of_all _ continuous_bmPath) one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0
    (b := Set.indicator (Set.Ico (1 : ℝ) 2) fun _ => (1 : ℝ))
    (measurable_const.indicator measurableSet_Ico) (B := 1) fun v _ => by
      by_cases hv : v ∈ Set.Ico (1 : ℝ) 2 <;> simp [Set.indicator, hv]
  exact hM

end Cochrane.ZeroBound.TidyR10StochWerningLocLoading
