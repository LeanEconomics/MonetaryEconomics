/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR11StochWerningPathsRandom
import ZeroBound.TidyR11StochWerningPathsInstances

/-!
# A random loading on bmPath

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, p. 474 ("do not
explode as time increases") and p. 476 (news), under uncertainty: non-vacuity of
TidyR11StochWerningPathsRandom.

On bmPath at the book's calibration, the loading `H_u = e^{λ^b u}b(u) + G_u` with the slowly
vanishing deterministic `b = swpiLog` of TidyR11StochWerningPathsInstances and the RANDOM news
`G_u(ω) = sin(W_1(ω))·1_{(1,2]}(u)` (its size is set by the history up to date `1`):

* `swprb_integrand`: `G` is in the extended class on every horizon, `|G| ≤ 1`;
* `swprb_energy`: its weighted energy is summable (it vanishes after date `2`);
* `swprb_growth`: `E∫_0^t H² ≤ K e^{2λ^b t}`;
* **`bmPath_swprb_log`**: the equilibrium exists and its inflation path is a.s. unbounded above
  and below.
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningPathsRandomBm

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR7StochWerningTrap
open Cochrane.ZeroBound.TidyR8StochWerningMartingale
open Cochrane.ZeroBound.TidyR9StochWerningInnovations
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR10DoobAugment Cochrane.ZeroBound.TidyR13MRepIntegral
  Cochrane.ZeroBound.TidyR13MRepCutoff Cochrane.ZeroBound.TidyR7ItoUnbounded
open Cochrane.ZeroBound.TidyR7BrownianExist Cochrane.ZeroBound.TidyR7BrownianSchauder
open Cochrane.ZeroBound.TidyR10StochWerningLocLoading
open Cochrane.ZeroBound.TidyR11StochWerningPathsCriterion
  Cochrane.ZeroBound.TidyR11StochWerningPathsInstances
  Cochrane.ZeroBound.TidyR11StochWerningPathsRandom
open scoped NNReal ENNReal

/-- Cochrane (2023), §20.2.2, p. 476: the random news `G_u = sin(W_1)·1_{(1,2]}(u)` on bmPath. -/
noncomputable def swprbG : ℝ → (ℕ → ℝ) → ℝ :=
  mrepCut 1 2 fun _ ω => Real.sin (bmReal bmPath 1 ω)

/-- Cochrane (2023), §20.2.2, p. 476 (tool): `sin(W_1)` is `𝓕_1`-measurable. -/
theorem swprb_adapted : StronglyMeasurable[bmFiltrationReal bmPath measurable_bmPath 1]
    fun ω => Real.sin (bmReal bmPath 1 ω) :=
  Real.continuous_sin.comp_stronglyMeasurable
    ((bmFiltrationReal_isBM isPreBrownianReal_bmPath measurable_bmPath).adapted 1)

/-- Cochrane (2023), §20.2.2, p. 476 (tool): the random news is bounded by `1`. -/
theorem swprb_bdd (u : ℝ) (ω : ℕ → ℝ) : |swprbG u ω| ≤ 1 := by
  unfold swprbG mrepCut
  rw [abs_mul]
  have h1 : |(Set.Ioc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) u| ≤ 1 := by
    by_cases h : u ∈ Set.Ioc (1 : ℝ) 2 <;> simp [Set.indicator, h]
  calc |Real.sin (bmReal bmPath 1 ω)| * |(Set.Ioc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) u|
      ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) h1 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Cochrane (2023), §20.2.2, p. 476 (tool): the random news is in the extended class on every
horizon. -/
theorem swprb_integrand (T' : ℝ) :
    MRepIntegrand gaussSeq (bmFiltrationReal bmPath measurable_bmPath) swprbG 0 T' := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  have hZm : Measurable fun ω => Real.sin (bmReal bmPath 1 ω) :=
    (swprb_adapted.mono ((bmFiltrationReal bmPath measurable_bmPath).le 1)).measurable
  have hZ2 : MemLp (fun ω => Real.sin (bmReal bmPath 1 ω)) 2 gaussSeq :=
    MemLp.of_bound hZm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have h2 := (mrep_cut hB measurable_bmPath h𝓕 le_rfl zero_le_one one_le_two
    (le_max_left 2 T') (G := fun _ ω => Real.sin (bmReal bmPath 1 ω))
    (msIntegrand_const (s := 1) (t := 2) swprb_adapted hZ2)
    (hZm.comp measurable_snd)).1
  exact mrep_mono h2 le_rfl (le_max_right 2 T')

/-- Cochrane (2023), §20.2.2, p. 476 (tool): the weighted energy of the random news is summable
(it vanishes after date `2`). -/
theorem swprb_energy : Summable (swprEnergy gaussSeq (lamb (1 / 20) 1 1) swprbG) := by
  have := isProbabilityMeasure_gaussSeq
  refine summable_of_ne_finset_zero (s := Finset.range 2) fun n hn => ?_
  have hn2 : 2 ≤ n := by simp at hn; omega
  have hae : ∀ᵐ x ∂mrepMeasure gaussSeq n ((n : ℝ) + 1), Function.uncurry swprbG x ^ 2 = 0 := by
    have h1 : ∀ᵐ x ∂mrepMeasure gaussSeq n ((n : ℝ) + 1), x.1 ∈ Set.Ioc (n : ℝ) (n + 1) :=
      (measurePreserving_fst (μ := volume.restrict (Set.Ioc (n : ℝ) (n + 1)))
        (ν := gaussSeq)).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1] with x hx
    have h2 : (2 : ℝ) < x.1 := lt_of_le_of_lt (by exact_mod_cast hn2) hx.1
    have h3 : x.1 ∉ Set.Ioc (1 : ℝ) 2 := fun h => absurd h.2 (not_le.2 h2)
    simp [swprbG, mrepCut, Function.uncurry, Set.indicator, h3]
  simp only [swprEnergy, integral_congr_ae hae, integral_zero, mul_zero]

/-- Cochrane (2023), §20.2.2, p. 476 (tool): the growth condition for
`H = e^{λ^b u}swpiLog(u) + G`: `E∫_0^t H² ≤ (2/(2λ^b) + 2/(2λ^b))e^{2λ^b t}`. -/
theorem swprb_growth (t : ℝ) (ht : 0 ≤ t) :
    ∫ x, Function.uncurry (fun u ω => loadH (lamb (1 / 20) 1 1) swpiLog u + swprbG u ω) x ^ 2
      ∂mrepMeasure gaussSeq 0 t ≤
      (2 * (1 ^ 2 / (2 * lamb (1 / 20) 1 1)) + 2 * (1 ^ 2 / (2 * lamb (1 / 20) 1 1))) *
        Real.exp (2 * lamb (1 / 20) 1 1 * t) := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  set lam := lamb (1 / 20) 1 1 with hlam
  have hlam0 : 0 < lam := lamb_pos one_pos one_pos
  obtain ⟨hc, hb1, -⟩ := swpiLog_props
  obtain ⟨hbL, hK, -⟩ := swloc_loading_bdd hB measurable_bmPath h𝓕
    (ae_of_all _ continuous_bmPath) one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0
    hc.measurable (B := 1) fun v _ => hb1 v
  have hHb := swloc_mrepIntegrand_det (P := gaussSeq) (bmFiltrationReal bmPath measurable_bmPath)
    (swpc_memLp_loadH hlam0 hc.measurable hbL t)
  have h1 := hHb.memLp.integrable_sq
  have h2 := (swprb_integrand t).memLp.integrable_sq
  have hb : ∫ x, Function.uncurry (fun (u : ℝ) (_ : ℕ → ℝ) => loadH lam swpiLog u) x ^ 2
      ∂mrepMeasure gaussSeq 0 t ≤ 1 ^ 2 / (2 * lam) * Real.exp (2 * lam * t) := by
    rw [swloc_integral_sq, ← intervalIntegral.integral_of_le ht]
    exact hK t ht
  have hg := swinnov_growth_of_bdd hlam0 swprb_integrand swprb_bdd t ht
  calc ∫ x, Function.uncurry (fun u ω => loadH lam swpiLog u + swprbG u ω) x ^ 2
        ∂mrepMeasure gaussSeq 0 t
      ≤ ∫ x, (2 * Function.uncurry (fun (u : ℝ) (_ : ℕ → ℝ) => loadH lam swpiLog u) x ^ 2 +
          2 * Function.uncurry swprbG x ^ 2) ∂mrepMeasure gaussSeq 0 t := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          ((h1.const_mul 2).add (h2.const_mul 2)) (ae_of_all _ fun x => ?_)
        simp only [Function.uncurry]
        nlinarith [sq_nonneg (loadH lam swpiLog x.1 - swprbG x.1 x.2)]
    _ = 2 * ∫ x, Function.uncurry (fun (u : ℝ) (_ : ℕ → ℝ) => loadH lam swpiLog u) x ^ 2
          ∂mrepMeasure gaussSeq 0 t +
        2 * ∫ x, Function.uncurry swprbG x ^ 2 ∂mrepMeasure gaussSeq 0 t := by
        rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ _ := by
        have hex : 0 ≤ Real.exp (2 * lam * t) := (Real.exp_pos _).le
        nlinarith

/-- **Cochrane (2023), §20.2.2, pp. 474–476 (non-vacuity): a random loading.** On bmPath at the
book's calibration, the loading `H_u = e^{λ^b u}(1 + log(1 + u))^{−1/4} + sin(W_1)·1_{(1,2]}(u)`
(random: the size of the news on `(1, 2]` depends on the history up to date `1`) gives a
mean-square bounded equilibrium for the completed filtration whose inflation path is almost
surely unbounded above and below on `[0, ∞)` (`swpr_loading_dichotomy` with
`swpi_log_not_bounded`). -/
theorem bmPath_swprb_log :
    ∃ M : ℝ → (ℕ → ℝ) → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[gaussSeq] fun ω => 0 + mrepInt gaussSeq
        (bmFiltrationReal bmPath measurable_bmPath) bmPath
          (fun u ω => loadH (lamb (1 / 20) 1 1) swpiLog u + swprbG u ω) 0 t ω) ∧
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
  obtain ⟨hc, hb1, -⟩ := swpiLog_props
  obtain ⟨hbL, -, -⟩ := swloc_loading_bdd hB measurable_bmPath h𝓕
    (ae_of_all _ continuous_bmPath) one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0
    hc.measurable (B := 1) fun v _ => hb1 v
  obtain ⟨M, hMI, heq, hbπ, h1, -, -, -⟩ := swpr_loading_dichotomy hB measurable_bmPath h𝓕
    (ae_of_all _ continuous_bmPath) one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0 0
    hc.measurable hbL swprb_integrand swprb_energy swprb_growth
  exact ⟨M, hMI, heq, hbπ, h1 swpi_log_not_bounded⟩

end Cochrane.ZeroBound.TidyR11StochWerningPathsRandomBm
