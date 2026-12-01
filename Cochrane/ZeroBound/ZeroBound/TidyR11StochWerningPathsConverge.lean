/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR11StochWerningPathsCriterion
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Square-integrable weighted loadings: the innovation martingale converges

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, p. 474 ("do not
explode as time increases"), under uncertainty.

If the weighted loading is square integrable on the whole half-line,
`∫_0^∞ e^{2λu}b(u)² du < ∞`, the news eventually stops mattering even though `b` need not vanish
after any date: the innovation martingale `M_t = ∫_0^t e^{λu}b(u)dW_u` converges almost surely
(it is bounded in `L²`), so `ζ_t = e^{−λt}M_t → 0` and the equilibrium paths are bounded.

* **`swpcv_tendsto`**: for a continuous version `M` of `∫_0^t h dW` with deterministic
  measurable `h` and `∫_0^∞ h² < ∞`, `M_t` converges almost surely as `t → ∞`. The proof is a
  Cauchy criterion: by Ottaviani's inequality
  (`TidyR11StochWerningPathsOttaviani.swpo_wiener`) and Chebyshev,
  `P(sup_{u ≥ n}|M_u − M_n| > 2K) ≤ 2∫_n^∞ h²/K² → 0`.
* **`swpcv_loading_converge`**: for measurable `b` with `∫_0^∞ e^{2λ^b u}b(u)² du < ∞` (`b` may be
  unbounded), the equilibrium of `TidyR10StochWerningLocLoading.swloc_loading` exists, and
  almost surely `M_t` converges, `π_t − wPi(0)_t → 0` and the path of `π` is bounded.
* **`bmPath_swpcv_exp`**: on bmPath, `b(u) = e^{−(λ^b+1)u}` (never zero) is an instance.
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningPathsConverge

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR7StochWerningTrap
open Cochrane.ZeroBound.TidyR8StochWerningMartingale
open Cochrane.ZeroBound.TidyR9StochWerningInnovations
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR10DoobAugment Cochrane.ZeroBound.TidyR13MRepIntegral
open Cochrane.ZeroBound.TidyR10StochWerningUnboundedVanish
  Cochrane.ZeroBound.TidyR10StochWerningLocLoading
open Cochrane.ZeroBound.TidyR11StochWerningPathsOttaviani
  Cochrane.ZeroBound.TidyR11StochWerningPathsCriterion
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-- Cochrane (2023), §20.2.2, p. 474 (tool): Chebyshev's inequality
`P(|X| > K) ≤ E[X²]/K²`. -/
theorem swpcv_cheb [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) {K : ℝ}
    (hK : 0 < K) : P {ω | K < |X ω|} ≤ ENNReal.ofReal ((∫ ω, X ω ^ 2 ∂P) / K ^ 2) := by
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (ae_of_all _ fun ω => sq_nonneg (X ω)) hX.integrable_sq (K ^ 2)
  have hsub : {ω | K < |X ω|} ⊆ {ω | K ^ 2 ≤ X ω ^ 2} := fun ω hω => by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← sq_abs (X ω)]
    exact pow_le_pow_left₀ hK.le hω.le 2
  have hK2 : 0 < K ^ 2 := by positivity
  have hreal : P.real {ω | K ^ 2 ≤ X ω ^ 2} ≤ (∫ ω, X ω ^ 2 ∂P) / K ^ 2 := by
    rw [le_div_iff₀ hK2]; linarith
  calc P {ω | K < |X ω|} ≤ P {ω | K ^ 2 ≤ X ω ^ 2} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | K ^ 2 ≤ X ω ^ 2}) := (ofReal_measureReal).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the tail integrals of an integrable function on
`(0, ∞)` tend to zero, `∫_n^∞ f → 0`. -/
theorem swpcv_tail_tendsto {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) :
    Tendsto (fun n : ℕ => ∫ u in Set.Ioi (n : ℝ), f u) atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone (μ := volume) (f := f)
    (s := fun n : ℕ => Set.Ioi (n : ℝ)) (fun n => measurableSet_Ioi)
    (fun m n hmn => Set.Ioi_subset_Ioi (by exact_mod_cast hmn)) ⟨0, by simpa using hf⟩
  have he : (⋂ n : ℕ, Set.Ioi (n : ℝ)) = ∅ := by
    ext u
    simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    exact exists_nat_ge u
  rwa [he, Measure.restrict_empty, integral_zero_measure] at h

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the probability that `M` moves by more than `2K`
after `n` is at most `2∫_n^∞ h²/K²`, when `∫_n^∞ h² ≤ K²/2`. -/
theorem swpcv_after (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {h : ℝ → ℝ} {M : ℝ → Ω → ℝ}
    (hM : ∀ t, 0 ≤ t → M t =ᵐ[P] mrepInt P 𝓕 W (fun u _ => h u) 0 t)
    (hMc : ∀ ω, Continuous fun t => M t ω)
    (hL : ∀ t, MemLp h 2 (volume.restrict (Set.Ioc 0 t)))
    (hint : IntegrableOn (fun u => h u ^ 2) (Set.Ioi 0)) (n : ℕ) {K : ℝ} (hK : 0 < K)
    (hq : ∫ u in Set.Ioi (n : ℝ), h u ^ 2 ≤ K ^ 2 / 2) :
    P {ω | ∃ u ∈ Set.Ici (n : ℝ), 2 * K < |M u ω - M n ω|} ≤
      2 * ENNReal.ofReal ((∫ u in Set.Ioi (n : ℝ), h u ^ 2) / K ^ 2) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hintn : IntegrableOn (fun u => h u ^ 2) (Set.Ioi (n : ℝ)) :=
    hint.mono_set (Set.Ioi_subset_Ioi hn0)
  have hsub : ∀ T : ℝ, ∫ u in Set.Ioc (n : ℝ) T, h u ^ 2 ≤ ∫ u in Set.Ioi (n : ℝ), h u ^ 2 :=
    fun T => setIntegral_mono_set hintn (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall Set.Ioc_subset_Ioi_self)
  set E : ℕ → Set Ω := fun T =>
    {ω | ∃ u ∈ Set.Icc (n : ℝ) (n + T + 1), 2 * K < |M u ω - M n ω|} with hE
  have hmono : Monotone E := fun T T' hTT' ω hω => by
    obtain ⟨u, hu, huK⟩ := hω
    have : (T : ℝ) ≤ T' := by exact_mod_cast hTT'
    exact ⟨u, ⟨hu.1, by linarith [hu.2]⟩, huK⟩
  have hcover : {ω | ∃ u ∈ Set.Ici (n : ℝ), 2 * K < |M u ω - M n ω|} ⊆ ⋃ T, E T := by
    intro ω hω
    obtain ⟨u, hu, huK⟩ := hω
    obtain ⟨T, hT⟩ := exists_nat_ge u
    exact Set.mem_iUnion.2 ⟨T, u, ⟨hu, by linarith⟩, huK⟩
  calc P {ω | ∃ u ∈ Set.Ici (n : ℝ), 2 * K < |M u ω - M n ω|} ≤ P (⋃ T, E T) :=
        measure_mono hcover
    _ = ⨆ T, P (E T) := hmono.measure_iUnion
    _ ≤ _ := iSup_le fun T => by
        have hT : (n : ℝ) < n + T + 1 := by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
        have h1 := swpo_wiener hB hW h𝓕 hM hMc hL hn0 hT hK ((hsub _).trans hq)
        refine h1.trans ?_
        gcongr
        have hincr := swpo_incr hB hW h𝓕 hM hL hn0 hT.le
        have hLn := swpo_memLp_sub hL hn0 (b := (n : ℝ) + T + 1)
        have hH := swloc_mrepIntegrand_det (P := P) 𝓕 hLn
        have hmem : MemLp (fun ω => M ((n : ℝ) + T + 1) ω - M n ω) 2 P :=
          (memLp_mrepInt hB hW h𝓕 hn0 hH).ae_eq hincr.symm
        refine (swpcv_cheb hmem hK).trans (ENNReal.ofReal_le_ofReal ?_)
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg K)
        have hsq : (fun ω => (M ((n : ℝ) + T + 1) ω - M n ω) ^ 2) =ᵐ[P]
            fun ω => mrepInt P 𝓕 W (fun u _ => h u) n ((n : ℝ) + T + 1) ω ^ 2 :=
          hincr.mono fun ω hω => by
            change (M ((n : ℝ) + T + 1) ω - M n ω) ^ 2 = _
            rw [show M ((n : ℝ) + T + 1) ω - M n ω =
              mrepInt P 𝓕 W (fun u _ => h u) n ((n : ℝ) + T + 1) ω from hω]
        rw [integral_congr_ae hsq, mrep_isometry hB hW h𝓕 hn0 hH, swloc_integral_sq]
        exact hsub _

/-- **Cochrane (2023), §20.2.2, p. 474: an `L²`-bounded Wiener martingale converges.** Let `W`
be pre-Brownian with measurable values, `𝓕` admissible, `h` measurable deterministic with
`h ∈ L²((0, t])` for every `t` and `∫_0^∞ h² < ∞`, and `M` with continuous paths and
`M_t = ∫_0^t h dW` a.s. for `t ≥ 0`. Then almost surely `M_t` converges as `t → ∞`. -/
theorem swpcv_tendsto (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {h : ℝ → ℝ} {M : ℝ → Ω → ℝ}
    (hM : ∀ t, 0 ≤ t → M t =ᵐ[P] mrepInt P 𝓕 W (fun u _ => h u) 0 t)
    (hMc : ∀ ω, Continuous fun t => M t ω)
    (hL : ∀ t, MemLp h 2 (volume.restrict (Set.Ioc 0 t)))
    (hint : IntegrableOn (fun u => h u ^ 2) (Set.Ioi 0)) :
    ∀ᵐ ω ∂P, ∃ L : ℝ, Tendsto (fun t => M t ω) atTop (𝓝 L) := by
  set q : ℕ → ℝ := fun n => ∫ u in Set.Ioi (n : ℝ), h u ^ 2 with hqdef
  have hq : Tendsto q atTop (𝓝 0) := swpcv_tail_tendsto hint
  have hstep : ∀ m : ℕ, ∀ᵐ ω ∂P, ∃ n : ℕ, ∀ u ∈ Set.Ici (n : ℝ),
      |M u ω - M n ω| ≤ 2 * (1 / ((m : ℝ) + 1)) := by
    intro m
    set K : ℝ := 1 / ((m : ℝ) + 1) with hKdef
    have hK : 0 < K := by positivity
    set D : ℕ → Set Ω := fun n => {ω | ∃ u ∈ Set.Ici (n : ℝ), 2 * K < |M u ω - M n ω|}
      with hD
    have hlim : Tendsto (fun n => 2 * ENNReal.ofReal (q n / K ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ENNReal.ofReal (q n / K ^ 2)) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal (hq.div_const (K ^ 2))
        simpa using this
      have := ENNReal.Tendsto.const_mul h1 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
      simpa using this
    have hev : ∀ᶠ n in atTop, P (⋂ k, D k) ≤ 2 * ENNReal.ofReal (q n / K ^ 2) := by
      filter_upwards [hq.eventually (ge_mem_nhds (show (0 : ℝ) < K ^ 2 / 2 by positivity))]
        with n hn
      exact (measure_mono (Set.iInter_subset _ n)).trans
        (swpcv_after hB hW h𝓕 hM hMc hL hint n hK hn)
    have h0 : P (⋂ k, D k) = 0 := le_antisymm (ge_of_tendsto hlim hev) bot_le
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    simp only [Set.mem_ofPred_eq, not_exists, not_forall, not_le] at hω
    refine Set.mem_iInter.2 fun n => ?_
    obtain ⟨u, hu, huK⟩ := hω n
    exact ⟨u, hu, huK⟩
  filter_upwards [ae_all_iff.2 hstep] with ω hω
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
  obtain ⟨n, hn⟩ := hω m
  refine ⟨(n : ℝ), fun t ht => ?_⟩
  rw [Real.dist_eq]
  have := hn t ht
  linarith

/-- **Cochrane (2023), (20.5)–(20.6), p. 474 and §20.2.2 "do not explode", under uncertainty:
square-integrable weighted loadings give convergent innovations and bounded paths.** Let `W` be
pre-Brownian with measurable values and a.s. continuous paths, `𝓕` admissible, `σ, κ > 0`, and
`b` measurable (not necessarily bounded, not necessarily eventually zero) with
`∫_0^∞ e^{2λ^b u}b(u)² du < ∞`. There is `M` with every path continuous and
`M_t = ∫_0^t e^{λ^b u}b(u)dW_u` a.s. such that `π = wPi(0) + e^{−λ^b t}M`,
`x = wX(0) + (λ^f/κ)e^{−λ^b t}M` is a mean-square bounded equilibrium of the trap experiment for
the completed filtration and, almost surely, `M_t` converges, `π_t − wPi(0)_t → 0`, and the
paths of `π` and `x` are bounded on `[0, ∞)`. -/
theorem swpcv_loading_converge (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω) {σ ρ κ : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (T u g : ℝ) {b : ℝ → ℝ} (hbm : Measurable b)
    (hint : IntegrableOn (fun v => loadH (lamb ρ κ σ) b v ^ 2) (Set.Ioi 0)) :
    ∃ M : ℝ → Ω → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[P]
        mrepInt P 𝓕 W (fun v _ => loadH (lamb ρ κ σ) b v) 0 t) ∧
      (∀ ω, Continuous fun t => M t ω) ∧
      IsStochEqm σ ρ κ P (augment P 𝓕) (fun _ => 0) (trapStep u T) (trapStep g T)
        (fun _ _ => 0) (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M))
        (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      BddL2 P (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      ∀ᵐ ω ∂P, (∃ L : ℝ, Tendsto (fun t => M t ω) atTop (𝓝 L)) ∧
        Tendsto (fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω -
          wPi σ κ ρ T u g 0 t) atTop (𝓝 0) ∧
        ((BddAbove ((fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) ∧
          BddBelow ((fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) ''
            Set.Ici 0)) ∧
        BddAbove ((fun t => zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) ∧
          BddBelow ((fun t => zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) ''
            Set.Ici 0)) := by
  set lam := lamb ρ κ σ with hlamdef
  have hlam : 0 < lam := lamb_pos hκ hσ
  have hb2 : IntegrableOn (fun v => b v ^ 2) (Set.Ioi 0) := swpc_integrableOn_sq hlam.le hbm hint
  have hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t)) := fun t =>
    (memLp_two_iff_integrable_sq hbm.aestronglyMeasurable).2
      (hb2.mono_set Set.Ioc_subset_Ioi_self)
  set C := ∫ v in Set.Ioi (0 : ℝ), loadH lam b v ^ 2 with hC
  have hC0 : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
  have hK : ∀ t, 0 ≤ t → ∫ v in (0 : ℝ)..t, loadH lam b v ^ 2 ≤ C * Real.exp (2 * lam * t) := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht]
    calc ∫ v in Set.Ioc 0 t, loadH lam b v ^ 2 ≤ C :=
          setIntegral_mono_set hint (ae_of_all _ fun _ => sq_nonneg _)
            (Eventually.of_forall Set.Ioc_subset_Ioi_self)
      _ ≤ C * Real.exp (2 * lam * t) :=
          le_mul_of_one_le_right hC0 (Real.one_le_exp (by positivity))
  obtain ⟨M, hMI, hMc, heq, -, -, -, hbπ, -⟩ :=
    swloc_loading hB hW h𝓕 hcont hσ hκ T u g hbm hbL hK
  have hvan : SwpcVanish b := swpc_vanish_of_summable (swpc_summable_news hb2)
  refine ⟨M, hMI, hMc, heq, hbπ, ?_⟩
  filter_upwards [swpcv_tendsto hB hW h𝓕 hMI hMc (swpc_memLp_loadH hlam hbm hbL) hint,
    swpc_zeta_tendsto hB hW h𝓕 hlam hbm hbL hMI hMc hvan,
    swpc_zeta_bounded hB hW h𝓕 hlam hbm hbL hMI hMc ⟨1, one_pos, hvan 1 one_pos⟩]
    with ω h1 h2 h3
  refine ⟨h1, ?_, swub_paths_bdd hσ hκ T u g 0 h3⟩
  simpa only [zPi, add_sub_cancel_left] using h2

open Cochrane.ZeroBound.TidyR7BrownianExist Cochrane.ZeroBound.TidyR7BrownianSchauder

/-- **Cochrane (2023), §20.2.2, p. 474 (non-vacuity): news that never stops but fades fast
enough.** On bmPath at the book's calibration, the loading `b(u) = e^{−(λ^b+1)u}` (positive at
every date, so not eventually zero; `∫_0^∞ e^{2λ^b u}b² = ∫_0^∞ e^{−2u} < ∞`) gives a
mean-square bounded equilibrium for the completed filtration whose innovation martingale
converges almost surely, with `π_t − wPi(0)_t → 0` and a bounded inflation path. -/
theorem bmPath_swpcv_exp :
    (∀ v, 0 < Real.exp (-(lamb (1 / 20) 1 1 + 1) * v)) ∧
    ∃ M : ℝ → (ℕ → ℝ) → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[gaussSeq]
        mrepInt gaussSeq (bmFiltrationReal bmPath measurable_bmPath) bmPath
          (fun v _ => loadH (lamb (1 / 20) 1 1)
            (fun v => Real.exp (-(lamb (1 / 20) 1 1 + 1) * v)) v) 0 t) ∧
      IsStochEqm 1 (1 / 20) 1 gaussSeq (augment gaussSeq
          (bmFiltrationReal bmPath measurable_bmPath)) (fun _ => 0) (trapStep (-2 / 100) 5)
        (trapStep 0 5) (fun _ _ => 0)
        (zX 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M))
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      ∀ᵐ ω ∂gaussSeq, (∃ L : ℝ, Tendsto (fun t => M t ω) atTop (𝓝 L)) ∧
        Tendsto (fun t => zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0
          (innovZeta (lamb (1 / 20) 1 1) M) t ω - wPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 t)
          atTop (𝓝 0) := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  set lam := lamb (1 / 20) 1 1 with hlam
  have hint : IntegrableOn (fun v => loadH lam (fun v => Real.exp (-(lam + 1) * v)) v ^ 2)
      (Set.Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 (show (0 : ℝ) < 2 by norm_num)).congr_fun
      (fun v _ => ?_) measurableSet_Ioi
    simp only [loadH]
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  obtain ⟨M, hMI, -, heq, -, hae⟩ := swpcv_loading_converge hB measurable_bmPath h𝓕
    (ae_of_all _ continuous_bmPath) one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0
    (b := fun v => Real.exp (-(lam + 1) * v)) (by fun_prop) hint
  exact ⟨fun v => Real.exp_pos _, M, hMI, heq, hae.mono fun ω h => ⟨h.1, h.2.1⟩⟩

end Cochrane.ZeroBound.TidyR11StochWerningPathsConverge
