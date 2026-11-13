/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR10StochWerningUnboundedLoading
import ZeroBound.TidyR8MonetarismItoDom
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The converse: loadings that stop delivering news give bounded paths

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, p. 474 ("do not
explode as time increases"), under uncertainty.

TidyR10StochWerningUnboundedLoading proves that the equilibria `π = wPi + e^{−λ^b t}M`,
`M_t = ∫_0^t e^{λ^b u}b(u)dW_u`, are almost surely unbounded on `[0, ∞)` when news keeps arriving
(`∫_n^{n+1} b² ≥ c > 0` for all `n`). That condition cannot simply be dropped: if the loading
vanishes after some date `t₀` (all news has arrived by `t₀`), then `M_t = M_{t₀}` for `t ≥ t₀`,
`π_t − wPi_t = e^{−λ^b t}M_{t₀} → 0`, and the paths are bounded. So the a.s. unboundedness of
p. 474 is a property of the news process, not of the model alone.

## Main results

* `swub_zeta_bdd_of_const`: pathwise, a continuous `m` that is constant after `t₀` gives a
  bounded `e^{−λt}m_t` tending to `0`;
* **`swub_loading_C1_vanish`**: a `C¹` loading with `b = 0` on `[t₀, ∞)` gives a regular
  mean-square bounded equilibrium (natural filtration) with EVERY path of `π` and `x` bounded on
  `[0, ∞)` and `π_t − wPi_t → 0`;
* **`swub_loading_continuous_vanish`**: the same, almost surely, for continuous loadings
  (completed filtration);
* non-vacuity on bmPath: `bmPath_swub_bump` (the `C^∞` loading `b(u) = S(1 − u)`, `S` Mathlib's
  `Real.smoothTransition`, which is `1` before `0` and `0` after `1`) and `bmPath_swub_ramp`
  (the continuous, not `C¹`, loading `max(1 − u, 0)`).
-/

namespace Cochrane.ZeroBound.TidyR10StochWerningUnboundedVanish

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR7StochWerningTrap
open Cochrane.ZeroBound.TidyR7StochWerningExist
open Cochrane.ZeroBound.TidyR8StochWerningMartingale
open Cochrane.ZeroBound.TidyR9StochWerningInnovations
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR7ItoIntegral Cochrane.ZeroBound.TidyR10DoobAugment
  Cochrane.ZeroBound.TidyR7WienerGaussian Cochrane.ZeroBound.TidyR7ItoBridge
  Cochrane.ZeroBound.TidyR8MonetarismItoDom
open Cochrane.ZeroBound.TidyR10StochWerningUnboundedGauss
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-! ## Pathwise boundedness -/

/-- Cochrane (2023), §20.2.2, p. 474: **a martingale path frozen after `t₀` gives a bounded,
vanishing innovation**: if `m` is continuous and `m_t = m_{t₀}` for `t ≥ t₀`, `λ > 0`, then
`e^{−λt}m_t` is bounded on `[0, ∞)` and tends to `0`. -/
theorem swub_zeta_bdd_of_const {m : ℝ → ℝ} (hm : Continuous m) {lam t0 : ℝ} (hlam : 0 < lam)
    (hconst : ∀ t, t0 ≤ t → m t = m t0) :
    BddOnIci (fun t => Real.exp (-(lam * t)) * m t) ∧
      Tendsto (fun t => Real.exp (-(lam * t)) * m t) atTop (𝓝 0) := by
  have hc : Continuous fun t => Real.exp (-(lam * t)) * m t := by fun_prop
  obtain ⟨K1, hK1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 t0)
    hc.continuousOn
  refine ⟨⟨max K1 |m t0|, fun t ht => ?_⟩, ?_⟩
  · rcases le_total t t0 with h | h
    · exact (by simpa [Real.norm_eq_abs] using hK1 t ⟨ht, h⟩ : _ ≤ K1).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      change |Real.exp (-(lam * t)) * m t| ≤ |m t0|
      rw [hconst t h, abs_mul, abs_of_pos (Real.exp_pos _)]
      have : Real.exp (-(lam * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      nlinarith [abs_nonneg (m t0)]
  · have h1 : Tendsto (fun t => Real.exp (-(lam * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop hlam))
    have h2 := h1.mul_const (m t0)
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop t0] with t ht
    rw [hconst t ht]

/-- Cochrane (2023), §20.2.2, p. 474 (tool): a path bounded on `[0, ∞)` has a bounded image of
`[0, ∞)`. -/
theorem swub_bdd_image {f : ℝ → ℝ} (hf : BddOnIci f) :
    BddAbove (f '' Set.Ici 0) ∧ BddBelow (f '' Set.Ici 0) := by
  obtain ⟨K, hK⟩ := hf
  refine ⟨⟨K, ?_⟩, ⟨-K, ?_⟩⟩ <;> rintro _ ⟨t, ht, rfl⟩
  · exact (abs_le.1 (hK t ht)).2
  · exact (abs_le.1 (hK t ht)).1

/-- Cochrane (2023), §20.2.2, p. 474 (tool): sums of paths bounded on `[0, ∞)` are bounded. -/
theorem swub_bddOnIci_add {f g : ℝ → ℝ} (hf : BddOnIci f) (hg : BddOnIci g) (c : ℝ) :
    BddOnIci (fun t => f t + c * g t) := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  refine ⟨K + |c| * L, fun t ht => ?_⟩
  calc |f t + c * g t| ≤ |f t| + |c| * |g t| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ K + |c| * L := add_le_add (hK t ht) (mul_le_mul_of_nonneg_left (hL t ht) (abs_nonneg _))

/-- Cochrane (2023), §20.2.2, p. 474 (tool): a continuous loading that vanishes after `t₀ ≥ 0` is
bounded on `[0, ∞)`. -/
theorem swub_bdd_of_vanish {b : ℝ → ℝ} (hb : Continuous b) {t0 : ℝ} (ht0 : 0 ≤ t0)
    (hb0 : ∀ u, t0 ≤ u → b u = 0) : ∃ B, ∀ u, 0 ≤ u → |b u| ≤ B := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 t0) hb.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, ht0⟩)
  refine ⟨C, fun u hu => ?_⟩
  rcases le_total u t0 with h | h
  · simpa [Real.norm_eq_abs] using hC u ⟨hu, h⟩
  · rw [hb0 u h, abs_zero]
    exact hC0

/-- **Cochrane (2023), §20.2.2, p. 474: bounded innovations give bounded equilibrium paths.**
If `e^{−λ^b t}M_t(ω)` is bounded on `[0, ∞)` then so are `π = wPi(π_T) + e^{−λ^b t}M` and
`x = wX(π_T) + (λ^f/κ)e^{−λ^b t}M` (for `σ, κ > 0`). -/
theorem swub_paths_bdd {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (T u g πT : ℝ)
    {M : ℝ → Ω → ℝ} {ω : Ω}
    (hζ : BddOnIci fun t => innovZeta (lamb ρ κ σ) M t ω) :
    (BddAbove ((fun t => zPi σ κ ρ T u g πT (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) ∧
      BddBelow ((fun t => zPi σ κ ρ T u g πT (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0)) ∧
    BddAbove ((fun t => zX σ κ ρ T u g πT (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) ∧
      BddBelow ((fun t => zX σ κ ρ T u g πT (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) := by
  have h1 := swub_bddOnIci_add (wPath_bdd (ρ := ρ) hκ hσ T u g πT).2 hζ 1
  have h2 := swub_bddOnIci_add (wPath_bdd (ρ := ρ) hκ hσ T u g πT).1 hζ (lamf ρ κ σ / κ)
  simp only [one_mul] at h1
  exact ⟨swub_bdd_image h1, swub_bdd_image h2⟩

/-! ## `C¹` loadings that vanish after a date -/

/-- Cochrane (2023), §20.2.2, p. 474: for a `C¹` loading with `b = 0` on `[t₀, ∞)`, the
by-parts martingale is frozen after `t₀`, path by path: `M_t = M_{t₀}` for `t ≥ t₀`. -/
theorem swub_wienerM_const (hcont : ∀ ω, Continuous fun t => W t ω) (lam : ℝ) {b b' : ℝ → ℝ}
    (hb : ∀ x, HasDerivAt b (b' x) x) (hb'c : Continuous b') {t0 : ℝ}
    (hb0 : ∀ u, t0 ≤ u → b u = 0) (ω : Ω) {t : ℝ} (ht : t0 ≤ t) :
    wienerM lam b b' W t ω = wienerM lam b b' W t0 ω := by
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun x => (hb x).continuousAt
  have hb'0 : ∀ u, t0 < u → b' u = 0 := by
    intro u hu
    have hev : b =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      exact hb0 v (le_of_lt hv)
    exact (hb u).unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev)
  have hb'0' : ∀ u, t0 ≤ u → b' u = 0 := by
    intro u hu
    have hcl : closure (Set.Ioi t0) ⊆ {v | b' v = 0} :=
      (isClosed_eq hb'c continuous_const).closure_subset_iff.2 fun v hv => hb'0 v hv
    rw [closure_Ioi] at hcl
    exact hcl hu
  have e := wienerM_sub hcont lam hbc hb'c t0 t ω
  have hz : wienerBP W (loadH lam b) (loadH' lam b b') t0 t ω = 0 := by
    have hint : ∫ v in t0..t, bmReal W v ω * loadH' lam b b' v = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun v hv => ?_]
      · simp
      · rw [Set.uIcc_of_le ht] at hv
        simp [loadH', hb0 v hv.1, hb'0' v hv.1]
    simp only [wienerBP, hint, loadH, hb0 t ht, hb0 t0 le_rfl]
    ring
  linarith

/-- **Cochrane (2023), §20.2.2, p. 474: the converse — news that stops gives bounded paths.**
For a `C¹` loading `b` with `b = 0` on `[t₀, ∞)`, `t₀ ≥ 0` (all news has arrived by `t₀`), the
equilibrium `π = wPi(π_T) + ζ^b`, `x = wX(π_T) + (λ^f/κ)ζ^b` of
`TidyR8StochWerningMartingale.isStochEqm_loading` (natural filtration, regular, bounded in mean
square) has EVERY path of `π` and of `x` bounded on `[0, ∞)`, and `π_t − wPi(π_T)_t → 0`. -/
theorem swub_loading_C1_vanish (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (T u g πT : ℝ) {b b' : ℝ → ℝ} (hb : ∀ x, HasDerivAt b (b' x) x) (hb'c : Continuous b')
    {t0 : ℝ} (ht0 : 0 ≤ t0) (hb0 : ∀ u, t0 ≤ u → b u = 0) :
    IsStochEqm σ ρ κ P (bmFiltrationReal W hW) (fun _ => 0) (trapStep u T) (trapStep g T)
        (fun _ _ => 0) (zX σ κ ρ T u g πT (zetaB (lamb ρ κ σ) b b' W))
        (zPi σ κ ρ T u g πT (zetaB (lamb ρ κ σ) b b' W)) ∧
      BddL2 P (zPi σ κ ρ T u g πT (zetaB (lamb ρ κ σ) b b' W)) ∧
      ∀ ω, ((BddAbove ((fun t => zPi σ κ ρ T u g πT (zetaB (lamb ρ κ σ) b b' W) t ω) ''
          Set.Ici 0) ∧
        BddBelow ((fun t => zPi σ κ ρ T u g πT (zetaB (lamb ρ κ σ) b b' W) t ω) '' Set.Ici 0)) ∧
        BddAbove ((fun t => zX σ κ ρ T u g πT (zetaB (lamb ρ κ σ) b b' W) t ω) '' Set.Ici 0) ∧
        BddBelow ((fun t => zX σ κ ρ T u g πT (zetaB (lamb ρ κ σ) b b' W) t ω) '' Set.Ici 0)) ∧
      Tendsto (fun t => zPi σ κ ρ T u g πT (zetaB (lamb ρ κ σ) b b' W) t ω -
        wPi σ κ ρ T u g πT t) atTop (𝓝 0) := by
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun x => (hb x).continuousAt
  obtain ⟨B, hbB⟩ := swub_bdd_of_vanish hbc ht0 hb0
  obtain ⟨heq, -, -, hπ2, -⟩ := isStochEqm_loading (P := P) hB hW hcont hσ hκ T u g πT hb hb'c
    hbB
  refine ⟨heq, hπ2, fun ω => ?_⟩
  have hMc : Continuous fun t => wienerM (lamb ρ κ σ) b b' W t ω :=
    (regular_wienerM hW hcont (lamb ρ κ σ) hbc hb'c).1 ω
  obtain ⟨hbdd, hlim⟩ := swub_zeta_bdd_of_const hMc (lamb_pos hκ hσ)
    fun t ht => swub_wienerM_const hcont _ hb hb'c hb0 ω ht
  refine ⟨swub_paths_bdd (M := wienerM (lamb ρ κ σ) b b' W) hσ hκ T u g πT hbdd, ?_⟩
  refine hlim.congr fun t => ?_
  simp only [zPi, zetaB]
  ring

/-! ## Continuous loadings that vanish after a date -/

/-- **Cochrane (2023), §20.2.2, p. 474: the converse for continuous loadings.** For a
continuous loading `b` with `b = 0` on `[t₀, ∞)`, `t₀ ≥ 0`, and ANY process `M` with every path
continuous and `M_t = ∫_0^t e^{λu}b(u)dW_u` a.s. for every `t ≥ 0`, almost surely `M_t = M_{t₀}`
for all `t ≥ t₀`, so `e^{−λt}M_t` is bounded on `[0, ∞)` and tends to `0` (`λ > 0`). -/
theorem swub_zeta_bdd_of_vanish (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hb : Continuous b)
    {t0 : ℝ} (ht0 : 0 ≤ t0) (hb0 : ∀ u, t0 ≤ u → b u = 0) {M : ℝ → Ω → ℝ}
    (hMc : ∀ ω, Continuous fun t => M t ω)
    (hM : ∀ t, 0 ≤ t → M t =ᵐ[P] itoInt P 𝓕 W (fun u _ => loadH lam b u) 0 t) :
    ∀ᵐ ω ∂P, BddOnIci (fun t => innovZeta lam M t ω) ∧
      Tendsto (fun t => innovZeta lam M t ω) atTop (𝓝 0) := by
  have hhc : Continuous (loadH lam b) := by unfold loadH; fun_prop
  have hstep : ∀ t, t0 ≤ t → M t =ᵐ[P] M t0 := by
    intro t ht
    obtain ⟨C, hC⟩ := swub_itoIntegrand_det (P := P) (𝓕 := 𝓕) hhc 0 t
    have hadd := itoInt_add_itoInt hB hW h𝓕 le_rfl ht0 ht hC
    have hz := itoInt_ae_zero_of_vanish (μ := P) (𝓕 := 𝓕) (W := W)
      (G := fun u _ => loadH lam b u) (r := t0) (t := t) fun v hv _ => by
        simp [loadH, hb0 v hv.1]
    filter_upwards [hM t (ht0.trans ht), hM t0 ht0, hadd, hz] with ω h1 h2 h3 h4
    rw [h1, h2, h3, h4, Pi.zero_apply, add_zero]
  have hQ : ∀ᵐ ω ∂P, ∀ q : ℚ, t0 ≤ (q : ℝ) → M q ω = M t0 ω := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : t0 ≤ (q : ℝ)
    · filter_upwards [hstep q hq] with ω hω _
      exact hω
    · exact ae_of_all _ fun ω h => absurd h hq
  filter_upwards [hQ] with ω hω
  have hconst : ∀ t, t0 ≤ t → M t ω = M t0 ω := by
    have hext : (fun t => M (max t t0) ω) = fun _ => M t0 ω := by
      refine Continuous.ext_on Rat.denseRange_cast
        ((hMc ω).comp (continuous_id.max continuous_const)) continuous_const ?_
      rintro _ ⟨q, rfl⟩
      rcases le_total (q : ℝ) t0 with h | h
      · simp only [max_eq_right h]
      · simp only [max_eq_left h]
        exact hω q h
    intro t ht
    have := congrFun hext t
    simpa only [max_eq_left ht] using this
  exact swub_zeta_bdd_of_const (hMc ω) hlam hconst

/-- **Cochrane (2023), (20.5)–(20.6), p. 474 and §20.2.2, under uncertainty: continuous
loadings that vanish after a date give bounded equilibria.** For a continuous loading `b` with
`b = 0` on `[t₀, ∞)`, `t₀ ≥ 0`, the equilibrium of
`TidyR9StochWerningInnovations.swinnov_loading_continuous` (completed filtration, regular,
bounded in mean square) has, almost surely, the paths of `π` and `x` bounded on `[0, ∞)` and
`π_t − wPi(0)_t → 0`. -/
theorem swub_loading_continuous_vanish (hB : IsPreBrownianReal W P)
    (hW : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration P W 𝓕)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω) {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (T u g : ℝ) {b : ℝ → ℝ} (hb : Continuous b) {t0 : ℝ} (ht0 : 0 ≤ t0)
    (hb0 : ∀ u, t0 ≤ u → b u = 0) :
    ∃ M : ℝ → Ω → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[P]
        itoInt P 𝓕 W (fun u _ => loadH (lamb ρ κ σ) b u) 0 t) ∧
      (∀ ω, Continuous fun t => M t ω) ∧
      IsStochEqm σ ρ κ P (augment P 𝓕) (fun _ => 0) (trapStep u T) (trapStep g T)
        (fun _ _ => 0) (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M))
        (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      BddL2 P (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      ∀ᵐ ω ∂P, ((BddAbove ((fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) ''
          Set.Ici 0) ∧
        BddBelow ((fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0)) ∧
        BddAbove ((fun t => zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) ∧
        BddBelow ((fun t => zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0)) ∧
      Tendsto (fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω -
        wPi σ κ ρ T u g 0 t) atTop (𝓝 0) := by
  obtain ⟨B, hbB⟩ := swub_bdd_of_vanish hb ht0 hb0
  obtain ⟨M, hMI, hMc, heq, -, -, -, hbπ⟩ :=
    swinnov_loading_continuous hB hW h𝓕 hcont hσ hκ T u g hb hbB
  refine ⟨M, hMI, hMc, heq, hbπ, ?_⟩
  filter_upwards [swub_zeta_bdd_of_vanish hB hW h𝓕 (lamb_pos hκ hσ) hb ht0 hb0 hMc hMI]
    with ω ⟨hbdd, hlim⟩
  refine ⟨swub_paths_bdd hσ hκ T u g 0 hbdd, hlim.congr fun t => ?_⟩
  simp only [zPi]
  ring

/-! ## Non-vacuity on the constructed Brownian motion -/

open Cochrane.ZeroBound.TidyR7BrownianExist Cochrane.ZeroBound.TidyR7BrownianSchauder

/-- Cochrane (2023), §20.2.2, p. 474 (non-vacuity, tool): the bump loading
`b(u) = S(1 − u)` (`S = Real.smoothTransition`) is `C^∞`, equal to `1` for `u ≤ 0` and to `0`
for `u ≥ 1`. -/
theorem swub_bump_props :
    ContDiff ℝ 1 (fun u : ℝ => Real.smoothTransition (1 - u)) ∧
      (∀ u : ℝ, 1 ≤ u → Real.smoothTransition (1 - u) = 0) ∧
      Real.smoothTransition (1 - 0) = 1 := by
  refine ⟨Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id), fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith), by
      simp⟩

/-- **Cochrane (2023), §20.2.2, p. 474 (non-vacuity): news that stops at date 1.** On bmPath at
the book's calibration (`ρ = 0.05`, `σ = κ = 1`, `T = 5`, `u_r = −2%`, `g = 0`, `π_T = 0`), the
smooth loading `b(u) = S(1 − u)` (news only before date `1`) gives a mean-square bounded
equilibrium with every inflation path bounded on `[0, ∞)`. -/
theorem bmPath_swub_bump :
    IsStochEqm 1 (1 / 20) 1 gaussSeq (bmFiltrationReal bmPath measurable_bmPath) (fun _ => 0)
        (trapStep (-2 / 100) 5) (trapStep 0 5) (fun _ _ => 0)
        (zX 1 1 (1 / 20) 5 (-2 / 100) 0 0 (zetaB (lamb (1 / 20) 1 1)
          (fun u => Real.smoothTransition (1 - u))
          (deriv fun u => Real.smoothTransition (1 - u)) bmPath))
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (zetaB (lamb (1 / 20) 1 1)
          (fun u => Real.smoothTransition (1 - u))
          (deriv fun u => Real.smoothTransition (1 - u)) bmPath)) ∧
      ∀ ω, BddAbove ((fun t => zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (zetaB (lamb (1 / 20) 1 1)
          (fun u => Real.smoothTransition (1 - u))
          (deriv fun u => Real.smoothTransition (1 - u)) bmPath) t ω) '' Set.Ici 0) ∧
        BddBelow ((fun t => zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (zetaB (lamb (1 / 20) 1 1)
          (fun u => Real.smoothTransition (1 - u))
          (deriv fun u => Real.smoothTransition (1 - u)) bmPath) t ω) '' Set.Ici 0) := by
  have := isProbabilityMeasure_gaussSeq
  obtain ⟨hcd, hb0, -⟩ := swub_bump_props
  have hd : ∀ x, HasDerivAt (fun u => Real.smoothTransition (1 - u))
      (deriv (fun u => Real.smoothTransition (1 - u)) x) x := fun x =>
    ((hcd.differentiable one_ne_zero) x).hasDerivAt
  obtain ⟨heq, -, hall⟩ := swub_loading_C1_vanish (P := gaussSeq) isPreBrownianReal_bmPath
    measurable_bmPath continuous_bmPath one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0 0 hd
    (hcd.continuous_deriv le_rfl) zero_le_one hb0
  exact ⟨heq, fun ω => (hall ω).1.1⟩

/-- **Cochrane (2023), §20.2.2, p. 474 (non-vacuity): a continuous, non-`C¹` loading that stops
at date 1.** On bmPath at the book's calibration, the ramp loading `b(u) = max(1 − u, 0)` gives
a mean-square bounded equilibrium for the completed filtration whose inflation paths are
almost surely bounded on `[0, ∞)`. -/
theorem bmPath_swub_ramp :
    ∃ M : ℝ → (ℕ → ℝ) → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[gaussSeq] itoInt gaussSeq
        (bmFiltrationReal bmPath measurable_bmPath) bmPath
          (fun u _ => loadH (lamb (1 / 20) 1 1) (fun t => max (1 - t) 0) u) 0 t) ∧
      IsStochEqm 1 (1 / 20) 1 gaussSeq (augment gaussSeq
          (bmFiltrationReal bmPath measurable_bmPath)) (fun _ => 0) (trapStep (-2 / 100) 5)
        (trapStep 0 5) (fun _ _ => 0)
        (zX 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M))
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      ∀ᵐ ω ∂gaussSeq,
        BddAbove ((fun t => zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0
          (innovZeta (lamb (1 / 20) 1 1) M) t ω) '' Set.Ici 0) ∧
        BddBelow ((fun t => zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0
          (innovZeta (lamb (1 / 20) 1 1) M) t ω) '' Set.Ici 0) := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  obtain ⟨M, hMI, -, heq, -, hae⟩ := swub_loading_continuous_vanish hB measurable_bmPath h𝓕
    (ae_of_all _ continuous_bmPath) one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0
    (b := fun t => max (1 - t) 0) (by fun_prop) zero_le_one
    fun u hu => max_eq_right (by linarith)
  exact ⟨M, hMI, heq, hae.mono fun ω h => h.1.1⟩

end Cochrane.ZeroBound.TidyR10StochWerningUnboundedVanish
