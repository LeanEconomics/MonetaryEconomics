/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR9StochWerningInnovations

/-!
# Equilibria on the natural (uncompleted) Brownian filtration

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, pp. 474–476
("multiple forward-stable equilibrium inflation paths, indexed by the free constant `C`",
p. 475; the fiscal innovation of p. 476). TidyR9StochWerningInnovations built the equilibria
indexed by `(c, H)` and those with continuous loadings for the completed filtration
`augment P 𝓕` only, because a version of `∫ H dW` with EVERY path continuous was only shown to
be adapted to the completion. Here the equilibrium conditions themselves are examined.

* The expectational equations (20.5)–(20.6) (`TidyR7StochWerning.IsStochEqm`) are statements
  about conditional expectations, so they hold for `𝓕` iff they hold for `augment P 𝓕`
  (`swlraw_isStochEqm_iff_augment`), and they are unchanged by an indistinguishable modification
  of `x` and `π` (`swlraw_isStochEqm_congr`).
* Hence path continuity is needed only outside a null set:
  `swlraw_isStochEqm_of_martingale_ae` is `TidyR8StochWerningMartingale.isStochEqm_of_martingale`
  for a martingale with ALMOST every path continuous, on ANY filtration. The equilibrium is
  `𝓕`-adapted with almost surely continuous paths (`SwlRegularAE`) and indistinguishable from a
  `TidyR7StochWerning.Regular` equilibrium of `augment P 𝓕`.
* **`swlraw_eqm_of_integrand`** (every admissible `(c, H)`) and
  **`swlraw_loading_continuous`** (continuous, not necessarily `C¹`, loadings): equilibria of
  the natural filtration `𝓕` itself, adapted to `𝓕`, with almost surely continuous paths,
  bounded in mean square; non-vacuity on `TidyR7BrownianExist.bmPath`:
  `bmPath_swlraw_window`, `bmPath_swlraw_abs_sin`, `bmPath_swlraw_window_regular`.

* `swlraw_window_regular`: when the integral has a pathwise formula, EVERY path can be made
  continuous on `𝓕` itself: news only in `(1, 2]`, `M_t = c + W_{(t ∨ 1) ∧ 2} − W_1`, gives a
  `Regular` `L¹`-bounded equilibrium of `bmFiltrationReal W` (as do the `C¹` loadings of
  `TidyR8StochWerningMartingale.isStochEqm_loading`).

Whether EVERY path can be made continuous while keeping adaptedness to the uncompleted `𝓕` is
left open here: the usual repairs (setting the process to a constant on the null set where the
approximations fail, or freezing it when they first fail) need the failure set or the failure
time to be visible in `𝓕_t`, which it is not in general.
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningRawEqm

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR7StochWerningTrap
open Cochrane.ZeroBound.TidyR7StochWerningNaturalExist
  Cochrane.ZeroBound.TidyR8StochWerningNaturalMean Cochrane.ZeroBound.TidyR8StochWerningMartingale
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR7ItoIntegral Cochrane.ZeroBound.TidyR7ItoUnbounded
  Cochrane.ZeroBound.TidyR10DoobAugment
  Cochrane.ZeroBound.TidyR13MRepIntegral Cochrane.ZeroBound.TidyR13MRepCutoff
  Cochrane.ZeroBound.TidyR13MRepMonetarism Cochrane.ZeroBound.TidyR9StochWerningMRepVersion
  Cochrane.ZeroBound.TidyR9StochWerningInnovations
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-! ## The equilibrium conditions do not see the completion or null sets -/

/-- Cochrane (2023), (20.5)–(20.6), p. 474: `E_t dZ = D dt` for the completed filtration
implies it for `𝓕` (conditional expectations agree a.s.). The converse is
`TidyR9StochWerningInnovations.swinnov_expDrift_augment`. -/
theorem swlraw_expDrift_of_augment [IsFiniteMeasure P] {𝓕 : Filtration ℝ mΩ}
    {Z D : ℝ → Ω → ℝ} (h : ExpDrift P (augment P 𝓕) Z D) : ExpDrift P 𝓕 Z D := by
  intro s t hs hst
  exact ⟨(h s t hs hst).1, (condExp_augment (P := P) (𝓕 := 𝓕) _ s).symm.trans (h s t hs hst).2⟩

/-- **Cochrane (2023), (20.5)–(20.6), p. 474: the equilibrium conditions for `𝓕` and for its
completion are the same.** -/
theorem swlraw_isStochEqm_iff_augment [IsFiniteMeasure P] {σ ρ κ : ℝ} {𝓕 : Filtration ℝ mΩ}
    {i u g : ℝ → ℝ} {ν x π : ℝ → Ω → ℝ} :
    IsStochEqm σ ρ κ P (augment P 𝓕) i u g ν x π ↔ IsStochEqm σ ρ κ P 𝓕 i u g ν x π :=
  ⟨fun h => ⟨swlraw_expDrift_of_augment h.1, swlraw_expDrift_of_augment h.2⟩,
    swinnov_isStochEqm_augment⟩

/-- Cochrane (2023), (20.5)–(20.6), p. 474 (tool): `E_t dZ = D dt` is unchanged when `Z` and
`D` are changed on a null set of paths (the same null set for all dates). -/
theorem swlraw_expDrift_congr {𝓕 : Filtration ℝ mΩ} {Z D Z' D' : ℝ → Ω → ℝ}
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z' t ω) (hD : ∀ᵐ ω ∂P, ∀ t, D t ω = D' t ω)
    (h : ExpDrift P 𝓕 Z D) : ExpDrift P 𝓕 Z' D' := by
  intro s t hs hst
  have he : (fun ω => Z t ω - Z s ω - ∫ r in s..t, D r ω) =ᵐ[P]
      fun ω => Z' t ω - Z' s ω - ∫ r in s..t, D' r ω := by
    filter_upwards [hZ, hD] with ω h1 h2
    simp only [h1, h2]
  exact ⟨(h s t hs hst).1.congr he, (condExp_congr_ae he.symm).trans (h s t hs hst).2⟩

/-- **Cochrane (2023), (20.5)–(20.6), p. 474: an equilibrium stays an equilibrium under an
indistinguishable modification** of `x` and `π` (deterministic `i`, `u`, `g`, shock `ν`). -/
theorem swlraw_isStochEqm_congr {σ ρ κ : ℝ} {𝓕 : Filtration ℝ mΩ} {i u g : ℝ → ℝ}
    {ν x π x' π' : ℝ → Ω → ℝ} (hx : ∀ᵐ ω ∂P, ∀ t, x t ω = x' t ω)
    (hπ : ∀ᵐ ω ∂P, ∀ t, π t ω = π' t ω) (h : IsStochEqm σ ρ κ P 𝓕 i u g ν x π) :
    IsStochEqm σ ρ κ P 𝓕 i u g ν x' π' := by
  refine ⟨swlraw_expDrift_congr hx ?_ h.1, swlraw_expDrift_congr hπ ?_ h.2⟩
  · filter_upwards [hπ] with ω hω t
    rw [hω t]
  · filter_upwards [hx, hπ] with ω h1 h2 t
    rw [h1 t, h2 t]

/-- Cochrane (2023), §20.2.2, p. 474: an **almost surely regular** process: adapted to `𝓕`,
with almost every path continuous. -/
def SwlRegularAE (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (Z : ℝ → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, Continuous fun t => Z t ω) ∧ ∀ t, StronglyMeasurable[𝓕 t] (Z t)

/-- Cochrane (2023), §20.2.2, p. 474: a regular process is almost surely regular. -/
theorem SwlRegularAE.of_regular {𝓕 : Filtration ℝ mΩ} {Z : ℝ → Ω → ℝ} (h : Regular 𝓕 Z) :
    SwlRegularAE P 𝓕 Z :=
  ⟨Eventually.of_forall h.1, h.2⟩

/-- Cochrane (2023), §20.2.2, p. 474 (tool): `L¹` boundedness depends only on the a.e. classes
of the `Z_t`. -/
theorem swlraw_bddL1_congr {Z Z' : ℝ → Ω → ℝ} (h : ∀ t, 0 ≤ t → Z t =ᵐ[P] Z' t)
    (hZ : BddL1 P Z) : BddL1 P Z' := by
  obtain ⟨K, hK⟩ := hZ
  refine ⟨K, fun t ht => ⟨(hK t ht).1.congr (h t ht), ?_⟩⟩
  have e : ∫ ω, |Z' t ω| ∂P = ∫ ω, |Z t ω| ∂P :=
    integral_congr_ae ((h t ht).mono fun ω hω => by simp only [hω])
  rw [e]
  exact (hK t ht).2

/-- Cochrane (2023), §20.2.2, p. 474 (tool): mean-square boundedness depends only on the a.e.
classes of the `Z_t`. -/
theorem swlraw_bddL2_congr {Z Z' : ℝ → Ω → ℝ} (h : ∀ t, 0 ≤ t → Z t =ᵐ[P] Z' t)
    (hZ : BddL2 P Z) : BddL2 P Z' := by
  obtain ⟨K, hK⟩ := hZ
  refine ⟨K, fun t ht => ⟨(hK t ht).1.ae_eq (h t ht), ?_⟩⟩
  have e : ∫ ω, Z' t ω ^ 2 ∂P = ∫ ω, Z t ω ^ 2 ∂P :=
    integral_congr_ae ((h t ht).mono fun ω hω => by simp only [hω])
  rw [e]
  exact (hK t ht).2

/-! ## Every martingale with almost every path continuous gives an equilibrium -/

/-- **Cochrane (2023), §20.2.2, pp. 474–476: every martingale with almost every path continuous
gives an equilibrium, on any filtration.** If `M` is adapted to `𝓕`, has almost every path
continuous, is a martingale on `[0, ∞)` and `e^{−λ^b t}M_t` is bounded in `L¹`, then with
`ζ_t = e^{−λ^b t}M_t` the processes `zX(0) ζ`, `zPi(0) ζ` are an `L¹`-bounded stochastic
equilibrium of the trap experiment for `𝓕`, almost surely regular for `𝓕`, and
indistinguishable from a `Regular` equilibrium of the completed filtration. Generalises
`TidyR8StochWerningMartingale.isStochEqm_of_martingale` (every path continuous). -/
theorem swlraw_isStochEqm_of_martingale_ae [IsProbabilityMeasure P] {σ ρ κ : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) {𝓕 : Filtration ℝ mΩ} (T u g : ℝ) {M : ℝ → Ω → ℝ}
    (hMc : ∀ᵐ ω ∂P, Continuous fun t => M t ω) (hMm : ∀ t, StronglyMeasurable[𝓕 t] (M t))
    (hmart : ∀ s t, 0 ≤ s → s ≤ t → P[M t | 𝓕 s] =ᵐ[P] M s)
    (hζb : BddL1 P (fun t ω => Real.exp (-(lamb ρ κ σ * t)) * M t ω)) :
    IsStochEqm σ ρ κ P 𝓕 (fun _ => 0) (trapStep u T) (trapStep g T) (fun _ _ => 0)
        (zX σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * M t ω)
        (zPi σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * M t ω) ∧
      SwlRegularAE P 𝓕 (zX σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * M t ω) ∧
      SwlRegularAE P 𝓕 (zPi σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * M t ω) ∧
      BddL1 P (zX σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * M t ω) ∧
      BddL1 P (zPi σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * M t ω) ∧
      ∃ M' : ℝ → Ω → ℝ, (∀ᵐ ω ∂P, ∀ t, M t ω = M' t ω) ∧
        Regular (augment P 𝓕) (zX σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) *
          M' t ω) ∧
        Regular (augment P 𝓕) (zPi σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) *
          M' t ω) := by
  classical
  have hbad : P {ω | ¬ Continuous fun t => M t ω} = 0 := ae_iff.1 hMc
  obtain ⟨N, hSN, hNm, hN0⟩ := exists_measurable_superset_of_null hbad
  set M' : ℝ → Ω → ℝ := fun t ω => if ω ∈ N then 0 else M t ω with hM'
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have hMM' : ∀ᵐ ω ∂P, ∀ t, M t ω = M' t ω := by
    filter_upwards [hNae] with ω hω t
    simp only [hM', hω, ↓reduceIte]
  have hMM't : ∀ t, M' t =ᵐ[P] M t := fun t => hMM'.mono fun ω hω => (hω t).symm
  have hM'c : ∀ ω, Continuous fun t => M' t ω := by
    intro ω
    by_cases hω : ω ∈ N
    · simp only [hM', hω, ↓reduceIte]
      exact continuous_const
    · have hc : Continuous fun t => M t ω := by
        by_contra h
        exact hω (hSN h)
      simpa only [hM', hω, ↓reduceIte] using hc
  have hM'm : ∀ t, StronglyMeasurable[augment P 𝓕 t] (M' t) := fun t =>
    stronglyMeasurable_augment_of_ae_eq
      (Measurable.ite hNm measurable_const ((hMm t).mono (𝓕.le t)).measurable)
      ((hMm t).mono (le_augment t)) (hMM't t)
  have hM'mart : ∀ s t, 0 ≤ s → s ≤ t → P[M' t | augment P 𝓕 s] =ᵐ[P] M' s := by
    intro s t hs hst
    exact (condExp_augment (P := P) (𝓕 := 𝓕) (M' t) s).trans
      ((condExp_congr_ae (hMM't t)).trans ((hmart s t hs hst).trans (hMM't s).symm))
  have hζ : ∀ t, (fun ω => Real.exp (-(lamb ρ κ σ * t)) * M t ω) =ᵐ[P]
      fun ω => Real.exp (-(lamb ρ κ σ * t)) * M' t ω := fun t =>
    (hMM't t).mono fun ω hω => by simp only [hω]
  obtain ⟨heq, hrx, hrπ, hbx, hbπ⟩ := isStochEqm_of_martingale (P := P) hσ hκ T u g hM'c hM'm
    hM'mart (swlraw_bddL1_congr (fun t _ => hζ t) hζb)
  have hxx : ∀ᵐ ω ∂P, ∀ t, (zX σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) *
      M' t ω) t ω = (zX σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * M t ω) t ω := by
    filter_upwards [hMM'] with ω hω t
    simp only [zX, hω t]
  have hππ : ∀ᵐ ω ∂P, ∀ t, (zPi σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) *
      M' t ω) t ω = (zPi σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * M t ω) t ω := by
    filter_upwards [hMM'] with ω hω t
    simp only [zPi, hω t]
  have hWc := wPi_continuous σ κ ρ T u g 0 hκ hσ
  have hXc := wX_continuous σ κ ρ T u g 0 hκ hσ
  have hec : Continuous fun t : ℝ => Real.exp (-(lamb ρ κ σ * t)) := by fun_prop
  refine ⟨swlraw_isStochEqm_congr hxx hππ (swlraw_isStochEqm_iff_augment.1 heq), ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, swlraw_bddL1_congr (fun t _ => hxx.mono fun ω hω => hω t) hbx,
    swlraw_bddL1_congr (fun t _ => hππ.mono fun ω hω => hω t) hbπ, M', hMM', hrx, hrπ⟩
  · filter_upwards [hMc] with ω hω
    exact hXc.add (continuous_const.mul (hec.mul hω))
  · exact fun t => stronglyMeasurable_const.add
      (stronglyMeasurable_const.mul (stronglyMeasurable_const.mul (hMm t)))
  · filter_upwards [hMc] with ω hω
    exact hWc.add (hec.mul hω)
  · exact fun t => stronglyMeasurable_const.add (stronglyMeasurable_const.mul (hMm t))

/-! ## Which innovations are allowed, on the natural filtration -/

/-- **Cochrane (2023), §20.2.2, pp. 474–476: every admissible innovation loading gives an
equilibrium of the natural filtration.** Let `W` be pre-Brownian with measurable values and
a.s. continuous paths, `𝓕` admissible (e.g. `bmFiltrationReal W`, NOT completed), `σ, κ > 0`,
`c ∈ ℝ`, and `H` in the extended class on every `[0, T']` with `E∫_0^t H² ≤ K e^{2λ^b t}`.
There is `M`, adapted to `𝓕` with almost every path continuous and `M_t = c + ∫_0^t H dW` a.s.
for every `t ≥ 0`, such that `(wX(0) + (λ^f/κ)e^{−λ^b t}M, wPi(0) + e^{−λ^b t}M)` is a
stochastic equilibrium of the trap experiment for `𝓕`, almost surely regular for `𝓕` and
bounded in mean square. The `𝓕`-version of
`TidyR9StochWerningInnovations.swinnov_eqm_of_integrand`. -/
theorem swlraw_eqm_of_integrand (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    {𝓕 : Filtration ℝ mΩ} (h𝓕 : BMFiltration P W 𝓕)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω) {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (T u g c : ℝ) {H : ℝ → Ω → ℝ} (hH : ∀ T', MRepIntegrand P 𝓕 H 0 T') {K : ℝ}
    (hK : ∀ t, 0 ≤ t → ∫ x, Function.uncurry H x ^ 2 ∂mrepMeasure P 0 t
      ≤ K * Real.exp (2 * lamb ρ κ σ * t)) :
    ∃ M : ℝ → Ω → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[P] fun ω => c + mrepInt P 𝓕 W H 0 t ω) ∧
      (∀ t, StronglyMeasurable[𝓕 t] (M t)) ∧ (∀ᵐ ω ∂P, Continuous fun t => M t ω) ∧
      IsStochEqm σ ρ κ P 𝓕 (fun _ => 0) (trapStep u T) (trapStep g T)
        (fun _ _ => 0) (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M))
        (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      SwlRegularAE P 𝓕 (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      SwlRegularAE P 𝓕 (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      BddL2 P (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      BddL2 P (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨X0, hX0m, hX0I, -, hX0c⟩ := swmrep_exists_adapted_continuous hB hW h𝓕 hcont le_rfl hH
  set M : ℝ → Ω → ℝ := fun t ω => c + X0 t ω with hMdef
  have hMI : ∀ t, 0 ≤ t → M t =ᵐ[P] fun ω => c + mrepInt P 𝓕 W H 0 t ω := fun t ht => by
    filter_upwards [hX0I t ht] with ω hω
    simp only [hMdef, hω]
  have hMm : ∀ t, StronglyMeasurable[𝓕 t] (M t) := fun t => stronglyMeasurable_const.add (hX0m t)
  have hMc : ∀ᵐ ω ∂P, Continuous fun t => M t ω := hX0c.mono fun ω hω =>
    continuous_const.add hω
  have hX0i : ∀ t, 0 ≤ t → Integrable (X0 t) P := fun t ht =>
    ((memLp_mrepInt hB hW h𝓕 le_rfl (hH t)).integrable one_le_two).congr (hX0I t ht).symm
  have hmart : ∀ s t, 0 ≤ s → s ≤ t → P[M t | 𝓕 s] =ᵐ[P] M s := by
    intro s t hs hst
    have h3 := condExp_add (integrable_const c) (hX0i t (hs.trans hst)) (𝓕 s)
    rw [condExp_const (𝓕.le s)] at h3
    filter_upwards [h3, condExp_congr_ae (m := 𝓕 s) (hX0I t (hs.trans hst)),
      mrepInt_condExp hB hW h𝓕 le_rfl hs hst (hH t), hX0I s hs] with ω e1 e2 e3 e4
    change P[(fun _ => c) + X0 t | 𝓕 s] ω = c + X0 s ω
    rw [e1, Pi.add_apply, e2, e3, e4]
  obtain ⟨M'', hM''I, -, -, -, -, hbx'', hbπ''⟩ := swinnov_eqm_of_integrand hB hW h𝓕 hcont hσ hκ
    T u g c hH hK
  have hζ : ∀ t, 0 ≤ t → innovZeta (lamb ρ κ σ) M'' t =ᵐ[P] innovZeta (lamb ρ κ σ) M t :=
    fun t ht => by
      filter_upwards [hM''I t ht, hMI t ht] with ω e1 e2
      simp only [innovZeta, e1, e2]
  have hbx : BddL2 P (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) :=
    swlraw_bddL2_congr (fun t ht => (hζ t ht).mono fun ω hω => by simp only [zX, hω]) hbx''
  have hbπ : BddL2 P (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) :=
    swlraw_bddL2_congr (fun t ht => (hζ t ht).mono fun ω hω => by simp only [zPi, hω]) hbπ''
  have hζb : BddL2 P (innovZeta (lamb ρ κ σ) M) := by
    have := BddL2.add hbπ (BddL2.const_mul (bddL2_det (P := P)
      (wPath_bdd (ρ := ρ) hκ hσ T u g 0).2) (-1))
    refine (show (fun t ω => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω +
      -1 * wPi σ κ ρ T u g 0 t) = innovZeta (lamb ρ κ σ) M from ?_) ▸ this
    funext t ω
    simp only [zPi]
    ring
  obtain ⟨heq, hrx, hrπ, -, -, -⟩ := swlraw_isStochEqm_of_martingale_ae hσ hκ T u g hMc hMm hmart
    hζb.bddL1
  exact ⟨M, hMI, hMm, hMc, heq, hrx, hrπ, hbx, hbπ⟩

/-- **Cochrane (2023), (20.5)–(20.6), p. 474: equilibria with continuous (not necessarily `C¹`)
loadings on the natural filtration.** For `b` continuous with `|b(u)| ≤ B` on `[0, ∞)`, the
innovation `dπ_t = b(t)dW_t` (`M_t = ∫_0^t e^{λ^b u}b(u) dW_u`, adapted to `𝓕`, almost every
path continuous) gives an equilibrium of the trap experiment for `𝓕` itself, almost surely
regular and bounded in mean square. The `𝓕`-version of
`TidyR9StochWerningInnovations.swinnov_loading_continuous`. -/
theorem swlraw_loading_continuous (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    {𝓕 : Filtration ℝ mΩ} (h𝓕 : BMFiltration P W 𝓕)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω) {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (T u g : ℝ) {b : ℝ → ℝ} (hb : Continuous b) {B : ℝ} (hbB : ∀ u, 0 ≤ u → |b u| ≤ B) :
    ∃ M : ℝ → Ω → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[P]
        itoInt P 𝓕 W (fun u _ => loadH (lamb ρ κ σ) b u) 0 t) ∧
      (∀ t, StronglyMeasurable[𝓕 t] (M t)) ∧ (∀ᵐ ω ∂P, Continuous fun t => M t ω) ∧
      IsStochEqm σ ρ κ P 𝓕 (fun _ => 0) (trapStep u T) (trapStep g T)
        (fun _ _ => 0) (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M))
        (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      SwlRegularAE P 𝓕 (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      SwlRegularAE P 𝓕 (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      BddL2 P (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      BddL2 P (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set lam := lamb ρ κ σ with hlam
  have hlam0 : 0 < lam := lamb_pos hκ hσ
  have hhc : Continuous (loadH lam b) := by unfold loadH; fun_prop
  have hms : ∀ T', MSIntegrand P 𝓕 (fun u _ => loadH lam b u) 0 T' := fun T' =>
    swinnov_msIntegrand_det 𝓕 hhc 0 T'
  have hm : Measurable (Function.uncurry fun (u : ℝ) (_ : Ω) => loadH lam b u) :=
    hhc.measurable.comp measurable_fst
  have hag := fun T' => mrep_agree hB hW h𝓕 le_rfl (hms T') hm
  have hK : ∀ t, 0 ≤ t → ∫ x, Function.uncurry (fun (u : ℝ) (_ : Ω) => loadH lam b u) x ^ 2
      ∂mrepMeasure P 0 t ≤ B ^ 2 / (2 * lam) * Real.exp (2 * lam * t) := by
    intro t ht
    rw [mrep_integral_sq (hms t) hm ht]
    simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
    have e2 : ∫ u in (0 : ℝ)..t, loadH lam b u ^ 2 ≤
        ∫ u in (0 : ℝ)..t, B ^ 2 * Real.exp (lam * u) ^ 2 := by
      refine intervalIntegral.integral_mono_on ht
        ((by fun_prop : Continuous fun u => loadH lam b u ^ 2).intervalIntegrable 0 t)
        ((by fun_prop : Continuous fun u => B ^ 2 * Real.exp (lam * u) ^ 2).intervalIntegrable
          0 t) fun u hu => ?_
      simp only [loadH, mul_pow]
      rw [mul_comm]
      have : b u ^ 2 ≤ B ^ 2 := by
        have := hbB u hu.1
        nlinarith [abs_nonneg (b u), sq_abs (b u)]
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul,
      Cochrane.ZeroBound.TidyR7OrnsteinUhlenbeck.integral_exp_sq hlam0.ne', mul_zero,
      Real.exp_zero] at e2
    calc ∫ u in (0 : ℝ)..t, loadH lam b u ^ 2
        ≤ B ^ 2 * ((Real.exp (2 * lam * t) - 1) / (2 * lam)) := e2
      _ ≤ B ^ 2 / (2 * lam) * Real.exp (2 * lam * t) := by
          rw [show B ^ 2 * ((Real.exp (2 * lam * t) - 1) / (2 * lam)) =
            B ^ 2 / (2 * lam) * Real.exp (2 * lam * t) - B ^ 2 / (2 * lam) by ring]
          have : 0 ≤ B ^ 2 / (2 * lam) := by positivity
          linarith
  obtain ⟨M, hMI, hMm, hMc, heq, hrx, hrπ, hbx, hbπ⟩ := swlraw_eqm_of_integrand hB hW h𝓕 hcont
    hσ hκ T u g 0 (fun T' => (hag T').1) hK
  refine ⟨M, fun t ht => ?_, hMm, hMc, heq, hrx, hrπ, hbx, hbπ⟩
  filter_upwards [hMI t ht, (hag t).2] with ω e1 e2
  rw [e1, e2, zero_add]

/-! ## Non-vacuity on the constructed Brownian motion -/

open Cochrane.ZeroBound.TidyR7BrownianExist Cochrane.ZeroBound.TidyR7BrownianSchauder

/-- **Cochrane (2023), §20.2.2, pp. 474–476 (non-vacuity): news in a window, natural
filtration.** On bmPath at the book's calibration (`ρ = 0.05`, `σ = κ = 1`, `T = 5`,
`u_r = −2%`, `g = 0`), the loading `H = 1_{(1,2]}` with `M_0 = c` gives, for every `c`, an
equilibrium of the uncompleted filtration `bmFiltrationReal bmPath`, almost surely regular for
it and bounded in mean square, with `M_t = c + ∫_0^t 1_{(1,2]} dW` a.s. -/
theorem bmPath_swlraw_window (c : ℝ) :
    ∃ M : ℝ → (ℕ → ℝ) → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[gaussSeq] fun ω => c + mrepInt gaussSeq
        (bmFiltrationReal bmPath measurable_bmPath) bmPath (mrepCut 1 2 fun _ _ => (1 : ℝ))
          0 t ω) ∧
      IsStochEqm 1 (1 / 20) 1 gaussSeq (bmFiltrationReal bmPath measurable_bmPath) (fun _ => 0)
        (trapStep (-2 / 100) 5) (trapStep 0 5) (fun _ _ => 0)
        (zX 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M))
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      SwlRegularAE gaussSeq (bmFiltrationReal bmPath measurable_bmPath)
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      BddL2 gaussSeq (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  have hC : ∀ (u : ℝ) (ω : ℕ → ℝ), |mrepCut 1 2 (fun _ _ => (1 : ℝ)) u ω| ≤ (1 : ℝ) :=
    fun u ω => by
      by_cases h : u ∈ Set.Ioc (1 : ℝ) 2 <;> simp [mrepCut, h]
  obtain ⟨M, hMI, -, -, heq, -, hrπ, -, hbπ⟩ := swlraw_eqm_of_integrand hB measurable_bmPath h𝓕
    (ae_of_all _ continuous_bmPath) one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0 c
    bmPath_window_integrand
    (swinnov_growth_of_bdd (lamb_pos one_pos one_pos) bmPath_window_integrand hC)
  exact ⟨M, hMI, heq, hrπ, hbπ⟩

/-- **Cochrane (2023), (20.5)–(20.6), p. 474 (non-vacuity): a continuous loading that is not
`C¹`, natural filtration.** On bmPath at the book's calibration, the loading `b(t) = |sin t|`
(`TidyR9StochWerningInnovations.not_differentiableAt_abs_sin`) gives an equilibrium of the
uncompleted filtration `bmFiltrationReal bmPath`, almost surely regular and bounded in mean
square, with `M_t = ∫_0^t e^{λ^b u}|sin u| dW_u` a.s. -/
theorem bmPath_swlraw_abs_sin :
    ∃ M : ℝ → (ℕ → ℝ) → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[gaussSeq] itoInt gaussSeq
        (bmFiltrationReal bmPath measurable_bmPath) bmPath
          (fun u _ => loadH (lamb (1 / 20) 1 1) (fun t => |Real.sin t|) u) 0 t) ∧
      IsStochEqm 1 (1 / 20) 1 gaussSeq (bmFiltrationReal bmPath measurable_bmPath) (fun _ => 0)
        (trapStep (-2 / 100) 5) (trapStep 0 5) (fun _ _ => 0)
        (zX 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M))
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      SwlRegularAE gaussSeq (bmFiltrationReal bmPath measurable_bmPath)
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      BddL2 gaussSeq (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  obtain ⟨M, hMI, -, -, heq, -, hrπ, -, hbπ⟩ := swlraw_loading_continuous hB measurable_bmPath
    h𝓕 (ae_of_all _ continuous_bmPath) one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0
    (b := fun t => |Real.sin t|) (by fun_prop) (B := 1) fun u _ => by
      rw [abs_abs]; exact Real.abs_sin_le_one u
  exact ⟨M, hMI, heq, hrπ, hbπ⟩

/-! ## Every path continuous on the natural filtration: news in a window -/

/-- Cochrane (2023), §20.2.2, p. 476: **news only between dates `1` and `2`**, pathwise:
`M_t = c + W_{(t ∨ 1) ∧ 2} − W_1` (the integral of `1_{(1,2]}` against `W`, defined for every
path). -/
noncomputable def swlrawWin (W : ℝ≥0 → Ω → ℝ) (c t : ℝ) (ω : Ω) : ℝ :=
  c + incr W 1 (max 1 (min t 2)) ω

/-- Cochrane (2023), §20.2.2, p. 475 (tool): `E[W_u | 𝓕_s] = W_{u ∧ s}`. -/
theorem swlraw_condExp_bm (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (s u : ℝ) :
    P[bmReal W u | bmFiltrationReal W hW s] =ᵐ[P] bmReal W (min u s) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  rcases le_or_gt u s with hus | hsu
  · rw [min_eq_left hus]
    refine EventuallyEq.of_eq (condExp_of_stronglyMeasurable ((bmFiltrationReal W hW).le s)
      (((bmFiltrationReal_isBM hB hW).adapted u).mono ((bmFiltrationReal W hW).mono hus)) ?_)
    exact hB.integrable_eval _
  · rw [min_eq_right hsu.le]
    exact (martingale_bmReal hB hW).2 s u hsu.le

/-- **Cochrane (2023), §20.2.2, pp. 474–476: window news with every path continuous on the
natural filtration.** Let `W` be pre-Brownian with measurable values and EVERY path continuous,
`σ, κ > 0`. For every `c`, with `M = swlrawWin W c` (`M_t = c + W_{(t ∨ 1) ∧ 2} − W_1`, the
loading `1_{(1,2]}`, which is not mean-square continuous) and `ζ_t = e^{−λ^b t}M_t`,
`(zX(0) ζ, zPi(0) ζ)` is an `L¹`-bounded stochastic equilibrium of the trap experiment for the
UNCOMPLETED filtration `bmFiltrationReal W`, both processes `Regular` for it (every path
continuous and adapted). -/
theorem swlraw_window_regular (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (T u g c : ℝ) :
    IsStochEqm σ ρ κ P (bmFiltrationReal W hW) (fun _ => 0) (trapStep u T) (trapStep g T)
        (fun _ _ => 0)
        (zX σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * swlrawWin W c t ω)
        (zPi σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * swlrawWin W c t ω) ∧
      Regular (bmFiltrationReal W hW)
        (zX σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * swlrawWin W c t ω) ∧
      Regular (bmFiltrationReal W hW)
        (zPi σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * swlrawWin W c t ω) ∧
      BddL1 P (zX σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * swlrawWin W c t ω) ∧
      BddL1 P (zPi σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) *
        swlrawWin W c t ω) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have h𝓕 := bmFiltrationReal_isBM hB hW
  set clip : ℝ → ℝ := fun t => max 1 (min t 2) with hclip
  have hc1 : ∀ t, 1 ≤ clip t := fun t => le_max_left _ _
  have hc2 : ∀ t, clip t ≤ 2 := fun t => max_le one_le_two (min_le_right _ _)
  have hMc : ∀ ω, Continuous fun t => swlrawWin W c t ω := fun ω => by
    have hcc : Continuous clip := by rw [hclip]; fun_prop
    unfold swlrawWin incr
    exact continuous_const.add (((continuous_bmReal (hcont ω)).comp hcc).sub continuous_const)
  have hMm : ∀ t, StronglyMeasurable[bmFiltrationReal W hW t] (swlrawWin W c t) := fun t => by
    rcases le_or_gt t 1 with ht | ht
    · have e : swlrawWin W c t = fun _ => c := by
        funext ω
        simp [swlrawWin, incr, min_eq_left (ht.trans one_le_two), max_eq_left ht]
      rw [e]
      exact stronglyMeasurable_const
    · have hle : clip t ≤ t := max_le ht.le (min_le_left _ _)
      exact stronglyMeasurable_const.add
        (((h𝓕.adapted _).mono ((bmFiltrationReal W hW).mono hle)).sub
          ((h𝓕.adapted 1).mono ((bmFiltrationReal W hW).mono ht.le)))
  have hint : ∀ v, Integrable (bmReal W v) P := fun v => hB.integrable_eval _
  have hmart : ∀ s t, 0 ≤ s → s ≤ t →
      P[swlrawWin W c t | bmFiltrationReal W hW s] =ᵐ[P] swlrawWin W c s := by
    intro s t hs hst
    have e : swlrawWin W c t = (fun _ => c) + (bmReal W (clip t) - bmReal W 1) := by
      funext ω
      simp [swlrawWin, incr, hclip]
    rw [e]
    have h1 := condExp_add (integrable_const c) ((hint (clip t)).sub (hint 1))
      (bmFiltrationReal W hW s)
    have h2 := condExp_sub (hint (clip t)) (hint 1) (bmFiltrationReal W hW s)
    rw [condExp_const ((bmFiltrationReal W hW).le s)] at h1
    filter_upwards [h1, h2, swlraw_condExp_bm hB hW s (clip t),
      swlraw_condExp_bm hB hW s 1] with ω e1 e2 e3 e4
    rw [e1, Pi.add_apply, e2, Pi.sub_apply, e3, e4]
    simp only [swlrawWin, incr]
    congr 1
    rcases le_or_gt s 1 with hs1 | hs1
    · rw [min_eq_right (hs1.trans (hc1 t)), min_eq_right hs1,
        show max 1 (min s 2) = 1 from max_eq_left ((min_le_left _ _).trans hs1)]
      simp
    · have hcs : clip s = min s 2 := max_eq_right (le_min hs1.le one_le_two)
      have hct : min (clip t) s = min s 2 := by
        rw [show clip t = min t 2 from max_eq_right (le_min (hs1.le.trans hst) one_le_two)]
        rcases le_or_gt t 2 with ht2 | ht2
        · rw [min_eq_left ht2, min_eq_right hst, min_eq_left (hst.trans ht2)]
        · rw [min_eq_right ht2.le]
          exact min_comm _ _
      rw [hct, min_eq_left hs1.le, show max 1 (min s 2) = min s 2 from hcs]
  have hζb : BddL1 P (fun t ω => Real.exp (-(lamb ρ κ σ * t)) * swlrawWin W c t ω) := by
    refine ⟨|c| + 1, fun t ht => ⟨?_, ?_⟩⟩
    · exact (((integrable_const c).add ((hint (clip t)).sub (hint 1))).const_mul
        (Real.exp (-(lamb ρ κ σ * t)))).congr (Eventually.of_forall fun ω => by
          simp only [swlrawWin, incr, Pi.add_apply, Pi.sub_apply, hclip])
    · have hsq := integral_incr_sq hB zero_le_one (hc1 t)
      have hi2 := integrable_incr_sq hB (W := W) 1 (clip t)
      have hlam := lamb_pos (ρ := ρ) hκ hσ
      have he : Real.exp (-(lamb ρ κ σ * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      calc ∫ ω, |Real.exp (-(lamb ρ κ σ * t)) * swlrawWin W c t ω| ∂P
          ≤ ∫ ω, ((|c| + 1 / 2) + incr W 1 (clip t) ω ^ 2 / 2) ∂P := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              ((integrable_const _).add (hi2.div_const 2)) (Eventually.of_forall fun ω => ?_)
            simp only [swlrawWin]
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            have h1 : |c + incr W 1 (clip t) ω| ≤ |c| + |incr W 1 (clip t) ω| := abs_add_le _ _
            have h2 : |incr W 1 (clip t) ω| ≤ (1 + incr W 1 (clip t) ω ^ 2) / 2 := by
              nlinarith [sq_nonneg (|incr W 1 (clip t) ω| - 1), sq_abs (incr W 1 (clip t) ω)]
            have h3 : 0 ≤ |c + incr W 1 (clip t) ω| := abs_nonneg _
            calc Real.exp (-(lamb ρ κ σ * t)) * |c + incr W 1 (clip t) ω|
                ≤ 1 * |c + incr W 1 (clip t) ω| := mul_le_mul_of_nonneg_right he h3
              _ ≤ (|c| + 1 / 2) + incr W 1 (clip t) ω ^ 2 / 2 := by linarith
        _ = (|c| + 1 / 2) + (clip t - 1) / 2 := by
            rw [integral_add (integrable_const _) (hi2.div_const 2), integral_const,
              integral_div, hsq]
            simp
        _ ≤ |c| + 1 := by linarith [hc2 t]
  exact isStochEqm_of_martingale hσ hκ T u g hMc hMm hmart hζb

/-- **Cochrane (2023), §20.2.2, p. 476 (non-vacuity): window news, every path continuous, natural
filtration, on bmPath** at the book's calibration (`ρ = 0.05`, `σ = κ = 1`, `T = 5`,
`u_r = −2%`, `g = 0`), for every `c`. -/
theorem bmPath_swlraw_window_regular (c : ℝ) :
    IsStochEqm 1 (1 / 20) 1 gaussSeq (bmFiltrationReal bmPath measurable_bmPath) (fun _ => 0)
        (trapStep (-2 / 100) 5) (trapStep 0 5) (fun _ _ => 0)
        (zX 1 1 (1 / 20) 5 (-2 / 100) 0 0 fun t ω =>
          Real.exp (-(lamb (1 / 20) 1 1 * t)) * swlrawWin bmPath c t ω)
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 fun t ω =>
          Real.exp (-(lamb (1 / 20) 1 1 * t)) * swlrawWin bmPath c t ω) ∧
      Regular (bmFiltrationReal bmPath measurable_bmPath)
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 fun t ω =>
          Real.exp (-(lamb (1 / 20) 1 1 * t)) * swlrawWin bmPath c t ω) ∧
      BddL1 gaussSeq (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 fun t ω =>
          Real.exp (-(lamb (1 / 20) 1 1 * t)) * swlrawWin bmPath c t ω) := by
  obtain ⟨heq, -, hrπ, -, hbπ⟩ := swlraw_window_regular isPreBrownianReal_bmPath
    measurable_bmPath continuous_bmPath one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0 c
  exact ⟨heq, hrπ, hbπ⟩

end Cochrane.ZeroBound.TidyR11StochWerningRawEqm
