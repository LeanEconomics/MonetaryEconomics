/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR10StochWerningTrackMart

/-!
# The tracking model on a general filtration: the particular solution as the reference

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, pp. 474–476 ("the
equilibrium nominal interest rate is zero up to period `T`, and then rises back to the natural
rate `i_t = u_{r,t}`, for `t ≥ T`", p. 474; the equilibria are "indexed by the free constant
`C`", p. 475), equations (20.5)–(20.10), with a random natural rate `u_r = trapStep u T + ν`,
`E_t dν = −ην dt` (TidyR8StochWerningNaturalTrack).

`TidyR10StochWerningTrackMart.swtrack_martingale_of_eqm` describes every tracking equilibrium
relative to a reference equilibrium, and the particular solution
`TidyR8StochWerningNaturalTrack.trackPi` was shown regular only on `bmFiltrationReal`. Here the
filtration `𝓕` is arbitrary and `ν` is any regular `L¹`-bounded process with
`E_t dν = −ην dt`.

* **Measurability** (`swtg_stronglyMeasurable_integral`): for `Z` regular for `𝓕` and `k`
  continuous, `∫_0^t k(u)Z_u du` is `𝓕_t`-measurable for `t ≥ 0` (Fubini for an `𝓕_t ⊗ Borel`
  jointly measurable integrand); for `t < 0` it needs `𝓕_0 ≤ 𝓕_t`, the only hypothesis on the
  filtration used anywhere below, and only for `trackPi` at negative dates.
* **The particular solution** (`swtg_regular_trackPi`, `swtg_bddL1_trackPi`,
  `swtg_bddL2_trackPi`): `trackPi`, `trackX` are regular for `𝓕` when `𝓕_0 ≤ 𝓕_t` for `t ≤ 0`
  (true for `bmFiltrationReal` and its completion, `swtg_bmFiltrationReal_le`,
  `swtg_augment_le`), and `L¹`- (`L²`-) bounded whenever `ν` is, on any filtration; they are a
  tracking equilibrium on any filtration (`TidyR8StochWerningNaturalTrack.isStochEqmTrack_trackPi`).
* **Without any hypothesis on the filtration** (`trackPiPos`, `trackXPos`,
  `swtg_isStochEqmTrack_pos`, `swtg_regular_pos`): the particular solution frozen at date `0`
  for negative dates is a regular tracking equilibrium equal to `trackPi` on `[0, ∞)`.
* **The martingale description directly** (`swtg_martingale_rep`): every regular `L¹`-bounded
  tracking equilibrium is `π_t = trackPi(π_T)_t + e^{−λ^b t}M_t`,
  `x_t = trackX(π_T)_t + (λ^f/κ)e^{−λ^b t}M_t` (a.s.) for `t ≥ 0`, with `M` a continuous adapted
  martingale and `e^{−λ^b t}M_t` bounded in `L¹`; conversely (`swtg_eqm_of_martingale`) every
  such `M` gives one. With `𝓕_0 ≤ 𝓕_t` for `t ≤ 0` the description holds with `trackPi` at
  every date (`swtg_martingale_rep_of_le`).
* Non-vacuity: `bmPath_swtg_track` (the completed natural filtration of bmPath at the book's
  calibration, OU natural-rate shock).
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningTrackGeneral

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR7StochWerningTrap
open Cochrane.ZeroBound.TidyR7StochWerningExist Cochrane.ZeroBound.TidyR7StochWerningNaturalExist
open Cochrane.ZeroBound.TidyR7StochWerningNatural Cochrane.ZeroBound.TidyR8StochWerningNaturalMean
open Cochrane.ZeroBound.TidyR8StochWerningNaturalTrack
open Cochrane.ZeroBound.TidyR9StochWerningInnovations
open Cochrane.ZeroBound.TidyR10StochWerningTrackMart
open Cochrane.ZeroBound.TidyR7OUPath Cochrane.ZeroBound.TidyR7BrownianTools
open Cochrane.ZeroBound.TidyR10DoobAugment
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ## Measurability of pathwise integrals on a general filtration -/

/-- Cochrane (2023), §20.2.2, p. 474 (tool): for a process `Z` regular for a filtration `𝓕` and
continuous `k`, `∫_0^t k(u)Z_u du` is `𝓕_t`-measurable provided `𝓕_{max(t,0)} ≤ 𝓕_t` (automatic
for `t ≥ 0`). Generalises `TidyR7StochWerningNaturalExist.stronglyMeasurable_integral_adapted`
(the Brownian filtration). -/
theorem swtg_stronglyMeasurable_integral {𝓕 : Filtration ℝ mΩ} {Z : ℝ → Ω → ℝ}
    (hZ : Regular 𝓕 Z) {k : ℝ → ℝ} (hk : Continuous k) {t : ℝ} (hmono : 𝓕 (max t 0) ≤ 𝓕 t) :
    StronglyMeasurable[𝓕 t] fun ω => ∫ u in (0 : ℝ)..t, k u * Z u ω := by
  set m := 𝓕 t
  let F : ℝ → Ω → ℝ := fun u ω => k u * Z (min u (max t 0)) ω
  have hFm : ∀ u, Measurable[m] (F u) := fun u =>
    (stronglyMeasurable_const.mul ((hZ.2 (min u (max t 0))).mono
      ((𝓕.mono (min_le_right _ _)).trans hmono))).measurable
  have hFc : ∀ ω, Continuous fun u => F u ω := fun ω =>
    hk.mul ((hZ.1 ω).comp (continuous_id.min continuous_const))
  have hF := (measurable_uncurry_of_continuous_of_measurable (m := m) hFc hFm).stronglyMeasurable
  have h1 := @StronglyMeasurable.integral_prod_left ℝ Ω ℝ _ m (volume.restrict (Set.Ioc 0 t))
    _ _ _ F hF
  have h2 := @StronglyMeasurable.integral_prod_left ℝ Ω ℝ _ m (volume.restrict (Set.Ioc t 0))
    _ _ _ F hF
  have hG : StronglyMeasurable[m] fun ω => ∫ u in (0 : ℝ)..t, F u ω := by
    simp only [intervalIntegral]
    exact h1.sub h2
  have heq : (fun ω => ∫ u in (0 : ℝ)..t, k u * Z u ω) = fun ω => ∫ u in (0 : ℝ)..t, F u ω := by
    funext ω
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu2 : u ≤ max t 0 := by
      have := hu.2
      rw [max_comm]
      exact this
    simp only [F, min_eq_left hu2]
  rw [heq]
  exact hG

/-- Cochrane (2023), §20.2.2, p. 475: **the smoothing `χ` of a regular process is regular** for
any filtration with `𝓕_0 ≤ 𝓕_t` for `t ≤ 0`. Generalises
`TidyR7StochWerningNaturalExist.regular_chiProc` (the Brownian filtration). -/
theorem swtg_regular_chiProc {𝓕 : Filtration ℝ mΩ} (h0 : ∀ t, t ≤ 0 → 𝓕 0 ≤ 𝓕 t)
    {Z : ℝ → Ω → ℝ} (hZ : Regular 𝓕 Z) (lam : ℝ) : Regular 𝓕 (chiProc lam Z) := by
  refine ⟨fun ω => continuous_iff_continuousAt.2 fun r =>
    (hasDerivAt_chiProc hZ.1 lam ω r).continuousAt, fun t => ?_⟩
  have hmono : 𝓕 (max t 0) ≤ 𝓕 t := by
    rcases le_total 0 t with ht | ht
    · rw [max_eq_left ht]
    · rw [max_eq_right ht]
      exact h0 t ht
  exact stronglyMeasurable_const.mul
    (swtg_stronglyMeasurable_integral hZ (k := fun u => Real.exp (lam * u)) (by fun_prop) hmono)

/-- Cochrane (2023), §20.2.2, p. 475: `χ_0 = 0`. -/
theorem swtg_chiProc_zero (lam : ℝ) (Z : ℝ → Ω → ℝ) (ω : Ω) : chiProc lam Z 0 ω = 0 := by
  simp [chiProc, ouPrim]

/-- Cochrane (2023), §20.2.2, p. 475: **the smoothing frozen before date `0`,
`t ↦ χ_{max(t, 0)}`, is regular for every filtration** when `Z` is. -/
theorem swtg_regular_chiProc_pos {𝓕 : Filtration ℝ mΩ} {Z : ℝ → Ω → ℝ} (hZ : Regular 𝓕 Z)
    (lam : ℝ) : Regular 𝓕 (fun t => chiProc lam Z (max t 0)) := by
  refine ⟨fun ω => (continuous_iff_continuousAt.2 fun r =>
    (hasDerivAt_chiProc hZ.1 lam ω r).continuousAt).comp (continuous_id.max continuous_const),
    fun t => ?_⟩
  change StronglyMeasurable[𝓕 t] (chiProc lam Z (max t 0))
  rcases le_total 0 t with ht | ht
  · have hmono : 𝓕 (max t 0) ≤ 𝓕 t := by rw [max_eq_left ht]
    rw [max_eq_left ht]
    exact stronglyMeasurable_const.mul
      (swtg_stronglyMeasurable_integral hZ (k := fun u => Real.exp (lam * u)) (by fun_prop) hmono)
  · rw [max_eq_right ht]
    have e : chiProc lam Z 0 = fun _ => 0 := funext fun ω => swtg_chiProc_zero lam Z ω
    rw [e]
    exact stronglyMeasurable_const

/-- Cochrane (2023), §20.2.2, p. 474 (tool): `L¹`-boundedness depends only on the dates
`t ≥ 0`. -/
theorem swtg_bddL1_congr {Z Z' : ℝ → Ω → ℝ} (h : BddL1 P Z) (hZ : ∀ t, 0 ≤ t → Z' t = Z t) :
    BddL1 P Z' := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun t ht => by rw [hZ t ht]; exact hK t ht⟩

/-- Cochrane (2023), §20.2.2, p. 474 (tool): `L²`-boundedness depends only on the dates
`t ≥ 0`. -/
theorem swtg_bddL2_congr {Z Z' : ℝ → Ω → ℝ} (h : BddL2 P Z) (hZ : ∀ t, 0 ≤ t → Z' t = Z t) :
    BddL2 P Z' := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun t ht => by rw [hZ t ht]; exact hK t ht⟩

/-- Cochrane (2023), §20.2.2, p. 475 (tool): **regularity of `Z` for its own natural
filtration**: with `W_s = Z_s` (`s ≥ 0`), the frozen process `t ↦ Z_{max(t, 0)}` is regular for
`bmFiltrationReal W`. Used to transfer the moment bounds of
TidyR7StochWerningNaturalExist and TidyR8StochWerningNaturalMean to any filtration. -/
theorem swtg_regular_frozen {Z : ℝ → Ω → ℝ} (hc : ∀ ω, Continuous fun t => Z t ω)
    (hm : ∀ t, Measurable (Z t)) :
    Regular (bmFiltrationReal (fun s : ℝ≥0 => Z s) fun s => hm s) (fun t => Z (max t 0)) := by
  refine ⟨fun ω => (hc ω).comp (continuous_id.max continuous_const), fun t => ?_⟩
  have h := stronglyAdapted_bmFiltration (W := fun s : ℝ≥0 => Z s) (fun s => hm s) t.toNNReal
  have e : (fun s : ℝ≥0 => Z s) t.toNNReal = Z (max t 0) := by
    simp only [Real.coe_toNNReal']
  rw [e] at h
  exact h

/-- Cochrane (2023), §20.2.2, p. 475 (tool): `χ` of `Z` and of the frozen `Z_{max(t,0)}` agree
at `t ≥ 0`. -/
theorem swtg_chiProc_frozen (lam : ℝ) (Z : ℝ → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    chiProc lam (fun t => Z (max t 0)) t = chiProc lam Z t := by
  funext ω
  simp only [chiProc, ouPrim]
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le ht] at hu
  simp only [max_eq_left hu.1]

/-- Cochrane (2023), §20.2.2, p. 475: **`χ` of an `L¹`-bounded process is `L¹`-bounded on any
filtration** (continuous paths, measurable sections, `λ > 0`). Generalises
`TidyR7StochWerningNaturalExist.bddL1_chiProc`. -/
theorem swtg_bddL1_chiProc [IsProbabilityMeasure P] {Z : ℝ → Ω → ℝ}
    (hc : ∀ ω, Continuous fun t => Z t ω) (hm : ∀ t, Measurable (Z t)) (hZb : BddL1 P Z)
    {lam : ℝ} (hlam : 0 < lam) : BddL1 P (chiProc lam Z) := by
  have hZ' := swtg_regular_frozen hc hm
  have hb : BddL1 P (fun t => Z (max t 0)) :=
    swtg_bddL1_congr hZb fun t ht => by simp only [max_eq_left ht]
  exact swtg_bddL1_congr (bddL1_chiProc _ hZ' hb hlam) fun t ht =>
    (swtg_chiProc_frozen lam Z ht).symm

/-- Cochrane (2023), §20.2.2, p. 475: **`χ` of an `L²`-bounded process is `L²`-bounded on any
filtration** (continuous paths, measurable sections, `λ > 0`). Generalises
`TidyR8StochWerningNaturalMean.bddL2_chiProc`. -/
theorem swtg_bddL2_chiProc [IsProbabilityMeasure P] {Z : ℝ → Ω → ℝ}
    (hc : ∀ ω, Continuous fun t => Z t ω) (hm : ∀ t, Measurable (Z t)) (hZb : BddL2 P Z)
    {lam : ℝ} (hlam : 0 < lam) : BddL2 P (chiProc lam Z) := by
  have hZ' := swtg_regular_frozen hc hm
  have hb : BddL2 P (fun t => Z (max t 0)) :=
    swtg_bddL2_congr hZb fun t ht => by simp only [max_eq_left ht]
  exact swtg_bddL2_congr (bddL2_chiProc _ hZ' hb hlam) fun t ht =>
    (swtg_chiProc_frozen lam Z ht).symm

/-- Cochrane (2023), §20.2.2, p. 474 (tool): a bounded deterministic multiple of an `L¹`-bounded
process is `L¹`-bounded. -/
theorem swtg_bddL1_mul_det {Z : ℝ → Ω → ℝ} (hZ : BddL1 P Z) {c : ℝ → ℝ} {C : ℝ}
    (hc : ∀ t, |c t| ≤ C) : BddL1 P (fun t ω => c t * Z t ω) := by
  obtain ⟨K, hK⟩ := hZ
  have hK0 : 0 ≤ K := (integral_nonneg fun _ => abs_nonneg _).trans (hK 0 le_rfl).2
  refine ⟨C * K, fun t ht => ⟨(hK t ht).1.const_mul _, ?_⟩⟩
  calc ∫ ω, |c t * Z t ω| ∂P = |c t| * ∫ ω, |Z t ω| ∂P := by
        rw [← integral_const_mul]; congr 1; funext ω; rw [abs_mul]
    _ ≤ C * K := mul_le_mul (hc t) (hK t ht).2 (integral_nonneg fun _ => abs_nonneg _)
        ((abs_nonneg _).trans (hc t))

/-! ## The particular solution on a general filtration -/

/-- Cochrane (2023), §20.2.2, p. 474: the filtration `bmFiltrationReal W` satisfies
`𝓕_0 ≤ 𝓕_t` for `t ≤ 0` (it is constant on `(−∞, 0]`). -/
theorem swtg_bmFiltrationReal_le {W : ℝ≥0 → Ω → ℝ} (hW : ∀ t, Measurable (W t)) (t : ℝ)
    (ht : t ≤ 0) : bmFiltrationReal W hW 0 ≤ bmFiltrationReal W hW t := by
  change bmFiltration W hW (0 : ℝ).toNNReal ≤ bmFiltration W hW t.toNNReal
  rw [Real.toNNReal_of_nonpos ht, Real.toNNReal_zero]

/-- Cochrane (2023), §20.2.2, p. 474: completing a filtration with `𝓕_0 ≤ 𝓕_t` for `t ≤ 0`
keeps this property. -/
theorem swtg_augment_le {𝓕 : Filtration ℝ mΩ} (h0 : ∀ t, t ≤ 0 → 𝓕 0 ≤ 𝓕 t) (t : ℝ)
    (ht : t ≤ 0) : augment P 𝓕 0 ≤ augment P 𝓕 t := by
  intro A hA
  obtain ⟨hA1, B, hB, hAB⟩ := hA
  exact ⟨hA1, B, h0 t ht B hB, hAB⟩

/-- **Cochrane (2023), §20.2.2, p. 474, under the tracking rule: the particular solution is
regular on a general filtration.** If `𝓕_0 ≤ 𝓕_t` for `t ≤ 0` and the shock `ν` is regular for
`𝓕`, then `trackPi(π_T)` and `trackX(π_T)` are regular for `𝓕`. Generalises
`TidyR8StochWerningNaturalTrack.regular_bddL2_track` (regularity part, `bmFiltrationReal`). -/
theorem swtg_regular_trackPi {σ ρ κ η : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) {𝓕 : Filtration ℝ mΩ}
    (h0 : ∀ t, t ≤ 0 → 𝓕 0 ≤ 𝓕 t) (T u g πT : ℝ) {ν : ℝ → Ω → ℝ} (hν : Regular 𝓕 ν) :
    Regular 𝓕 (trackPi σ κ ρ η T u g πT ν) ∧ Regular 𝓕 (trackX σ κ ρ η T u g πT ν) := by
  have hZ : Regular 𝓕 (fun t ω => trackD σ κ ρ η T t * ν t ω) :=
    ⟨fun ω => (continuous_trackD σ κ ρ η T).mul (hν.1 ω), fun t =>
      stronglyMeasurable_const.mul (hν.2 t)⟩
  have hχ := swtg_regular_chiProc h0 hZ (lamb ρ κ σ)
  have eX : trackX σ κ ρ η T u g πT ν = fun t ω => (wX σ κ ρ T u g πT t +
      lamf ρ κ σ / κ * trackChi σ κ ρ η T ν t ω) +
        (-1 / κ) * (trackD σ κ ρ η T t * ν t ω) := by
    funext t ω
    simp only [trackX]
    ring
  refine ⟨Regular.add (regular_det _ (wPi_continuous σ κ ρ T u g πT hκ hσ)) hχ, ?_⟩
  rw [eX]
  exact Regular.add (Regular.add (regular_det _ (wX_continuous σ κ ρ T u g πT hκ hσ))
    (Regular.const_mul hχ _)) (Regular.const_mul hZ _)

/-- **Cochrane (2023), §20.2.2, p. 474, under the tracking rule: the particular solution is
`L¹`-bounded on any filtration** when the shock is (`ν` with continuous paths and measurable
sections, `η ≥ 0`). -/
theorem swtg_bddL1_trackPi [IsProbabilityMeasure P] {σ ρ κ η : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hη : 0 ≤ η) (T u g πT : ℝ) {ν : ℝ → Ω → ℝ} (hνc : ∀ ω, Continuous fun t => ν t ω)
    (hνm : ∀ t, Measurable (ν t)) (hνb : BddL1 P ν) :
    BddL1 P (trackPi σ κ ρ η T u g πT ν) ∧ BddL1 P (trackX σ κ ρ η T u g πT ν) := by
  have hlb := lamb_pos (ρ := ρ) hκ hσ
  have hcd : ∀ r, |trackD σ κ ρ η T r| ≤ |natD σ κ ρ η| :=
    abs_trackD_le (by linarith [lamf_pos (ρ := ρ) hκ hσ])
  have hZb := swtg_bddL1_mul_det hνb hcd
  have hχb : BddL1 P (trackChi σ κ ρ η T ν) := swtg_bddL1_chiProc
    (fun ω => (continuous_trackD σ κ ρ η T).mul (hνc ω))
    (fun t => measurable_const.mul (hνm t)) hZb hlb
  have eX : trackX σ κ ρ η T u g πT ν = fun t ω => (wX σ κ ρ T u g πT t +
      lamf ρ κ σ / κ * trackChi σ κ ρ η T ν t ω) +
        (-1 / κ) * (trackD σ κ ρ η T t * ν t ω) := by
    funext t ω
    simp only [trackX]
    ring
  refine ⟨BddL1.add (bddL1_det (wPath_bdd (ρ := ρ) hκ hσ T u g πT).2) hχb, ?_⟩
  rw [eX]
  exact BddL1.add (BddL1.add (bddL1_det (wPath_bdd (ρ := ρ) hκ hσ T u g πT).1)
    (BddL1.const_mul hχb _)) (BddL1.const_mul hZb _)

/-- **Cochrane (2023), §20.2.2, p. 474, under the tracking rule: the particular solution is
`L²`-bounded on any filtration** when the shock is. Generalises
`TidyR8StochWerningNaturalTrack.regular_bddL2_track` (bound part, `bmFiltrationReal`). -/
theorem swtg_bddL2_trackPi [IsProbabilityMeasure P] {σ ρ κ η : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hη : 0 ≤ η) (T u g πT : ℝ) {ν : ℝ → Ω → ℝ} (hνc : ∀ ω, Continuous fun t => ν t ω)
    (hνm : ∀ t, Measurable (ν t)) (hνb : BddL2 P ν) :
    BddL2 P (trackPi σ κ ρ η T u g πT ν) ∧ BddL2 P (trackX σ κ ρ η T u g πT ν) := by
  have hlb := lamb_pos (ρ := ρ) hκ hσ
  have hcd : ∀ r, |trackD σ κ ρ η T r| ≤ |natD σ κ ρ η| :=
    abs_trackD_le (by linarith [lamf_pos (ρ := ρ) hκ hσ])
  have hZb := bddL2_mul_det hνb hcd
  have hχb : BddL2 P (trackChi σ κ ρ η T ν) := swtg_bddL2_chiProc
    (fun ω => (continuous_trackD σ κ ρ η T).mul (hνc ω))
    (fun t => measurable_const.mul (hνm t)) hZb hlb
  have eX : trackX σ κ ρ η T u g πT ν = fun t ω => (wX σ κ ρ T u g πT t +
      lamf ρ κ σ / κ * trackChi σ κ ρ η T ν t ω) +
        (-1 / κ) * (trackD σ κ ρ η T t * ν t ω) := by
    funext t ω
    simp only [trackX]
    ring
  refine ⟨BddL2.add (bddL2_det (wPath_bdd (ρ := ρ) hκ hσ T u g πT).2) hχb, ?_⟩
  rw [eX]
  exact BddL2.add (BddL2.add (bddL2_det (wPath_bdd (ρ := ρ) hκ hσ T u g πT).1)
    (BddL2.const_mul hχb _)) (BddL2.const_mul hZb _)

/-! ## The particular solution frozen before date `0` -/

/-- Cochrane (2023), (20.8), p. 474, under the tracking rule: inflation of the particular
solution with the smoothing frozen before date `0`, `wPi(π_T)_t + χ_{max(t, 0)}`. -/
noncomputable def trackPiPos (σ κ ρ η T u g πT : ℝ) (ν : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  wPi σ κ ρ T u g πT t + trackChi σ κ ρ η T ν (max t 0) ω

/-- Cochrane (2023), (20.10), p. 475, under the tracking rule: output of the particular solution
with the smoothing frozen before date `0`. -/
noncomputable def trackXPos (σ κ ρ η T u g πT : ℝ) (ν : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  wX σ κ ρ T u g πT t + lamf ρ κ σ / κ * trackChi σ κ ρ η T ν (max t 0) ω -
    trackD σ κ ρ η T t * ν t ω / κ

/-- Cochrane (2023), (20.8), p. 474: `trackPiPos = trackPi` on `[0, ∞)`. -/
theorem swtg_trackPiPos_eq (σ κ ρ η T u g πT : ℝ) (ν : ℝ → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    trackPiPos σ κ ρ η T u g πT ν t = trackPi σ κ ρ η T u g πT ν t := by
  funext ω
  simp only [trackPiPos, trackPi, max_eq_left ht]

/-- Cochrane (2023), (20.10), p. 475: `trackXPos = trackX` on `[0, ∞)`. -/
theorem swtg_trackXPos_eq (σ κ ρ η T u g πT : ℝ) (ν : ℝ → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    trackXPos σ κ ρ η T u g πT ν t = trackX σ κ ρ η T u g πT ν t := by
  funext ω
  simp only [trackXPos, trackX, max_eq_left ht]

/-- Cochrane (2023), (20.5)–(20.6), p. 474 (tool): `E_t dZ = D dt` (from date `0`) depends only on
`Z` and `D` at dates `t ≥ 0`. -/
theorem swtg_expDrift_congr {𝓕 : Filtration ℝ mΩ} {Z Z' D D' : ℝ → Ω → ℝ}
    (h : ExpDrift P 𝓕 Z D) (hZ : ∀ t, 0 ≤ t → Z' t = Z t) (hD : ∀ r, 0 ≤ r → D' r = D r) :
    ExpDrift P 𝓕 Z' D' := by
  intro s t hs hst
  have e : (fun ω => Z' t ω - Z' s ω - ∫ r in s..t, D' r ω) =
      fun ω => Z t ω - Z s ω - ∫ r in s..t, D r ω := by
    funext ω
    rw [hZ t (hs.trans hst), hZ s hs]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hst] at hr
    simp only [hD r (hs.trans hr.1)]
  rw [e]
  exact h s t hs hst

/-- **Cochrane (2023), (20.5)–(20.6), p. 474, under the tracking rule: the frozen particular
solution is a tracking equilibrium on any filtration** (`ν` regular, `L¹`-bounded,
`E_t dν = −ην dt`, `η ≥ 0`). -/
theorem swtg_isStochEqmTrack_pos [IsProbabilityMeasure P] {σ ρ κ η : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) (hη : 0 ≤ η) {𝓕 : Filtration ℝ mΩ} (T u g πT : ℝ) {ν : ℝ → Ω → ℝ}
    (hν : Regular 𝓕 ν) (hνb : BddL1 P ν) (hνd : ExpDrift P 𝓕 ν (fun r ω => -(η * ν r ω))) :
    IsStochEqmTrack σ ρ κ P 𝓕 T u g ν (trackXPos σ κ ρ η T u g πT ν)
      (trackPiPos σ κ ρ η T u g πT ν) := by
  obtain ⟨h1, h2⟩ := isStochEqmTrack_trackPi (P := P) (ρ := ρ) hσ hκ hη T u g πT hν hνb hνd
  refine ⟨swtg_expDrift_congr h1 (fun t ht => swtg_trackXPos_eq σ κ ρ η T u g πT ν ht)
    (fun r hr => ?_), swtg_expDrift_congr h2 (fun t ht => swtg_trackPiPos_eq σ κ ρ η T u g πT ν ht)
    (fun r hr => ?_)⟩
  · funext ω
    simp only [swtg_trackPiPos_eq σ κ ρ η T u g πT ν hr]
  · funext ω
    simp only [swtg_trackPiPos_eq σ κ ρ η T u g πT ν hr, swtg_trackXPos_eq σ κ ρ η T u g πT ν hr]

/-- **Cochrane (2023), §20.2.2, p. 474, under the tracking rule: the frozen particular solution
is regular for every filtration** for which the shock is, and `L¹`-bounded when the shock is. -/
theorem swtg_regular_pos [IsProbabilityMeasure P] {σ ρ κ η : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hη : 0 ≤ η) {𝓕 : Filtration ℝ mΩ} (T u g πT : ℝ) {ν : ℝ → Ω → ℝ} (hν : Regular 𝓕 ν)
    (hνb : BddL1 P ν) :
    Regular 𝓕 (trackPiPos σ κ ρ η T u g πT ν) ∧ Regular 𝓕 (trackXPos σ κ ρ η T u g πT ν) ∧
      BddL1 P (trackPiPos σ κ ρ η T u g πT ν) ∧ BddL1 P (trackXPos σ κ ρ η T u g πT ν) := by
  have hZ : Regular 𝓕 (fun t ω => trackD σ κ ρ η T t * ν t ω) :=
    ⟨fun ω => (continuous_trackD σ κ ρ η T).mul (hν.1 ω), fun t =>
      stronglyMeasurable_const.mul (hν.2 t)⟩
  have hχ : Regular 𝓕 (fun t => trackChi σ κ ρ η T ν (max t 0)) :=
    swtg_regular_chiProc_pos hZ (lamb ρ κ σ)
  have hνm : ∀ t, Measurable (ν t) := fun t => ((hν.2 t).mono (𝓕.le t)).measurable
  obtain ⟨b1, b2⟩ := swtg_bddL1_trackPi (P := P) (ρ := ρ) hσ hκ hη T u g πT hν.1 hνm hνb
  have eX : trackXPos σ κ ρ η T u g πT ν = fun t ω => (wX σ κ ρ T u g πT t +
      lamf ρ κ σ / κ * trackChi σ κ ρ η T ν (max t 0) ω) +
        (-1 / κ) * (trackD σ κ ρ η T t * ν t ω) := by
    funext t ω
    simp only [trackXPos]
    ring
  refine ⟨Regular.add (regular_det _ (wPi_continuous σ κ ρ T u g πT hκ hσ)) hχ, ?_,
    swtg_bddL1_congr b1 fun t ht => swtg_trackPiPos_eq σ κ ρ η T u g πT ν ht,
    swtg_bddL1_congr b2 fun t ht => swtg_trackXPos_eq σ κ ρ η T u g πT ν ht⟩
  rw [eX]
  exact Regular.add (Regular.add (regular_det _ (wX_continuous σ κ ρ T u g πT hκ hσ))
    (Regular.const_mul hχ _)) (Regular.const_mul hZ _)

/-! ## The martingale description without a reference equilibrium -/

/-- **Cochrane (2023), §20.2.2, pp. 474–476, under the tracking rule with natural-rate shocks:
every tracking equilibrium is the particular solution plus a martingale, on any filtration.**
Let `𝓕` be any filtration, `σ, κ > 0`, `η ≥ 0`, `ν` regular and `L¹`-bounded with
`E_t dν = −ην dt`, and `π_T ∈ ℝ`. For every regular `L¹`-bounded tracking equilibrium `(x, π)`
with shock `ν` there is a continuous adapted martingale `M` on `[0, ∞)` with `e^{−λ^b t}M_t`
bounded in `L¹` such that, for every `t ≥ 0`, `π_t = trackPi(π_T)_t + e^{−λ^b t}M_t` on every
path and `x_t = trackX(π_T)_t + (λ^f/κ)e^{−λ^b t}M_t` almost surely. No reference equilibrium
and no hypothesis on `𝓕` is needed: the reference is the particular solution itself, frozen
before date `0` (`swtg_isStochEqmTrack_pos`, `swtg_regular_pos`).
Removes the reference equilibrium of `TidyR10StochWerningTrackMart.swtrack_martingale_of_eqm`. -/
theorem swtg_martingale_rep [IsProbabilityMeasure P] {σ ρ κ η : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hη : 0 ≤ η) {𝓕 : Filtration ℝ mΩ} {T u g : ℝ} (πT : ℝ) {ν x π : ℝ → Ω → ℝ}
    (hν : Regular 𝓕 ν) (hνb : BddL1 P ν) (hνd : ExpDrift P 𝓕 ν (fun r ω => -(η * ν r ω)))
    (hx : Regular 𝓕 x) (hxb : BddL1 P x) (hπ : Regular 𝓕 π) (hπb : BddL1 P π)
    (h : IsStochEqmTrack σ ρ κ P 𝓕 T u g ν x π) :
    ∃ M : ℝ → Ω → ℝ, (∀ ω, Continuous fun t => M t ω) ∧
      (∀ t, StronglyMeasurable[𝓕 t] (M t)) ∧
      (∀ s t, 0 ≤ s → s ≤ t → P[M t | 𝓕 s] =ᵐ[P] M s) ∧
      BddL1 P (fun t ω => Real.exp (-(lamb ρ κ σ * t)) * M t ω) ∧
      (∀ t, 0 ≤ t → ∀ ω, π t ω = trackPi σ κ ρ η T u g πT ν t ω +
        Real.exp (-(lamb ρ κ σ * t)) * M t ω) ∧
      ∀ t, 0 ≤ t → x t =ᵐ[P] fun ω => trackX σ κ ρ η T u g πT ν t ω +
        lamf ρ κ σ / κ * (Real.exp (-(lamb ρ κ σ * t)) * M t ω) := by
  obtain ⟨rπ, rx, bπ, bx⟩ := swtg_regular_pos (P := P) (ρ := ρ) hσ hκ hη T u g πT hν hνb
  have href := swtg_isStochEqmTrack_pos (P := P) (ρ := ρ) hσ hκ hη T u g πT hν hνb hνd
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := swtrack_martingale_of_eqm hσ hκ hν.1 hx hxb hπ hπb h rx bx
    rπ bπ href
  refine ⟨_, h1, h2, h3, h4, fun t ht ω => ?_, fun t ht => ?_⟩
  · rw [← swtg_trackPiPos_eq σ κ ρ η T u g πT ν ht]
    exact h5 t ω
  · rw [← swtg_trackXPos_eq σ κ ρ η T u g πT ν ht]
    exact h6 t ht

/-- **Cochrane (2023), §20.2.2, pp. 474–476, under the tracking rule: every martingale gives a
tracking equilibrium, on any filtration.** Under the hypotheses on `𝓕`, `ν` of
`swtg_martingale_rep`, for every continuous adapted martingale `M` on `[0, ∞)` with
`e^{−λ^b t}M_t` bounded in `L¹`, the processes
`(trackXPos(π_T) + (λ^f/κ)e^{−λ^b t}M, trackPiPos(π_T) + e^{−λ^b t}M)` are a regular `L¹`-bounded
tracking equilibrium, equal to `trackX(π_T) + (λ^f/κ)e^{−λ^b t}M`,
`trackPi(π_T) + e^{−λ^b t}M` at every date `t ≥ 0`. -/
theorem swtg_eqm_of_martingale [IsProbabilityMeasure P] {σ ρ κ η : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) (hη : 0 ≤ η) {𝓕 : Filtration ℝ mΩ} (T u g πT : ℝ) {ν M : ℝ → Ω → ℝ}
    (hν : Regular 𝓕 ν) (hνb : BddL1 P ν) (hνd : ExpDrift P 𝓕 ν (fun r ω => -(η * ν r ω)))
    (hMc : ∀ ω, Continuous fun t => M t ω) (hMm : ∀ t, StronglyMeasurable[𝓕 t] (M t))
    (hmart : ∀ s t, 0 ≤ s → s ≤ t → P[M t | 𝓕 s] =ᵐ[P] M s)
    (hζb : BddL1 P (fun t ω => Real.exp (-(lamb ρ κ σ * t)) * M t ω)) :
    IsStochEqmTrack σ ρ κ P 𝓕 T u g ν
        (fun t ω => trackXPos σ κ ρ η T u g πT ν t ω +
          lamf ρ κ σ / κ * (Real.exp (-(lamb ρ κ σ * t)) * M t ω))
        (fun t ω => trackPiPos σ κ ρ η T u g πT ν t ω + Real.exp (-(lamb ρ κ σ * t)) * M t ω) ∧
      Regular 𝓕 (fun t ω => trackXPos σ κ ρ η T u g πT ν t ω +
          lamf ρ κ σ / κ * (Real.exp (-(lamb ρ κ σ * t)) * M t ω)) ∧
      Regular 𝓕 (fun t ω => trackPiPos σ κ ρ η T u g πT ν t ω +
          Real.exp (-(lamb ρ κ σ * t)) * M t ω) ∧
      BddL1 P (fun t ω => trackXPos σ κ ρ η T u g πT ν t ω +
          lamf ρ κ σ / κ * (Real.exp (-(lamb ρ κ σ * t)) * M t ω)) ∧
      BddL1 P (fun t ω => trackPiPos σ κ ρ η T u g πT ν t ω +
          Real.exp (-(lamb ρ κ σ * t)) * M t ω) ∧
      ∀ t, 0 ≤ t → ∀ ω, trackPiPos σ κ ρ η T u g πT ν t ω + Real.exp (-(lamb ρ κ σ * t)) * M t ω
        = trackPi σ κ ρ η T u g πT ν t ω + Real.exp (-(lamb ρ κ σ * t)) * M t ω ∧
        trackXPos σ κ ρ η T u g πT ν t ω +
          lamf ρ κ σ / κ * (Real.exp (-(lamb ρ κ σ * t)) * M t ω) =
        trackX σ κ ρ η T u g πT ν t ω +
          lamf ρ κ σ / κ * (Real.exp (-(lamb ρ κ σ * t)) * M t ω) := by
  obtain ⟨rπ, rx, bπ, bx⟩ := swtg_regular_pos (P := P) (ρ := ρ) hσ hκ hη T u g πT hν hνb
  have href := swtg_isStochEqmTrack_pos (P := P) (ρ := ρ) hσ hκ hη T u g πT hν hνb hνd
  obtain ⟨e1, e2, e3, e4, e5⟩ := swtrack_eqm_of_martingale hσ hκ hν.1 rx bx rπ bπ href hMc hMm
    hmart hζb
  refine ⟨e1, e2, e3, e4, e5, fun t ht ω => ⟨?_, ?_⟩⟩
  · rw [swtg_trackPiPos_eq σ κ ρ η T u g πT ν ht]
  · rw [swtg_trackXPos_eq σ κ ρ η T u g πT ν ht]

/-- **Cochrane (2023), §20.2.2, pp. 474–476, under the tracking rule: the martingale description
with the particular solution at every date.** If moreover `𝓕_0 ≤ 𝓕_t` for `t ≤ 0` (e.g.
`bmFiltrationReal W` and its completion), every regular `L¹`-bounded tracking equilibrium is
`π = trackPi(π_T) + e^{−λ^b t}M` on every path at every date `t ∈ ℝ`, with
`M_t = e^{λ^b t}(π_t − trackPi(π_T)_t)` a continuous adapted martingale on `[0, ∞)` and
`x_t = trackX(π_T)_t + (λ^f/κ)e^{−λ^b t}M_t` a.s. for `t ≥ 0`
(`TidyR10StochWerningTrackMart.swtrack_martingale_of_eqm` with `trackPi` as the reference). -/
theorem swtg_martingale_rep_of_le [IsProbabilityMeasure P] {σ ρ κ η : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) (hη : 0 ≤ η) {𝓕 : Filtration ℝ mΩ} (h0 : ∀ t, t ≤ 0 → 𝓕 0 ≤ 𝓕 t)
    {T u g : ℝ} (πT : ℝ) {ν x π : ℝ → Ω → ℝ}
    (hν : Regular 𝓕 ν) (hνb : BddL1 P ν) (hνd : ExpDrift P 𝓕 ν (fun r ω => -(η * ν r ω)))
    (hx : Regular 𝓕 x) (hxb : BddL1 P x) (hπ : Regular 𝓕 π) (hπb : BddL1 P π)
    (h : IsStochEqmTrack σ ρ κ P 𝓕 T u g ν x π) :
    (∀ ω, Continuous fun t => Real.exp (lamb ρ κ σ * t) *
        (π t ω - trackPi σ κ ρ η T u g πT ν t ω)) ∧
      (∀ t, StronglyMeasurable[𝓕 t] fun ω => Real.exp (lamb ρ κ σ * t) *
        (π t ω - trackPi σ κ ρ η T u g πT ν t ω)) ∧
      (∀ s t, 0 ≤ s → s ≤ t →
        P[fun ω => Real.exp (lamb ρ κ σ * t) * (π t ω - trackPi σ κ ρ η T u g πT ν t ω) | 𝓕 s]
          =ᵐ[P] fun ω => Real.exp (lamb ρ κ σ * s) * (π s ω - trackPi σ κ ρ η T u g πT ν s ω)) ∧
      (∀ t ω, π t ω = trackPi σ κ ρ η T u g πT ν t ω + Real.exp (-(lamb ρ κ σ * t)) *
        (Real.exp (lamb ρ κ σ * t) * (π t ω - trackPi σ κ ρ η T u g πT ν t ω))) ∧
      ∀ t, 0 ≤ t → x t =ᵐ[P] fun ω => trackX σ κ ρ η T u g πT ν t ω + lamf ρ κ σ / κ *
        (Real.exp (-(lamb ρ κ σ * t)) *
          (Real.exp (lamb ρ κ σ * t) * (π t ω - trackPi σ κ ρ η T u g πT ν t ω))) := by
  obtain ⟨rπ, rx⟩ := swtg_regular_trackPi (ρ := ρ) (η := η) hσ hκ h0 T u g πT hν
  have hνm : ∀ t, Measurable (ν t) := fun t => ((hν.2 t).mono (𝓕.le t)).measurable
  obtain ⟨bπ, bx⟩ := swtg_bddL1_trackPi (P := P) (ρ := ρ) hσ hκ hη T u g πT hν.1 hνm hνb
  have href := isStochEqmTrack_trackPi (P := P) (ρ := ρ) hσ hκ hη T u g πT hν hνb hνd
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := swtrack_martingale_of_eqm hσ hκ hν.1 hx hxb hπ hπb h rx bx
    rπ bπ href
  exact ⟨h1, h2, h3, h5, h6⟩

/-! ## Non-vacuity -/

open Cochrane.ZeroBound.TidyR7OrnsteinUhlenbeck
open Cochrane.ZeroBound.TidyR7BrownianExist Cochrane.ZeroBound.TidyR7BrownianSchauder

/-- **Cochrane (2023), §20.2.2, pp. 474–475 (non-vacuity): the particular solution on the
completed filtration.** On bmPath at the book's calibration (`ρ = 0.05`, `σ = κ = 1`, `T = 5`,
`u = −2%`, `g = 0`) with the OU natural-rate shock `η = 1/2`, `s_ν = 1/100` and the completed
natural filtration `𝓖 = augment P (bmFiltrationReal bmPath)` (which is not `bmFiltrationReal`
itself): `𝓖_0 ≤ 𝓖_t` for `t ≤ 0`, the shock is regular for `𝓖`, `L²`-bounded with
`E_t dν = −ην dt`, and `trackPi(0)`, `trackX(0)` are a regular, mean-square bounded tracking
equilibrium for `𝓖`, so `swtg_martingale_rep_of_le` applies on `𝓖`. -/
theorem bmPath_swtg_track :
    (∀ t, t ≤ 0 → augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath) 0 ≤
      augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath) t) ∧
    Regular (augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath))
      (ouProc (1 / 2) 0 0 (1 / 100) bmPath) ∧
    BddL2 gaussSeq (ouProc (1 / 2) 0 0 (1 / 100) bmPath) ∧
    ExpDrift gaussSeq (augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath))
      (ouProc (1 / 2) 0 0 (1 / 100) bmPath)
      (fun r ω => -(1 / 2 * ouProc (1 / 2) 0 0 (1 / 100) bmPath r ω)) ∧
    IsStochEqmTrack 1 (1 / 20) 1 gaussSeq (augment gaussSeq
        (bmFiltrationReal bmPath measurable_bmPath)) 5 (-2 / 100) 0
      (ouProc (1 / 2) 0 0 (1 / 100) bmPath)
      (trackX 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0 (ouProc (1 / 2) 0 0 (1 / 100) bmPath))
      (trackPi 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0 (ouProc (1 / 2) 0 0 (1 / 100) bmPath)) ∧
    Regular (augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath))
      (trackPi 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0 (ouProc (1 / 2) 0 0 (1 / 100) bmPath)) ∧
    Regular (augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath))
      (trackX 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0 (ouProc (1 / 2) 0 0 (1 / 100) bmPath)) ∧
    BddL2 gaussSeq
      (trackPi 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0 (ouProc (1 / 2) 0 0 (1 / 100) bmPath)) ∧
    BddL2 gaussSeq
      (trackX 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0 (ouProc (1 / 2) 0 0 (1 / 100) bmPath)) := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have hη : (0 : ℝ) < 1 / 2 := by norm_num
  have hν := regular_ouProc measurable_bmPath continuous_bmPath (1 / 2) 0 0 (1 / 100)
  have hν2 := bddL2_ou hB measurable_bmPath continuous_bmPath bmPath_zero hη (1 / 100)
  have hνd := expDrift_ou hB measurable_bmPath continuous_bmPath (1 / 2) (1 / 100)
  have h0 : ∀ t, t ≤ 0 → augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath) 0 ≤
      augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath) t :=
    swtg_augment_le (swtg_bmFiltrationReal_le measurable_bmPath)
  have hνG := swinnov_regular_augment (P := gaussSeq) hν
  have hνdG := swinnov_expDrift_augment hνd
  have hνm : ∀ t, Measurable (ouProc (1 / 2) 0 0 (1 / 100) bmPath t) := fun t =>
    ((hν.2 t).mono ((bmFiltrationReal bmPath measurable_bmPath).le t)).measurable
  obtain ⟨rπ, rx⟩ := swtg_regular_trackPi (ρ := 1 / 20) (η := 1 / 2) one_pos one_pos h0 5
    (-2 / 100) 0 0 hνG
  obtain ⟨bπ, bx⟩ := swtg_bddL2_trackPi (P := gaussSeq) (ρ := 1 / 20) one_pos one_pos hη.le 5
    (-2 / 100) 0 0 hν.1 hνm hν2
  exact ⟨h0, hνG, hν2, hνdG, isStochEqmTrack_trackPi (P := gaussSeq) one_pos one_pos hη.le 5
    (-2 / 100) 0 0 hνG hν2.bddL1 hνdG, rπ, rx, bπ, bx⟩

end Cochrane.ZeroBound.TidyR11StochWerningTrackGeneral
