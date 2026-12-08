/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Generality.TidyR12SDEVersion
import Generality.TidyR9MartingaleDrift
import Generality.TidyR9PositiveDiscount

/-!
# The converse along whole paths through adapted continuous versions

Cochrane (2023), *The Fiscal Theory of the Price Level*, Online Appendix A1.5, p. 566 (the basic
pricing relation `E_t[d(Λ_tW_t)] = 0`, written on the coefficients as
`E_t[dΛ/Λ + dW/W + dΛdW/(ΛW)] = 0`), and Chapter 3, §3.6, (3.35), p. 74.
`TidyR9MartingaleDrift.drift_pathwise_zero_of_martingale` showed: if `ΛW` is a martingale and
`Λ`, `W` have a.s. continuous paths, then a.s. the coefficient identity
`Λ a_W + W a_Λ + σ_Λσ_W = 0` holds at EVERY date. An Itô process is specified at each date only
up to a null set, so path continuity was an extra hypothesis.

## Main results

* `exists_adapted_continuous_itoProcessMS`: every Itô process with mean-square continuous
  coefficients on `[s, t]` (in particular every Itô process with bounded coefficients) has an
  ADAPTED version with a.s. continuous paths (B3's
  `TidyR10DoobVersion.exists_adapted_continuous_version` with the continuous modifications
  `TidyR12SDEVersion.exists_continuous_modification_dtInt` and
  `TidyR10DoobMSVersion.exists_continuous_modification_ms`).
* `itoProcess_of_version`: an adapted version of an Itô process is an Itô process with the same
  coefficients.
* **`drift_pathwise_zero_of_martingale_version`**: if `ΛW` is a martingale on `[s, t]`, then `Λ`
  and `W` have adapted a.s.-continuous versions `Λ̃`, `W̃` (Itô processes with the same
  coefficients, `Λ̃W̃` again a martingale) and a.s. `Λ̃ a_W + W̃ a_Λ + σ_Λσ_W = 0` at every date of
  `[s, t]`. No path hypothesis is left; `pw_drift_pathwise_version` is the instance on economy W⁺.
* **`pathwise_fails_without_version`** (the version cannot be dropped): on `bmPath`, the
  modification `Λ'_u = e^{−u} + 1{u = τ}`, `τ = 3/2 + arctan(B_1)/π ∈ (1, 2)`, of `Λ = e^{−u}`
  is an Itô process with the coefficients of `Λ`, `Λ'W` (`W = e^u`) is a martingale on `[0, 2]`,
  and yet for EVERY `ω` the identity fails at the date `τ(ω)`.
-/

namespace Cochrane.Generality.TidyR10DriftVersion

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.Generality.TidyR7StieltjesSums Cochrane.Generality.TidyR7BrownianTools
  Cochrane.Generality.TidyR7BrownianQV Cochrane.Generality.TidyR7ItoL2
  Cochrane.Generality.TidyR7ItoSums Cochrane.Generality.TidyR7ItoIntegral
  Cochrane.Generality.TidyR7ItoUnbounded Cochrane.Generality.TidyR7ItoProducts
  Cochrane.Generality.TidyR7ItoProcess Cochrane.Generality.TidyR7BrownianExist
  Cochrane.Generality.TidyR7BrownianSchauder Cochrane.Generality.TidyR7ItoDiscountFactor
  Cochrane.Generality.TidyR7ItoDiscountFactorCex Cochrane.Generality.TidyR9MartingaleDrift
  Cochrane.Generality.TidyR9PositiveDiscount Cochrane.Generality.TidyR10DoobVersion
  Cochrane.Generality.TidyR10DoobMSVersion Cochrane.Generality.TidyR12SDEProcess
  Cochrane.Generality.TidyR12SDEVersion
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ mΩ}
  {W : ℝ≥0 → Ω → ℝ} {s t : ℝ}

/-! ## Adapted continuous versions of Itô processes -/

/-- **Cochrane (2023), A1.5, p. 566, and A1 §1.6, pp. 567–568: an Itô process with mean-square
continuous coefficients has an adapted continuous version.** For `W` with a.s. continuous paths,
`0 ≤ s < t` and `X` an `ItoProcessMS` on `[s, t]`, there is `Z` with `Z_u` `𝓕_u`-strongly
measurable and `Z_u = X_u` a.s. for every `u ∈ [s, t]`, and a.s. every path `u ↦ Z_u` continuous
on `ℝ` (the stopped process `X_{u∧t} − X_s` has the continuous modification
`D_{u∧t} + I_{u∧t}` built from those of `∫a` and `∫H dW`; then
`TidyR10DoobVersion.exists_adapted_continuous_version`). -/
theorem exists_adapted_continuous_itoProcessMS (hB : IsPreBrownianReal W P)
    (hW : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration P W 𝓕)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω) (hs : 0 ≤ s) (hst : s < t)
    {X a H : ℝ → Ω → ℝ} (hX : ItoProcessMS P 𝓕 W X a H s t) :
    ∃ Z : ℝ → Ω → ℝ, (∀ u ∈ Set.Icc s t, StronglyMeasurable[𝓕 u] (Z u)) ∧
      (∀ u ∈ Set.Icc s t, Z u =ᵐ[P] X u) ∧ ∀ᵐ ω ∂P, Continuous fun u => Z u ω := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨D, hD, hDc⟩ := exists_continuous_modification_dtInt hs hst hX.drift
  obtain ⟨I, hI, hIc⟩ := exists_continuous_modification_ms hB hW h𝓕 hcont hs hst hX.diff
  have hξ : StronglyMeasurable[𝓕 s] (X s) := hX.adapted s ⟨le_rfl, hst.le⟩
  have hXc : ∀ u ∈ Set.Icc s t, (fun ω => X s ω + D u ω + I u ω) =ᵐ[P] X u := fun u hu => by
    filter_upwards [hD u hu, hI u hu, hX.eq u hu] with ω h1 h2 h3
    rw [h3, h1, h2]
  have hmin : ∀ u, s ≤ u → min u t ∈ Set.Icc s t := fun u hu =>
    ⟨le_min hu hst.le, min_le_right _ _⟩
  set Y : ℝ → Ω → ℝ := fun u => if s < u then fun ω => X (min u t) ω - X s ω else 0 with hYdef
  have hYa : ∀ u, StronglyMeasurable[𝓕 u] (Y u) := by
    intro u
    by_cases h : s < u
    · simp only [hYdef, h, ↓reduceIte]
      exact ((hX.adapted (min u t) (hmin u h.le)).mono (𝓕.mono (min_le_left _ _))).sub
        (hξ.mono (𝓕.mono h.le))
    · simp only [hYdef, h, ↓reduceIte]
      exact stronglyMeasurable_zero
  have hYs : ∀ ω, Y s ω = 0 := fun ω => by simp [hYdef]
  have hmod : ∀ N : ℕ, ∃ Z : ℝ → Ω → ℝ, (∀ u ∈ Set.Icc s (s + N), Z u =ᵐ[P] Y u) ∧
      ∀ᵐ ω ∂P, ContinuousOn (fun u => Z u ω) (Set.Icc s (s + N)) := by
    intro N
    refine ⟨fun u ω => D (min u t) ω + I (min u t) ω, fun u hu => ?_, ?_⟩
    · rcases hu.1.lt_or_eq with h | h
      · filter_upwards [hXc _ (hmin u hu.1)] with ω h1
        simp only [hYdef, h, ↓reduceIte]
        rw [← h1]
        ring
      · filter_upwards [hXc _ (hmin s le_rfl)] with ω h1
        rw [← h, hYs]
        rw [min_eq_left hst.le] at h1 ⊢
        linarith
    · filter_upwards [hDc, hIc] with ω h1 h2
      exact (h1.comp (continuous_id.min continuous_const).continuousOn fun u hu =>
        hmin u hu.1).add (h2.comp (continuous_id.min continuous_const).continuousOn fun u hu =>
        hmin u hu.1)
  obtain ⟨Z, hZa, hZY, hZ0, hZc⟩ := exists_adapted_continuous_version (P := P) hYa hYs hmod
  refine ⟨fun u ω => X s ω + Z u ω, fun u hu => (hξ.mono (𝓕.mono hu.1)).add (hZa u),
    fun u hu => ?_, ?_⟩
  · rcases hu.1.lt_or_eq with h | h
    · filter_upwards [hZY u hu.1] with ω h1
      simp only [h1, hYdef, h, ↓reduceIte, min_eq_left hu.2]
      ring
    · refine ae_of_all _ fun ω => ?_
      simp only [← h, hZ0 s le_rfl, add_zero]
  · filter_upwards [hZc] with ω h
    exact continuous_const.add h

/-- Cochrane (2023), A1.5, p. 566: **an adapted version of an Itô process is an Itô process with
the same coefficients** on `[s, t]`, `s ≤ t`. -/
theorem itoProcess_of_version {X Z a H : ℝ → Ω → ℝ} {Ca CH : ℝ}
    (hX : ItoProcess P 𝓕 W X a H s t Ca CH) (hst : s ≤ t)
    (hZa : ∀ u ∈ Set.Icc s t, StronglyMeasurable[𝓕 u] (Z u))
    (hZ : ∀ u ∈ Set.Icc s t, Z u =ᵐ[P] X u) : ItoProcess P 𝓕 W Z a H s t Ca CH where
  adapted := hZa
  init := hX.init.ae_eq (hZ s ⟨le_rfl, hst⟩).symm
  drift := hX.drift
  diff := hX.diff
  eq u hu := by
    filter_upwards [hZ u hu, hZ s ⟨le_rfl, hst⟩, hX.eq u hu] with ω h1 h2 h3
    rw [h1, h2, h3]

variable {Λ R aΛ σΛ aR σR : ℝ → Ω → ℝ} {CΛ CΛσ CR CRσ : ℝ}

/-- **Cochrane (2023), A1.5, p. 566: the converse, at every date along almost every path, with
no path hypothesis.** Let `Λ` and the cumulative return `W` (here `R`) be Itô processes with
bounded coefficients on `[s, t]`, `0 ≤ s < t`, driven by a Brownian motion with a.s. continuous
paths, and let `ΛR` be a martingale on `[s, t]`. Then there are versions `Λ̃`, `R̃` (adapted,
`Λ̃_u = Λ_u`, `R̃_u = R_u` a.s. for every `u ∈ [s, t]`, a.s. continuous paths; Itô processes with
the coefficients of `Λ`, `R`) such that a.s., for EVERY `u ∈ [s, t]`,
`Λ̃_u a_R(u) + R̃_u a_Λ(u) + σ_Λ(u)σ_R(u) = 0`.
Removes the continuity hypotheses of `TidyR9MartingaleDrift.drift_pathwise_zero_of_martingale`;
`pathwise_fails_without_version` shows the versions are needed. -/
theorem drift_pathwise_zero_of_martingale_version (hB : IsPreBrownianReal W P)
    (hW : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration P W 𝓕)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω) (hs : 0 ≤ s) (hst : s < t)
    (hΛ : ItoProcess P 𝓕 W Λ aΛ σΛ s t CΛ CΛσ) (hR : ItoProcess P 𝓕 W R aR σR s t CR CRσ)
    (hmart : ∀ r u, s ≤ r → r < u → u ≤ t →
      P[fun ω => Λ u ω * R u ω | 𝓕 r] =ᵐ[P] fun ω => Λ r ω * R r ω) :
    ∃ Λ' R' : ℝ → Ω → ℝ, (∀ u ∈ Set.Icc s t, Λ' u =ᵐ[P] Λ u ∧ R' u =ᵐ[P] R u) ∧
      (∀ᵐ ω ∂P, Continuous (fun u => Λ' u ω) ∧ Continuous (fun u => R' u ω)) ∧
      ItoProcess P 𝓕 W Λ' aΛ σΛ s t CΛ CΛσ ∧ ItoProcess P 𝓕 W R' aR σR s t CR CRσ ∧
      ∀ᵐ ω ∂P, ∀ u ∈ Set.Icc s t,
        Λ' u ω * aR u ω + R' u ω * aΛ u ω + σΛ u ω * σR u ω = 0 := by
  obtain ⟨Λ', hΛa, hΛv, hΛc⟩ :=
    exists_adapted_continuous_itoProcessMS hB hW h𝓕 hcont hs hst (ItoProcess.toItoProcessMS hΛ hB)
  obtain ⟨R', hRa, hRv, hRc⟩ :=
    exists_adapted_continuous_itoProcessMS hB hW h𝓕 hcont hs hst (ItoProcess.toItoProcessMS hR hB)
  have hΛ' := itoProcess_of_version hΛ hst.le hΛa hΛv
  have hR' := itoProcess_of_version hR hst.le hRa hRv
  have hmart' : ∀ r u, s ≤ r → r < u → u ≤ t →
      P[fun ω => Λ' u ω * R' u ω | 𝓕 r] =ᵐ[P] fun ω => Λ' r ω * R' r ω := by
    intro r u hsr hru hut
    have hu : u ∈ Set.Icc s t := ⟨hsr.trans hru.le, hut⟩
    have hr : r ∈ Set.Icc s t := ⟨hsr, hru.le.trans hut⟩
    have e1 : (fun ω => Λ' u ω * R' u ω) =ᵐ[P] fun ω => Λ u ω * R u ω := by
      filter_upwards [hΛv u hu, hRv u hu] with ω h1 h2
      rw [h1, h2]
    filter_upwards [condExp_congr_ae (m := 𝓕 r) e1, hmart r u hsr hru hut, hΛv r hr,
      hRv r hr] with ω h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  refine ⟨Λ', R', fun u hu => ⟨hΛv u hu, hRv u hu⟩, ?_, hΛ', hR', ?_⟩
  · filter_upwards [hΛc, hRc] with ω h1 h2
    exact ⟨h1, h2⟩
  · exact drift_pathwise_zero_of_martingale hB hW h𝓕 hs hst hΛ' hR'
      (by filter_upwards [hΛc] with ω h; exact h.continuousOn)
      (by filter_upwards [hRc] with ω h; exact h.continuousOn) hmart'

/-- **Cochrane (2023), A1.5, p. 566 (non-vacuity, economy W⁺ of
`TidyR9PositiveDiscount`):** on the constructed Brownian motion and `[0, t]`, `t > 0`,
`Λ = 2 + sin B`, `W = 1/Λ` have adapted a.s.-continuous versions along which a.s. the coefficient
identity `Λ̃ a_W + W̃ a_Λ + σ_Λσ_W = 0` holds at every date (from the martingale property of
`ΛW` alone, `drift_pathwise_zero_of_martingale_version`). -/
theorem pw_drift_pathwise_version {t : ℝ} (ht : 0 < t) :
    ∃ Λ' R' : ℝ → (ℕ → ℝ) → ℝ, (∀ u ∈ Set.Icc 0 t, Λ' u =ᵐ[gaussSeq] pwΛ u ∧
        R' u =ᵐ[gaussSeq] pwR u) ∧
      (∀ᵐ ω ∂gaussSeq, Continuous (fun u => Λ' u ω) ∧ Continuous (fun u => R' u ω)) ∧
      ∀ᵐ ω ∂gaussSeq, ∀ u ∈ Set.Icc 0 t,
        Λ' u ω * pwaR u ω + R' u ω * pwaΛ u ω + pwσΛ u ω * pwσR u ω = 0 := by
  have hBM := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hBM measurable_bmPath
  have hm := pwModel le_rfl ht.le
  obtain ⟨Λ', R', h1, h2, -, -, h5⟩ := drift_pathwise_zero_of_martingale_version hBM
    measurable_bmPath h𝓕 (ae_of_all _ continuous_bmPath) le_rfl ht hm.lam_ito hm.val_ito
    fun r u hr hru hu => hm.martingale_W hBM measurable_bmPath h𝓕 le_rfl hr hru.le hu
  exact ⟨Λ', R', h1, h2, h5⟩

/-! ## The version cannot be dropped -/

/-- Cochrane (2023), A1.5, p. 566 (counterexample): the random date
`τ = 3/2 + arctan(B_1)/π ∈ (1, 2)`. -/
noncomputable def cexTau (ω : ℕ → ℝ) : ℝ := 3 / 2 + Real.arctan (bmReal bmPath 1 ω) / Real.pi

/-- Cochrane (2023), A1.5, p. 566 (counterexample): `1 < τ < 2`. -/
theorem cexTau_mem (ω : ℕ → ℝ) : 1 < cexTau ω ∧ cexTau ω < 2 := by
  have h1 := Real.neg_pi_div_two_lt_arctan (bmReal bmPath 1 ω)
  have h2 := Real.arctan_lt_pi_div_two (bmReal bmPath 1 ω)
  have hp := Real.pi_pos
  constructor
  · have : -(1 / 2) < Real.arctan (bmReal bmPath 1 ω) / Real.pi := by
      rw [lt_div_iff₀ hp]; linarith
    simp only [cexTau]; linarith
  · have : Real.arctan (bmReal bmPath 1 ω) / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ hp]; linarith
    simp only [cexTau]; linarith

/-- Cochrane (2023), A1.5, p. 566 (counterexample): the modification
`Λ'_u = e^{−u} + 1{u = τ}` of the deterministic discount factor `e^{−u}`. -/
noncomputable def cexΛ (u : ℝ) (ω : ℕ → ℝ) : ℝ :=
  Real.exp (-u) + if u = cexTau ω then 1 else 0

/-- Cochrane (2023), A1.5, p. 566 (counterexample): **`Λ'_u = e^{−u}` a.s. for every date `u`**
(`{τ = u} ⊆ {B_1 = tan(π(u − 3/2))}`, null since `B_1 ~ N(0, 1)` has no atoms). -/
theorem cexΛ_ae (u : ℝ) : cexΛ u =ᵐ[gaussSeq] fun _ => Real.exp (-u) := by
  have hlaw := isPreBrownianReal_bmPath.hasLaw_eval 1
  set c := Real.tan (Real.pi * (u - 3 / 2)) with hc
  have hnull : gaussSeq (bmPath 1 ⁻¹' {c}) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton c),
      hlaw.map_eq]
    exact measure_singleton c
  have hsub : {ω | u = cexTau ω} ⊆ bmPath 1 ⁻¹' {c} := by
    intro ω hω
    have hω' : u = cexTau ω := hω
    have hB : bmReal bmPath 1 ω = bmPath 1 ω := by simp [bmReal]
    have ha : Real.arctan (bmReal bmPath 1 ω) = Real.pi * (u - 3 / 2) := by
      rw [hω', cexTau]
      field_simp
      ring
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hc]
    rw [← ha, Real.tan_arctan, hB]
  have h0 : gaussSeq {ω | u = cexTau ω} = 0 := measure_mono_null hsub hnull
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
  have hne : ¬ u = cexTau ω := hω
  simp only [cexΛ, hne, ↓reduceIte, add_zero]

/-- Cochrane (2023), A1.5, p. 566 (counterexample): `Λ'_u` is `𝓕_u`-measurable (for `u < 1` it
is `e^{−u}`; for `u ≥ 1` the event `{τ = u}` is `𝓕_1`-measurable). -/
theorem cexΛ_adapted (u : ℝ) : StronglyMeasurable[bmF u] (cexΛ u) := by
  have h𝓕 := bmFiltrationReal_isBM isPreBrownianReal_bmPath measurable_bmPath
  by_cases hu : u < 1
  · have e : cexΛ u = fun _ => Real.exp (-u) := funext fun ω => by
      have : ¬ u = cexTau ω := by linarith [(cexTau_mem ω).1]
      simp only [cexΛ, this, ↓reduceIte, add_zero]
    rw [e]
    exact stronglyMeasurable_const
  · push Not at hu
    have hB1 : Measurable[bmF 1] (bmReal bmPath 1) := (h𝓕.adapted 1).measurable
    have hτ : Measurable[bmF 1] cexTau :=
      measurable_const.add ((Real.continuous_arctan.measurable.comp hB1).div_const _)
    have hS : MeasurableSet[bmF 1] {ω | u = cexTau ω} :=
      measurableSet_eq_fun (m := bmF 1) measurable_const hτ
    have hi : StronglyMeasurable[bmF 1] fun ω => if u = cexTau ω then (1 : ℝ) else 0 :=
      StronglyMeasurable.ite hS stronglyMeasurable_const stronglyMeasurable_const
    exact (stronglyMeasurable_const.add hi).mono (bmF.mono hu)

/-- Cochrane (2023), A1.5, p. 566 (counterexample): `e^{−u}` is an Itô process on `[0, 2]` with
drift `−e^{−u}` and no diffusion (`TidyR7ItoDiscountFactorCex.itoProcess_det`). -/
theorem cex_exp_neg_ito : ItoProcess gaussSeq bmF bmPath (fun u _ => Real.exp (-u))
    (fun u _ => -Real.exp (-u)) (fun _ _ => 0) 0 2 1 0 := by
  have hBM := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hBM measurable_bmPath
  refine itoProcess_det hBM measurable_bmPath h𝓕 le_rfl (f := fun u => Real.exp (-u))
    (g := fun u => -Real.exp (-u)) (by fun_prop) (fun u hu => ?_) (fun u _ => ?_)
  · rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith [hu.1])
  · exact ftc_split (fun τ => ((hasDerivAt_neg τ).exp).congr_deriv (by ring))
      (by fun_prop) 0 u

/-- Cochrane (2023), A1.5, p. 566 (counterexample): `W = e^u` is an Itô process on `[0, 2]`
with drift `e^u` and no diffusion. -/
theorem cex_exp_ito : ItoProcess gaussSeq bmF bmPath (fun u _ => Real.exp u)
    (fun u _ => Real.exp u) (fun _ _ => 0) 0 2 (Real.exp 2) 0 := by
  have hBM := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hBM measurable_bmPath
  refine itoProcess_det hBM measurable_bmPath h𝓕 le_rfl (f := fun u => Real.exp u)
    (g := fun u => Real.exp u) (by fun_prop) (fun u hu => ?_) (fun u _ => ?_)
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 hu.2
  · exact ftc_split (fun τ => Real.hasDerivAt_exp τ) Real.continuous_exp 0 u

/-- **Cochrane (2023), A1.5, p. 566 (counterexample): without the continuous version the
converse along whole paths FAILS.** On the constructed Brownian motion and `[0, 2]`:
`Λ'_u = e^{−u} + 1{u = τ}` is an Itô process with drift `−e^{−u}` and no diffusion,
`W = e^u` one with drift `e^u`, and `Λ'W` is a martingale on `[0, 2]` (every hypothesis of
`TidyR9MartingaleDrift.drift_pathwise_zero_of_martingale` except continuity of the paths of
`Λ'`); yet for EVERY `ω` the coefficient identity `Λ' a_W + W a_Λ + σ_Λσ_W = 0` fails at the date
`τ(ω) ∈ (1, 2)` (there it equals `e^τ`), so it does not hold a.s. at every date. -/
theorem pathwise_fails_without_version :
    ItoProcess gaussSeq bmF bmPath cexΛ (fun u _ => -Real.exp (-u)) (fun _ _ => 0) 0 2 1 0 ∧
    ItoProcess gaussSeq bmF bmPath (fun u _ => Real.exp u) (fun u _ => Real.exp u)
      (fun _ _ => 0) 0 2 (Real.exp 2) 0 ∧
    (∀ r u, 0 ≤ r → r < u → u ≤ 2 →
      gaussSeq[fun ω => cexΛ u ω * Real.exp u | bmF r] =ᵐ[gaussSeq]
        fun ω => cexΛ r ω * Real.exp r) ∧
    (∀ ω, ∃ u ∈ Set.Icc (0 : ℝ) 2,
      cexΛ u ω * Real.exp u + Real.exp u * -Real.exp (-u) + 0 * 0 ≠ 0) ∧
    ¬ (∀ᵐ ω ∂gaussSeq, ∀ u ∈ Set.Icc (0 : ℝ) 2,
      cexΛ u ω * Real.exp u + Real.exp u * -Real.exp (-u) + 0 * 0 = 0) := by
  have := isProb
  have hΛ : ItoProcess gaussSeq bmF bmPath cexΛ (fun u _ => -Real.exp (-u)) (fun _ _ => 0) 0 2
      1 0 := itoProcess_of_version cex_exp_neg_ito zero_le_two (fun u _ => cexΛ_adapted u)
    fun u _ => cexΛ_ae u
  have hone : ∀ u, (fun ω => cexΛ u ω * Real.exp u) =ᵐ[gaussSeq] fun _ => (1 : ℝ) := fun u => by
    filter_upwards [cexΛ_ae u] with ω h
    rw [h, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hfail : ∀ ω, ∃ u ∈ Set.Icc (0 : ℝ) 2,
      cexΛ u ω * Real.exp u + Real.exp u * -Real.exp (-u) + 0 * 0 ≠ 0 := by
    intro ω
    obtain ⟨h1, h2⟩ := cexTau_mem ω
    refine ⟨cexTau ω, ⟨by linarith, h2.le⟩, ?_⟩
    have e : cexΛ (cexTau ω) ω * Real.exp (cexTau ω)
        + Real.exp (cexTau ω) * -Real.exp (-cexTau ω) + 0 * 0 = Real.exp (cexTau ω) := by
      simp only [cexΛ, ↓reduceIte]
      ring
    rw [e]
    exact (Real.exp_pos _).ne'
  refine ⟨hΛ, cex_exp_ito, fun r u _ _ _ => ?_, hfail, fun h => ?_⟩
  · filter_upwards [condExp_congr_ae (m := bmF r) (hone u), hone r] with ω h1 h2
    rw [h1, h2, condExp_const (bmF.le r)]
  · obtain ⟨ω, hω⟩ := h.exists
    obtain ⟨u, hu, hne⟩ := hfail ω
    exact hne (hω u hu)

end Cochrane.Generality.TidyR10DriftVersion
