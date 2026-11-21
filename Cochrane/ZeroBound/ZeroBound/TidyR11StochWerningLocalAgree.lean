/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR11StochWerningLocalRep

/-!
# The localised integral extends the square-integrable one

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, pp. 474–476
("multiple forward-stable equilibrium inflation paths, indexed by the free constant `C`",
p. 475). The localised Itô integral `swlLocInt` of TidyR11StochWerningLocalRep, which writes
the `L¹` martingales indexing the equilibria as `c + ∫ H dW`, agrees with the integral
`TidyR13MRepIntegral.mrepInt` of TidyR9StochWerningInnovations on the extended class: an
integrand `H` in the class on every `[0, T]` is localised by the deterministic times `σ_n = n`
and `swlLocInt H σ t = mrepInt H 0 t` a.s.

## Main results

* `swlagree_cut_class`: cutting a class integrand at a deterministic time `n ≥ 0` keeps it in
  the class on every `[0, T]` (`TidyR13MRepCutoff.mrep_cut` on the approximations and closedness
  of the class, `TidyR13MRepIntegral.mrep_of_L2Tendsto`).
* **`swlagree_det`**: `σ_n = n` localises `H`, and `∫_0^t H dW` (localised) `= mrepInt H 0 t`
  a.s. for every `t ≥ 0`.
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningLocalAgree

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR7ItoL2 Cochrane.ZeroBound.TidyR10DoobAugment
  Cochrane.ZeroBound.TidyR13MRepIntegral Cochrane.ZeroBound.TidyR13MRepCutoff
  Cochrane.ZeroBound.TidyR13MRepMonetarism Cochrane.ZeroBound.TidyR9StochWerningMRepVersion
  Cochrane.ZeroBound.TidyR11StochWerningLocalIsom Cochrane.ZeroBound.TidyR11StochWerningLocalRep
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-- Cochrane (2023), §20.2.2, p. 475 (tool): a class integrand cut at a deterministic time
`n ≥ 0` stays in the extended class on every `[0, T]`. -/
theorem swlagree_cut_class (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {H : ℝ → Ω → ℝ} (hH : ∀ T, MRepIntegrand P 𝓕 H 0 T)
    {n : ℝ} (hn : 0 ≤ n) (T : ℝ) : MRepIntegrand P 𝓕 (swlCut H fun _ => n) 0 T := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hpos : ∀ᵐ x ∂mrepMeasure P 0 T, x.1 ∈ Set.Ioc 0 T := by
    rw [ae_iff]
    have e : {x : ℝ × Ω | ¬ x.1 ∈ Set.Ioc 0 T} = (Set.Ioc 0 T)ᶜ ×ˢ Set.univ := by
      ext x
      simp
    rw [e, mrepMeasure, Measure.prod_prod]
    simp
  rcases le_or_gt T n with hTn | hnT
  · refine swmrep_integrand_congr_ae (hH T) ?_
    filter_upwards [hpos] with x hx
    simp [Function.uncurry, swlCut, hx.2.trans hTn]
  obtain ⟨G, hGms, hGm, hGL⟩ := hH T
  have hcut : ∀ k, MRepIntegrand P 𝓕 (mrepCut 0 n (G k)) 0 T := fun k =>
    (mrep_cut hB hW h𝓕 le_rfl le_rfl hn hnT.le ((hGms k).mono le_rfl hnT.le) (hGm k)).1
  set Z : ℝ × Ω → ℝ := fun x => (Set.Ioc (0 : ℝ) n).indicator (fun _ => (1 : ℝ)) x.1 with hZ
  have hZm : Measurable Z := (measurable_const.indicator measurableSet_Ioc).comp measurable_fst
  have hZb : ∀ x, |Z x| ≤ 1 := fun x => by
    by_cases h : x.1 ∈ Set.Ioc (0 : ℝ) n <;> simp [hZ, h]
  have hL := swlisom_L2Tendsto_mul hGL hZm.aestronglyMeasurable hZb
  refine mrep_of_L2Tendsto hcut ((hL.congr_seq fun k => Eventually.of_forall fun x => ?_).congr_ae
    ?_)
  · simp only [hZ, Function.uncurry, mrepCut]
    ring
  · filter_upwards [hpos] with x hx
    by_cases h : x.1 ≤ n
    · have hm : x.1 ∈ Set.Ioc (0 : ℝ) n := ⟨hx.1, h⟩
      simp [hZ, Function.uncurry, swlCut, h, hm]
    · have hm : x.1 ∉ Set.Ioc (0 : ℝ) n := fun hm => h hm.2
      simp [hZ, Function.uncurry, swlCut, h, hm]

/-- **Cochrane (2023), §20.2.2, p. 475: the localised integral agrees with the square-integrable
one.** If `H` is in the extended class on every `[0, T]`, the deterministic times `σ_n = n`
localise `H` (`TidyR11StochWerningLocalRep.SwlLocalising`) and
`TidyR11StochWerningLocalRep.swlLocInt H σ t = mrepInt H 0 t` a.s. for every `t ≥ 0`. -/
theorem swlagree_det (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {H : ℝ → Ω → ℝ} (hH : ∀ T, MRepIntegrand P 𝓕 H 0 T) :
    SwlLocalising P 𝓕 H (fun n _ => (n : ℝ)) ∧
      ∀ t, 0 ≤ t → swlLocInt P 𝓕 W H (fun n _ => (n : ℝ)) t =ᵐ[P] mrepInt P 𝓕 W H 0 t := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hcl : ∀ (n : ℕ) T, MRepIntegrand P 𝓕 (swlCut H fun _ => (n : ℝ)) 0 T := fun n T =>
    swlagree_cut_class hB hW h𝓕 hH (Nat.cast_nonneg n) T
  refine ⟨⟨fun n => measurable_const, fun n r => ?_, fun n ω => ?_, fun ω t => ?_, hcl⟩,
    fun t ht => ?_⟩
  · by_cases h : r < (n : ℝ)
    · simp only [h, Set.ofPred_true]
      exact @MeasurableSet.univ Ω (augment P 𝓕 r)
    · simp only [h, Set.ofPred_false]
      exact @MeasurableSet.empty Ω (augment P 𝓕 r)
  · change (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.le_succ n
  · obtain ⟨N, hN⟩ := exists_nat_ge t
    exact eventually_atTop.2 ⟨N, fun n hn => hN.trans (Nat.cast_le.2 hn)⟩
  · have hn : ∀ n : ℕ, t ≤ n → mrepInt P 𝓕 W (swlCut H fun _ => (n : ℝ)) 0 t =ᵐ[P]
        mrepInt P 𝓕 W H 0 t := fun n htn => by
      refine mrepInt_congr_ae hB hW h𝓕 le_rfl (hcl n t) (hH t) ?_
      have hpos : ∀ᵐ x ∂mrepMeasure P 0 t, x.1 ∈ Set.Ioc 0 t := by
        rw [ae_iff]
        have e : {x : ℝ × Ω | ¬ x.1 ∈ Set.Ioc 0 t} = (Set.Ioc 0 t)ᶜ ×ˢ Set.univ := by
          ext x
          simp
        rw [e, mrepMeasure, Measure.prod_prod]
        simp
      filter_upwards [hpos] with x hx
      simp [Function.uncurry, swlCut, hx.2.trans htn]
    have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, t ≤ n →
        mrepInt P 𝓕 W (swlCut H fun _ => (n : ℝ)) 0 t ω = mrepInt P 𝓕 W H 0 t ω :=
      ae_all_iff.2 fun n => by
        by_cases htn : t ≤ n
        · filter_upwards [hn n htn] with ω hω _
          exact hω
        · exact Eventually.of_forall fun _ h => absurd h htn
    filter_upwards [hall] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_ge t
    have hlim : Tendsto (fun n : ℕ => mrepInt P 𝓕 W (swlCut H fun _ => (n : ℝ)) 0 t ω) atTop
        (𝓝 (mrepInt P 𝓕 W H 0 t ω)) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn =>
        (hω n (hN.trans (Nat.cast_le.2 hn))).symm⟩)
    exact hlim.limUnder_eq

end Cochrane.ZeroBound.TidyR11StochWerningLocalAgree
