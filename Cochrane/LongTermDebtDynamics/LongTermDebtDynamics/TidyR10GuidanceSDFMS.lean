/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LongTermDebtDynamics.TidyR7GuidanceSDF
import LongTermDebtDynamics.TidyR12SDEProcess

/-!
# The nominal discount factor with a known rate and an unbounded diffusion

Cochrane (2023), *The Fiscal Theory of the Price Level*, Online Appendix A1, §1.2.1, pp. 559–561
(the forward-guidance formula of p. 561), under uncertainty.

`TidyR7GuidanceSDF.SDFPiece` asks the diffusion `H` of `dΛ = −cΛ dt + H dW` to be a bounded
admissible integrand. A geometric Brownian motion `dΛ = −rΛ dt + σΛ dW` has the unbounded
diffusion `σΛ`. Here the diffusion is only a mean-square continuous integrand
(`TidyR7ItoUnbounded.MSIntegrand`: adapted, square integrable, uniformly continuous in mean
square), the class of the Itô processes with unbounded coefficients
(`TidyR12SDEProcess.ItoProcessMS`).

## Main results

* `SDFPieceMS`; `SDFPiece.toMS`: **every piece with a bounded diffusion is one**.
* `SDFPieceMS.of_itoProcessMS`: an `ItoProcessMS` with drift `−cΛ` and a.s. continuous paths
  (and jointly integrable values) is an `SDFPieceMS`: the mean-square time integral is the
  pathwise one.
* `setIntegral_sdfMS`, `condExp_sdfMS`, `condExp_sdfMS_const`:
  **`E[Λ_u | 𝓕_s] = e^{−c(u−s)} Λ_s`**, whatever the (unbounded) diffusion: the statements of
  `TidyR7GuidanceSDF.setIntegral_sdf`, `TidyR7GuidanceSDF.condExp_sdf` without the bound.
-/

namespace Cochrane.LongTermDebtDynamics.TidyR10GuidanceSDFMS

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.LongTermDebtDynamics.TidyR7BrownianTools
  Cochrane.LongTermDebtDynamics.TidyR7BrownianQV Cochrane.LongTermDebtDynamics.TidyR7ItoL2
  Cochrane.LongTermDebtDynamics.TidyR7ItoIntegral Cochrane.LongTermDebtDynamics.TidyR7ItoUnbounded
  Cochrane.LongTermDebtDynamics.TidyR7ItoProducts Cochrane.LongTermDebtDynamics.TidyR12SDEProcess
  Cochrane.LongTermDebtDynamics.TidyR7GuidanceSDF
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ mΩ}
  {W : ℝ≥0 → Ω → ℝ}

variable (P 𝓕 W) (Λ H : ℝ → Ω → ℝ) (c : Ω → ℝ) (s t : ℝ)

/-- **Cochrane (2023), Online Appendix §A1.2.1, pp. 559–561 (under uncertainty): a piece of
the nominal discount factor with an unbounded diffusion.** As `TidyR7GuidanceSDF.SDFPiece`
(rate `c` known at `s`, finitely many values; `Λ_u = Λ_s − c ∫_s^u Λ_v dv + ∫_s^u H dW` a.s.
for each `u ∈ [s, t]`; integrability), but the diffusion `H` is only a mean-square continuous
integrand: no bound, no path regularity (e.g. `H = σΛ` for a geometric Brownian motion). -/
structure SDFPieceMS where
  adapted : StronglyMeasurable[𝓕 s] (Λ s)
  rate : StronglyMeasurable[𝓕 s] c
  rate_finite : ∃ S : Finset ℝ, ∀ ω, c ω ∈ S
  integ : Integrable (fun p : ℝ × Ω => Λ p.1 p.2) ((volume.restrict (Set.Ioc s t)).prod P)
  integ_at : ∀ u ∈ Set.Icc s t, Integrable (Λ u) P
  diff : MSIntegrand P 𝓕 H s t
  eq : ∀ u ∈ Set.Icc s t, Λ u =ᵐ[P] fun ω => Λ s ω - c ω * (∫ v in s..u, Λ v ω)
    + itoInt P 𝓕 W H s u ω

variable {P 𝓕 W Λ H c s t}

/-- **Cochrane (2023), Online Appendix §A1.2.1, pp. 559–561: a piece with a bounded diffusion is
a piece with a mean-square continuous diffusion** (`TidyR7ItoUnbounded.ItoIntegrand.toMS`), on a
finite measure space. -/
theorem SDFPiece.toMS [IsFiniteMeasure P] {C : ℝ} (hΛ : SDFPiece P 𝓕 W Λ H c s t C) :
    SDFPieceMS P 𝓕 W Λ H c s t where
  adapted := hΛ.adapted
  rate := hΛ.rate
  rate_finite := hΛ.rate_finite
  integ := hΛ.integ
  integ_at := hΛ.integ_at
  diff := ItoIntegrand.toMS hΛ.diff
  eq := hΛ.eq

/-- **Cochrane (2023), Online Appendix §A1.2.1, pp. 559–561: an Itô process with unbounded
coefficients and drift `−cΛ` is a discount-factor piece.** If `Λ` is a
`TidyR12SDEProcess.ItoProcessMS` on `[s, t]` (`0 ≤ s`) with drift `−cΛ` (`c` known at `s`,
finitely many values) and diffusion `H`, its paths are a.s. continuous on `[s, t]` and
`(u, ω) ↦ Λ_u(ω)` is integrable on `(s, t] × Ω`, then `Λ` is an `SDFPieceMS`: the mean-square
time integral of the drift is the pathwise one (`TidyR7ItoProducts.dtInt_ae_eq_integral`). -/
theorem SDFPieceMS.of_itoProcessMS (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hs : 0 ≤ s) (hst : s ≤ t)
    (hX : ItoProcessMS P 𝓕 W Λ (fun u ω => -c ω * Λ u ω) H s t)
    (hc : StronglyMeasurable[𝓕 s] c) (hcS : ∃ S : Finset ℝ, ∀ ω, c ω ∈ S)
    (hpath : ∀ᵐ ω ∂P, ContinuousOn (fun u => Λ u ω) (Set.Icc s t))
    (hint : Integrable (fun p : ℝ × Ω => Λ p.1 p.2) ((volume.restrict (Set.Ioc s t)).prod P)) :
    SDFPieceMS P 𝓕 W Λ H c s t where
  adapted := hX.adapted s ⟨le_rfl, hst⟩
  rate := hc
  rate_finite := hcS
  integ := hint
  integ_at u hu := by
    have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
    exact (hX.memLp hB hW h𝓕 hs hu).integrable one_le_two
  diff := hX.diff
  eq u hu := by
    have hd := dtInt_ae_eq_integral (𝓕 := 𝓕) hu.1 (hX.drift.mono le_rfl hu.2)
      (G := fun u ω => -c ω * Λ u ω) (by
        filter_upwards [hpath] with ω hω
        exact (continuousOn_const.mul hω).mono (Set.Icc_subset_Icc_right hu.2))
    filter_upwards [hX.eq u hu, hd] with ω h1 h2
    rw [h1, h2, intervalIntegral.integral_const_mul]
    ring

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561 (under uncertainty): the Itô integral of a
mean-square continuous integrand has mean zero on every event known at its start,
`∫_A ∫_s^u H dW dP = 0` for `A ∈ 𝓕_s`, `0 ≤ s`. The case `Z = 1_A` of
`TidyR7ItoUnbounded.integral_mul_itoInt_ms`. -/
theorem setIntegral_itoInt_eq_zero_ms (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hs : 0 ≤ s) {u : ℝ} (hH : MSIntegrand P 𝓕 H s u)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, itoInt P 𝓕 W H s u ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hA' : MeasurableSet A := 𝓕.le s A hA
  have h := integral_mul_itoInt_ms hB hW h𝓕 hs hH (Z := A.indicator fun _ => (1 : ℝ))
    (stronglyMeasurable_const.indicator hA)
    (memLp_of_bound (measurable_const.indicator hA') (C := 1)
      (fun ω => by by_cases h : ω ∈ A <;> simp [h]))
  rwa [integral_indicator_one_mul hA'] at h

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the joint integrability of `Λ` on
`(s, t] × Ω` restricts to `(s, u] × A` for `u ≤ t`.
As `TidyR7GuidanceSDF.SDFPiece.integrable_window`. -/
theorem SDFPieceMS.integrable_window [SFinite P] (hΛ : SDFPieceMS P 𝓕 W Λ H c s t) {u : ℝ}
    (hut : u ≤ t) (A : Set Ω) :
    Integrable (Function.uncurry Λ) ((volume.restrict (Set.Ioc s u)).prod (P.restrict A)) := by
  have h := hΛ.integ
  rw [← Measure.restrict_univ (μ := P), Measure.prod_restrict] at h
  rw [Measure.prod_restrict]
  exact h.mono_measure (Measure.restrict_mono
    (Set.prod_mono (Set.Ioc_subset_Ioc_right hut) (Set.subset_univ A)) le_rfl)

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561 (under uncertainty): `E_s ∫ = ∫ E_s` on
test sets, unbounded diffusion.** If the rate is `c₀` on `A ∈ 𝓕_s`, then for `u ∈ [s, t]`
`∫_A Λ_u = ∫_A Λ_s − c₀ ∫_s^u (∫_A Λ_v dP) dv`. -/
theorem setIntegral_eq_sub_integral_ms (hB : IsPreBrownianReal W P)
    (hW : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration P W 𝓕) (hs : 0 ≤ s)
    (hΛ : SDFPieceMS P 𝓕 W Λ H c s t) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) {c₀ : ℝ}
    (hc : ∀ ω ∈ A, c ω = c₀) {u : ℝ} (hu : u ∈ Set.Icc s t) :
    ∫ ω in A, Λ u ω ∂P = ∫ ω in A, Λ s ω ∂P - c₀ * ∫ v in s..u, ∫ ω in A, Λ v ω ∂P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hA' : MeasurableSet A := 𝓕.le s A hA
  have hwin := hΛ.integrable_window hu.2 A
  have hI : Integrable (fun ω => ∫ v in s..u, Λ v ω) (P.restrict A) := by
    have h := hwin.integral_prod_right
    refine h.congr (ae_of_all _ fun ω => ?_)
    simp only [Function.uncurry_apply_pair]
    rw [intervalIntegral.integral_of_le hu.1]
  have hJ : Integrable (itoInt P 𝓕 W H s u) P :=
    (memLp_itoInt_ms hB hW h𝓕 hs (hΛ.diff.mono le_rfl hu.2)).integrable one_le_two
  have hswap := intervalIntegral_integral_swap (μ := P.restrict A) (a := s) (b := u) (f := Λ)
    (by rw [Set.uIoc_of_le hu.1]; exact hwin)
  rw [integral_congr_ae (ae_restrict_of_ae (hΛ.eq u hu))]
  rw [setIntegral_congr_fun hA' (g := fun ω => Λ s ω - c₀ * (∫ v in s..u, Λ v ω)
    + itoInt P 𝓕 W H s u ω) (fun ω hω => by simp only [hc ω hω])]
  have h0 : Integrable (Λ s) (P.restrict A) :=
    (hΛ.integ_at s ⟨le_rfl, hu.1.trans hu.2⟩).integrableOn
  have hf : Integrable (fun ω => Λ s ω - c₀ * ∫ v in s..u, Λ v ω) (P.restrict A) :=
    h0.sub (hI.const_mul c₀)
  rw [integral_add hf hJ.integrableOn, integral_sub h0 (hI.const_mul c₀), integral_const_mul,
    setIntegral_itoInt_eq_zero_ms hB hW h𝓕 hs (hΛ.diff.mono le_rfl hu.2) hA, hswap, add_zero]

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561 (under uncertainty): the expected
discount factor decays at the known rate, unbounded diffusion.** If the rate is `c₀` on
`A ∈ 𝓕_s`, then for every `u ∈ [s, t]`, `∫_A Λ_u dP = e^{−c₀(u−s)} ∫_A Λ_s dP` (the linear
integral equation of `setIntegral_eq_sub_integral_ms`, solved by ODE uniqueness). -/
theorem setIntegral_sdfMS (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hs : 0 ≤ s) (hΛ : SDFPieceMS P 𝓕 W Λ H c s t) {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) {c₀ : ℝ} (hc : ∀ ω ∈ A, c ω = c₀) {u : ℝ}
    (hu : u ∈ Set.Icc s t) :
    ∫ ω in A, Λ u ω ∂P = Real.exp (-c₀ * (u - s)) * ∫ ω in A, Λ s ω ∂P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set g : ℝ → ℝ := fun v => ∫ ω in A, Λ v ω ∂P with hg
  have hst : s ≤ t := hu.1.trans hu.2
  have heq : ∀ v ∈ Set.Icc s t, g v = g s - c₀ * ∫ x in s..v, g x := fun v hv =>
    setIntegral_eq_sub_integral_ms hB hW h𝓕 hs hΛ hA hc hv
  have hgi : IntervalIntegrable g volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    exact (hΛ.integrable_window le_rfl A).integral_prod_left
  have hF : ContinuousOn (fun v => ∫ x in s..v, g x) (Set.Icc s t) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hgi Set.left_mem_uIcc
    rwa [Set.uIcc_of_le hst] at h
  have hgc : ContinuousOn g (Set.Icc s t) :=
    (continuousOn_const.sub (continuousOn_const.mul hF)).congr fun v hv => heq v hv
  have hgd : ∀ v ∈ Set.Ico s t, HasDerivWithinAt g (-c₀ * g v) (Set.Ici v) v := by
    intro v hv
    have hmem : Set.Icc s t ∈ 𝓝[Set.Ioi v] v :=
      mem_of_superset (Ioc_mem_nhdsGT hv.2) fun x hx => ⟨hv.1.trans hx.1.le, hx.2⟩
    have hd : HasDerivWithinAt (fun w => ∫ x in s..w, g x) (g v) (Set.Ici v) v :=
      intervalIntegral.integral_hasDerivWithinAt_right
        (hgi.mono_set (by rw [Set.uIcc_of_le hv.1, Set.uIcc_of_le hst]
                          exact Set.Icc_subset_Icc_right hv.2.le))
        ((hgc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc v).filter_mono
          (nhdsWithin_le_of_mem hmem))
        ((hgc v ⟨hv.1, hv.2.le⟩).mono_of_mem_nhdsWithin hmem)
    have hd2 := (hd.const_mul c₀).const_sub (g s)
    refine (hd2.congr_of_eventuallyEq ?_ (heq v ⟨hv.1, hv.2.le⟩)).congr_deriv ?_
    · filter_upwards [Ico_mem_nhdsGE hv.2] with w hw
      exact heq w ⟨hv.1.trans hw.1, hw.2.le⟩
    · rw [heq v ⟨hv.1, hv.2.le⟩]
      ring
  set φ : ℝ → ℝ := fun v => Real.exp (-c₀ * (v - s)) * g s with hφ
  have hφd : ∀ v, HasDerivAt φ (-c₀ * φ v) v := by
    intro v
    have h1 : HasDerivAt (fun v => -c₀ * (v - s)) (-c₀) v := by
      simpa using ((hasDerivAt_id v).sub_const s).const_mul (-c₀)
    have h2 := (h1.exp).mul_const (g s)
    refine h2.congr_deriv ?_
    simp only [hφ]
    ring
  have hlip : ∀ v ∈ Set.Ico s t,
      LipschitzOnWith ‖c₀‖₊ (fun x : ℝ => -c₀ * x) Set.univ := by
    intro _ _
    refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
    rw [Real.dist_eq, Real.dist_eq, coe_nnnorm, Real.norm_eq_abs, ← abs_mul]
    exact le_of_eq (by rw [← abs_neg]; congr 1; ring)
  have hE := ODE_solution_unique_of_mem_Icc_right (v := fun _ x => -c₀ * x)
    (s := fun _ => Set.univ) hlip hgc hgd (fun _ _ => Set.mem_univ _)
    (fun v _ => (hφd v).continuousAt.continuousWithinAt)
    (fun v _ => (hφd v).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
    (by simp [hφ]) hu
  simpa [hφ] using hE

/-- **Cochrane (2023), Online Appendix §A1.2.1, pp. 559–561 (under uncertainty): bond prices
with a rate known at `s`, unbounded diffusion.** On a piece `[s, t]` with rate `c` known at `s`
(finitely many values), `E[Λ_u | 𝓕_s] = e^{−c(u−s)} Λ_s` a.s. for `u ∈ [s, t]`, for every
mean-square continuous diffusion `H`. Generalises `TidyR7GuidanceSDF.condExp_sdf`. -/
theorem condExp_sdfMS (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hs : 0 ≤ s) (hΛ : SDFPieceMS P 𝓕 W Λ H c s t) {u : ℝ}
    (hu : u ∈ Set.Icc s t) :
    P[Λ u | 𝓕 s] =ᵐ[P] fun ω => Real.exp (-c ω * (u - s)) * Λ s ω := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨S, hS⟩ := hΛ.rate_finite
  have hs0 : Integrable (Λ s) P := hΛ.integ_at s ⟨le_rfl, hu.1.trans hu.2⟩
  have hcm : StronglyMeasurable[𝓕 s] (fun ω => Real.exp (-c ω * (u - s))) :=
    Real.continuous_exp.comp_stronglyMeasurable (hΛ.rate.neg.mul_const (u - s))
  set M : ℝ := ∑ x ∈ S, Real.exp (-x * (u - s)) with hM
  have hbd : ∀ ω, ‖Real.exp (-c ω * (u - s))‖ ≤ M := by
    intro ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hM]
    exact Finset.single_le_sum (f := fun x => Real.exp (-x * (u - s)))
      (fun x _ => (Real.exp_pos _).le) (hS ω)
  have hgi : Integrable (fun ω => Real.exp (-c ω * (u - s)) * Λ s ω) P :=
    hs0.bdd_mul (hcm.mono (𝓕.le s)).aestronglyMeasurable (ae_of_all _ hbd)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hΛ.integ_at u hu)
    (fun _ _ _ => hgi.integrableOn) (fun A hA _ => ?_)
    (hcm.mul hΛ.adapted).aestronglyMeasurable).symm
  set B : ℝ → Set Ω := fun x => A ∩ c ⁻¹' {x} with hBdef
  have hBm : ∀ x, MeasurableSet[𝓕 s] (B x) := fun x =>
    hA.inter (hΛ.rate.measurable (measurableSet_singleton x))
  have hAU : A = ⋃ x ∈ S, B x := by
    ext ω
    simp only [hBdef, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, exists_prop]
    exact ⟨fun h => ⟨c ω, hS ω, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  have hdisj : (S : Set ℝ).Pairwise (Function.onFun Disjoint B) := by
    intro x _ y _ hxy
    refine Set.disjoint_left.2 fun ω h1 h2 => hxy ?_
    exact (Set.mem_singleton_iff.1 h1.2).symm.trans (Set.mem_singleton_iff.1 h2.2)
  have hBm' : ∀ x ∈ S, MeasurableSet (B x) := fun x _ => 𝓕.le s _ (hBm x)
  rw [hAU, integral_biUnion_finset S hBm' hdisj (fun _ _ => hgi.integrableOn),
    integral_biUnion_finset S hBm' hdisj (fun _ _ => (hΛ.integ_at u hu).integrableOn)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcB : ∀ ω ∈ B x, c ω = x := fun ω hω => Set.mem_singleton_iff.1 hω.2
  rw [setIntegral_sdfMS hB hW h𝓕 hs hΛ (hBm x) hcB hu,
    setIntegral_congr_fun (hBm' x (by assumption))
      (g := fun ω => Real.exp (-x * (u - s)) * Λ s ω) (fun ω hω => by simp only [hcB ω hω]),
    integral_const_mul]

/-- **Cochrane (2023), Online Appendix §A1.2.1, pp. 559–561 (under uncertainty): a known
constant rate, unbounded diffusion.** If `dΛ = −c₀Λ dt + H dW` on `[s, t]` with a deterministic
rate `c₀` and a mean-square continuous `H`, then `E[Λ_u | 𝓕_s] = e^{−c₀(u−s)} Λ_s` a.s. -/
theorem condExp_sdfMS_const (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hs : 0 ≤ s) {c₀ : ℝ}
    (hΛ : SDFPieceMS P 𝓕 W Λ H (fun _ => c₀) s t) {u : ℝ} (hu : u ∈ Set.Icc s t) :
    P[Λ u | 𝓕 s] =ᵐ[P] fun ω => Real.exp (-c₀ * (u - s)) * Λ s ω :=
  condExp_sdfMS hB hW h𝓕 hs hΛ hu

end Cochrane.LongTermDebtDynamics.TidyR10GuidanceSDFMS
