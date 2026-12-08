/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Generality.TidyR12SDEProductRule
import Generality.TidyR7ItoDiscountFactor

/-!
# Discount factors with unbounded coefficients: `E_t[d(ΛV)] = −Λs dt` for an `ItoProcessMS` `Λ`

Cochrane (2023), *The Fiscal Theory of the Price Level*, Online Appendix A1.5, pp. 565–566
(`E_t[d(Λ_tW_t)] = 0`, `E_t[d(Λ_tV_t)] = −Λ_ts_t dt`), and Chapter 3, §3.6, (3.35), p. 74.
`TidyR7ItoDiscountFactor.ItoDiscountModel` asks the discount factor `Λ` to be an Itô process
with BOUNDED coefficients. The canonical positive diffusive discount factor with a known constant
rate, `Λ_u = e^{−ru}exp(σB_u − σ²u/2)` (`dΛ = −rΛ dt + σΛ dW`), has the unbounded diffusion
`σΛ`. This module states the model with `Λ` an Itô process with mean-square continuous
coefficients (`TidyR12SDEProcess.ItoProcessMS`) and the value `V` (or the cumulative return
`W`) an Itô process with bounded coefficients and bounded values, and proves the A1.5 step with
the conditional product rule for that pair (`TidyR12SDEProductRule.condExp_product_rule_ms`).

## Main results

* `ItoDiscountModelMS`: the model; `ItoDiscountModelMS.restrict`.
* `ItoDiscountModelMS.step`: `E_s[Λ_tV_t − Λ_sV_s] = −E_s[∫_s^t Λs du]`;
  `ItoDiscountModelMS.step_W` (`s = 0`: `E_s[Λ_tW_t − Λ_sW_s] = 0`);
  `ItoDiscountModelMS.martingale_W` (`ΛW` is a martingale on `[s, t]`).
* `ItoDiscountModelMS.bookForm_iff`: the step without the covariation `dΛ dV` holds iff
  `E_s[∫_s^t σ_Λσ_V du] = 0`; `ItoDiscountModelMS.bookForm_fails`: it fails whenever
  `E[∫_s^t σ_Λσ_V du] ≠ 0`.
-/

namespace Cochrane.Generality.TidyR10DiscountMS

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.Generality.TidyR7StieltjesSums Cochrane.Generality.TidyR7BrownianTools
  Cochrane.Generality.TidyR7BrownianQV Cochrane.Generality.TidyR7ItoL2
  Cochrane.Generality.TidyR7ItoSums Cochrane.Generality.TidyR7ItoIntegral
  Cochrane.Generality.TidyR7ItoUnbounded Cochrane.Generality.TidyR7ItoProducts
  Cochrane.Generality.TidyR7ItoProcess Cochrane.Generality.TidyR7ItoBondStep
  Cochrane.Generality.TidyR7ItoDiscountFactor Cochrane.Generality.TidyR12SDEProcess
  Cochrane.Generality.TidyR12SDEProductRule
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

variable (μ : Measure Ω) (𝓕 : Filtration ℝ mΩ) (W : ℝ≥0 → Ω → ℝ)
  (Λ V aΛ σΛ aV σV sp : ℝ → Ω → ℝ) (s t CV CVσ CVb : ℝ)

/-- **Cochrane (2023), A1.5, pp. 565–566, and §3.6, (3.35), p. 74: the discount factor as an
Itô process with mean-square continuous coefficients.** `Λ` (drift `a_Λ`, diffusion `σ_Λ`, both
possibly unbounded, e.g. `σ_Λ = σΛ`) is an `ItoProcessMS`, the value of debt `V` (drift `a_V`,
diffusion `σ_V`) an Itô process with bounded coefficients and bounded values, both driven by the
same Brownian motion, and the pricing condition `E_t[d(ΛV)] = −Λ s dt` holds on the coefficients:
`Λ a_V + V a_Λ + σ_Λσ_V = −Λ s`. With `s = 0` and `V` the cumulative return `W` this is
`E_t[d(ΛW)] = 0`. -/
structure ItoDiscountModelMS where
  lam_ito : ItoProcessMS μ 𝓕 W Λ aΛ σΛ s t
  val_ito : ItoProcess μ 𝓕 W V aV σV s t CV CVσ
  val_bdd : ItoIntegrand μ 𝓕 V s t CVb
  pricing : ∀ u ∈ Set.Icc s t, ∀ ω,
    Λ u ω * aV u ω + V u ω * aΛ u ω + σΛ u ω * σV u ω = -(Λ u ω * sp u ω)

variable {μ 𝓕 W Λ V aΛ σΛ aV σV sp s t CV CVσ CVb}

namespace ItoDiscountModelMS

/-- Cochrane (2023), A1.5, p. 566: **the model restricts to every `[r, t'] ⊆ [s, t]`**,
`0 ≤ s`. -/
theorem restrict (hm : ItoDiscountModelMS μ 𝓕 W Λ V aΛ σΛ aV σV sp s t CV CVσ CVb)
    (hBM : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration μ W 𝓕)
    (hs : 0 ≤ s) {r t' : ℝ} (hsr : s ≤ r) (hrt : r ≤ t') (ht' : t' ≤ t) :
    ItoDiscountModelMS μ 𝓕 W Λ V aΛ σΛ aV σV sp r t' CV CVσ CVb where
  lam_ito := hm.lam_ito.mono hBM hWm h𝓕 hs hsr hrt ht'
  val_ito := itoProcess_restrict hBM hWm h𝓕 hs hm.val_ito hsr hrt ht'
  val_bdd := hm.val_bdd.mono hsr ht'
  pricing u hu := hm.pricing u ⟨hsr.trans hu.1, hu.2.trans ht'⟩

variable (hm : ItoDiscountModelMS μ 𝓕 W Λ V aΛ σΛ aV σV sp s t CV CVσ CVb)
include hm

/-- Cochrane (2023), A1.5, p. 566: the discounted surplus `Λ s` is a mean-square continuous
integrand on `[s, t]` (it equals `−(Λ a_V + V a_Λ + σ_Λσ_V)` by the pricing condition), so its
time integral `∫_s^t Λ s du` (`TidyR7ItoProducts.dtInt`) exists. -/
theorem msIntegrand_lamSp (hBM : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) (hs : 0 ≤ s) :
    MSIntegrand μ 𝓕 (fun u ω => Λ u ω * sp u ω) s t := by
  have : IsProbabilityMeasure μ := hBM.isGaussianProcess.isProbabilityMeasure
  have G1 := MSIntegrand.mul_itoIntegrand (hm.lam_ito.toMS hBM hWm h𝓕 hs) hm.val_ito.drift
  have G2 := msIntegrand_itoIntegrand_mul hm.val_bdd hm.lam_ito.drift
  have G3 := MSIntegrand.mul_itoIntegrand hm.lam_ito.diff hm.val_ito.diff
  have h := MSIntegrand.const_mul (MSIntegrand.add (MSIntegrand.add G1 G2) G3) (-1)
  refine msIntegrand_congr h fun u hu ω => ?_
  rw [hm.pricing u hu ω]
  ring

/-- **Cochrane (2023), A1.5, p. 566: `E_t[d(Λ_tV_t)] = −Λ_t s_t dt` with an unbounded diffusive
discount factor.** For `0 ≤ s < t`, almost surely
`E_s[Λ_tV_t − Λ_sV_s] = −E_s[∫_s^t Λ_u s_u du]`. From the conditional product rule
`d(ΛV) = Λ dV + V dΛ + dΛ dV` for an `ItoProcessMS` times a bounded Itô process
(`TidyR12SDEProductRule.condExp_product_rule_ms`) and the pricing condition.
Generalises `TidyR7ItoDiscountFactor.ItoDiscountModel.step` (bounded `Λ`). -/
theorem step (hBM : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) (hs : 0 ≤ s) (hst : s < t) :
    μ[fun ω => Λ t ω * V t ω - Λ s ω * V s ω | 𝓕 s] =ᵐ[μ]
      μ[fun ω => -dtInt μ 𝓕 (fun u ω => Λ u ω * sp u ω) s t ω | 𝓕 s] := by
  have : IsProbabilityMeasure μ := hBM.isGaussianProcess.isProbabilityMeasure
  have G1 := MSIntegrand.mul_itoIntegrand (hm.lam_ito.toMS hBM hWm h𝓕 hs) hm.val_ito.drift
  have G2 := msIntegrand_itoIntegrand_mul hm.val_bdd hm.lam_ito.drift
  have G3 := MSIntegrand.mul_itoIntegrand hm.lam_ito.diff hm.val_ito.diff
  have a1 := dtInt_add G1 G2
  have a2 := dtInt_add (MSIntegrand.add G1 G2) G3
  have hfun : dtInt μ 𝓕 (fun u ω => (Λ u ω * aV u ω + V u ω * aΛ u ω) + σΛ u ω * σV u ω) s t
      = dtInt μ 𝓕 (fun u ω => -1 * (Λ u ω * sp u ω)) s t :=
    dtInt_congr fun u hu ω => by rw [hm.pricing u hu ω]; ring
  beta_reduce at a2
  rw [hfun] at a2
  have a3 := dtInt_const_mul (hm.msIntegrand_lamSp hBM hWm h𝓕 hs) (-1)
  refine (condExp_product_rule_ms hBM hWm h𝓕 hs hst hm.lam_ito hm.val_ito hm.val_bdd).trans
    (condExp_congr_ae ?_)
  filter_upwards [a1, a2, a3] with ω h1 h2 h4
  simp only [Pi.add_apply] at h1 h2
  linarith

/-- **Cochrane (2023), A1.5, p. 566: the step without the covariation term holds exactly when
the conditional bracket vanishes**, with an unbounded diffusive discount factor. For
`0 ≤ s < t`, the bracket-free identity
`E_s[Λ_tV_t − Λ_sV_s] = E_s[∫Λ a_V du + ∫V a_Λ du]` holds a.s. iff
`E_s[∫_s^t σ_Λσ_V du] = 0` a.s.
An instance of `TidyR12SDEProductRule.condExp_product_rule_ms_bookForm_iff`. -/
theorem bookForm_iff (hBM : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) (hs : 0 ≤ s) (hst : s < t) :
    (μ[fun ω => Λ t ω * V t ω - Λ s ω * V s ω | 𝓕 s] =ᵐ[μ]
      μ[fun ω => dtInt μ 𝓕 (fun u ω => Λ u ω * aV u ω) s t ω
        + dtInt μ 𝓕 (fun u ω => V u ω * aΛ u ω) s t ω | 𝓕 s]) ↔
      μ[dtInt μ 𝓕 (fun u ω => σΛ u ω * σV u ω) s t | 𝓕 s] =ᵐ[μ] 0 :=
  condExp_product_rule_ms_bookForm_iff hBM hWm h𝓕 hs hst hm.lam_ito hm.val_ito hm.val_bdd

/-- **Cochrane (2023), A1.5, p. 566: the step without the covariation term FAILS whenever the
expected bracket is nonzero**: if `E[∫_s^t σ_Λσ_V du] ≠ 0` (`0 ≤ s < t`), then
`E_s[Λ_tV_t − Λ_sV_s]` is not a.s. `E_s[∫Λ a_V du + ∫V a_Λ du]` (taking `E` of
`E_s[∫σ_Λσ_V] = 0` would give `E[∫σ_Λσ_V] = 0`). -/
theorem bookForm_fails (hBM : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) (hs : 0 ≤ s) (hst : s < t)
    (hQ : ∫ ω, dtInt μ 𝓕 (fun u ω => σΛ u ω * σV u ω) s t ω ∂μ ≠ 0) :
    ¬ (μ[fun ω => Λ t ω * V t ω - Λ s ω * V s ω | 𝓕 s] =ᵐ[μ]
      μ[fun ω => dtInt μ 𝓕 (fun u ω => Λ u ω * aV u ω) s t ω
        + dtInt μ 𝓕 (fun u ω => V u ω * aΛ u ω) s t ω | 𝓕 s]) := by
  have : IsProbabilityMeasure μ := hBM.isGaussianProcess.isProbabilityMeasure
  intro h
  have h0 := (hm.bookForm_iff hBM hWm h𝓕 hs hst).1 h
  apply hQ
  rw [← integral_condExp (𝓕.le s), integral_congr_ae h0]
  simp

omit hm in
/-- **Cochrane (2023), A1.5, p. 566: the basic pricing relation `E_t[d(Λ_tW_t)] = 0` with an
unbounded diffusive discount factor.** If `Λ` and the cumulative return `W` (here `V`) satisfy
the pricing condition with zero surplus, then for `0 ≤ s < t`, `E_s[Λ_tW_t − Λ_sW_s] = 0` a.s.
Generalises `TidyR7ItoDiscountFactor.ItoDiscountModel.step_W` (bounded `Λ`). -/
theorem step_W
    (hm : ItoDiscountModelMS μ 𝓕 W Λ V aΛ σΛ aV σV (fun _ _ => 0) s t CV CVσ CVb)
    (hBM : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration μ W 𝓕)
    (hs : 0 ≤ s) (hst : s < t) :
    μ[fun ω => Λ t ω * V t ω - Λ s ω * V s ω | 𝓕 s] =ᵐ[μ] 0 := by
  refine (hm.step hBM hWm h𝓕 hs hst).trans ?_
  have z : dtInt μ 𝓕 (fun u ω => Λ u ω * (fun _ _ => (0 : ℝ)) u ω) s t =ᵐ[μ] 0 :=
    dtInt_of_eq_zero fun u _ ω => by simp
  have z' : (fun ω => -dtInt μ 𝓕 (fun u ω => Λ u ω * (fun _ _ => (0 : ℝ)) u ω) s t ω)
      =ᵐ[μ] (0 : Ω → ℝ) := by
    filter_upwards [z] with ω hω
    change -dtInt μ 𝓕 (fun u ω => Λ u ω * 0) s t ω = 0
    rw [hω, Pi.zero_apply, neg_zero]
  exact (condExp_congr_ae z').trans (by rw [condExp_zero])

omit hm in
/-- **Cochrane (2023), A1.5, p. 566: `Λ W` is a martingale on `[s, t]` with an unbounded
diffusive discount factor.** Under the zero-surplus pricing condition on `[s, t]`, `0 ≤ s`, for
all `s ≤ r ≤ u ≤ t`, `E_r[Λ_uW_u] = Λ_rW_r` a.s.
Generalises `TidyR7ItoDiscountFactor.ItoDiscountModel.martingale_W` (bounded `Λ`). -/
theorem martingale_W
    (hm : ItoDiscountModelMS μ 𝓕 W Λ V aΛ σΛ aV σV (fun _ _ => 0) s t CV CVσ CVb)
    (hBM : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration μ W 𝓕)
    (hs : 0 ≤ s) {r u : ℝ} (hsr : s ≤ r) (hru : r ≤ u) (hut : u ≤ t) :
    μ[fun ω => Λ u ω * V u ω | 𝓕 r] =ᵐ[μ] fun ω => Λ r ω * V r ω := by
  have : IsProbabilityMeasure μ := hBM.isGaussianProcess.isProbabilityMeasure
  have hr0 : 0 ≤ r := hs.trans hsr
  have hmr := hm.restrict hBM hWm h𝓕 hs hsr hru hut
  have hYr : StronglyMeasurable[𝓕 r] (fun ω => Λ r ω * V r ω) :=
    (hmr.lam_ito.adapted r ⟨le_rfl, hru⟩).mul (hmr.val_ito.adapted r ⟨le_rfl, hru⟩)
  have iu : Integrable (fun ω => Λ u ω * V u ω) μ :=
    (hmr.lam_ito.memLp hBM hWm h𝓕 hr0 ⟨hru, le_rfl⟩).integrable_mul
      (hmr.val_ito.memLp hBM hWm h𝓕 hr0 ⟨hru, le_rfl⟩)
  have ir : Integrable (fun ω => Λ r ω * V r ω) μ :=
    (hmr.lam_ito.memLp hBM hWm h𝓕 hr0 ⟨le_rfl, hru⟩).integrable_mul
      (hmr.val_ito.memLp hBM hWm h𝓕 hr0 ⟨le_rfl, hru⟩)
  rcases hru.lt_or_eq with hru' | hru'
  · have h0 := hmr.step_W hBM hWm h𝓕 hr0 hru'
    have h1 := condExp_sub (m := 𝓕 r) iu ir
    have h2 : μ[fun ω => Λ r ω * V r ω | 𝓕 r] = fun ω => Λ r ω * V r ω :=
      condExp_of_stronglyMeasurable (𝓕.le r) hYr ir
    filter_upwards [h0, h1] with ω e0 e1
    have e1' : μ[fun ω => Λ u ω * V u ω - Λ r ω * V r ω | 𝓕 r] ω =
        μ[fun ω => Λ u ω * V u ω | 𝓕 r] ω - Λ r ω * V r ω := by
      rw [show (fun ω => Λ u ω * V u ω - Λ r ω * V r ω) =
        (fun ω => Λ u ω * V u ω) - fun ω => Λ r ω * V r ω from rfl, e1, Pi.sub_apply, h2]
    rw [e1'] at e0
    simp only [Pi.zero_apply] at e0
    linarith
  · subst hru'
    rw [condExp_of_stronglyMeasurable (𝓕.le r) hYr ir]

omit hm in
/-- **Cochrane (2023), A1.5, p. 566: the expectation of `ΛW` is constant on `[s, t]`.** Under
the zero-surplus pricing condition on `[s, t]`, `0 ≤ s`, `E[Λ_uW_u] = E[Λ_sW_s]` for every
`u ∈ [s, t]` (`martingale_W` integrated). -/
theorem integral_W_eq
    (hm : ItoDiscountModelMS μ 𝓕 W Λ V aΛ σΛ aV σV (fun _ _ => 0) s t CV CVσ CVb)
    (hBM : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration μ W 𝓕)
    (hs : 0 ≤ s) {u : ℝ} (hu : u ∈ Set.Icc s t) :
    ∫ ω, Λ u ω * V u ω ∂μ = ∫ ω, Λ s ω * V s ω ∂μ := by
  have : IsProbabilityMeasure μ := hBM.isGaussianProcess.isProbabilityMeasure
  rw [← integral_condExp (𝓕.le s) (f := fun ω => Λ u ω * V u ω),
    integral_congr_ae (hm.martingale_W hBM hWm h𝓕 hs le_rfl hu.1 hu.2)]

end ItoDiscountModelMS

end Cochrane.Generality.TidyR10DiscountMS
