/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Generality.TidyR13ItoLinearGBM

/-!
# The AR(1) fiscal-inflation economy as an Itô linear model

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 3, §3.6.3, pp. 76–79.
`TidyR8StochasticNews.fiscalInflation` verified the forecast-path field of `StochLinearEqm` by
hand for the economy `v = q = b = 1`, `R^n = r`, `s̃ = r + x`, `π = −x`, `x` the AR(1) surplus
deviation `dx = −ηx dt + σ dε` (`TidyR8OUPresentValue.ouPath`). Here the same economy is an
`TidyR13ItoLinearModel.ItoLinearModel` (`fiscalInflation_itoModel`), so its forecast paths come
out of `TidyR13ItoLinearModel.ItoLinearModel.toStochLinearEqm`
(`fiscalInflation_stochLinearEqm`); the derived forecast of the value of debt is the constant
`1` (`forecastV_fiscalInflation`), the forecast used in `TidyR8StochasticNews.fiscalInflation`.
`bmPath_fiscalInflation_itoModel` is the instance on the constructed motion.
-/

namespace Cochrane.Generality.TidyR13ItoLinearAR1

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.Generality.TidyR7BrownianTools Cochrane.Generality.TidyR7BrownianQV
  Cochrane.Generality.TidyR7ItoInnovation Cochrane.Generality.TidyR12SDEProcess
  Cochrane.Generality.TidyR13ItoForecast Cochrane.Generality.TidyR13ItoLinearModel
  Cochrane.Generality.TidyR13ItoLinearGBM Cochrane.Generality.TidyR8StochasticNews
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-- **Cochrane (2023), §3.6.3, pp. 76–79: the AR(1) fiscal-inflation economy is an Itô linear
model.** With `x = ouPath` (`dx = −ηx dt + σ dε`), `v = q = b = 1` (no diffusion), `R^n = r`,
`π = −x`, `s̃ = r + x`, forecasts `F^{R^n} = r`, `F^π_u(τ) = −e^{−η(τ−u)}x_u`,
`F^s̃_u(τ) = r + e^{−η(τ−u)}x_u`, for `r > 0`, `r + η > 0`, every `ω` and a motion with continuous
paths. -/
theorem fiscalInflation_itoModel (hBM : IsPreBrownianReal W μ) (hWm : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) (hcont : ∀ x, Continuous fun t => W t x) {r η : ℝ}
    (hr : 0 < r) (hrη : 0 < r + η) (ω σ s0 : ℝ) :
    ItoLinearModel μ 𝓕 W r ω (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => r)
      (fun τ x => -TidyR8OUPresentValue.ouPath W η σ s0 τ x)
      (fun τ x => r + TidyR8OUPresentValue.ouPath W η σ s0 τ x) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ _ => r) (fun u τ x => -ouForecast μ 𝓕 W η σ s0 u τ x)
      (fun u τ x => r + ouForecast μ 𝓕 W η σ s0 u τ x) := by
  have : IsProbabilityMeasure μ := hBM.isGaussianProcess.isProbabilityMeasure
  have hfx : ∀ u τ, 0 ≤ u → u ≤ τ → μ[TidyR8OUPresentValue.ouPath W η σ s0 τ | 𝓕 u] =ᵐ[μ]
      ouForecast μ 𝓕 W η σ s0 u τ := fun u τ hu huτ => by
    filter_upwards [condExp_congr_ae (m := 𝓕 u)
      (TidyR8OUPresentValue.ouPath_ae_eq hBM hWm h𝓕 hcont η σ s0 (hu.trans huτ)),
      ou_condExp hBM hWm h𝓕 η σ s0 hu huτ] with x h1 h2
    rw [h1, h2]
    rfl
  have hint : ∀ τ, 0 ≤ τ → Integrable (TidyR8OUPresentValue.ouPath W η σ s0 τ) μ :=
    fun τ hτ => (TidyR8OUPresentValue.integrable_ou hBM hWm h𝓕 η σ s0 τ).congr
      (TidyR8OUPresentValue.ouPath_ae_eq hBM hWm h𝓕 hcont η σ s0 hτ).symm
  have hz : ∀ (u : ℝ) (f : ℝ → ℝ), (∀ τ, f τ = 0) → IntegrableOn f (Set.Ioi u) := fun u f hf =>
    IntegrableOn.congr_fun (integrableOn_zero (s := Set.Ioi u) (μ := volume))
      (fun τ _ => (hf τ).symm) measurableSet_Ioi
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(r * n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
  exact
    { bm := hBM
      wMeas := hWm
      filt := h𝓕
      itoV := fun T => by
        have e : (fun τ x => r * 1 + (r - -TidyR8OUPresentValue.ouPath W η σ s0 τ x - r) -
            (r + TidyR8OUPresentValue.ouPath W η σ s0 τ x)) = fun (_ : ℝ) (_ : Ω) => (0 : ℝ) := by
          funext τ x
          ring
        rw [e]
        exact itoProcessMS_const hBM hWm h𝓕 le_rfl 1
      itoQ := fun T => by
        have e : (fun (τ : ℝ) (_ : Ω) => (r - r) + (r + ω) * (1 - 1)) = fun _ _ => (0 : ℝ) := by
          funext τ x
          ring
        rw [e]
        exact itoProcessMS_const hBM hWm h𝓕 le_rfl 1
      value := fun _ _ => ae_of_all _ fun _ => by ring
      adV := fun _ => stronglyMeasurable_const
      adQ := fun _ => stronglyMeasurable_const
      adB := fun _ => stronglyMeasurable_const
      intV := fun _ => integrable_const _
      intQ := fun _ => integrable_const _
      intB := fun _ => integrable_const _
      intRn := fun _ _ => integrable_const _
      intInfl := fun τ hτ => (hint τ hτ).neg
      intS := fun τ hτ => (integrable_const r).add (hint τ hτ)
      fcRn := fun u _ _ _ => by rw [condExp_const (𝓕.le u)]
      fcInfl := fun u τ hu huτ => by
        have e : (fun x => -TidyR8OUPresentValue.ouPath W η σ s0 τ x) =
            -TidyR8OUPresentValue.ouPath W η σ s0 τ := rfl
        rw [e]
        filter_upwards [condExp_neg (μ := μ) (TidyR8OUPresentValue.ouPath W η σ s0 τ) (𝓕 u),
          hfx u τ hu huτ] with x h1 h2
        rw [h1, Pi.neg_apply, h2]
      fcS := fun u τ hu huτ => by
        have e : (fun x => r + TidyR8OUPresentValue.ouPath W η σ s0 τ x) =
            (fun _ => r) + TidyR8OUPresentValue.ouPath W η σ s0 τ := rfl
        rw [e]
        filter_upwards [condExp_add (m := 𝓕 u) (integrable_const r) (hint τ (hu.trans huτ)),
          hfx u τ hu huτ] with x h1 h2
        rw [h1, Pi.add_apply, condExp_const (𝓕.le u), h2]
      contF := fun u _ => ae_of_all _ fun x =>
        ⟨continuous_const, by unfold ouForecast; fun_prop, by unfold ouForecast; fun_prop⟩
      intFS := fun u _ => ae_of_all _ fun x =>
        integrableOn_forecast hr hrη r (ou μ 𝓕 W η σ s0 u x) u
      intFR := fun u _ => ae_of_all _ fun x =>
        (integrableOn_forecast hr hrη 0 (ou μ 𝓕 W η σ s0 u x) u).congr_fun
          (fun τ _ => by simp only [ouForecast]; ring) measurableSet_Ioi
      intFN := fun u _ => ae_of_all _ fun x => hz u _ fun τ => by ring
      tvcV := fun u _ => ae_of_all _ fun x => by
        refine hexp.congr fun n => ?_
        simp [condExp_const (𝓕.le u)]
      tvcQ := fun u _ => ae_of_all _ fun x => by
        refine tendsto_const_nhds.congr fun n => ?_
        rw [condExp_const (𝓕.le u)]
        ring }

/-- **Cochrane (2023), §3.6.3, pp. 76–79: the AR(1) fiscal-inflation economy is a stochastic
linearised equilibrium with derived forecast paths** (`fiscalInflation_itoModel`,
`TidyR13ItoLinearModel.ItoLinearModel.toStochLinearEqm`); compare the hand-verified
`TidyR8StochasticNews.fiscalInflation`. -/
theorem fiscalInflation_stochLinearEqm (hBM : IsPreBrownianReal W μ)
    (hWm : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration μ W 𝓕)
    (hcont : ∀ x, Continuous fun t => W t x) {r η : ℝ} (hr : 0 < r) (hrη : 0 < r + η)
    (ω σ s0 : ℝ) :
    StochLinearEqm μ 𝓕 r ω (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => r)
      (fun τ x => -TidyR8OUPresentValue.ouPath W η σ s0 τ x)
      (fun τ x => r + TidyR8OUPresentValue.ouPath W η σ s0 τ x)
      (forecastV r (fun _ _ => 1) (fun _ _ _ => r) (fun u τ x => -ouForecast μ 𝓕 W η σ s0 u τ x)
        (fun u τ x => r + ouForecast μ 𝓕 W η σ s0 u τ x))
      (forecastQ r ω (fun _ _ => 1) (fun _ _ _ => r))
      (forecastB r ω (fun _ _ => 1) (fun _ _ => 1) (fun _ _ _ => r)
        (fun u τ x => -ouForecast μ 𝓕 W η σ s0 u τ x)
        (fun u τ x => r + ouForecast μ 𝓕 W η σ s0 u τ x))
      (fun _ _ _ => r) (fun u τ x => -ouForecast μ 𝓕 W η σ s0 u τ x)
      (fun u τ x => r + ouForecast μ 𝓕 W η σ s0 u τ x) :=
  (fiscalInflation_itoModel hBM hWm h𝓕 hcont hr hrη ω σ s0).toStochLinearEqm

/-- Cochrane (2023), §3.6.3, p. 77: in the AR(1) fiscal-inflation economy the derived forecast
of the value of debt is the constant `1`: the expected flow `y' = ry − r`, `y(u) = 1`, stays at
`1` (the forecast assumed in `TidyR8StochasticNews.fiscalInflation`). -/
theorem forecastV_fiscalInflation (r η σ s0 u τ : ℝ) (x : Ω) :
    forecastV r (fun _ _ => 1) (fun _ _ _ => r) (fun u τ x => -ouForecast μ 𝓕 W η σ s0 u τ x)
      (fun u τ x => r + ouForecast μ 𝓕 W η σ s0 u τ x) u τ x = 1 := by
  have e : (fun θ => Real.exp (-(r * θ)) * (r - -ouForecast μ 𝓕 W η σ s0 u θ x - r -
      (r + ouForecast μ 𝓕 W η σ s0 u θ x))) = fun θ => -(r * Real.exp (-(r * θ))) := by
    funext θ
    ring
  have hE : Real.exp (r * τ) * Real.exp (-(r * τ)) = 1 := by rw [← Real.exp_add]; simp
  simp only [forecastV, linForecast]
  rw [e, intervalIntegral.integral_neg, integral_mul_exp_neg]
  linear_combination hE

/-- **Cochrane (2023), §3.6.3, pp. 76–79 (non-vacuity on the constructed motion).** On `bmPath`
with its natural filtration the AR(1) fiscal-inflation economy is an Itô linear model
(`r > 0`, `r + η > 0`). -/
theorem bmPath_fiscalInflation_itoModel {r η : ℝ} (hr : 0 < r) (hrη : 0 < r + η)
    (ω σ s0 : ℝ) :
    ItoLinearModel TidyR7BrownianSchauder.gaussSeq TidyR7ItoDiscountFactorCex.bmF
      TidyR7BrownianExist.bmPath r ω (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
      (fun _ _ => r) (fun τ x => -TidyR8OUPresentValue.ouPath TidyR7BrownianExist.bmPath η σ s0 τ x)
      (fun τ x => r + TidyR8OUPresentValue.ouPath TidyR7BrownianExist.bmPath η σ s0 τ x)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ _ => r)
      (fun u τ x => -ouForecast TidyR7BrownianSchauder.gaussSeq TidyR7ItoDiscountFactorCex.bmF
        TidyR7BrownianExist.bmPath η σ s0 u τ x)
      (fun u τ x => r + ouForecast TidyR7BrownianSchauder.gaussSeq
        TidyR7ItoDiscountFactorCex.bmF TidyR7BrownianExist.bmPath η σ s0 u τ x) :=
  fiscalInflation_itoModel TidyR7BrownianExist.isPreBrownianReal_bmPath
    TidyR7BrownianExist.measurable_bmPath
    (bmFiltrationReal_isBM TidyR7BrownianExist.isPreBrownianReal_bmPath
      TidyR7BrownianExist.measurable_bmPath) TidyR7BrownianExist.continuous_bmPath hr hrη ω σ s0

end Cochrane.Generality.TidyR13ItoLinearAR1
