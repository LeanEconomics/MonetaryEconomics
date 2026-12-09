/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Generality.TidyR13ItoLinearModel
import Generality.TidyR12SDEGBM

/-!
# A stochastic linearised equilibrium with a diffusive value of debt

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 3, §3.6.3, pp. 76–79
(non-vacuity of `TidyR13ItoLinearModel.ItoLinearModel` with a nonzero diffusion).

## The economy

Fix `r`, `ω`, `κ`, `σ` with `m = κ + σ²/2 < r`. The value of debt is the geometric Brownian
motion `v_τ = exp(κτ + σW_τ)` (`dv = mv dt + σv dW`, `TidyR12SDEGBM.gbm`), the bond price is
`q = 1`, the face value `b = v`, `R^n = r`, `π = 0`, and surpluses are proportional to the value
of debt, `s̃ = (r − m)v`. The flow (3.42) reads `dv = (rv − s̃)dt + σv dW = mv dt + σv dW`; the
forecasts are `E_u s̃_τ = (r − m)e^{m(τ−u)}v_u`; the present value of expected surpluses is
`∫_0^∞ e^{−rτ}(r − m)e^{mτ}v_u dτ = v_u`.

## Main results

* `gbmModel`: for every Brownian motion with a Brownian filtration this is an
  `ItoLinearModel` (diffusion `σv`, unbounded, so the mean-square class is needed);
  `gbmEconomy_stochLinearEqm`: hence a `StochLinearEqm` with the derived forecast paths.
* `bmPath_gbmModel`: the instance on the constructed motion `bmPath`.
* `gbm_diffusion_ne_zero`: the diffusion of `v` vanishes nowhere when `σ ≠ 0`.
* **`bmPath_gbm_revision_pos`**: for `σ ≠ 0`, `t > 0`, the revision of the value of debt has
  positive mean square, `E[(v_t − E_0 v_t)²] = e^{2mt}(e^{σ²t} − 1) > 0`
  (`integral_gbm_revision_sq`), so the news identity (3.46)
  (`TidyR13ItoLinearModel.ItoLinearModel.revision_value`) is not vacuous.
-/

namespace Cochrane.Generality.TidyR13ItoLinearGBM

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.Generality.TidyR7BrownianTools Cochrane.Generality.TidyR7BrownianQV
  Cochrane.Generality.TidyR7ItoSums Cochrane.Generality.TidyR7ItoIntegral
  Cochrane.Generality.TidyR7ItoUnbounded Cochrane.Generality.TidyR7ItoProducts
  Cochrane.Generality.TidyR12SDEProcess Cochrane.Generality.TidyR12SDEGauss
  Cochrane.Generality.TidyR12SDEGBM Cochrane.Generality.TidyR13ItoForecast
  Cochrane.Generality.TidyR13ItoLinearModel Cochrane.Generality.TidyR8StochasticNews
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-- Cochrane (2023), §3.6.3, p. 77 (non-vacuity): the value of debt
`v_τ = exp(κτ + σ(W_τ − W_0))`, a geometric Brownian motion from `v_0 = 1`. -/
noncomputable def debtValue (W : ℝ≥0 → Ω → ℝ) (κ σ : ℝ) : ℝ → Ω → ℝ :=
  gbm W (fun _ => 1) 0 κ σ

/-- Cochrane (2023), §3.6.3, p. 77 (non-vacuity): the surplus forecast
`F^s̃_u(τ) = (r − m)e^{m(τ−u)}v_u`, `m = κ + σ²/2`. -/
noncomputable def surplusForecast (W : ℝ≥0 → Ω → ℝ) (r κ σ u τ : ℝ) (x : Ω) : ℝ :=
  (r - (κ + σ ^ 2 / 2)) * (Real.exp ((κ + σ ^ 2 / 2) * (τ - u)) * debtValue W κ σ u x)

/-- Cochrane (2023), §3.6.3, p. 77: before date `0` the value of debt is deterministic,
`v_u = e^{κu}` for `u ≤ 0` (the motion is frozen at `W_0`). -/
theorem debtValue_of_nonpos (κ σ : ℝ) {u : ℝ} (hu : u ≤ 0) :
    debtValue W κ σ u = fun _ => Real.exp (κ * u) := by
  funext x
  simp [debtValue, gbm, incr, bmReal, Real.toNNReal_of_nonpos hu]

/-- Cochrane (2023), §3.6.3, p. 77: `v` is adapted at every date. -/
theorem adapted_debtValue (h𝓕 : BMFiltration μ W 𝓕) (κ σ u : ℝ) :
    StronglyMeasurable[𝓕 u] (debtValue W κ σ u) := by
  rcases le_or_gt 0 u with hu | hu
  · exact stronglyMeasurable_gbm h𝓕 stronglyMeasurable_const hu
  · rw [debtValue_of_nonpos κ σ hu.le]
    exact stronglyMeasurable_const

/-- Cochrane (2023), §3.6.3, p. 77: `v_u` is integrable at every date. -/
theorem integrable_debtValue (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) (κ σ u : ℝ) : Integrable (debtValue W κ σ u) μ := by
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  rcases le_or_gt 0 u with hu | hu
  · exact (memLp_gbm hB hW h𝓕 le_rfl (memLp_const 1) stronglyMeasurable_const hu).integrable
      one_le_two
  · rw [debtValue_of_nonpos κ σ hu.le]
    exact integrable_const _

/-- Cochrane (2023), §3.6.3, (3.44), p. 77: `E_u v_τ = e^{m(τ−u)}v_u` for `0 ≤ u ≤ τ`,
`m = κ + σ²/2` (restart the geometric Brownian motion at `u`,
`TidyR12SDEGBM.condExp_gbm`). -/
theorem condExp_debtValue (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) (κ σ : ℝ) {u τ : ℝ} (hu : 0 ≤ u) (huτ : u ≤ τ) :
    μ[debtValue W κ σ τ | 𝓕 u] =ᵐ[μ]
      fun x => Real.exp ((κ + σ ^ 2 / 2) * (τ - u)) * debtValue W κ σ u x := by
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  have e : debtValue W κ σ τ = gbm W (debtValue W κ σ u) u κ σ τ := by
    funext x
    simp only [debtValue]
    rw [gbm_step u τ x]
    rfl
  rw [e]
  filter_upwards [condExp_gbm (κ := κ) (σ := σ) hB hW h𝓕 hu
    (memLp_gbm hB hW h𝓕 le_rfl (memLp_const 1) stronglyMeasurable_const hu)
    (adapted_debtValue h𝓕 κ σ u) huτ] with x hx
  refine hx.trans ?_
  rw [congrFun gbm_self x]
  rfl

/-- Cochrane (2023), §3.6.3, p. 78 (non-vacuity): a constant is an Itô process with mean-square
continuous coefficients, zero drift and zero diffusion, on every `[s, t]`, `0 ≤ s`. -/
theorem itoProcessMS_const (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) {s t : ℝ} (hs : 0 ≤ s) (k : ℝ) :
    ItoProcessMS μ 𝓕 W (fun _ _ => k) (fun _ _ => 0) (fun _ _ => 0) s t := by
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  refine ⟨fun _ _ => stronglyMeasurable_const, memLp_const k,
    msIntegrand_const stronglyMeasurable_const (memLp_const 0),
    msIntegrand_const stronglyMeasurable_const (memLp_const 0), fun u hu => ?_⟩
  have h0 : dtInt μ 𝓕 (fun _ _ => (0 : ℝ)) s u =ᵐ[μ] 0 := dtInt_of_eq_zero fun _ _ _ => rfl
  have hz := itoInt_const hB hW h𝓕 hs hu.1 (c := fun _ => (0 : ℝ)) stronglyMeasurable_const
    (C := 0) (fun _ => by simp)
  filter_upwards [h0, hz] with ω h1 h2
  change k = k + dtInt μ 𝓕 (fun _ _ => (0 : ℝ)) s u ω + itoInt μ 𝓕 W (fun _ _ => 0) s u ω
  rw [h1, h2]
  simp

/-- **Cochrane (2023), §3.6.3, (3.42)–(3.49), pp. 76–78 (non-vacuity of `ItoLinearModel` with
a nonzero diffusion).** For `m = κ + σ²/2 < r` and any `ω`, the economy `v = exp(κτ + σW_τ)`,
`q = 1`, `b = v`, `R^n = r`, `π = 0`, `s̃ = (r − m)v` (diffusion `σv` of `v`), with forecasts
`F^{R^n} = r`, `F^π = 0`, `F^s̃_u(τ) = (r − m)e^{m(τ−u)}v_u`, is an Itô linear model. -/
theorem gbmModel (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) {r κ σ : ℝ} (hm : κ + σ ^ 2 / 2 < r) (ω : ℝ) :
    ItoLinearModel μ 𝓕 W r ω (debtValue W κ σ) (fun _ _ => 1) (debtValue W κ σ)
      (fun _ _ => r) (fun _ _ => 0) (fun τ x => (r - (κ + σ ^ 2 / 2)) * debtValue W κ σ τ x)
      (fun τ x => σ * debtValue W κ σ τ x) (fun _ _ => 0) (fun _ _ _ => r) (fun _ _ _ => 0)
      (surplusForecast W r κ σ) := by
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  set m := κ + σ ^ 2 / 2 with hmdef
  have hrm : 0 < r - m := sub_pos.2 hm
  have iV := integrable_debtValue hB hW h𝓕 κ σ
  have hFs : ∀ u τ, 0 ≤ u → u ≤ τ → surplusForecast W r κ σ u τ =ᵐ[μ]
      μ[fun x => (r - m) * debtValue W κ σ τ x | 𝓕 u] := by
    intro u τ hu huτ
    have e : (fun x => (r - m) * debtValue W κ σ τ x) = (r - m) • debtValue W κ σ τ := rfl
    rw [e]
    filter_upwards [condExp_smul (μ := μ) (r - m) (debtValue W κ σ τ) (𝓕 u),
      condExp_debtValue hB hW h𝓕 κ σ hu huτ] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    rfl
  have hz : ∀ (u : ℝ) (f : ℝ → ℝ), (∀ τ, f τ = 0) → IntegrableOn f (Set.Ioi u) := fun u f hf =>
    IntegrableOn.congr_fun (integrableOn_zero (s := Set.Ioi u) (μ := volume))
      (fun τ _ => (hf τ).symm) measurableSet_Ioi
  exact
    { bm := hB
      wMeas := hW
      filt := h𝓕
      itoV := fun T => by
        have e : (fun τ x => r * debtValue W κ σ τ x + (r - 0 - r) -
            (r - m) * debtValue W κ σ τ x) =
            fun u ω => (κ + σ ^ 2 / 2) * gbm W (fun _ => 1) 0 κ σ u ω := by
          funext τ x
          simp only [debtValue, hmdef]
          ring
        rw [e]
        exact gbm_itoProcessMS hB hW h𝓕 le_rfl (memLp_const 1) stronglyMeasurable_const T
      itoQ := fun T => by
        have e : (fun (τ : ℝ) (_ : Ω) => (r - r) + (r + ω) * (1 - 1)) = fun _ _ => (0 : ℝ) := by
          funext τ x
          ring
        rw [e]
        exact itoProcessMS_const hB hW h𝓕 le_rfl 1
      value := fun _ _ => ae_of_all _ fun _ => by ring
      adV := adapted_debtValue h𝓕 κ σ
      adQ := fun _ => stronglyMeasurable_const
      adB := adapted_debtValue h𝓕 κ σ
      intV := iV
      intQ := fun _ => integrable_const _
      intB := iV
      intRn := fun _ _ => integrable_const _
      intInfl := fun _ _ => integrable_const _
      intS := fun τ _ => (iV τ).const_mul _
      fcRn := fun u _ _ _ => by rw [condExp_const (𝓕.le u)]
      fcInfl := fun u _ _ _ => by rw [condExp_const (𝓕.le u)]
      fcS := hFs
      contF := fun u _ => ae_of_all _ fun x =>
        ⟨continuous_const, continuous_const, by unfold surplusForecast; fun_prop⟩
      intFS := fun u _ => ae_of_all _ fun x => by
        have i := (integrableOn_exp_mul_Ioi (a := -(r - m)) (by linarith) u).mul_const
          ((r - m) * (Real.exp (-(m * u)) * debtValue W κ σ u x))
        refine IntegrableOn.congr_fun i (fun τ _ => ?_) measurableSet_Ioi
        have e : Real.exp (-(r * τ)) * Real.exp (m * (τ - u)) =
            Real.exp (-(r - m) * τ) * Real.exp (-(m * u)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
        simp only [surplusForecast, ← hmdef]
        linear_combination (-((r - m) * debtValue W κ σ u x)) * e
      intFR := fun u _ => ae_of_all _ fun x => hz u _ fun τ => by ring
      intFN := fun u _ => ae_of_all _ fun x => hz u _ fun τ => by ring
      tvcV := fun u hu => by
        have hV : ∀ᵐ x ∂μ, ∀ n : ℕ, u ≤ n → μ[debtValue W κ σ n | 𝓕 u] x =
            Real.exp (m * (n - u)) * debtValue W κ σ u x := by
          refine ae_all_iff.2 fun n => ?_
          by_cases h : u ≤ n
          · filter_upwards [condExp_debtValue hB hW h𝓕 κ σ hu h] with x hx
            exact fun _ => hx
          · exact ae_of_all _ fun x h' => absurd h' h
        filter_upwards [hV] with x hx
        have hlim : Tendsto (fun n : ℕ => Real.exp (-((r - m) * n)) *
            (Real.exp (-(m * u)) * debtValue W κ σ u x)) atTop (𝓝 0) := by
          have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_natCast_atTop_atTop.const_mul_atTop hrm)
          simpa using h1.mul_const (Real.exp (-(m * u)) * debtValue W κ σ u x)
        refine hlim.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈u⌉₊] with n hn
        rw [hx n (Nat.ceil_le.1 hn)]
        have e : Real.exp (-((r - m) * n)) * Real.exp (-(m * u)) =
            Real.exp (-(r * n)) * Real.exp (m * (n - u)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
        linear_combination (debtValue W κ σ u x) * e
      tvcQ := fun u _ => ae_of_all _ fun x => by
        refine tendsto_const_nhds.congr fun n => ?_
        rw [condExp_const (𝓕.le u)]
        ring }

/-- **Cochrane (2023), §3.6.3, (3.42)–(3.51), pp. 76–79: the diffusive economy is a stochastic
linearised equilibrium** whose forecast paths are derived, not assumed (`gbmModel`,
`TidyR13ItoLinearModel.ItoLinearModel.toStochLinearEqm`). -/
theorem gbmEconomy_stochLinearEqm (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) {r κ σ : ℝ} (hm : κ + σ ^ 2 / 2 < r) (ω : ℝ) :
    StochLinearEqm μ 𝓕 r ω (debtValue W κ σ) (fun _ _ => 1) (debtValue W κ σ)
      (fun _ _ => r) (fun _ _ => 0) (fun τ x => (r - (κ + σ ^ 2 / 2)) * debtValue W κ σ τ x)
      (forecastV r (debtValue W κ σ) (fun _ _ _ => r) (fun _ _ _ => 0)
        (surplusForecast W r κ σ))
      (forecastQ r ω (fun _ _ => 1) (fun _ _ _ => r))
      (forecastB r ω (debtValue W κ σ) (fun _ _ => 1) (fun _ _ _ => r) (fun _ _ _ => 0)
        (surplusForecast W r κ σ))
      (fun _ _ _ => r) (fun _ _ _ => 0) (surplusForecast W r κ σ) :=
  (gbmModel hB hW h𝓕 hm ω).toStochLinearEqm

/-- Cochrane (2023), §3.6.3, p. 77 (non-vacuity): the diffusion `σv` of the value of debt
vanishes nowhere when `σ ≠ 0` (`v > 0`, `TidyR12SDEGBM.gbm_pos`). -/
theorem gbm_diffusion_ne_zero {κ σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ) (x : Ω) :
    σ * debtValue W κ σ τ x ≠ 0 :=
  mul_ne_zero hσ (gbm_pos (fun _ => one_pos) τ x).ne'

/-- **Cochrane (2023), (3.46), p. 77 (non-vacuity): the revision of the value of debt in the
diffusive economy.** For `t ≥ 0`, `E[(v_t − E_0 v_t)²] = e^{2mt}(e^{σ²t} − 1)`,
`m = κ + σ²/2`. -/
theorem integral_gbm_revision_sq (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) (κ σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, (debtValue W κ σ t x - μ[debtValue W κ σ t | 𝓕 0] x) ^ 2 ∂μ =
      Real.exp (2 * (κ + σ ^ 2 / 2) * t) * (Real.exp (σ ^ 2 * t) - 1) := by
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  have hm2 := memLp_exp_incr hB hW le_rfl ht κ σ
  have hv : debtValue W κ σ t = fun x => Real.exp (κ * (t - 0) + σ * incr W 0 t x) := by
    funext x
    simp [debtValue, gbm]
  have h0 : debtValue W κ σ 0 = fun _ => 1 := by
    funext x
    simp [debtValue, gbm, incr_self]
  have hae : (fun x => (debtValue W κ σ t x - μ[debtValue W κ σ t | 𝓕 0] x) ^ 2) =ᵐ[μ]
      fun x => Real.exp (κ * (t - 0) + σ * incr W 0 t x) ^ 2 -
        2 * Real.exp ((κ + σ ^ 2 / 2) * (t - 0)) * Real.exp (κ * (t - 0) + σ * incr W 0 t x) +
        Real.exp ((κ + σ ^ 2 / 2) * (t - 0)) ^ 2 := by
    filter_upwards [condExp_debtValue hB hW h𝓕 κ σ le_rfl ht] with x hx
    rw [hx, h0, hv]
    ring
  rw [integral_congr_ae hae]
  have iE2 : Integrable (fun x => Real.exp (κ * (t - 0) + σ * incr W 0 t x) ^ 2) μ :=
    hm2.integrable_sq
  have iE : Integrable (fun x => Real.exp (κ * (t - 0) + σ * incr W 0 t x)) μ :=
    hm2.integrable one_le_two
  have iE' : Integrable (fun x => 2 * Real.exp ((κ + σ ^ 2 / 2) * (t - 0)) *
      Real.exp (κ * (t - 0) + σ * incr W 0 t x)) μ := iE.const_mul _
  have i1 : Integrable (fun x => Real.exp (κ * (t - 0) + σ * incr W 0 t x) ^ 2 -
      2 * Real.exp ((κ + σ ^ 2 / 2) * (t - 0)) * Real.exp (κ * (t - 0) + σ * incr W 0 t x)) μ :=
    iE2.sub iE'
  rw [integral_add i1 (integrable_const _), integral_sub iE2 iE', integral_const_mul,
    integral_exp_incr_sq hB le_rfl ht κ σ, integral_exp_incr hB le_rfl ht κ σ]
  simp only [integral_const, probReal_univ, one_smul]
  have e1 : Real.exp ((2 * κ + 2 * σ ^ 2) * (t - 0)) =
      Real.exp (2 * (κ + σ ^ 2 / 2) * t) * Real.exp (σ ^ 2 * t) := by
    rw [← Real.exp_add]
    ring_nf
  have e2 : Real.exp ((κ + σ ^ 2 / 2) * (t - 0)) * Real.exp ((κ + σ ^ 2 / 2) * (t - 0)) =
      Real.exp (2 * (κ + σ ^ 2 / 2) * t) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e1]
  linear_combination (-1 : ℝ) * e2

/-- **Cochrane (2023), (3.46), p. 77 (non-vacuity on the constructed motion): the news is
genuine.** On `bmPath` with its natural filtration, for `σ ≠ 0` and `t > 0`, the revision of the
value of debt in the diffusive economy has positive mean square,
`E[(v_t − E_0 v_t)²] > 0`. -/
theorem bmPath_gbm_revision_pos (κ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {t : ℝ} (ht : 0 < t) :
    0 < ∫ x, (debtValue TidyR7BrownianExist.bmPath κ σ t x -
      TidyR7BrownianSchauder.gaussSeq[debtValue TidyR7BrownianExist.bmPath κ σ t |
        TidyR7ItoDiscountFactorCex.bmF 0] x) ^ 2 ∂TidyR7BrownianSchauder.gaussSeq := by
  rw [integral_gbm_revision_sq TidyR7BrownianExist.isPreBrownianReal_bmPath
    TidyR7BrownianExist.measurable_bmPath
    (bmFiltrationReal_isBM TidyR7BrownianExist.isPreBrownianReal_bmPath
      TidyR7BrownianExist.measurable_bmPath) κ σ ht.le]
  refine mul_pos (Real.exp_pos _) (sub_pos.2 (Real.one_lt_exp_iff.2 ?_))
  have := sq_pos_of_ne_zero hσ
  positivity

/-- **Cochrane (2023), §3.6.3, pp. 76–78 (non-vacuity on the constructed motion).** On `bmPath`
with its natural filtration, the diffusive economy (`σ` arbitrary, `κ + σ²/2 < r`) is an Itô
linear model. -/
theorem bmPath_gbmModel {r κ σ : ℝ} (hm : κ + σ ^ 2 / 2 < r) (ω : ℝ) :
    ItoLinearModel TidyR7BrownianSchauder.gaussSeq TidyR7ItoDiscountFactorCex.bmF
      TidyR7BrownianExist.bmPath r ω (debtValue TidyR7BrownianExist.bmPath κ σ) (fun _ _ => 1)
      (debtValue TidyR7BrownianExist.bmPath κ σ) (fun _ _ => r) (fun _ _ => 0)
      (fun τ x => (r - (κ + σ ^ 2 / 2)) * debtValue TidyR7BrownianExist.bmPath κ σ τ x)
      (fun τ x => σ * debtValue TidyR7BrownianExist.bmPath κ σ τ x) (fun _ _ => 0)
      (fun _ _ _ => r) (fun _ _ _ => 0) (surplusForecast TidyR7BrownianExist.bmPath r κ σ) :=
  gbmModel TidyR7BrownianExist.isPreBrownianReal_bmPath TidyR7BrownianExist.measurable_bmPath
    (bmFiltrationReal_isBM TidyR7BrownianExist.isPreBrownianReal_bmPath
      TidyR7BrownianExist.measurable_bmPath) hm ω

end Cochrane.Generality.TidyR13ItoLinearGBM
