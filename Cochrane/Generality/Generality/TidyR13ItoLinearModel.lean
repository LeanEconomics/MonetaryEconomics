/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Generality.TidyR13ItoForecast
import Generality.TidyR8StochasticNews

/-!
# The forecast-path field of `StochLinearEqm`, derived from an Itô model

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 3, §3.6.3, pp. 76–79,
eqs. (3.42)–(3.51). `TidyR8StochasticNews.StochLinearEqm` ASSUMES (field
`TidyR8StochasticNews.StochLinearEqm.path`) that for every
date `u` and almost every state the forecast paths `τ ↦ F^x_u(τ)` (versions of `E_u x_τ`) form a
linearised equilibrium from `u` (`ContinuousLinear.Eqm.LinearEqm`). Here that field is DERIVED
from an Itô-process model of the value of debt and the bond price.

## The Itô linear model (`ItoLinearModel`)

On a filtered probability space carrying a Brownian motion `W`:
* the value of debt `v` is an Itô process on every `[0, T]`,
  `dv = (rv + (R^n − π − r) − s̃)dt + H^v dW` (the flow (3.42)), and the bond price `q` is one,
  `dq = ((R^n − r) + (r + ω)(q − 1))dt + H^q dW` (the bond identity (3.48)), both with
  mean-square continuous, square-integrable, possibly unbounded coefficients
  (`TidyR12SDEProcess.ItoProcessMS`); no bound and no path regularity is asked of `v`, `q`,
  `H^v`, `H^q`, and the drifts need only be mean-square continuous;
* the value split `v = q + b − 1` holds a.s. at every date `τ ≥ 0`; `v`, `q`, `b` are adapted and
  integrable at every date (as `StochLinearEqm` asks);
* the expected nominal return `R^n`, inflation `π` and surplus `s̃` are integrable, with given
  versions `F^{R^n}_u(τ)`, `F^π_u(τ)`, `F^s̃_u(τ)` of their forecasts (`τ ≥ u ≥ 0`) whose paths
  are a.s. continuous in `τ` on all of `ℝ` (the values for `τ < u` are free, e.g. `F_u(u)`);
* the expected paths satisfy the integrability conditions of (3.43) and (3.49) on `(u, ∞)`, and
  the transversality conditions in conditional-expectation form,
  `e^{−rn}E_u v_n → 0` and `e^{−(r+ω)n}(E_u q_n − 1) → 0` as `n → ∞` through the integers (a
  statement about countably many conditional expectations, so it does not depend on the chosen
  versions).

## Main results

* `forecastV`, `forecastQ`, `forecastB`: explicit versions of `E_u v_τ`, `E_u q_τ`, `E_u b_τ`,
  `F^v_u(τ) = e^{rτ}(e^{−ru}v_u + ∫_u^τ e^{−rθ}(F^{R^n} − F^π − r − F^s̃)_u(θ)dθ)` and
  `F^q_u(τ) = 1 + e^{(r+ω)τ}(e^{−(r+ω)u}(q_u − 1) + ∫_u^τ e^{−(r+ω)θ}(F^{R^n}_u(θ) − r)dθ)`.
* `ItoLinearModel.forecast_v`, `ItoLinearModel.forecast_q`, `ItoLinearModel.forecast_b`: they ARE
  versions of the conditional expectations (`TidyR13ItoForecast.condExp_linear_ito`: product
  rule with `e^{−aθ}` plus conditional Fubini for the drift plus `E_u ∫H dW = 0`).
* **`ItoLinearModel.path`**: for every `u ≥ 0` and a.e. state, the forecast paths form a
  linearised equilibrium from `u`: the flow and bond ODEs hold at every `τ` (`HasDerivAt`), the
  value split, both transversality conditions and the three integrabilities.
* **`ItoLinearModel.toStochLinearEqm`**: every Itô linear model is a `StochLinearEqm`, so (3.46),
  (3.50), (3.51) (`TidyR8StochasticNews.StochLinearEqm.revision_value`,
  `TidyR8StochasticNews.StochLinearEqm.revision_bond`,
  `TidyR8StochasticNews.StochLinearEqm.revision_weighted_inflation`) hold for it with no
  forecast-path assumption.

Non-vacuity with nonzero diffusion: `TidyR13ItoLinearGBM`.
-/

namespace Cochrane.Generality.TidyR13ItoLinearModel

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.Generality.TidyR7BrownianTools Cochrane.Generality.TidyR7BrownianQV
  Cochrane.Generality.TidyR12SDEProcess Cochrane.Generality.TidyR13ItoForecast
  Cochrane.Generality.TidyR8StochasticNews Cochrane.Generality.ContinuousLinear
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ## Linearity of versions -/

/-- Cochrane (2023), §3.6.3, p. 77 (linearity of `E_u`): versions of `E_u A`, `E_u B`, `E_u C`
give the version `F_A − F_B − k − F_C` of `E_u[A − B − k − C]`. -/
theorem version_sub_sub_sub {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {A B C FA FB FC : Ω → ℝ} (iA : Integrable A μ) (iB : Integrable B μ)
    (iC : Integrable C μ) (hA : FA =ᵐ[μ] μ[A | m]) (hB : FB =ᵐ[μ] μ[B | m])
    (hC : FC =ᵐ[μ] μ[C | m]) (k : ℝ) :
    (fun x => FA x - FB x - k - FC x) =ᵐ[μ] μ[fun x => A x - B x - k - C x | m] := by
  have e : (fun x => A x - B x - k - C x) = A - B - (fun _ => k) - C := rfl
  rw [e]
  filter_upwards [condExp_sub (m := m) ((iA.sub iB).sub (integrable_const k)) iC,
    condExp_sub (m := m) (iA.sub iB) (integrable_const k), condExp_sub (m := m) iA iB,
    hA, hB, hC] with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.sub_apply, condExp_const hm, h4, h5, h6]

/-- Cochrane (2023), §3.6.3, p. 78 (linearity of `E_u`): a version of `E_u A` gives the version
`F_A − k` of `E_u[A − k]`. -/
theorem version_sub_const {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {A FA : Ω → ℝ} (iA : Integrable A μ) (hA : FA =ᵐ[μ] μ[A | m]) (k : ℝ) :
    (fun x => FA x - k) =ᵐ[μ] μ[fun x => A x - k | m] := by
  have e : (fun x => A x - k) = A - (fun _ => k) := rfl
  rw [e]
  filter_upwards [condExp_sub (m := m) iA (integrable_const k), hA] with x h1 h2
  rw [h1, Pi.sub_apply, condExp_const hm, h2]

/-! ## The model -/

/-- Cochrane (2023), §3.6.3, (3.42), p. 76: the forecast `F^v_u(τ)` of the value of debt, the
solution of the expected flow `y' = ry + (F^{R^n} − F^π − r) − F^s̃` from `y(u) = v_u`. -/
noncomputable def forecastV (r : ℝ) (v : ℝ → Ω → ℝ) (FRn Finfl Fs : ℝ → ℝ → Ω → ℝ)
    (u τ : ℝ) (x : Ω) : ℝ :=
  linForecast r u (v u x) (fun θ => FRn u θ x - Finfl u θ x - r - Fs u θ x) τ

/-- Cochrane (2023), §3.6.3, (3.48), p. 78: the forecast `F^q_u(τ)` of the bond price, the
solution of the expected bond identity `y' = (F^{R^n} − r) + (r + ω)(y − 1)` from `y(u) = q_u`. -/
noncomputable def forecastQ (r ω : ℝ) (q : ℝ → Ω → ℝ) (FRn : ℝ → ℝ → Ω → ℝ) (u τ : ℝ)
    (x : Ω) : ℝ :=
  1 + linForecast (r + ω) u (q u x - 1) (fun θ => FRn u θ x - r) τ

/-- Cochrane (2023), §3.6.3, pp. 76–77: the forecast of the real face value from the value
split, `F^b = F^v − F^q + 1`. -/
noncomputable def forecastB (r ω : ℝ) (v q : ℝ → Ω → ℝ) (FRn Finfl Fs : ℝ → ℝ → Ω → ℝ)
    (u τ : ℝ) (x : Ω) : ℝ :=
  forecastV r v FRn Finfl Fs u τ x - forecastQ r ω q FRn u τ x + 1

variable (μ : Measure Ω) (𝓕 : Filtration ℝ mΩ) (W : ℝ≥0 → Ω → ℝ) (r ω : ℝ)
  (v q b Rn infl s Hv Hq : ℝ → Ω → ℝ) (FRn Finfl Fs : ℝ → ℝ → Ω → ℝ)

/-- **Cochrane (2023), §3.6.3, (3.42)–(3.49), pp. 76–78: the linearised fiscal economy driven by
a Brownian motion.** The value of debt and the bond price are Itô processes with the drifts of
the flow (3.42) and the bond identity (3.48) and arbitrary mean-square continuous diffusions
`H^v`, `H^q`; the value split holds; `R^n`, `π`, `s̃` are integrable with forecast versions that
are a.s. continuous in the horizon; expected paths satisfy the integrability conditions of
(3.43), (3.49) and the transversality conditions `e^{−rn}E_u v_n → 0`,
`e^{−(r+ω)n}(E_u q_n − 1) → 0` (`n ∈ ℕ`). -/
structure ItoLinearModel where
  bm : IsPreBrownianReal W μ
  wMeas : ∀ t, Measurable (W t)
  filt : BMFiltration μ W 𝓕
  itoV : ∀ T, ItoProcessMS μ 𝓕 W v
    (fun τ x => r * v τ x + (Rn τ x - infl τ x - r) - s τ x) Hv 0 T
  itoQ : ∀ T, ItoProcessMS μ 𝓕 W q (fun τ x => (Rn τ x - r) + (r + ω) * (q τ x - 1)) Hq 0 T
  value : ∀ τ, 0 ≤ τ → v τ =ᵐ[μ] fun x => q τ x + b τ x - 1
  adV : ∀ u, StronglyMeasurable[𝓕 u] (v u)
  adQ : ∀ u, StronglyMeasurable[𝓕 u] (q u)
  adB : ∀ u, StronglyMeasurable[𝓕 u] (b u)
  intV : ∀ u, Integrable (v u) μ
  intQ : ∀ u, Integrable (q u) μ
  intB : ∀ u, Integrable (b u) μ
  intRn : ∀ τ, 0 ≤ τ → Integrable (Rn τ) μ
  intInfl : ∀ τ, 0 ≤ τ → Integrable (infl τ) μ
  intS : ∀ τ, 0 ≤ τ → Integrable (s τ) μ
  fcRn : ∀ u τ, 0 ≤ u → u ≤ τ → FRn u τ =ᵐ[μ] μ[Rn τ | 𝓕 u]
  fcInfl : ∀ u τ, 0 ≤ u → u ≤ τ → Finfl u τ =ᵐ[μ] μ[infl τ | 𝓕 u]
  fcS : ∀ u τ, 0 ≤ u → u ≤ τ → Fs u τ =ᵐ[μ] μ[s τ | 𝓕 u]
  contF : ∀ u, 0 ≤ u → ∀ᵐ x ∂μ, Continuous (fun τ => FRn u τ x) ∧
    Continuous (fun τ => Finfl u τ x) ∧ Continuous (fun τ => Fs u τ x)
  intFS : ∀ u, 0 ≤ u → ∀ᵐ x ∂μ,
    IntegrableOn (fun τ => Real.exp (-(r * τ)) * Fs u τ x) (Set.Ioi u)
  intFR : ∀ u, 0 ≤ u → ∀ᵐ x ∂μ,
    IntegrableOn (fun τ => Real.exp (-(r * τ)) * (FRn u τ x - Finfl u τ x - r)) (Set.Ioi u)
  intFN : ∀ u, 0 ≤ u → ∀ᵐ x ∂μ,
    IntegrableOn (fun τ => Real.exp (-((r + ω) * τ)) * (FRn u τ x - r)) (Set.Ioi u)
  tvcV : ∀ u, 0 ≤ u → ∀ᵐ x ∂μ,
    Tendsto (fun n : ℕ => Real.exp (-(r * n)) * μ[v n | 𝓕 u] x) atTop (𝓝 0)
  tvcQ : ∀ u, 0 ≤ u → ∀ᵐ x ∂μ,
    Tendsto (fun n : ℕ => Real.exp (-((r + ω) * n)) * (μ[q n | 𝓕 u] x - 1)) atTop (𝓝 0)

variable {μ 𝓕 W r ω v q b Rn infl s Hv Hq FRn Finfl Fs}

namespace ItoLinearModel

variable (M : ItoLinearModel μ 𝓕 W r ω v q b Rn infl s Hv Hq FRn Finfl Fs)
include M

/-- **Cochrane (2023), §3.6.3, (3.42), (3.44), p. 76: `F^v_u(τ)` is a version of `E_u v_τ`**
(`0 ≤ u ≤ τ`): the expected value of debt follows the expected flow. -/
theorem forecast_v {u τ : ℝ} (hu : 0 ≤ u) (huτ : u ≤ τ) :
    forecastV r v FRn Finfl Fs u τ =ᵐ[μ] μ[v τ | 𝓕 u] := by
  have : IsProbabilityMeasure μ := M.bm.isGaussianProcess.isProbabilityMeasure
  have hX := (M.itoV τ).mono M.bm M.wMeas M.filt le_rfl hu huτ le_rfl
  have e : (fun τ x => r * v τ x + (Rn τ x - infl τ x - r) - s τ x) =
      fun θ y => r * (v θ y - 0) + (Rn θ y - infl θ y - r - s θ y) := by
    funext θ y
    ring
  rw [e] at hX
  have hG : ∀ θ ∈ Set.Icc u τ, (fun x => FRn u θ x - Finfl u θ x - r - Fs u θ x) =ᵐ[μ]
      μ[fun x => Rn θ x - infl θ x - r - s θ x | 𝓕 u] := fun θ hθ =>
    version_sub_sub_sub (𝓕.le u) (M.intRn θ (hu.trans hθ.1)) (M.intInfl θ (hu.trans hθ.1))
      (M.intS θ (hu.trans hθ.1)) (M.fcRn u θ hu hθ.1) (M.fcInfl u θ hu hθ.1)
      (M.fcS u θ hu hθ.1) r
  have hGc : ∀ᵐ x ∂μ, ContinuousOn (fun θ => FRn u θ x - Finfl u θ x - r - Fs u θ x)
      (Set.Icc u τ) := by
    filter_upwards [M.contF u hu] with x hx
    exact (((hx.1.sub hx.2.1).sub continuous_const).sub hx.2.2).continuousOn
  have h := condExp_linear_ito M.bm M.wMeas M.filt hu huτ hX hG hGc
  filter_upwards [h] with x hx
  rw [hx]
  simp [forecastV]

/-- **Cochrane (2023), §3.6.3, (3.48), p. 78: `F^q_u(τ)` is a version of `E_u q_τ`**
(`0 ≤ u ≤ τ`): the expected bond price follows the expected bond identity. -/
theorem forecast_q {u τ : ℝ} (hu : 0 ≤ u) (huτ : u ≤ τ) :
    forecastQ r ω q FRn u τ =ᵐ[μ] μ[q τ | 𝓕 u] := by
  have : IsProbabilityMeasure μ := M.bm.isGaussianProcess.isProbabilityMeasure
  have hX := (M.itoQ τ).mono M.bm M.wMeas M.filt le_rfl hu huτ le_rfl
  have e : (fun τ x => (Rn τ x - r) + (r + ω) * (q τ x - 1)) =
      fun θ y => (r + ω) * (q θ y - 1) + (Rn θ y - r) := by
    funext θ y
    ring
  rw [e] at hX
  have hG : ∀ θ ∈ Set.Icc u τ, (fun x => FRn u θ x - r) =ᵐ[μ]
      μ[fun x => Rn θ x - r | 𝓕 u] := fun θ hθ =>
    version_sub_const (𝓕.le u) (M.intRn θ (hu.trans hθ.1)) (M.fcRn u θ hu hθ.1) r
  have hGc : ∀ᵐ x ∂μ, ContinuousOn (fun θ => FRn u θ x - r) (Set.Icc u τ) := by
    filter_upwards [M.contF u hu] with x hx
    exact (hx.1.sub continuous_const).continuousOn
  have h := condExp_linear_ito M.bm M.wMeas M.filt hu huτ hX hG hGc
  filter_upwards [h] with x hx
  rw [hx]
  rfl

/-- Cochrane (2023), §3.6.3, pp. 76–77: `F^b_u(τ) = F^v_u(τ) − F^q_u(τ) + 1` is a version of
`E_u b_τ` (`0 ≤ u ≤ τ`), by the value split. -/
theorem forecast_b {u τ : ℝ} (hu : 0 ≤ u) (huτ : u ≤ τ) :
    forecastB r ω v q FRn Finfl Fs u τ =ᵐ[μ] μ[b τ | 𝓕 u] := by
  have : IsProbabilityMeasure μ := M.bm.isGaussianProcess.isProbabilityMeasure
  have hb : b τ =ᵐ[μ] v τ - q τ + fun _ => (1 : ℝ) := by
    filter_upwards [M.value τ (hu.trans huτ)] with x hx
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith
  filter_upwards [condExp_congr_ae (m := 𝓕 u) hb,
    condExp_add (m := 𝓕 u) ((M.intV τ).sub (M.intQ τ)) (integrable_const (1 : ℝ)),
    condExp_sub (m := 𝓕 u) (M.intV τ) (M.intQ τ), M.forecast_v hu huτ, M.forecast_q hu huτ]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, Pi.sub_apply, condExp_const (𝓕.le u), ← h4, ← h5]
  rfl

/-- **Cochrane (2023), §3.6.3, (3.42)–(3.49), pp. 76–78: the forecast paths of an Itô linear
model form a linearised equilibrium.** For every `u ≥ 0` and a.e. state, `τ ↦ F^x_u(τ)` satisfy
the flow (3.42) and bond (3.48) ODEs at every `τ`, the value split at `u`, both transversality
conditions and the integrabilities: the field `StochLinearEqm.path`, derived. -/
theorem path {u : ℝ} (hu : 0 ≤ u) :
    ∀ᵐ x ∂μ, Eqm.LinearEqm r ω u (fun τ => forecastV r v FRn Finfl Fs u τ x)
      (fun τ => forecastQ r ω q FRn u τ x) (fun τ => forecastB r ω v q FRn Finfl Fs u τ x)
      (fun τ => FRn u τ x) (fun τ => Finfl u τ x) (fun τ => Fs u τ x) := by
  have hV : ∀ᵐ x ∂μ, ∀ n : ℕ, u ≤ n → forecastV r v FRn Finfl Fs u n x = μ[v n | 𝓕 u] x := by
    refine ae_all_iff.2 fun n => ?_
    by_cases h : u ≤ n
    · filter_upwards [M.forecast_v hu h] with x hx
      exact fun _ => hx
    · exact ae_of_all _ fun x h' => absurd h' h
  have hQ : ∀ᵐ x ∂μ, ∀ n : ℕ, u ≤ n → forecastQ r ω q FRn u n x = μ[q n | 𝓕 u] x := by
    refine ae_all_iff.2 fun n => ?_
    by_cases h : u ≤ n
    · filter_upwards [M.forecast_q hu h] with x hx
      exact fun _ => hx
    · exact ae_of_all _ fun x h' => absurd h' h
  have hev : ∀ᶠ n : ℕ in atTop, u ≤ n := by
    filter_upwards [eventually_ge_atTop ⌈u⌉₊] with n hn
    exact Nat.ceil_le.1 hn
  filter_upwards [M.contF u hu, M.intFS u hu, M.intFR u hu, M.intFN u hu, M.tvcV u hu,
    M.tvcQ u hu, hV, hQ] with x hc hS hR hN htv htq hVx hQx
  have hGv : Continuous fun θ => FRn u θ x - Finfl u θ x - r - Fs u θ x :=
    ((hc.1.sub hc.2.1).sub continuous_const).sub hc.2.2
  have hGq : Continuous fun θ => FRn u θ x - r := hc.1.sub continuous_const
  have iV : IntegrableOn (fun θ => Real.exp (-(r * θ)) *
      (FRn u θ x - Finfl u θ x - r - Fs u θ x)) (Set.Ioi u) :=
    (hR.sub hS).congr_fun (fun θ _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have tV : Tendsto (fun n : ℕ => Real.exp (-(r * n)) *
      linForecast r u (v u x) (fun θ => FRn u θ x - Finfl u θ x - r - Fs u θ x) n)
      atTop (𝓝 0) := by
    refine htv.congr' ?_
    filter_upwards [hev] with n hn
    rw [← hVx n hn]
    rfl
  have tQ : Tendsto (fun n : ℕ => Real.exp (-((r + ω) * n)) *
      linForecast (r + ω) u (q u x - 1) (fun θ => FRn u θ x - r) n) atTop (𝓝 0) := by
    refine htq.congr' ?_
    filter_upwards [hev] with n hn
    rw [← hQx n hn]
    simp only [forecastQ]
    ring
  exact
    { flow := fun τ _ => (hasDerivAt_linForecast hGv r u (v u x) τ).congr_deriv
        (by simp only [forecastV]; ring)
      bond := fun τ _ => ((hasDerivAt_linForecast hGq (r + ω) u (q u x - 1) τ).const_add
        1).congr_deriv (by simp only [forecastQ]; ring)
      value := by simp only [forecastB]; ring
      tvcV := tendsto_linForecast_of_nat iV tV
      tvcQ := by
        have h := tendsto_linForecast_of_nat hN tQ
        refine h.congr fun T => ?_
        simp only [forecastQ]
        ring
      intS := hS
      intR := hR
      intN := hN }

/-- **Cochrane (2023), §3.6.3, (3.42)–(3.51), pp. 76–79: an Itô linear model is a stochastic
linearised equilibrium**, with the forecast versions `forecastV`, `forecastQ`, `forecastB` and
the given `F^{R^n}`, `F^π`, `F^s̃`. The field `StochLinearEqm.path` is no longer an
assumption: (3.46), (3.50), (3.51) (`StochLinearEqm.revision_value`, `StochLinearEqm.revision_bond`,
`StochLinearEqm.revision_weighted_inflation`) hold in every Itô linear model. -/
theorem toStochLinearEqm :
    StochLinearEqm μ 𝓕 r ω v q b Rn infl s (forecastV r v FRn Finfl Fs) (forecastQ r ω q FRn)
      (forecastB r ω v q FRn Finfl Fs) FRn Finfl Fs where
  fcV _ _ hu huτ := M.forecast_v hu huτ
  fcQ _ _ hu huτ := M.forecast_q hu huτ
  fcB _ _ hu huτ := M.forecast_b hu huτ
  fcRn := M.fcRn
  fcInfl := M.fcInfl
  fcS := M.fcS
  path _ hu := M.path hu
  value := M.value
  adV := M.adV
  adQ := M.adQ
  adB := M.adB
  intV := M.intV
  intQ := M.intQ
  intB := M.intB

/-- **Cochrane (2023), (3.46), p. 77, in an Itô linear model:** for `0 ≤ t₀ ≤ t`, a.s.
`v_t − E_{t₀}v_t = ∫_0^∞ e^{−rτ}Δs̃_{t+τ}dτ − ∫_0^∞ e^{−rτ}ΔR'_{t+τ}dτ` with
`Δ = F_t − F_{t₀}` (`StochLinearEqm.revision_value` applied to
`ItoLinearModel.toStochLinearEqm`). -/
theorem revision_value {t₀ t : ℝ} (h0 : 0 ≤ t₀) (h : t₀ ≤ t) :
    ∀ᵐ x ∂μ, v t x - μ[v t | 𝓕 t₀] x =
      (∫ τ in Set.Ioi 0, Real.exp (-(r * τ)) * (Fs t (t + τ) x - Fs t₀ (t + τ) x)) -
        ∫ τ in Set.Ioi 0, Real.exp (-(r * τ)) *
          ((FRn t (t + τ) x - Finfl t (t + τ) x) - (FRn t₀ (t + τ) x - Finfl t₀ (t + τ) x)) := by
  have : IsProbabilityMeasure μ := M.bm.isGaussianProcess.isProbabilityMeasure
  exact M.toStochLinearEqm.revision_value h0 h

end ItoLinearModel

end Cochrane.Generality.TidyR13ItoLinearModel
