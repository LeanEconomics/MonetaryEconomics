/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Generality.TidyR10DiscountMS
import Generality.TidyR12SDEGBM
import Generality.TidyR9PositiveDiscount
import Generality.TidyR9MartingaleDrift

/-!
# A positive discount factor with a KNOWN rate, a non-constant positive martingale `ΛW`, and the
bracket-free step failing on every `[s, t]`

Cochrane (2023), *The Fiscal Theory of the Price Level*, Online Appendix A1.5, pp. 565–566
(`E_t[d(Λ_tW_t)] = 0`, written `E_t[dΛ/Λ + dW/W + dΛdW/(ΛW)] = 0`), and Chapter 3, §3.6,
(3.35), p. 74. The positive economies of `TidyR9PositiveDiscount` had bounded coefficients:
economy W⁺ (`Λ = 2 + sin B`, `W = 1/Λ`) has the CONSTANT martingale `ΛW = 1`, its rate is random,
and the bracket-free failure was shown on `[0, t]` only. Here, with the Itô processes with
mean-square continuous coefficients of `TidyR12SDEProcess` and geometric Brownian motion
(`TidyR12SDEGBM`), all on the constructed Brownian motion `bmPath` (`B` read on `ℝ`):

## The discount factor (`gbmΛ`)

`Λ_u = e^{−ru}·exp(σB_u − σ²u/2)`: `dΛ = −rΛ dt + σΛ dW` with a KNOWN constant rate `r`
(`gbmΛ_itoProcessMS`, `gbmΛ_eq_sdeSol`), `Λ > 0` for every `σ`, date and state (`gbmΛ_pos`),
and `E_s[Λ_t] = e^{−r(t − s)}Λ_s` (`gbmΛ_condExp`).

## The cumulative return (`gwW`, horizon `T`)

`W_u = a e^{ru} + c e^{(r+½)u − T/2} sin(B_u − σu + φ)`, an Itô process with bounded coefficients
on every `[s, t] ⊆ [0, T]` (`gw_ito`; Itô's formula with time,
`TidyR9ItoFormulaVariants.itoProcess_comp_time`), with drift `rW − σσ_W` and diffusion
`σ_W = c e^{(r+½)u − T/2} cos(B_u − σu + φ)`. The pricing condition
`Λ a_W + W a_Λ + σ_Λσ_W = 0` holds identically (`gwModel`), so `ΛW` is a martingale
(`gw_martingale`).

## Main results (`a = 2`, `c = 1`, `φ = 0`)

* `gw_bounds`: on `[0, T]`, `e^{ru} ≤ W ≤ 3e^{ru}`, `Λ > 0`, `ΛW > 0`.
* **`gw_not_const`**: for `σ ≠ 0` and `0 < t ≤ T`, `Λ_tW_t` is NOT a.s. equal to `Λ_0W_0 = 2`:
  the positive martingale `ΛW` is not constant (Gaussian law of `B_t`).
* `gw_bracket_mean`: `E[σ_Λσ_W(u)] = σc e^{−T/2}cos φ` for `u ∈ [0, T]` (from the martingale
  property of a second economy with `a = 0`, `φ + π/2`); **`gw_bookForm_fails`**: the step
  without the covariation fails on EVERY `[s, t]`, `0 ≤ s < t ≤ T`, for `σ ≠ 0`, `c ≠ 0`,
  `cos φ ≠ 0`.
* **`gw_headline`**.
-/

namespace Cochrane.Generality.TidyR10PositiveGBM

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.Generality.TidyR7StieltjesSums Cochrane.Generality.TidyR7BrownianTools
  Cochrane.Generality.TidyR7BrownianQV Cochrane.Generality.TidyR7ItoL2
  Cochrane.Generality.TidyR7ItoSums Cochrane.Generality.TidyR7ItoIntegral
  Cochrane.Generality.TidyR7ItoUnbounded Cochrane.Generality.TidyR7ItoProducts
  Cochrane.Generality.TidyR7ItoProcess Cochrane.Generality.TidyR7ItoProductRule
  Cochrane.Generality.TidyR7BrownianExist Cochrane.Generality.TidyR7BrownianSchauder
  Cochrane.Generality.TidyR7ItoDiscountFactorCex Cochrane.Generality.TidyR9ItoFormula
  Cochrane.Generality.TidyR9ItoFormulaVariants Cochrane.Generality.TidyR9PositiveDiscount
  Cochrane.Generality.TidyR9MartingaleDrift Cochrane.Generality.TidyR12SDEProcess
  Cochrane.Generality.TidyR12SDEExist Cochrane.Generality.TidyR12SDEGBM
  Cochrane.Generality.TidyR10DiscountMS
open scoped ENNReal NNReal

/-! ## The discount factor -/

/-- Cochrane (2023), A1.5, p. 566, and §3.6, (3.35), p. 74 (a positive discount factor with a
known rate): **`Λ_u = e^{−ru}exp(σB_u − σ²u/2)`**, geometric Brownian motion from `Λ_0 = 1`
(`TidyR12SDEGBM.gbm` with `κ = −r − σ²/2`). -/
noncomputable abbrev gbmΛ (r σ : ℝ) : ℝ → (ℕ → ℝ) → ℝ :=
  gbm bmPath (fun _ => 1) 0 (-r - σ ^ 2 / 2) σ

/-- Cochrane (2023), A1.5, p. 566: **`Λ_u = e^{−ru}·exp(σB_u − σ²u/2)`** for every date and
state. -/
theorem gbmΛ_eq (r σ u : ℝ) (ω : ℕ → ℝ) :
    gbmΛ r σ u ω = Real.exp (-(r * u)) * Real.exp (σ * bmReal bmPath u ω - σ ^ 2 / 2 * u) := by
  simp only [gbm, incr, bmReal_bmPath_zero, sub_zero, one_mul]
  rw [← Real.exp_add]
  ring_nf

/-- **Cochrane (2023), A1.5, p. 566: `Λ > 0`** for every `r`, `σ`, date and state. -/
theorem gbmΛ_pos (r σ u : ℝ) (ω : ℕ → ℝ) : 0 < gbmΛ r σ u ω :=
  gbm_pos (fun _ => one_pos) u ω

/-- Cochrane (2023), A1.5, p. 566: `Λ_0 = 1`. -/
theorem gbmΛ_zero (r σ : ℝ) (ω : ℕ → ℝ) : gbmΛ r σ 0 ω = 1 := by
  rw [gbmΛ_eq]
  simp [bmReal_bmPath_zero]

/-- **Cochrane (2023), A1.5, p. 566, and §3.6, (3.35), p. 74: `dΛ = −rΛ dt + σΛ dW`.** For every
`r`, `σ` and horizon `T`, `Λ` is an Itô process with mean-square continuous coefficients on
`[0, T]` (`TidyR12SDEProcess.ItoProcessMS`) with drift `−rΛ` (the known constant rate `r`) and
the unbounded diffusion `σΛ`. An instance of `TidyR12SDEGBM.gbm_itoProcessMS`. -/
theorem gbmΛ_itoProcessMS (r σ T : ℝ) :
    ItoProcessMS gaussSeq bmF bmPath (gbmΛ r σ) (fun u ω => -(r * gbmΛ r σ u ω))
      (fun u ω => σ * gbmΛ r σ u ω) 0 T := by
  have := isProb
  have hBM := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hBM measurable_bmPath
  have h := gbm_itoProcessMS (κ := -r - σ ^ 2 / 2) (σ := σ) hBM measurable_bmPath h𝓕 le_rfl
    (ξ := fun _ => 1) (memLp_const 1) stronglyMeasurable_const T
  have e : (fun u ω => (-r - σ ^ 2 / 2 + σ ^ 2 / 2) * gbmΛ r σ u ω) =
      fun u ω => -(r * gbmΛ r σ u ω) := funext fun u => funext fun ω => by ring
  rw [e] at h
  exact h

/-- **Cochrane (2023), A1.5, p. 566: `Λ` solves the SDE `dX = −rX dt + σX dW`, `X_0 = 1`**: on
every `[0, T]`, `Λ_t` is a.s. the Picard solution `TidyR12SDEExist.sdeSol` (unique among
mean-square continuous solutions). An instance of `TidyR12SDEGBM.gbm_eq_sdeSol`. -/
theorem gbmΛ_eq_sdeSol (r σ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∀ t ∈ Set.Icc 0 T, gbmΛ r σ t =ᵐ[gaussSeq]
      sdeSol gaussSeq bmF bmPath (fun _ x => -r * x) (fun _ x => σ * x) (fun _ => 1) 0 t := by
  have := isProb
  have hBM := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hBM measurable_bmPath
  have h := gbm_eq_sdeSol (κ := -r - σ ^ 2 / 2) (σ := σ) hBM measurable_bmPath h𝓕 le_rfl
    (ξ := fun _ => 1) (memLp_const 1) stronglyMeasurable_const hT
  have e : (fun (_ : ℝ) (x : ℝ) => (-r - σ ^ 2 / 2 + σ ^ 2 / 2) * x) = fun _ x => -r * x :=
    funext fun _ => funext fun x => by ring
  rw [e] at h
  exact h

/-- **Cochrane (2023), A1.5, p. 566, and §3.6, (3.35), p. 74: the known rate.** For
`0 ≤ s ≤ t`, `E_s[Λ_t] = e^{−r(t − s)}Λ_s` a.s.: the riskless rate `−E_t[dΛ/Λ]/dt = r` is the
constant `r` (`TidyR12SDEGBM.condExp_gbm` restarted at `s`). -/
theorem gbmΛ_condExp (r σ : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    gaussSeq[gbmΛ r σ t | bmF s] =ᵐ[gaussSeq]
      fun ω => Real.exp (-r * (t - s)) * gbmΛ r σ s ω := by
  have := isProb
  have hBM := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hBM measurable_bmPath
  have hG := gbm_ms (κ := -r - σ ^ 2 / 2) (σ := σ) hBM measurable_bmPath h𝓕 le_rfl
    (ξ := fun _ => 1) (memLp_const 1) stronglyMeasurable_const (s + t)
  have hξ : StronglyMeasurable[bmF s] (gbmΛ r σ s) := hG.adapted s ⟨hs, by linarith⟩
  have hξ2 : MemLp (gbmΛ r σ s) 2 gaussSeq := hG.memLp s ⟨hs, by linarith⟩
  have e : gbmΛ r σ t = gbm bmPath (gbmΛ r σ s) s (-r - σ ^ 2 / 2) σ t :=
    funext fun ω => gbm_step (W := bmPath) (ξ := fun _ => 1) (s := 0) (κ := -r - σ ^ 2 / 2)
      (σ := σ) s t ω
  rw [e]
  filter_upwards [condExp_gbm hBM measurable_bmPath h𝓕 hs hξ2 hξ hst] with ω h
  rw [h, congrFun gbm_self ω]
  ring_nf

/-- **Cochrane (2023), A1.5, p. 566: headline for the discount factor.** For every `r`, `σ`
and horizon `T ≥ 0`: `Λ > 0` everywhere, `dΛ = −rΛ dt + σΛ dW` on `[0, T]`, `Λ` is the SDE
solution, and `E_s[Λ_t] = e^{−r(t − s)}Λ_s` for `0 ≤ s ≤ t`. -/
theorem gbmΛ_headline (r σ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (∀ u ω, 0 < gbmΛ r σ u ω) ∧
    ItoProcessMS gaussSeq bmF bmPath (gbmΛ r σ) (fun u ω => -(r * gbmΛ r σ u ω))
      (fun u ω => σ * gbmΛ r σ u ω) 0 T ∧
    (∀ t ∈ Set.Icc 0 T, gbmΛ r σ t =ᵐ[gaussSeq]
      sdeSol gaussSeq bmF bmPath (fun _ x => -r * x) (fun _ x => σ * x) (fun _ => 1) 0 t) ∧
    ∀ s t, 0 ≤ s → s ≤ t → gaussSeq[gbmΛ r σ t | bmF s] =ᵐ[gaussSeq]
      fun ω => Real.exp (-r * (t - s)) * gbmΛ r σ s ω :=
  ⟨gbmΛ_pos r σ, gbmΛ_itoProcessMS r σ T, gbmΛ_eq_sdeSol r σ hT,
    fun _ _ hs hst => gbmΛ_condExp r σ hs hst⟩

/-! ## The cumulative return -/

/-- Cochrane (2023), A1.5, p. 566 (the cumulative return as a function of time and the
Brownian motion): `f(u, x) = a e^{ru} + c e^{(r+½)u − T/2} sin(x − σu + φ)`. -/
noncomputable def gwF (r σ T a c φ : ℝ) (u x : ℝ) : ℝ :=
  a * Real.exp (r * u) + c * Real.exp ((r + 1 / 2) * u - T / 2) * Real.sin (x - σ * u + φ)

/-- Cochrane (2023), A1.5, p. 566: the time derivative `∂f/∂u` of `gwF`. -/
noncomputable def gwFt (r σ T a c φ : ℝ) (u x : ℝ) : ℝ :=
  a * r * Real.exp (r * u)
    + c * (r + 1 / 2) * Real.exp ((r + 1 / 2) * u - T / 2) * Real.sin (x - σ * u + φ)
    - c * σ * Real.exp ((r + 1 / 2) * u - T / 2) * Real.cos (x - σ * u + φ)

/-- Cochrane (2023), A1.5, p. 566: the space derivative `∂f/∂x` of `gwF` (the diffusion of
`W` per unit of `dB`). -/
noncomputable def gwFx (r σ T c φ : ℝ) (u x : ℝ) : ℝ :=
  c * Real.exp ((r + 1 / 2) * u - T / 2) * Real.cos (x - σ * u + φ)

/-- Cochrane (2023), A1.5, p. 566: the second space derivative `∂²f/∂x²` of `gwF`. -/
noncomputable def gwFxx (r σ T c φ : ℝ) (u x : ℝ) : ℝ :=
  -(c * Real.exp ((r + 1 / 2) * u - T / 2) * Real.sin (x - σ * u + φ))

/-- Cochrane (2023), A1.5, p. 566: `∂f/∂u = gwFt`. -/
theorem hasDerivAt_gwF_time (r σ T a c φ u x : ℝ) :
    HasDerivAt (fun u => gwF r σ T a c φ u x) (gwFt r σ T a c φ u x) u := by
  have h1 : HasDerivAt (fun u => Real.exp (r * u)) (Real.exp (r * u) * (r * 1)) u :=
    ((hasDerivAt_id u).const_mul r).exp
  have h2 : HasDerivAt (fun u => Real.exp ((r + 1 / 2) * u - T / 2))
      (Real.exp ((r + 1 / 2) * u - T / 2) * ((r + 1 / 2) * 1)) u :=
    (((hasDerivAt_id u).const_mul (r + 1 / 2)).sub_const (T / 2)).exp
  have h3 : HasDerivAt (fun u => Real.sin (x - σ * u + φ))
      (Real.cos (x - σ * u + φ) * (-(σ * 1))) u :=
    ((((hasDerivAt_id u).const_mul σ).const_sub x).add_const φ).sin
  have h := (h1.const_mul a).add ((h2.const_mul c).mul h3)
  refine h.congr_deriv ?_
  simp only [gwFt]
  ring

/-- Cochrane (2023), A1.5, p. 566: `∂f/∂x = gwFx`. -/
theorem hasDerivAt_gwF_space (r σ T a c φ u x : ℝ) :
    HasDerivAt (gwF r σ T a c φ u) (gwFx r σ T c φ u x) x := by
  have h3 : HasDerivAt (fun x => Real.sin (x - σ * u + φ)) (Real.cos (x - σ * u + φ) * 1) x :=
    (((hasDerivAt_id x).sub_const (σ * u)).add_const φ).sin
  have h := (h3.const_mul (c * Real.exp ((r + 1 / 2) * u - T / 2))).const_add
    (a * Real.exp (r * u))
  refine HasDerivAt.congr_deriv (f := fun x => a * Real.exp (r * u) +
    c * Real.exp ((r + 1 / 2) * u - T / 2) * Real.sin (x - σ * u + φ)) h ?_
  simp only [gwFx]
  ring

/-- Cochrane (2023), A1.5, p. 566: `∂²f/∂x² = gwFxx`. -/
theorem hasDerivAt_gwFx_space (r σ T c φ u x : ℝ) :
    HasDerivAt (gwFx r σ T c φ u) (gwFxx r σ T c φ u x) x := by
  have h3 : HasDerivAt (fun x => Real.cos (x - σ * u + φ)) (-Real.sin (x - σ * u + φ) * 1) x :=
    (((hasDerivAt_id x).sub_const (σ * u)).add_const φ).cos
  have h := h3.const_mul (c * Real.exp ((r + 1 / 2) * u - T / 2))
  refine HasDerivAt.congr_deriv (f := fun x =>
    c * Real.exp ((r + 1 / 2) * u - T / 2) * Real.cos (x - σ * u + φ)) h ?_
  simp only [gwFxx]
  ring

/-- Cochrane (2023), A1.5, p. 566: on `0 ≤ u ≤ T` both exponentials of `gwF` are at most
`e^{|r|T}`. -/
theorem gw_exp_le {r T u : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) :
    Real.exp (r * u) ≤ Real.exp (|r| * T) ∧
      Real.exp ((r + 1 / 2) * u - T / 2) ≤ Real.exp (|r| * T) := by
  have h1 : r * u ≤ |r| * T :=
    (mul_le_mul_of_nonneg_right (le_abs_self r) hu0).trans
      (mul_le_mul_of_nonneg_left huT (abs_nonneg r))
  exact ⟨Real.exp_le_exp.2 h1, Real.exp_le_exp.2 (by linarith)⟩

/-- Cochrane (2023), A1.5, p. 566: `|k e g| ≤ |k| K` when `0 ≤ e ≤ K` and `|g| ≤ 1`. -/
theorem abs_mul_mul_le {k e g K : ℝ} (he : 0 ≤ e) (heK : e ≤ K) (hg : |g| ≤ 1) :
    |k * e * g| ≤ |k| * K := by
  rw [abs_mul, abs_mul, abs_of_nonneg he]
  calc |k| * e * |g| ≤ |k| * K * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left heK (abs_nonneg k)) hg (abs_nonneg _)
          (mul_nonneg (abs_nonneg k) (he.trans heK))
    _ = |k| * K := mul_one _

/-! ## The economy -/

/-- Cochrane (2023), A1.5, p. 566 (the economy): the cumulative return
`W_u = a e^{ru} + c e^{(r+½)u − T/2} sin(B_u − σu + φ)`. -/
noncomputable abbrev gwW (r σ T a c φ : ℝ) : ℝ → (ℕ → ℝ) → ℝ :=
  fun u ω => gwF r σ T a c φ u (bmReal bmPath u ω)

/-- Cochrane (2023), A1.5, p. 566 (the economy): the diffusion
`σ_W = c e^{(r+½)u − T/2} cos(B_u − σu + φ)` of `W`. -/
noncomputable abbrev gwσW (r σ T c φ : ℝ) : ℝ → (ℕ → ℝ) → ℝ :=
  fun u ω => gwFx r σ T c φ u (bmReal bmPath u ω)

/-- Cochrane (2023), A1.5, p. 566 (the economy): the drift `a_W = rW − σσ_W` of `W`, which is
the pricing condition `a_W/W + a_Λ/Λ + σ_Λσ_W/(ΛW) = 0` with `a_Λ = −rΛ`, `σ_Λ = σΛ`. -/
noncomputable abbrev gwaW (r σ T a c φ : ℝ) : ℝ → (ℕ → ℝ) → ℝ :=
  fun u ω => r * gwW r σ T a c φ u ω - σ * gwσW r σ T c φ u ω

/-- **Cochrane (2023), A1.5, p. 566: `W` is an Itô process with bounded coefficients** on every
`[s, t] ⊆ [0, T]`, drift `rW − σσ_W`, diffusion `σ_W` (Itô's formula with time,
`TidyR9ItoFormulaVariants.itoProcess_comp_time`). -/
theorem gw_ito (r σ T a c φ : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ItoProcess gaussSeq bmF bmPath (gwW r σ T a c φ) (gwaW r σ T a c φ) (gwσW r σ T c φ) s t
      ((|a * r| + |c * (r + 1 / 2)| + |c * σ|) * Real.exp (|r| * T)
        + |c| * Real.exp (|r| * T) * 0 + |c| * Real.exp (|r| * T) / 2 * (1 * 1))
      (|c| * Real.exp (|r| * T) * 1) := by
  have hBM := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hBM measurable_bmPath
  set K := Real.exp (|r| * T) with hK
  have hE : ∀ u ∈ Set.Icc s t, Real.exp (r * u) ≤ K ∧
      Real.exp ((r + 1 / 2) * u - T / 2) ≤ K := fun u hu =>
    gw_exp_le (hs.trans hu.1) (hu.2.trans htT)
  have h := itoProcess_comp_time (t := t) hBM measurable_bmPath h𝓕 hs hst
    (itoProcess_bm hBM measurable_bmPath h𝓕 hs)
    (ae_of_all _ fun ω => (continuous_bmReal_bmPath ω).continuousOn)
    (f := gwF r σ T a c φ) (ft := gwFt r σ T a c φ) (fx := gwFx r σ T c φ)
    (fxx := gwFxx r σ T c φ) (fun u x => hasDerivAt_gwF_time r σ T a c φ u x)
    (fun u x => hasDerivAt_gwF_space r σ T a c φ u x)
    (fun u x => hasDerivAt_gwFx_space r σ T c φ u x)
    (by unfold gwF Function.uncurry; fun_prop) (by unfold gwFt Function.uncurry; fun_prop)
    (by unfold gwFx Function.uncurry; fun_prop) (by unfold gwFxx Function.uncurry; fun_prop)
    (Lt := (|a * r| + |c * (r + 1 / 2)| + |c * σ|) * K) (L1 := |c| * K) (L2 := |c| * K)
    (fun u hu x => by
      obtain ⟨e1, e2⟩ := hE u hu
      have p1 := abs_mul_mul_le (k := a * r) (g := 1) (Real.exp_pos (r * u)).le e1
        (by norm_num)
      have p2 := abs_mul_mul_le (k := c * (r + 1 / 2)) (Real.exp_pos _).le e2
        (Real.abs_sin_le_one (x - σ * u + φ))
      have p3 := abs_mul_mul_le (k := c * σ) (Real.exp_pos _).le e2
        (Real.abs_cos_le_one (x - σ * u + φ))
      have e : gwFt r σ T a c φ u x = a * r * Real.exp (r * u) * 1
          + c * (r + 1 / 2) * Real.exp ((r + 1 / 2) * u - T / 2) * Real.sin (x - σ * u + φ)
          - c * σ * Real.exp ((r + 1 / 2) * u - T / 2) * Real.cos (x - σ * u + φ) := by
        simp only [gwFt]
        ring
      rw [e]
      calc _ ≤ |a * r * Real.exp (r * u) * 1
            + c * (r + 1 / 2) * Real.exp ((r + 1 / 2) * u - T / 2) * Real.sin (x - σ * u + φ)|
            + |c * σ * Real.exp ((r + 1 / 2) * u - T / 2) * Real.cos (x - σ * u + φ)| :=
            abs_sub _ _
        _ ≤ |a * r * Real.exp (r * u) * 1|
            + |c * (r + 1 / 2) * Real.exp ((r + 1 / 2) * u - T / 2) * Real.sin (x - σ * u + φ)|
            + |c * σ * Real.exp ((r + 1 / 2) * u - T / 2) * Real.cos (x - σ * u + φ)| := by
            gcongr
            exact abs_add_le _ _
        _ ≤ |a * r| * K + |c * (r + 1 / 2)| * K + |c * σ| * K := by gcongr
        _ = (|a * r| + |c * (r + 1 / 2)| + |c * σ|) * K := by ring)
    (fun u hu x => abs_mul_mul_le (Real.exp_pos _).le (hE u hu).2
      (Real.abs_cos_le_one (x - σ * u + φ)))
    (fun u hu x => by
      rw [gwFxx, abs_neg]
      exact abs_mul_mul_le (Real.exp_pos _).le (hE u hu).2
        (Real.abs_sin_le_one (x - σ * u + φ)))
  refine itoProcess_of_coeff_eq h (fun u ω => ?_) (fun u ω => ?_)
  · simp only [gwaW, gwW, gwσW, gwF, gwFt, gwFx, gwFxx]
    ring
  · simp only [gwσW]
    ring

/-- Cochrane (2023), A1.5, p. 566: **`W` is bounded on `[s, t] ⊆ [0, T]`**,
`|W| ≤ (|a| + |c|)e^{|r|T}` (adapted, continuous paths). -/
theorem gw_bdd (r σ T a c φ : ℝ) {s t : ℝ} (hs : 0 ≤ s) (htT : t ≤ T) :
    ItoIntegrand gaussSeq bmF (gwW r σ T a c φ) s t ((|a| + |c|) * Real.exp (|r| * T)) := by
  have h𝓕 := bmFiltrationReal_isBM isPreBrownianReal_bmPath measurable_bmPath
  refine itoIntegrand_comp (fun u _ => h𝓕.adapted u)
    (ae_of_all _ fun ω => (continuous_bmReal_bmPath ω).continuousOn)
    (g := gwF r σ T a c φ) (by unfold gwF Function.uncurry; fun_prop) fun u hu x => ?_
  obtain ⟨e1, e2⟩ := gw_exp_le (r := r) (hs.trans hu.1) (hu.2.trans htT)
  have p1 := abs_mul_mul_le (k := a) (g := 1) (Real.exp_pos (r * u)).le e1 (by norm_num)
  have p2 := abs_mul_mul_le (k := c) (Real.exp_pos _).le e2
    (Real.abs_sin_le_one (x - σ * u + φ))
  have e : gwF r σ T a c φ u x = a * Real.exp (r * u) * 1
      + c * Real.exp ((r + 1 / 2) * u - T / 2) * Real.sin (x - σ * u + φ) := by
    simp only [gwF]
    ring
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ |a| * Real.exp (|r| * T) + |c| * Real.exp (|r| * T) := add_le_add p1 p2
    _ = (|a| + |c|) * Real.exp (|r| * T) := by ring

/-- **Cochrane (2023), A1.5, p. 566, and §3.6, (3.35), p. 74: the economy is a zero-surplus
pricing model with a positive, unbounded, diffusive discount factor with a KNOWN rate** on every
`[s, t] ⊆ [0, T]`: `Λ = e^{−ru}exp(σB − σ²u/2)` (drift `−rΛ`, diffusion `σΛ`) and
`W = a e^{ru} + c e^{(r+½)u − T/2} sin(B − σu + φ)` satisfy `Λ a_W + W a_Λ + σ_Λσ_W = 0`. -/
theorem gwModel (r σ T a c φ : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ItoDiscountModelMS gaussSeq bmF bmPath (gbmΛ r σ) (gwW r σ T a c φ)
      (fun u ω => -(r * gbmΛ r σ u ω)) (fun u ω => σ * gbmΛ r σ u ω) (gwaW r σ T a c φ)
      (gwσW r σ T c φ) (fun _ _ => 0) s t
      ((|a * r| + |c * (r + 1 / 2)| + |c * σ|) * Real.exp (|r| * T)
        + |c| * Real.exp (|r| * T) * 0 + |c| * Real.exp (|r| * T) / 2 * (1 * 1))
      (|c| * Real.exp (|r| * T) * 1) ((|a| + |c|) * Real.exp (|r| * T)) where
  lam_ito := (gbmΛ_itoProcessMS r σ t).mono isPreBrownianReal_bmPath measurable_bmPath
    (bmFiltrationReal_isBM isPreBrownianReal_bmPath measurable_bmPath) le_rfl hs hst le_rfl
  val_ito := gw_ito r σ T a c φ hs hst htT
  val_bdd := gw_bdd r σ T a c φ hs htT
  pricing u _ ω := by
    simp only [gwaW]
    ring

/-- **Cochrane (2023), A1.5, p. 566: `ΛW` is a martingale on `[0, T]`** in the economy: for
`0 ≤ q ≤ u ≤ T`, `E_q[Λ_uW_u] = Λ_qW_q` a.s. -/
theorem gw_martingale (r σ T a c φ : ℝ) {q u : ℝ} (hq : 0 ≤ q) (hqu : q ≤ u) (huT : u ≤ T) :
    gaussSeq[fun ω => gbmΛ r σ u ω * gwW r σ T a c φ u ω | bmF q] =ᵐ[gaussSeq]
      fun ω => gbmΛ r σ q ω * gwW r σ T a c φ q ω :=
  (gwModel r σ T a c φ hq hqu huT).martingale_W isPreBrownianReal_bmPath measurable_bmPath
    (bmFiltrationReal_isBM isPreBrownianReal_bmPath measurable_bmPath) hq le_rfl hqu le_rfl

/-- Cochrane (2023), A1.5, p. 566: `Λ_0W_0 = a + c e^{−T/2} sin φ`. -/
theorem gw_initial (r σ T a c φ : ℝ) (ω : ℕ → ℝ) :
    gbmΛ r σ 0 ω * gwW r σ T a c φ 0 ω = a + c * Real.exp (-(T / 2)) * Real.sin φ := by
  rw [gbmΛ_zero]
  simp only [gwW, gwF, bmReal_bmPath_zero]
  simp

/-- **Cochrane (2023), A1.5, p. 566 (the economy with `a = 2`, `c = 1`, `φ = 0`): positivity.**
For `u ≤ T`: `e^{ru} ≤ W_u ≤ 3e^{ru}`, `Λ_u > 0`, and
`exp(σB_u − σ²u/2) ≤ Λ_uW_u ≤ 3exp(σB_u − σ²u/2)`, so `ΛW > 0`. -/
theorem gw_bounds (r σ T : ℝ) {u : ℝ} (huT : u ≤ T) (ω : ℕ → ℝ) :
    Real.exp (r * u) ≤ gwW r σ T 2 1 0 u ω ∧ gwW r σ T 2 1 0 u ω ≤ 3 * Real.exp (r * u) ∧
    0 < gbmΛ r σ u ω ∧
    Real.exp (σ * bmReal bmPath u ω - σ ^ 2 / 2 * u) ≤ gbmΛ r σ u ω * gwW r σ T 2 1 0 u ω ∧
    gbmΛ r σ u ω * gwW r σ T 2 1 0 u ω ≤ 3 * Real.exp (σ * bmReal bmPath u ω - σ ^ 2 / 2 * u) ∧
    0 < gbmΛ r σ u ω * gwW r σ T 2 1 0 u ω := by
  have hsplit : Real.exp ((r + 1 / 2) * u - T / 2) = Real.exp (r * u) * Real.exp ((u - T) / 2) := by
    rw [← Real.exp_add]
    ring_nf
  have hE1 : Real.exp ((u - T) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hE0 := Real.exp_pos ((u - T) / 2)
  have hR := Real.exp_pos (r * u)
  have hs1 := Real.neg_one_le_sin (bmReal bmPath u ω - σ * u + 0)
  have hs2 := Real.sin_le_one (bmReal bmPath u ω - σ * u + 0)
  have hW : gwW r σ T 2 1 0 u ω = Real.exp (r * u) *
      (2 + Real.exp ((u - T) / 2) * Real.sin (bmReal bmPath u ω - σ * u + 0)) := by
    simp only [gwW, gwF, hsplit]
    ring
  have hlo : 1 ≤ 2 + Real.exp ((u - T) / 2) * Real.sin (bmReal bmPath u ω - σ * u + 0) := by
    nlinarith
  have hhi : 2 + Real.exp ((u - T) / 2) * Real.sin (bmReal bmPath u ω - σ * u + 0) ≤ 3 := by
    nlinarith
  have hΛ : gbmΛ r σ u ω * Real.exp (r * u) = Real.exp (σ * bmReal bmPath u ω - σ ^ 2 / 2 * u) := by
    rw [gbmΛ_eq, mul_comm (Real.exp (-(r * u))), mul_assoc, ← Real.exp_add]
    simp
  have hΛW : gbmΛ r σ u ω * gwW r σ T 2 1 0 u ω =
      Real.exp (σ * bmReal bmPath u ω - σ ^ 2 / 2 * u) *
        (2 + Real.exp ((u - T) / 2) * Real.sin (bmReal bmPath u ω - σ * u + 0)) := by
    rw [hW, ← mul_assoc, hΛ]
  have hEx := Real.exp_pos (σ * bmReal bmPath u ω - σ ^ 2 / 2 * u)
  refine ⟨?_, ?_, gbmΛ_pos r σ u ω, ?_, ?_, ?_⟩
  · rw [hW]; nlinarith
  · rw [hW]; nlinarith
  · rw [hΛW]; nlinarith
  · rw [hΛW]; nlinarith
  · rw [hΛW]; positivity

/-- **Cochrane (2023), A1.5, p. 566: the positive martingale `ΛW` is NOT constant.** In the
economy with `a = 2`, `c = 1`, `φ = 0`, for `σ ≠ 0` and `0 < t ≤ T`, `Λ_tW_t` is not a.s. equal
to `Λ_0W_0 = 2`: `Λ_tW_t ≥ exp(σB_t − σ²t/2)`, which exceeds `2` with positive probability
(`B_t` has the law `N(0, t)`, which charges every open half-line). Contrast economy W⁺
(`TidyR9PositiveDiscount.pw_bounds`, `ΛW = 1`). -/
theorem gw_not_const (r T : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {t : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    ¬ ((fun ω => gbmΛ r σ t ω * gwW r σ T 2 1 0 t ω) =ᵐ[gaussSeq]
      fun ω => gbmΛ r σ 0 ω * gwW r σ T 2 1 0 0 ω) := by
  intro h
  set K : ℝ := σ ^ 2 / 2 * t + Real.log 2 with hK
  have hbad : ∀ᵐ ω ∂gaussSeq, bmPath t.toNNReal ω ∉ {x : ℝ | K < σ * x} := by
    filter_upwards [h] with ω hω hx
    have hx' : K < σ * bmReal bmPath t ω := hx
    have h0 : gbmΛ r σ 0 ω * gwW r σ T 2 1 0 0 ω = 2 := by
      rw [gw_initial]
      simp
    have hb := (gw_bounds r σ T htT ω).2.2.2.1
    rw [hω, h0] at hb
    have : Real.log 2 < σ * bmReal bmPath t ω - σ ^ 2 / 2 * t := by linarith
    have h2 : (2 : ℝ) < Real.exp (σ * bmReal bmPath t ω - σ ^ 2 / 2 * t) :=
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ < _ := Real.exp_lt_exp.2 this
    linarith
  have hS : MeasurableSet {x : ℝ | K < σ * x} :=
    measurableSet_lt measurable_const (measurable_const.mul measurable_id)
  have hlaw := isPreBrownianReal_bmPath.hasLaw_eval t.toNNReal
  have hzero : gaussianReal 0 t.toNNReal {x : ℝ | K < σ * x} = 0 := by
    rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hS]
    exact measure_eq_zero_iff_ae_notMem.2 hbad
  have hv : t.toNNReal ≠ 0 := by simpa using ht
  have hvol := gaussianReal_absolutelyContinuous' 0 hv hzero
  have hopen : IsOpen {x : ℝ | K < σ * x} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hne : ({x : ℝ | K < σ * x} : Set ℝ).Nonempty := ⟨(K + 1) / σ, by
    change K < σ * ((K + 1) / σ)
    rw [mul_div_cancel₀ _ hσ]
    linarith⟩
  exact (hopen.measure_pos volume hne).ne' hvol

/-- **Cochrane (2023), A1.5, p. 566: the mean bracket density.** For `u ∈ [0, T]`,
`E[σ_Λ(u)σ_W(u)] = σc e^{−T/2}cos φ`, where `σ_Λσ_W = σΛ·c e^{(r+½)u−T/2}cos(B − σu + φ)`. The
product `Λ·e^{(r+½)u−T/2}cos(B − σu + φ)` is `ΛW'` for the economy with `a = 0`, `c = 1`,
phase `φ + π/2`, a martingale (`gw_martingale`), so its mean is its value `e^{−T/2}cos φ` at
`0`. -/
theorem gw_bracket_mean (r σ T c φ : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) :
    ∫ ω, σ * gbmΛ r σ u ω * gwσW r σ T c φ u ω ∂gaussSeq =
      σ * c * Real.exp (-(T / 2)) * Real.cos φ := by
  have := isProb
  have hm := gwModel r σ T 0 1 (φ + Real.pi / 2) le_rfl hu0 huT
  have hBM := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hBM measurable_bmPath
  have hE := hm.integral_W_eq hBM measurable_bmPath h𝓕 le_rfl ⟨hu0, le_rfl⟩
  have e1 : ∀ ω, σ * gbmΛ r σ u ω * gwσW r σ T c φ u ω =
      (σ * c) * (gbmΛ r σ u ω * gwW r σ T 0 1 (φ + Real.pi / 2) u ω) := fun ω => by
    simp only [gwσW, gwW, gwFx, gwF]
    rw [show bmReal bmPath u ω - σ * u + (φ + Real.pi / 2) =
      (bmReal bmPath u ω - σ * u + φ) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    ring
  simp_rw [e1]
  rw [integral_const_mul, hE]
  simp_rw [gw_initial]
  rw [integral_const, Real.sin_add_pi_div_two]
  simp
  ring

/-- **Cochrane (2023), A1.5, p. 566: the expected bracket on `[s, t]`.** For
`0 ≤ s < t ≤ T`, `E[∫_s^t σ_Λσ_W du] = σc e^{−T/2}cos φ (t − s)` (mean-square time integral;
`TidyR9MartingaleDrift.integral_mul_dtInt` and `gw_bracket_mean`). -/
theorem gw_bracket_integral (r σ T a c φ : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (htT : t ≤ T) :
    ∫ ω, dtInt gaussSeq bmF (fun u ω => (fun u ω => σ * gbmΛ r σ u ω) u ω *
      gwσW r σ T c φ u ω) s t ω ∂gaussSeq = σ * c * Real.exp (-(T / 2)) * Real.cos φ * (t - s) := by
  have := isProb
  have hm := gwModel r σ T a c φ hs hst.le htT
  have G := MSIntegrand.mul_itoIntegrand hm.lam_ito.diff hm.val_ito.diff
  have h := integral_mul_dtInt hst G (G := fun _ => (1 : ℝ)) measurable_const (C := 1)
    (fun _ => by norm_num)
  simp only [one_mul] at h
  rw [h, intervalIntegral.integral_congr (g := fun _ => σ * c * Real.exp (-(T / 2)) * Real.cos φ)
    fun u hu => by
      rw [Set.uIcc_of_le hst.le] at hu
      exact gw_bracket_mean r σ T c φ (hs.trans hu.1) (hu.2.trans htT)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Cochrane (2023), A1.5, p. 566 (counterexample with `Λ > 0` and a KNOWN constant rate):
the step without the covariation term fails on EVERY `[s, t]`**, `0 ≤ s < t ≤ T`, for every
`σ ≠ 0`, `c ≠ 0`, `cos φ ≠ 0`: `E_s[Λ_tW_t − Λ_sW_s]` is not a.s.
`E_s[∫Λ a_W du + ∫W a_Λ du]` (`TidyR10DiscountMS.ItoDiscountModelMS.bookForm_fails`, with
`E[∫_s^t σ_Λσ_W] = σc e^{−T/2}cos φ (t − s) ≠ 0`). The book writes the term `dΛdW/(ΛW)`, so its
A1.5 is right; the bracket-free reading is wrong. Strengthens
`TidyR9PositiveDiscount.pw_bookForm_fails` (random rate, `[0, t]` only). -/
theorem gw_bookForm_fails (r T a φ : ℝ) {σ c : ℝ} (hσ : σ ≠ 0) (hc : c ≠ 0)
    (hφ : Real.cos φ ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (htT : t ≤ T) :
    ¬ (gaussSeq[fun ω => gbmΛ r σ t ω * gwW r σ T a c φ t ω
        - gbmΛ r σ s ω * gwW r σ T a c φ s ω | bmF s] =ᵐ[gaussSeq]
      gaussSeq[fun ω => dtInt gaussSeq bmF (fun u ω => gbmΛ r σ u ω * gwaW r σ T a c φ u ω) s t ω
        + dtInt gaussSeq bmF (fun u ω => gwW r σ T a c φ u ω * -(r * gbmΛ r σ u ω)) s t ω
        | bmF s]) := by
  have hQ := gw_bracket_integral r σ T a c φ hs hst htT
  refine (gwModel r σ T a c φ hs hst.le htT).bookForm_fails isPreBrownianReal_bmPath
    measurable_bmPath (bmFiltrationReal_isBM isPreBrownianReal_bmPath measurable_bmPath) hs hst ?_
  rw [hQ]
  have := Real.exp_pos (-(T / 2))
  have : 0 < t - s := sub_pos.2 hst
  positivity

/-- **Cochrane (2023), A1.5, p. 566: headline.** On the constructed Brownian motion, for every
`r`, `σ ≠ 0`, horizon `T` and `[s, t] ⊆ [0, T]` with `s < t`, in the economy
`Λ = e^{−ru}exp(σB − σ²u/2)`, `W = 2e^{ru} + e^{(r+½)u − T/2}sin(B − σu)`:
`Λ > 0` with the known rate (`E_s[Λ_t] = e^{−r(t − s)}Λ_s`), `W ≥ e^{ru} > 0`, `ΛW` is a
positive martingale (`E_s[Λ_tW_t] = Λ_sW_s`) that is not constant, and the bracket-free step
fails on `[s, t]`. -/
theorem gw_headline (r T : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (htT : t ≤ T) :
    (∀ u ω, 0 < gbmΛ r σ u ω) ∧
    (gaussSeq[gbmΛ r σ t | bmF s] =ᵐ[gaussSeq]
      fun ω => Real.exp (-r * (t - s)) * gbmΛ r σ s ω) ∧
    (∀ u ∈ Set.Icc 0 T, ∀ ω, Real.exp (r * u) ≤ gwW r σ T 2 1 0 u ω ∧
      0 < gbmΛ r σ u ω * gwW r σ T 2 1 0 u ω) ∧
    (gaussSeq[fun ω => gbmΛ r σ t ω * gwW r σ T 2 1 0 t ω | bmF s] =ᵐ[gaussSeq]
      fun ω => gbmΛ r σ s ω * gwW r σ T 2 1 0 s ω) ∧
    (¬ ((fun ω => gbmΛ r σ t ω * gwW r σ T 2 1 0 t ω) =ᵐ[gaussSeq]
      fun ω => gbmΛ r σ 0 ω * gwW r σ T 2 1 0 0 ω)) ∧
    ¬ (gaussSeq[fun ω => gbmΛ r σ t ω * gwW r σ T 2 1 0 t ω
        - gbmΛ r σ s ω * gwW r σ T 2 1 0 s ω | bmF s] =ᵐ[gaussSeq]
      gaussSeq[fun ω => dtInt gaussSeq bmF (fun u ω => gbmΛ r σ u ω * gwaW r σ T 2 1 0 u ω) s t ω
        + dtInt gaussSeq bmF (fun u ω => gwW r σ T 2 1 0 u ω * -(r * gbmΛ r σ u ω)) s t ω
        | bmF s]) :=
  ⟨gbmΛ_pos r σ, gbmΛ_condExp r σ hs hst.le,
    fun u hu ω => ⟨(gw_bounds r σ T hu.2 ω).1, (gw_bounds r σ T hu.2 ω).2.2.2.2.2⟩,
    gw_martingale r σ T 2 1 0 hs hst.le htT, gw_not_const r T hσ (hs.trans_lt hst) htT,
    gw_bookForm_fails r T 2 0 hσ one_ne_zero (by simp) hs hst htT⟩

end Cochrane.Generality.TidyR10PositiveGBM
