/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LongTermDebtDynamics.TidyR10GuidanceDateTMS
import LongTermDebtDynamics.TidyR12SDEGBM
import LongTermDebtDynamics.TidyR8GuidanceDateTBM

/-!
# A geometric-Brownian-motion discount factor: positive for every noise size and horizon

Cochrane (2023), *The Fiscal Theory of the Price Level*, Online Appendix A1, §1.2.1,
pp. 559–561 (the forward-guidance formula of p. 561), under uncertainty.

TidyR9GuidancePositiveBM gives positive known-rate discount factors only for noise of size
`|κ| < e^{−T/2}`. Here the nominal discount factor is a geometric Brownian motion on the
constructed Brownian motion `W` (TidyR7GuidanceItoBM.bmW), with the announced rate path,

`gbmSDF σ r i T`: `Λ_t = exp(−R(t) − σ²t/2 + σW_t)`, `R(t) = r min(t, T) + i max(t − T, 0)`,

so `dΛ = −r Λ dt + σΛ dW` before `T` and `dΛ = −iΛ dt + σΛ dW` after. It is positive for EVERY
`σ` and every date (`gbmSDF_pos`), the rate path is known, and its diffusion `σΛ` is unbounded
(`not_itoIntegrand_gbm`: it is outside `TidyR7GuidanceSDF.SDFPiece`); it is a
`TidyR10GuidanceSDFMS.SDFPieceMS` on every piece of the path (`gbm_piece`).

## Main results

* `gbm_piece`, `guidanceSDFAt_gbm`, `integrable_debtAt_gbm`: the hypotheses of
  TidyR10GuidanceDateTMS hold for every `σ`.
* `gbm_guidance_jump` (**date 0**) and `gbm_guidance_jump_at` (**date `a`**, random surpluses
  `s̄ + σ_sW`): the book's formula `P/P' − 1 = cfgJump r i ϖ τ` holds with positive discount
  factors of any noise size `σ, σ'` and any horizon.
* `condExp_debtAt_gbm`, `condExp_debtAt_gbm_not_const`: the date-`a` value of the debt is
  `cfgValue · Λ_a`, which depends on the state for `σ ≠ 0`, `a > 0`.
-/

namespace Cochrane.LongTermDebtDynamics.TidyR10GuidanceGBM

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.LongTermDebtDynamics.TidyR7BrownianExist
  Cochrane.LongTermDebtDynamics.TidyR7BrownianSchauder
  Cochrane.LongTermDebtDynamics.TidyR7BrownianTools
  Cochrane.LongTermDebtDynamics.TidyR7BrownianQV Cochrane.LongTermDebtDynamics.TidyR7ItoIntegral
  Cochrane.LongTermDebtDynamics.TidyR7ItoUnbounded Cochrane.LongTermDebtDynamics.TidyR7ItoProducts
  Cochrane.LongTermDebtDynamics.TidyR7ItoBondStep Cochrane.LongTermDebtDynamics.TidyR12SDEGauss
  Cochrane.LongTermDebtDynamics.TidyR12SDEGBM
  Cochrane.LongTermDebtDynamics.TidyR7GuidanceItoValuation
  Cochrane.LongTermDebtDynamics.TidyR7GuidanceItoBM
  Cochrane.LongTermDebtDynamics.TidyR7GuidanceItoCex
  Cochrane.LongTermDebtDynamics.TidyR8GuidanceDateT
  Cochrane.LongTermDebtDynamics.TidyR8GuidanceDateTBM
  Cochrane.LongTermDebtDynamics.TidyR10GuidanceSDFMS
  Cochrane.LongTermDebtDynamics.TidyR10GuidanceDateTMS
  Cochrane.LongTermDebtDynamics.ForwardGuidance
open scoped NNReal

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the integrated announced rate path,
`R(t) = r min(t, T) + i max(t − T, 0)` (`r` until `T`, `i` after). -/
noncomputable def rateInt (r i T t : ℝ) : ℝ := r * min t T + i * max (t - T) 0

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: a geometric-Brownian-motion nominal
discount factor with the announced rate path**, `Λ_t = exp(−R(t) − σ²t/2 + σW_t)` on the
constructed Brownian motion. -/
noncomputable def gbmSDF (σ r i T t : ℝ) (ω : ℕ → ℝ) : ℝ :=
  Real.exp (-rateInt r i T t - σ ^ 2 / 2 * t + σ * bmW t ω)

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: before `T`, `R(t) = rt`. -/
theorem rateInt_of_le (r i : ℝ) {T t : ℝ} (ht : t ≤ T) : rateInt r i T t = r * t := by
  rw [rateInt, min_eq_left ht, max_eq_right (by linarith)]
  ring

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: after `T`, `R(t) = rT + i(t − T)`. -/
theorem rateInt_of_ge (r i : ℝ) {T t : ℝ} (ht : T ≤ t) : rateInt r i T t = r * T + i * (t - T) := by
  rw [rateInt, min_eq_right ht, max_eq_left (by linarith)]

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: `R(t) ≥ 0` for `t ≥ 0` when `r, i ≥ 0`
and `T ≥ 0`. -/
theorem rateInt_nonneg {r i T t : ℝ} (hr : 0 ≤ r) (hi : 0 ≤ i) (hT : 0 ≤ T) (ht : 0 ≤ t) :
    0 ≤ rateInt r i T t :=
  add_nonneg (mul_nonneg hr (le_min ht hT)) (mul_nonneg hi (le_max_right _ _))

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: the discount factor is positive** at
every date and in every state, for every noise size `σ`. -/
theorem gbmSDF_pos (σ r i T t : ℝ) (ω : ℕ → ℝ) : 0 < gbmSDF σ r i T t ω := Real.exp_pos _

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: `Λ_0 = 1` (`T ≥ 0`). -/
theorem gbmSDF_zero (σ r i : ℝ) {T : ℝ} (hT : 0 ≤ T) (ω : ℕ → ℝ) : gbmSDF σ r i T 0 ω = 1 := by
  rw [gbmSDF, rateInt_of_le r i hT, bmW_zero]
  simp

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: for `u ≥ 0`,
`Λ_u = e^{−R(u) − σ²u/2} · e^{0·(u − 0) + σ(W_u − W_0)}`, the form of
`TidyR12SDEGauss.integral_exp_incr`. -/
theorem gbmSDF_eq_mul (σ r i T : ℝ) (u : ℝ) (ω : ℕ → ℝ) :
    gbmSDF σ r i T u ω = Real.exp (-rateInt r i T u - σ ^ 2 / 2 * u)
      * Real.exp (0 * (u - 0) + σ * incr bmPath 0 u ω) := by
  have h0 : bmReal bmPath 0 ω = 0 := bmW_zero ω
  rw [gbmSDF, ← Real.exp_add, incr, h0]
  congr 1
  ring

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: each `Λ_u`, `u ≥ 0`, is square
integrable (`TidyR12SDEGauss.memLp_exp_incr`). -/
theorem memLp_gbmSDF (σ r i T : ℝ) {u : ℝ} (hu : 0 ≤ u) : MemLp (gbmSDF σ r i T u) 2 gaussSeq := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  have e : gbmSDF σ r i T u = fun ω => Real.exp (-rateInt r i T u - σ ^ 2 / 2 * u)
      * Real.exp (0 * (u - 0) + σ * incr bmPath 0 u ω) := funext (gbmSDF_eq_mul σ r i T u)
  rw [e]
  exact (memLp_exp_incr isPreBrownianReal_bmPath measurable_bmPath le_rfl hu 0 σ).const_mul _

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: **`E[Λ_u] = e^{−R(u)}`** for `u ≥ 0`:
the expected discount factor is the deterministic one of the book. -/
theorem integral_gbmSDF (σ r i T : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ∫ ω, gbmSDF σ r i T u ω ∂gaussSeq = Real.exp (-rateInt r i T u) := by
  simp_rw [gbmSDF_eq_mul σ r i T u]
  rw [integral_const_mul, integral_exp_incr isPreBrownianReal_bmPath le_rfl hu, ← Real.exp_add]
  congr 1
  ring

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: `Λ_u` is known at `u`. -/
theorem stronglyMeasurable_gbmSDF (σ r i T u : ℝ) :
    StronglyMeasurable[bmF u] (gbmSDF σ r i T u) := by
  have hW : StronglyMeasurable[bmF u] (bmW u) :=
    (bmFiltrationReal_isBM isPreBrownianReal_bmPath measurable_bmPath).adapted u
  exact Real.continuous_exp.comp_stronglyMeasurable
    ((stronglyMeasurable_const.sub stronglyMeasurable_const).add
      (stronglyMeasurable_const.mul hW))

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the integrated rate path is continuous. -/
theorem continuous_rateInt (r i T : ℝ) : Continuous (rateInt r i T) := by
  unfold rateInt
  fun_prop

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the discount factor is jointly
measurable. -/
theorem measurable_gbmSDF (σ r i T : ℝ) :
    Measurable fun p : ℝ × (ℕ → ℝ) => gbmSDF σ r i T p.1 p.2 := by
  have hW := measurable_bmW
  have hR : Measurable fun p : ℝ × (ℕ → ℝ) => rateInt r i T p.1 :=
    (continuous_rateInt r i T).measurable.comp measurable_fst
  unfold gbmSDF
  fun_prop

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: every path `t ↦ Λ_t(ω)` is
continuous. -/
theorem continuous_gbmSDF (σ r i T : ℝ) (ω : ℕ → ℝ) :
    Continuous fun t => gbmSDF σ r i T t ω := by
  have hW : Continuous fun t => bmW t ω := continuous_bmReal (continuous_bmPath ω)
  have hR := continuous_rateInt r i T
  unfold gbmSDF
  fun_prop

/-- Cochrane (2023), A1 §1.6, pp. 567–568: every path of a geometric Brownian motion on the
constructed motion is continuous. -/
theorem continuous_gbm (ξ : (ℕ → ℝ) → ℝ) (s κ σ : ℝ) (ω : ℕ → ℝ) :
    Continuous fun u => gbm bmPath ξ s κ σ u ω := by
  have hW : Continuous fun t => bmReal bmPath t ω := continuous_bmReal (continuous_bmPath ω)
  unfold gbm incr
  fun_prop

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: on a piece of constant rate `c` the
discount factor is a geometric Brownian motion**: if `R(v) = R(s) + c(v − s)` on `[s, t]`, then
for `u ∈ [s, t]`, `Λ_u = Λ_s exp((−c − σ²/2)(u − s) + σ(W_u − W_s))`
(`TidyR12SDEGBM.gbm` started at `s` from `Λ_s`). -/
theorem gbmSDF_eq_gbm (σ r i T : ℝ) {s t c : ℝ}
    (hpc : ∀ v ∈ Set.Icc s t, rateInt r i T v = rateInt r i T s + c * (v - s)) {u : ℝ}
    (hu : u ∈ Set.Icc s t) (ω : ℕ → ℝ) :
    gbmSDF σ r i T u ω = gbm bmPath (gbmSDF σ r i T s) s (-c - σ ^ 2 / 2) σ u ω := by
  rw [gbm, gbmSDF, gbmSDF, hpc u hu, ← Real.exp_add, incr]
  congr 1
  ring

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: **joint integrability.** For `I ⊆ [0, ∞)`
measurable and `w ≥ 0` measurable and integrable on `I`, `(j, ω) ↦ w(j)Λ_{a+j}(ω)` is integrable
on `I × Ω` (`a ≥ 0`, `r, i, T ≥ 0`): `E[Λ_{a+j}] = e^{−R(a+j)} ≤ 1` (`integral_gbmSDF`). -/
theorem integrable_prod_gbmSDF (σ : ℝ) {r i T a : ℝ} (hr : 0 ≤ r) (hi : 0 ≤ i) (hT : 0 ≤ T)
    (ha : 0 ≤ a) {I : Set ℝ} (hIm : MeasurableSet I) (hI : I ⊆ Set.Ici 0) {w : ℝ → ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hwm : Measurable w) (hwi : IntegrableOn w I) :
    Integrable (fun p : ℝ × (ℕ → ℝ) => w p.1 * gbmSDF σ r i T (a + p.1) p.2)
      ((volume.restrict I).prod gaussSeq) := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  have hFm : Measurable fun p : ℝ × (ℕ → ℝ) => w p.1 * gbmSDF σ r i T (a + p.1) p.2 :=
    (hwm.comp measurable_fst).mul ((measurable_gbmSDF σ r i T).comp
      ((measurable_const.add measurable_fst).prodMk measurable_snd))
  refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem hIm] with j hj
    have hj0 : 0 ≤ a + j := add_nonneg ha (hI hj)
    exact ((memLp_gbmSDF σ r i T hj0).integrable one_le_two).const_mul (w j)
  · refine hwi.mono' hFm.norm.aestronglyMeasurable.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem hIm] with j hj
    have hj0 : 0 ≤ a + j := add_nonneg ha (hI hj)
    have hn : ∀ ω, ‖w j * gbmSDF σ r i T (a + j) ω‖ = w j * gbmSDF σ r i T (a + j) ω :=
      fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 j) (gbmSDF_pos _ _ _ _ _ _).le)]
    simp_rw [hn]
    rw [integral_const_mul, integral_gbmSDF σ r i T hj0, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hw0 j) (Real.exp_pos _).le)]
    have h1 : Real.exp (-rateInt r i T (a + j)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [rateInt_nonneg hr hi hT hj0])
    calc w j * Real.exp (-rateInt r i T (a + j)) ≤ w j * 1 :=
          mul_le_mul_of_nonneg_left h1 (hw0 j)
      _ = w j := mul_one _

/-- **Cochrane (2023), Online Appendix §A1.2.1, pp. 559–561: on a piece of constant rate the
geometric discount factor is an `SDFPieceMS`.** If `R(v) = R(s) + c(v − s)` on `[s, t]`
(`0 ≤ s`; `r, i, T ≥ 0`), then `dΛ = −cΛ dt + σΛ dW` on `[s, t]`: a.s.
`Λ_u = Λ_s − c ∫_s^u Λ_v dv + ∫_s^u σG dW` with `G` the geometric Brownian motion from `Λ_s`
(equal to `Λ` on `[s, t]`, `gbmSDF_eq_gbm`), a mean-square continuous, unbounded diffusion
(`TidyR12SDEGBM.gbm_eq`, `TidyR12SDEGBM.gbm_ms`). -/
theorem gbm_piece (σ : ℝ) {r i T s t c : ℝ} (hr : 0 ≤ r) (hi : 0 ≤ i) (hT : 0 ≤ T) (hs : 0 ≤ s)
    (hpc : ∀ v ∈ Set.Icc s t, rateInt r i T v = rateInt r i T s + c * (v - s)) :
    SDFPieceMS gaussSeq bmF bmPath (gbmSDF σ r i T)
      (fun u ω => σ * gbm bmPath (gbmSDF σ r i T s) s (-c - σ ^ 2 / 2) σ u ω) (fun _ => c) s t
    := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  have hξ2 := memLp_gbmSDF σ r i T hs
  have hξ := stronglyMeasurable_gbmSDF σ r i T s
  refine
    { adapted := hξ
      rate := stronglyMeasurable_const
      rate_finite := ⟨{c}, fun _ => Finset.mem_singleton_self c⟩
      integ := ?_
      integ_at := fun u hu => (memLp_gbmSDF σ r i T (hs.trans hu.1)).integrable one_le_two
      diff := MSIntegrand.const_mul (gbm_ms hB measurable_bmPath h𝓕 hs hξ2 hξ t) σ
      eq := fun u hu => ?_ }
  · have h := integrable_prod_gbmSDF σ hr hi hT le_rfl (I := Set.Ioc s t) measurableSet_Ioc
      (fun j hj => hs.trans hj.1.le) (w := fun _ => 1) (fun _ => zero_le_one) measurable_const
      (integrableOn_const (by simp))
    simpa using h
  · have hG := gbm_ms (κ := -c - σ ^ 2 / 2) (σ := σ) hB measurable_bmPath h𝓕 hs hξ2 hξ u
    have hd := dtInt_ae_eq_integral (𝓕 := bmF) hu.1
      (MSIntegrand.const_mul hG (-c - σ ^ 2 / 2 + σ ^ 2 / 2))
      (ae_of_all _ fun ω => (continuous_const.mul (continuous_gbm _ s _ σ ω)).continuousOn)
    filter_upwards [gbm_eq (κ := -c - σ ^ 2 / 2) (σ := σ) hB measurable_bmPath h𝓕 hs hξ2 hξ
      hu.1, hd] with ω h1 h2
    have e1 : gbmSDF σ r i T u ω = gbm bmPath (gbmSDF σ r i T s) s (-c - σ ^ 2 / 2) σ u ω :=
      gbmSDF_eq_gbm σ r i T hpc hu ω
    have e0 : gbm bmPath (gbmSDF σ r i T s) s (-c - σ ^ 2 / 2) σ s ω = gbmSDF σ r i T s ω :=
      congrFun gbm_self ω
    have e3 : ∫ v in s..u, (-c - σ ^ 2 / 2 + σ ^ 2 / 2)
          * gbm bmPath (gbmSDF σ r i T s) s (-c - σ ^ 2 / 2) σ v ω
        = -c * ∫ v in s..u, gbmSDF σ r i T v ω := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hu.1] at hv
      rw [gbmSDF_eq_gbm σ r i T hpc ⟨hv.1, hv.2.trans hu.2⟩ ω]
      ring
    rw [e1]
    linarith

/-- **Cochrane (2023), Online Appendix §A1.2.1, pp. 559–561: the geometric discount factor
satisfies the date-`a` announcement structure with unbounded diffusions**
(`TidyR10GuidanceDateTMS.GuidanceSDFAtMS`: rate `r` on `[a, a + τ]`, `i` after; `T = a + τ`),
for every noise size `σ` (`r, i, a, τ ≥ 0`). -/
theorem guidanceSDFAt_gbm (σ : ℝ) {r i a τ T : ℝ} (hr : 0 ≤ r) (hi : 0 ≤ i) (ha : 0 ≤ a)
    (hτ : 0 ≤ τ) (hT : a + τ = T) :
    GuidanceSDFAtMS gaussSeq bmF bmPath (gbmSDF σ r i T)
      (fun u ω => σ * gbm bmPath (gbmSDF σ r i T a) a (-r - σ ^ 2 / 2) σ u ω)
      (fun u ω => σ * gbm bmPath (gbmSDF σ r i T (a + τ)) (a + τ) (-i - σ ^ 2 / 2) σ u ω)
      r (fun _ => i) a τ := by
  subst hT
  exact
    { pre := gbm_piece σ hr hi (by linarith) ha fun v hv => by
        rw [rateInt_of_le r i hv.2, rateInt_of_le r i (by linarith [hv.1, hv.2])]
        ring
      post := fun t _ => gbm_piece σ hr hi (by linarith) (by linarith) fun v hv => by
        rw [rateInt_of_ge r i hv.1, rateInt_of_ge r i le_rfl]
        ring }

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the debt payoffs from date `a ≥ 0` are
jointly integrable, `(j, ω) ↦ ϖe^{−ϖj}Λ_{a+j}(ω)` on `(0, ∞) × Ω` (`ϖ > 0`, `r, i, T ≥ 0`). -/
theorem integrable_debtAt_gbm (σ : ℝ) {r i T a ϖ : ℝ} (hr : 0 ≤ r) (hi : 0 ≤ i) (hT : 0 ≤ T)
    (ha : 0 ≤ a) (hϖ : 0 < ϖ) :
    Integrable (fun p : ℝ × (ℕ → ℝ) => ϖ * Real.exp (-ϖ * p.1) * gbmSDF σ r i T (a + p.1) p.2)
      ((volume.restrict (Set.Ioi 0)).prod gaussSeq) :=
  integrable_prod_gbmSDF σ hr hi hT ha measurableSet_Ioi (fun _ hj => Set.mem_Ici.2 (le_of_lt hj))
    (fun _ => by positivity) (by fun_prop) ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul ϖ)

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: the forward-guidance formula at date 0
with positive discount factors of any noise size and any horizon.** On the constructed Brownian
motion, with `Λ = gbmSDF σ r i T` (guidance: `r` then `i` from `T`) and `Λ' = gbmSDF σ' r r T`
(no guidance), for EVERY `σ, σ'`, constant surpluses `s̄ > 0`, `B_0 = 1`, `r > 0`, `i ≥ 0`,
`ϖ > 0`, `T ≥ 0`: both discount factors are positive at every date and state, the price levels
`P_0 = cfgValue r i ϖ T · r/s̄`, `P_0' = cfgValue r r ϖ T · r/s̄` satisfy the stochastic valuation
equations, and `P_0/P_0' − 1 = cfgJump r i ϖ T`
(`TidyR10GuidanceDateTMS.guidance_jump_ms`). -/
theorem gbm_guidance_jump (σ σ' : ℝ) {r i ϖ T sbar : ℝ} (hr : 0 < r) (hi : 0 ≤ i) (hϖ : 0 < ϖ)
    (hT : 0 ≤ T) (hs : 0 < sbar) :
    (∀ t ω, 0 < gbmSDF σ r i T t ω ∧ 0 < gbmSDF σ' r r T t ω)
      ∧ (∀ᵐ ω ∂gaussSeq, 1 / (cfgValue r i ϖ T * r / sbar)
          * debtValue gaussSeq bmF (gbmSDF σ r i T) ϖ ω
          = pvSurplus gaussSeq bmF r (fun _ _ => sbar) ω)
      ∧ (∀ᵐ ω ∂gaussSeq, 1 / (cfgValue r r ϖ T * r / sbar)
          * debtValue gaussSeq bmF (gbmSDF σ' r r T) ϖ ω
          = pvSurplus gaussSeq bmF r (fun _ _ => sbar) ω)
      ∧ cfgValue r i ϖ T * r / sbar / (cfgValue r r ϖ T * r / sbar) - 1
          = cfgJump r i ϖ T := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  have hrv : 0 < r + ϖ := by linarith
  have hiv : 0 < i + ϖ := by linarith
  have hV := cfgValue_pos hϖ hrv hiv hT
  have hV' := cfgValue_pos hϖ hrv hrv hT
  have hP : 0 < cfgValue r i ϖ T * r / sbar := by positivity
  have hP' : 0 < cfgValue r r ϖ T * r / sbar := by positivity
  have hG := guidanceSDFAt_gbm σ hr.le hi le_rfl hT (zero_add T)
  have hG' := guidanceSDFAt_gbm σ' hr.le hr.le le_rfl hT (zero_add T)
  have hI := integrable_debtAt_gbm σ hr.le hi hT le_rfl hϖ (T := T)
  have hI' := integrable_debtAt_gbm σ' hr.le hr.le hT le_rfl hϖ (T := T)
  simp only [zero_add] at hI hI'
  have hd : ∀ᵐ ω ∂gaussSeq, debtValue gaussSeq bmF (gbmSDF σ r i T) ϖ ω = cfgValue r i ϖ T := by
    filter_upwards [debtValueAt_guidanceMS hB measurable_bmPath h𝓕 le_rfl hT hG hrv hiv
      (by simpa using hI)] with ω hω
    rw [← debtValueAt_zero]
    exact hω (gbmSDF_pos _ _ _ _ _ _).ne'
  have hd' : ∀ᵐ ω ∂gaussSeq, debtValue gaussSeq bmF (gbmSDF σ' r r T) ϖ ω = cfgValue r r ϖ T := by
    filter_upwards [debtValueAt_guidanceMS hB measurable_bmPath h𝓕 le_rfl hT hG' hrv hrv
      (by simpa using hI')] with ω hω
    rw [← debtValueAt_zero]
    exact hω (gbmSDF_pos _ _ _ _ _ _).ne'
  have hval : ∀ᵐ ω ∂gaussSeq, 1 / (cfgValue r i ϖ T * r / sbar)
      * debtValue gaussSeq bmF (gbmSDF σ r i T) ϖ ω
      = pvSurplus gaussSeq bmF r (fun _ _ => sbar) ω := by
    filter_upwards [hd] with ω hω
    rw [hω, pvSurplus_const hr]
    field_simp
  have hval' : ∀ᵐ ω ∂gaussSeq, 1 / (cfgValue r r ϖ T * r / sbar)
      * debtValue gaussSeq bmF (gbmSDF σ' r r T) ϖ ω
      = pvSurplus gaussSeq bmF r (fun _ _ => sbar) ω := by
    filter_upwards [hd'] with ω hω
    rw [hω, pvSurplus_const hr]
    field_simp
  refine ⟨fun t ω => ⟨gbmSDF_pos _ _ _ _ t ω, gbmSDF_pos _ _ _ _ t ω⟩, hval, hval', ?_⟩
  have hj := guidance_jump_ms hB measurable_bmPath h𝓕 hT hϖ hrv hiv (B0 := fun _ => 1)
    (P0 := fun _ => cfgValue r i ϖ T * r / sbar) (P0' := fun _ => cfgValue r r ϖ T * r / sbar)
    hG hI hG' hI' (fun _ => hP) (fun _ => hP') hval hval'
  obtain ⟨ω, hω⟩ := hj.exists
  refine hω (gbmSDF_pos _ _ _ _ _ _).ne' (gbmSDF_pos _ _ _ _ _ _).ne' ?_
  rw [pvSurplus_const hr]
  positivity

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: the date-`a` value of the debt with the
geometric discount factor**: with the known announcement (`r` on `[a, a + τ]`, `i ≥ 0` after),
`E_a ∫_0^∞ ϖe^{−ϖj}Λ_{a+j} dj = cfgValue r i ϖ τ · Λ_a` a.s.
(`TidyR10GuidanceDateTMS.condExp_debtValueAtMS` on `guidanceSDFAt_gbm`). -/
theorem condExp_debtAt_gbm (σ : ℝ) {r i a τ ϖ : ℝ} (hr : 0 ≤ r) (hi : 0 ≤ i) (ha : 0 ≤ a)
    (hτ : 0 ≤ τ) (hϖ : 0 < ϖ) :
    gaussSeq[fun ω => ∫ j in Set.Ioi (0 : ℝ),
        ϖ * Real.exp (-ϖ * j) * gbmSDF σ r i (a + τ) (a + j) ω | bmF a]
      =ᵐ[gaussSeq] fun ω => cfgValue r i ϖ τ * gbmSDF σ r i (a + τ) a ω :=
  condExp_debtValueAtMS isPreBrownianReal_bmPath measurable_bmPath
    (bmFiltrationReal_isBM isPreBrownianReal_bmPath measurable_bmPath) ha hτ
    (guidanceSDFAt_gbm σ hr hi ha hτ rfl) (by linarith) (by linarith)
    (integrable_debtAt_gbm σ hr hi (by linarith) ha hϖ)

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: with the geometric discount factor the
date-`a` value of the debt depends on the state.** For `σ ≠ 0`, `a > 0` (`r, i ≥ 0`, `ϖ > 0`,
`τ ≥ 0`) the conditional expectation of `condExp_debtAt_gbm` is not a.s. constant: it is
`cfgValue · e^{−R(a) − σ²a/2} e^{σW_a}`, and `W_a` is not a.s. constant
(`TidyR8GuidanceDateTBM.bmW_not_ae_const`). -/
theorem condExp_debtAt_gbm_not_const {σ r i a τ ϖ : ℝ} (hσ : σ ≠ 0) (hr : 0 ≤ r) (hi : 0 ≤ i)
    (ha : 0 < a) (hτ : 0 ≤ τ) (hϖ : 0 < ϖ) (d : ℝ) :
    ¬ (gaussSeq[fun ω => ∫ j in Set.Ioi (0 : ℝ),
        ϖ * Real.exp (-ϖ * j) * gbmSDF σ r i (a + τ) (a + j) ω | bmF a]
      =ᵐ[gaussSeq] fun _ => d) := by
  intro h
  have hV := cfgValue_pos hϖ (by linarith) (by linarith) hτ (r := r) (i := i)
  refine bmW_not_ae_const ha ((Real.log d - Real.log (cfgValue r i ϖ τ)
    + rateInt r i (a + τ) a + σ ^ 2 / 2 * a) / σ) ?_
  filter_upwards [h, condExp_debtAt_gbm σ hr hi ha.le hτ hϖ] with ω h1 h2
  rw [h2] at h1
  have hl := congrArg Real.log h1
  rw [gbmSDF, Real.log_mul hV.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  rw [eq_div_iff hσ]
  linarith

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: the forward-guidance formula at date `a`
with positive discount factors of any noise size and any horizon.** As
`TidyR9GuidancePositiveBM.pos_guidance_jump_at`, with the geometric discount factors
`gbmSDF σ r i (a + τ)` (guidance) and `gbmSDF σ' r r (a + τ)` (none) for EVERY `σ, σ'`, random
surpluses `s̄ + σ_s W_j` (`TidyR8GuidanceDateTBM.bmSurplus`), `B_a = 1`, `r > 0`, `i ≥ 0`, `ϖ > 0`,
`a, τ ≥ 0`: both discount factors are positive everywhere, the random price levels
`P_a = cfgValue r i ϖ τ · r/(s̄ + σ_sW_a)`, `P_a' = cfgValue r r ϖ τ · r/(s̄ + σ_sW_a)` satisfy
the date-`a` valuation equations a.s., and `P_a/P_a' − 1 = cfgJump r i ϖ τ` a.s. wherever
`s̄ + σ_sW_a > 0`. -/
theorem gbm_guidance_jump_at (σ σ' : ℝ) {r i ϖ a τ : ℝ} (sbar σs : ℝ) (hr : 0 < r) (hi : 0 ≤ i)
    (hϖ : 0 < ϖ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) :
    (∀ t ω, 0 < gbmSDF σ r i (a + τ) t ω ∧ 0 < gbmSDF σ' r r (a + τ) t ω)
    ∧ (∀ᵐ ω ∂gaussSeq, 1 / (cfgValue r i ϖ τ * r / (sbar + σs * bmW a ω))
          * debtValueAt gaussSeq bmF (gbmSDF σ r i (a + τ)) a ϖ ω
        = pvSurplusAt gaussSeq bmF r a (bmSurplus sbar σs) ω)
    ∧ (∀ᵐ ω ∂gaussSeq, 1 / (cfgValue r r ϖ τ * r / (sbar + σs * bmW a ω))
          * debtValueAt gaussSeq bmF (gbmSDF σ' r r (a + τ)) a ϖ ω
        = pvSurplusAt gaussSeq bmF r a (bmSurplus sbar σs) ω)
    ∧ ∀ᵐ ω ∂gaussSeq, 0 < sbar + σs * bmW a ω →
        cfgValue r i ϖ τ * r / (sbar + σs * bmW a ω)
          / (cfgValue r r ϖ τ * r / (sbar + σs * bmW a ω)) - 1 = cfgJump r i ϖ τ := by
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  have hrv : 0 < r + ϖ := by linarith
  have hiv : 0 < i + ϖ := by linarith
  have hV := cfgValue_pos hϖ hrv hiv hτ
  have hV' := cfgValue_pos hϖ hrv hrv hτ
  have hG := guidanceSDFAt_gbm σ hr.le hi ha hτ rfl
  have hG' := guidanceSDFAt_gbm σ' hr.le hr.le ha hτ rfl
  have hI := integrable_debtAt_gbm σ hr.le hi (by linarith) ha hϖ (T := a + τ)
  have hI' := integrable_debtAt_gbm σ' hr.le hr.le (by linarith) ha hϖ (T := a + τ)
  have hpv := pvSurplusAt_bm sbar σs hr ha
  have key : ∀ {V S : ℝ}, V ≠ 0 → 1 / (V * r / S) * V = S / r := fun {V S} hV0 => by
    rw [one_div_div, div_mul_eq_mul_div, mul_comm V r, mul_div_mul_right _ _ hV0]
  have hval : ∀ᵐ ω ∂gaussSeq, 1 / (cfgValue r i ϖ τ * r / (sbar + σs * bmW a ω))
        * debtValueAt gaussSeq bmF (gbmSDF σ r i (a + τ)) a ϖ ω
      = pvSurplusAt gaussSeq bmF r a (bmSurplus sbar σs) ω := by
    filter_upwards [debtValueAt_guidanceMS hB measurable_bmPath h𝓕 ha hτ hG hrv hiv hI, hpv]
      with ω e1 e2
    rw [e1 (gbmSDF_pos _ _ _ _ a ω).ne', e2]
    exact key hV.ne'
  have hval' : ∀ᵐ ω ∂gaussSeq, 1 / (cfgValue r r ϖ τ * r / (sbar + σs * bmW a ω))
        * debtValueAt gaussSeq bmF (gbmSDF σ' r r (a + τ)) a ϖ ω
      = pvSurplusAt gaussSeq bmF r a (bmSurplus sbar σs) ω := by
    filter_upwards [debtValueAt_guidanceMS hB measurable_bmPath h𝓕 ha hτ hG' hrv hrv hI', hpv]
      with ω e1 e2
    rw [e1 (gbmSDF_pos _ _ _ _ a ω).ne', e2]
    exact key hV'.ne'
  refine ⟨fun t ω => ⟨gbmSDF_pos _ _ _ _ t ω, gbmSDF_pos _ _ _ _ t ω⟩, hval, hval', ?_⟩
  have hj := guidance_jump_atMS hB measurable_bmPath h𝓕 ha hτ hϖ hrv hiv (B := fun _ => 1)
    (Pa := fun ω => cfgValue r i ϖ τ * r / (sbar + σs * bmW a ω))
    (Pa' := fun ω => cfgValue r r ϖ τ * r / (sbar + σs * bmW a ω))
    (s := bmSurplus sbar σs) hG hI hG' hI' (by filter_upwards [hval] with ω h _; exact h)
    (by filter_upwards [hval'] with ω h _; exact h)
  filter_upwards [hj, hpv] with ω hω e2 hS
  exact hω (gbmSDF_pos _ _ _ _ a ω).ne' (gbmSDF_pos _ _ _ _ a ω).ne'
    (by rw [e2]; exact (div_pos hS hr).ne') (div_pos (mul_pos hV hr) hS)
    (div_pos (mul_pos hV' hr) hS)

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: the diffusion of the geometric discount
factor is unbounded**, so the instance is outside the bounded-diffusion class
`TidyR7GuidanceSDF.SDFPiece` of the earlier modules: for `σ ≠ 0` and `0 < t`, `s ≤ t`, the
process `σΛ` is not an admissible bounded integrand on `[s, t]` for any bound `C`
(`W_t` exceeds any level with positive probability). -/
theorem not_itoIntegrand_gbm {σ : ℝ} (hσ : σ ≠ 0) (r i T : ℝ) {s t : ℝ} (hst : s ≤ t)
    (ht : 0 < t) (C : ℝ) :
    ¬ ItoIntegrand gaussSeq bmF (fun u ω => σ * gbmSDF σ r i T u ω) s t C := by
  intro hH
  set D : ℝ := Real.exp (-rateInt r i T t - σ ^ 2 / 2 * t) with hD
  have hD0 : 0 < D := Real.exp_pos _
  have hσ0 : 0 < |σ| := abs_pos.2 hσ
  set g : ℝ → ℝ := fun x => |σ| * D * Real.exp (σ * x) with hg
  have hgc : Continuous g := by fun_prop
  set x₀ : ℝ := Real.log ((|C| + 1) / (|σ| * D)) / σ with hx₀
  have hgx : g x₀ = |C| + 1 := by
    simp only [hg, hx₀]
    rw [mul_div_cancel₀ _ hσ, Real.exp_log (by positivity)]
    field_simp
  have hopen : IsOpen {x | C < g x} := isOpen_lt continuous_const hgc
  have hne : x₀ ∈ {x | C < g x} := by
    change C < g x₀
    rw [hgx]
    linarith [le_abs_self C]
  have hvol : volume {x | C < g x} ≠ 0 := (hopen.measure_pos volume ⟨x₀, hne⟩).ne'
  have hpos := gaussSeq_preimage_pos ht hopen.measurableSet hvol
  obtain ⟨ω, hω⟩ := MeasureTheory.nonempty_of_measure_ne_zero hpos
  have hb := hH.bound t ⟨hst, le_rfl⟩ ω
  change C < g (bmW t ω) at hω
  have e : |σ * gbmSDF σ r i T t ω| = g (bmW t ω) := by
    rw [abs_mul, abs_of_pos (gbmSDF_pos _ _ _ _ _ _), gbmSDF]
    simp only [hg, hD]
    rw [mul_assoc, ← Real.exp_add]
  rw [e] at hb
  linarith

end Cochrane.LongTermDebtDynamics.TidyR10GuidanceGBM
