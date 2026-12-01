/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR8StochWerningNaturalTrack
import ZeroBound.TidyR9StochWerningInnovations

/-!
# The tracking model: stable innovations, martingales, `(c, H)`, and `E_s x_t`

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, pp. 474–476 ("the
equilibrium nominal interest rate is zero up to period `T`, and then rises back to the natural
rate `i_t = u_{r,t}`, for `t ≥ T`", p. 474; "multiple forward-stable equilibrium inflation
paths, indexed by the free constant `C`", p. 475), equations (20.5)–(20.10), with a random
natural rate `u_r = trapStep u T + ν`, `E_t dν = −ην dt` (TidyR8StochWerningNaturalTrack,
`TidyR8StochWerningNaturalTrack.IsStochEqmTrack`).

TidyR8StochWerningNaturalTrack builds one family of tracking equilibria (`trackPi`, `trackX`,
indexed by `π_T`, with no added stable innovation) and computes `E_sπ_t`. Here:

* **Linearity** (`swtrack_sub_isStochEqm`, `swtrack_add_isStochEqm`): the difference of two
  tracking equilibria with the same shock `ν` is an equilibrium of the unforced trap model
  (`i = u = g = ν = 0`), and adding an unforced equilibrium to a tracking equilibrium gives a
  tracking equilibrium. So the natural-rate shock is absorbed by one particular solution and the
  remaining freedom is exactly that of the trap with `ν = 0`.
* **Added stable innovations**: `swtrack_ou_loading` (constant loading `b`, on the
  natural Brownian filtration; the equilibria with `b ≠ 0` differ from `b = 0`,
  `bmPath_swtrack_loading`), `swtrack_loading` (`C¹` loadings), and on the completed filtration
  every admissible loading process (`swtrack_eqm_of_integrand`), each bounded in mean square.
* **The martingale description**: `swtrack_martingale_of_eqm` (on any filtration,
  relative to any reference tracking equilibrium `(x', π')`, `M_t = e^{λ^b t}(π_t − π'_t)` is a
  continuous adapted martingale with `e^{−λ^b t}M_t` bounded in `L¹`, `π = π' + e^{−λ^b t}M`,
  `x = x' + (λ^f/κ)e^{−λ^b t}M`) and `swtrack_eqm_of_martingale` (the converse); this is
  `TidyR8StochWerningMartingale.martingale_of_isStochEqm` / `isStochEqm_of_martingale` with
  natural-rate shocks `ν ≠ 0`.
* **The `(c, H)` description on the Brownian filtration**: `swtrack_eqm_rep` (every regular
  `L¹`-bounded tracking equilibrium for `augment P (bmFiltrationReal W)` with `π_t ∈ L²` is
  `π_t = trackPi(0)_t + e^{−λ^b t}(c + ∫_0^t H dW)`, `x` likewise, `c = E[π_0 − trackPi(0)_0]`)
  and `swtrack_eqm_of_integrand` (every `(c, H)` with `E∫_0^t H² ≤ K e^{2λ^b t}` gives one,
  bounded in mean square). Non-vacuity: `bmPath_swtrack_rep`, `bmPath_swtrack_window`.
* **`E_s x_t` in the tracking model**: `swtrack_condExp_x`,
  `E_s x_t = wX(0)_t + (λ^f/κ)(e^{−λ^b(t−s)}(π_s − wPi(0)_s) + K(s,t)ν_s)
  − c(t)e^{−η(t−s)}ν_s/κ`, with `c(t)` the deterministic response `trackD` (not the constant `c`
  of the `(c, H)` form).
-/

namespace Cochrane.ZeroBound.TidyR10StochWerningTrackMart

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR7StochWerningTrap
open Cochrane.ZeroBound.TidyR7StochWerningExist Cochrane.ZeroBound.TidyR7StochWerningNaturalExist
open Cochrane.ZeroBound.TidyR8StochWerningNaturalMean
open Cochrane.ZeroBound.TidyR8StochWerningMartingale Cochrane.ZeroBound.TidyR8StochWerningActiveTrap
open Cochrane.ZeroBound.TidyR8StochWerningNaturalTrack
open Cochrane.ZeroBound.TidyR9StochWerningInnovations
open Cochrane.ZeroBound.TidyR7OrnsteinUhlenbeck Cochrane.ZeroBound.TidyR7BrownianTools
open Cochrane.ZeroBound.TidyR7BrownianQV Cochrane.ZeroBound.TidyR10DoobAugment
open Cochrane.ZeroBound.TidyR13MRepIntegral
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ## Tools -/

/-- Cochrane (2023), §20.2.2, p. 475: the unforced family member `wPi(0)` of the trap with
`u = g = 0` is zero. -/
theorem swtrack_wPi_zero (σ κ ρ T t : ℝ) : wPi σ κ ρ T 0 0 0 t = 0 := by
  unfold wPi trapPi
  split_ifs <;> simp

/-- Cochrane (2023), (20.10), p. 475: the unforced output path `wX(0)` with `u = g = 0` is
zero. -/
theorem swtrack_wX_zero (σ κ ρ T t : ℝ) : wX σ κ ρ T 0 0 0 t = 0 := by
  unfold wX trapPi trapY
  split_ifs <;> simp

/-- Cochrane (2023), §20.2.2, p. 474: the zero trap step vanishes. -/
theorem swtrack_trapStep_zero (T t : ℝ) : trapStep 0 T t = 0 := by
  simp [trapStep]

/-- Cochrane (2023), (20.5)–(20.6), p. 474 (tool): **`E_t dZ = D dt` is additive** when the
drifts have interval-integrable paths. -/
theorem swtrack_expDrift_add {𝓕 : Filtration ℝ mΩ} {Z D Z' D' : ℝ → Ω → ℝ}
    (h : ExpDrift P 𝓕 Z D) (h' : ExpDrift P 𝓕 Z' D')
    (hD : ∀ ω s t, IntervalIntegrable (fun r => D r ω) volume s t)
    (hD' : ∀ ω s t, IntervalIntegrable (fun r => D' r ω) volume s t) :
    ExpDrift P 𝓕 (fun t ω => Z t ω + Z' t ω) (fun r ω => D r ω + D' r ω) := by
  intro s t hs hst
  obtain ⟨i1, c1⟩ := h s t hs hst
  obtain ⟨i2, c2⟩ := h' s t hs hst
  have e : (fun ω => (Z t ω + Z' t ω) - (Z s ω + Z' s ω) - ∫ r in s..t, (D r ω + D' r ω)) =
      (fun ω => Z t ω - Z s ω - ∫ r in s..t, D r ω) +
        fun ω => Z' t ω - Z' s ω - ∫ r in s..t, D' r ω := by
    funext ω
    simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (hD ω s t) (hD' ω s t)]
    ring
  rw [e]
  refine ⟨i1.add i2, ?_⟩
  filter_upwards [condExp_add i1 i2 (𝓕 s), c1, c2] with ω e1 e2 e3
  rw [e1, Pi.add_apply, e2, e3]
  simp

/-- Cochrane (2023), (20.5)–(20.6), p. 474 (tool): **`E_t dZ = D dt` is subtractive** when the
drifts have interval-integrable paths. -/
theorem swtrack_expDrift_sub {𝓕 : Filtration ℝ mΩ} {Z D Z' D' : ℝ → Ω → ℝ}
    (h : ExpDrift P 𝓕 Z D) (h' : ExpDrift P 𝓕 Z' D')
    (hD : ∀ ω s t, IntervalIntegrable (fun r => D r ω) volume s t)
    (hD' : ∀ ω s t, IntervalIntegrable (fun r => D' r ω) volume s t) :
    ExpDrift P 𝓕 (fun t ω => Z t ω - Z' t ω) (fun r ω => D r ω - D' r ω) := by
  intro s t hs hst
  obtain ⟨i1, c1⟩ := h s t hs hst
  obtain ⟨i2, c2⟩ := h' s t hs hst
  have e : (fun ω => (Z t ω - Z' t ω) - (Z s ω - Z' s ω) - ∫ r in s..t, (D r ω - D' r ω)) =
      (fun ω => Z t ω - Z s ω - ∫ r in s..t, D r ω) -
        fun ω => Z' t ω - Z' s ω - ∫ r in s..t, D' r ω := by
    funext ω
    simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_sub (hD ω s t) (hD' ω s t)]
    ring
  rw [e]
  refine ⟨i1.sub i2, ?_⟩
  filter_upwards [condExp_sub i1 i2 (𝓕 s), c1, c2] with ω e1 e2 e3
  rw [e1, Pi.sub_apply, e2, e3]
  simp

/-- Cochrane (2023), §20.2.2, p. 474 (tool): regular processes are closed under addition. -/
theorem swtrack_regular_add {𝓕 : Filtration ℝ mΩ} {Z Z' : ℝ → Ω → ℝ} (h : Regular 𝓕 Z)
    (h' : Regular 𝓕 Z') : Regular 𝓕 (fun t ω => Z t ω + Z' t ω) :=
  ⟨fun ω => (h.1 ω).add (h'.1 ω), fun t => (h.2 t).add (h'.2 t)⟩

/-- Cochrane (2023), §20.2.2, p. 474 (tool): regular processes are closed under subtraction. -/
theorem swtrack_regular_sub {𝓕 : Filtration ℝ mΩ} {Z Z' : ℝ → Ω → ℝ} (h : Regular 𝓕 Z)
    (h' : Regular 𝓕 Z') : Regular 𝓕 (fun t ω => Z t ω - Z' t ω) :=
  ⟨fun ω => (h.1 ω).sub (h'.1 ω), fun t => (h.2 t).sub (h'.2 t)⟩

/-- Cochrane (2023), §20.2.2, p. 474 (tool): `L¹`-bounded processes are closed under
subtraction. -/
theorem swtrack_bddL1_sub {Z Z' : ℝ → Ω → ℝ} (h : BddL1 P Z) (h' : BddL1 P Z') :
    BddL1 P (fun t ω => Z t ω - Z' t ω) := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨K', hK'⟩ := h'
  refine ⟨K + K', fun t ht => ⟨(hK t ht).1.sub (hK' t ht).1, ?_⟩⟩
  calc ∫ ω, |Z t ω - Z' t ω| ∂P ≤ ∫ ω, (|Z t ω| + |Z' t ω|) ∂P :=
        integral_mono ((hK t ht).1.sub (hK' t ht).1).abs
          ((hK t ht).1.abs.add (hK' t ht).1.abs) fun ω => abs_sub _ _
    _ = ∫ ω, |Z t ω| ∂P + ∫ ω, |Z' t ω| ∂P :=
        integral_add (hK t ht).1.abs (hK' t ht).1.abs
    _ ≤ K + K' := add_le_add (hK t ht).2 (hK' t ht).2

/-- Cochrane (2023), (20.5), p. 474 (tool): under the tracking rule the IS drift
`σ(0 − z − (u + 1{t<T}ν))` of a continuous `z` has interval-integrable paths. -/
theorem swtrack_intervalIntegrable_x {σ T u : ℝ} {ν z : ℝ → Ω → ℝ}
    (hν : ∀ ω, Continuous fun t => ν t ω) (hz : ∀ ω, Continuous fun t => z t ω) (ω : Ω)
    (s t : ℝ) :
    IntervalIntegrable (fun r => σ * (0 - z r ω - (trapStep u T r + trapStep 1 T r * ν r ω)))
      volume s t :=
  (((intervalIntegrable_const (μ := volume)).sub ((hz ω).intervalIntegrable s t)).sub
    ((trapStep_intervalIntegrable u T s t).add
      ((trapStep_intervalIntegrable 1 T s t).mul_continuousOn
        (hν ω).continuousOn))).const_mul σ

/-- Cochrane (2023), (20.6), p. 474 (tool): the Phillips-curve drift `ρz − κ(y + g)` of
continuous `y, z` has interval-integrable paths. -/
theorem swtrack_intervalIntegrable_pi {ρ κ T g : ℝ} {y z : ℝ → Ω → ℝ}
    (hy : ∀ ω, Continuous fun t => y t ω) (hz : ∀ ω, Continuous fun t => z t ω) (ω : Ω)
    (s t : ℝ) :
    IntervalIntegrable (fun r => ρ * z r ω - κ * (y r ω + trapStep g T r)) volume s t :=
  (((hz ω).intervalIntegrable s t).const_mul ρ).sub
    ((((hy ω).intervalIntegrable s t).add (trapStep_intervalIntegrable g T s t)).const_mul κ)

/-! ## Linearity of the tracking model -/

/-- **Cochrane (2023), (20.5)–(20.6), p. 474, under the tracking rule: the difference of two
tracking equilibria is an unforced trap equilibrium.** If `(x, π)` and `(x', π')` are tracking
equilibria (`IsStochEqmTrack`) with the same natural-rate shock `ν` and continuous paths, then
`(x − x', π − π')` is a stochastic equilibrium with `i = 0`, `u = g = 0` and `ν = 0`. -/
theorem swtrack_sub_isStochEqm {σ ρ κ : ℝ} {𝓕 : Filtration ℝ mΩ} {T u g : ℝ}
    {ν x π x' π' : ℝ → Ω → ℝ} (hνc : ∀ ω, Continuous fun t => ν t ω)
    (hxc : ∀ ω, Continuous fun t => x t ω) (hπc : ∀ ω, Continuous fun t => π t ω)
    (hxc' : ∀ ω, Continuous fun t => x' t ω) (hπc' : ∀ ω, Continuous fun t => π' t ω)
    (h : IsStochEqmTrack σ ρ κ P 𝓕 T u g ν x π)
    (h' : IsStochEqmTrack σ ρ κ P 𝓕 T u g ν x' π') :
    IsStochEqm σ ρ κ P 𝓕 (fun _ => 0) (trapStep 0 T) (trapStep 0 T) (fun _ _ => 0)
      (fun t ω => x t ω - x' t ω) (fun t ω => π t ω - π' t ω) := by
  refine ⟨expDrift_of_ae_eq (swtrack_expDrift_sub (expDrift_x_track h) (expDrift_x_track h')
      (swtrack_intervalIntegrable_x hνc hπc) (swtrack_intervalIntegrable_x hνc hπc'))
      (Eventually.of_forall fun ω r _ => ?_),
    expDrift_of_ae_eq (swtrack_expDrift_sub h.2 h'.2 (swtrack_intervalIntegrable_pi hxc hπc)
      (swtrack_intervalIntegrable_pi hxc' hπc')) (Eventually.of_forall fun ω r _ => ?_)⟩
  · simp only [swtrack_trapStep_zero]
    ring
  · simp only [swtrack_trapStep_zero]
    ring

/-- **Cochrane (2023), (20.5)–(20.6), p. 474, under the tracking rule: adding an unforced trap
equilibrium.** If `(x', π')` is a tracking equilibrium with shock `ν` and `(y, z)` is a
stochastic equilibrium with `i = 0`, `u = g = 0`, `ν = 0` (all paths continuous), then
`(x' + y, π' + z)` is a tracking equilibrium with shock `ν`. -/
theorem swtrack_add_isStochEqm {σ ρ κ : ℝ} {𝓕 : Filtration ℝ mΩ} {T u g : ℝ}
    {ν x' π' y z : ℝ → Ω → ℝ} (hνc : ∀ ω, Continuous fun t => ν t ω)
    (hxc' : ∀ ω, Continuous fun t => x' t ω) (hπc' : ∀ ω, Continuous fun t => π' t ω)
    (hyc : ∀ ω, Continuous fun t => y t ω) (hzc : ∀ ω, Continuous fun t => z t ω)
    (h' : IsStochEqmTrack σ ρ κ P 𝓕 T u g ν x' π')
    (h0 : IsStochEqm σ ρ κ P 𝓕 (fun _ => 0) (trapStep 0 T) (trapStep 0 T) (fun _ _ => 0) y z) :
    IsStochEqmTrack σ ρ κ P 𝓕 T u g ν (fun t ω => x' t ω + y t ω)
      (fun t ω => π' t ω + z t ω) := by
  have i0x : ∀ ω s t, IntervalIntegrable
      (fun r => σ * ((fun _ => (0 : ℝ)) r - z r ω - (trapStep 0 T r + (fun _ _ => (0 : ℝ)) r ω)))
      volume s t := fun ω s t => by
    simp only [swtrack_trapStep_zero, add_zero]
    exact (((intervalIntegrable_const (μ := volume)).sub
      ((hzc ω).intervalIntegrable s t)).sub (intervalIntegrable_const (μ := volume))).const_mul σ
  have i0π : ∀ ω s t, IntervalIntegrable
      (fun r => ρ * z r ω - κ * (y r ω + trapStep 0 T r)) volume s t :=
    swtrack_intervalIntegrable_pi hyc hzc
  refine ⟨expDrift_of_ae_eq (swtrack_expDrift_add (expDrift_x_track h') h0.1
      (swtrack_intervalIntegrable_x hνc hπc') i0x) (Eventually.of_forall fun ω r _ => ?_),
    expDrift_of_ae_eq (swtrack_expDrift_add h'.2 h0.2 (swtrack_intervalIntegrable_pi hxc' hπc')
      i0π) (Eventually.of_forall fun ω r _ => ?_)⟩
  · have e := trackRate_sub T u ν r ω
    simp only [swtrack_trapStep_zero]
    linear_combination (-σ) * e
  · simp only [swtrack_trapStep_zero]
    ring

/-! ## The martingale description with natural-rate shocks -/

/-- **Cochrane (2023), §20.2.2, pp. 474–476, under the tracking rule with natural-rate shocks:
every tracking equilibrium is given by a martingale.** On any filtration, let `(x', π')` be a
regular `L¹`-bounded tracking equilibrium with shock `ν` (continuous paths). In every regular
`L¹`-bounded tracking equilibrium `(x, π)` with the same shock,
`M_t = e^{λ^b t}(π_t − π'_t)` is a continuous adapted martingale on `[0, ∞)`, `e^{−λ^b t}M_t`
is `L¹`-bounded, `π = π' + e^{−λ^b t}M` on every path and
`x_t = x'_t + (λ^f/κ)e^{−λ^b t}M_t` almost surely at every date. The natural-rate version of
`TidyR8StochWerningMartingale.martingale_of_isStochEqm`. -/
theorem swtrack_martingale_of_eqm [IsProbabilityMeasure P] {σ ρ κ : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) {𝓕 : Filtration ℝ mΩ} {T u g : ℝ} {ν x π x' π' : ℝ → Ω → ℝ}
    (hνc : ∀ ω, Continuous fun t => ν t ω) (hx : Regular 𝓕 x) (hxb : BddL1 P x)
    (hπ : Regular 𝓕 π) (hπb : BddL1 P π) (h : IsStochEqmTrack σ ρ κ P 𝓕 T u g ν x π)
    (hx' : Regular 𝓕 x') (hxb' : BddL1 P x') (hπ' : Regular 𝓕 π') (hπb' : BddL1 P π')
    (h' : IsStochEqmTrack σ ρ κ P 𝓕 T u g ν x' π') :
    (∀ ω, Continuous fun t => Real.exp (lamb ρ κ σ * t) * (π t ω - π' t ω)) ∧
      (∀ t, StronglyMeasurable[𝓕 t] fun ω => Real.exp (lamb ρ κ σ * t) * (π t ω - π' t ω)) ∧
      (∀ s t, 0 ≤ s → s ≤ t →
        P[fun ω => Real.exp (lamb ρ κ σ * t) * (π t ω - π' t ω) | 𝓕 s] =ᵐ[P]
          fun ω => Real.exp (lamb ρ κ σ * s) * (π s ω - π' s ω)) ∧
      BddL1 P (fun t ω => Real.exp (-(lamb ρ κ σ * t)) *
        (Real.exp (lamb ρ κ σ * t) * (π t ω - π' t ω))) ∧
      (∀ t ω, π t ω = π' t ω + Real.exp (-(lamb ρ κ σ * t)) *
        (Real.exp (lamb ρ κ σ * t) * (π t ω - π' t ω))) ∧
      ∀ t, 0 ≤ t → x t =ᵐ[P] fun ω => x' t ω + lamf ρ κ σ / κ *
        (Real.exp (-(lamb ρ κ σ * t)) * (Real.exp (lamb ρ κ σ * t) * (π t ω - π' t ω))) := by
  have hD := swtrack_sub_isStochEqm hνc hx.1 hπ.1 hx'.1 hπ'.1 h h'
  have hm := martingale_of_isStochEqm hσ hκ (swtrack_regular_sub hx hx')
    (swtrack_bddL1_sub hxb hxb') (swtrack_regular_sub hπ hπ') (swtrack_bddL1_sub hπb hπb') hD
  simp only [swtrack_wPi_zero, swtrack_wX_zero, sub_zero, zero_add] at hm
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := hm
  refine ⟨h1, h2, h3, h4, fun t ω => ?_, fun t ht => ?_⟩
  · have e : Real.exp (-(lamb ρ κ σ * t)) * Real.exp (lamb ρ κ σ * t) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination (-(π t ω - π' t ω)) * e
  · filter_upwards [h6 t ht] with ω hω
    linarith

/-- **Cochrane (2023), §20.2.2, pp. 474–476, under the tracking rule with natural-rate shocks:
every martingale gives a tracking equilibrium.** On any filtration, if `(x', π')` is a tracking
equilibrium with shock `ν` (continuous paths) and `M` is a continuous adapted martingale on
`[0, ∞)` with `e^{−λ^b t}M_t` bounded in `L¹`, then
`(x' + (λ^f/κ)e^{−λ^b t}M, π' + e^{−λ^b t}M)` is a tracking equilibrium with shock `ν`; it is
regular and `L¹`-bounded when `(x', π')` is. The natural-rate version of
`TidyR8StochWerningMartingale.isStochEqm_of_martingale`. -/
theorem swtrack_eqm_of_martingale [IsProbabilityMeasure P] {σ ρ κ : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) {𝓕 : Filtration ℝ mΩ} {T u g : ℝ} {ν x' π' M : ℝ → Ω → ℝ}
    (hνc : ∀ ω, Continuous fun t => ν t ω) (hx' : Regular 𝓕 x') (hxb' : BddL1 P x')
    (hπ' : Regular 𝓕 π') (hπb' : BddL1 P π') (h' : IsStochEqmTrack σ ρ κ P 𝓕 T u g ν x' π')
    (hMc : ∀ ω, Continuous fun t => M t ω) (hMm : ∀ t, StronglyMeasurable[𝓕 t] (M t))
    (hmart : ∀ s t, 0 ≤ s → s ≤ t → P[M t | 𝓕 s] =ᵐ[P] M s)
    (hζb : BddL1 P (fun t ω => Real.exp (-(lamb ρ κ σ * t)) * M t ω)) :
    IsStochEqmTrack σ ρ κ P 𝓕 T u g ν
        (fun t ω => x' t ω + lamf ρ κ σ / κ * (Real.exp (-(lamb ρ κ σ * t)) * M t ω))
        (fun t ω => π' t ω + Real.exp (-(lamb ρ κ σ * t)) * M t ω) ∧
      Regular 𝓕 (fun t ω => x' t ω + lamf ρ κ σ / κ * (Real.exp (-(lamb ρ κ σ * t)) * M t ω)) ∧
      Regular 𝓕 (fun t ω => π' t ω + Real.exp (-(lamb ρ κ σ * t)) * M t ω) ∧
      BddL1 P (fun t ω => x' t ω + lamf ρ κ σ / κ * (Real.exp (-(lamb ρ κ σ * t)) * M t ω)) ∧
      BddL1 P (fun t ω => π' t ω + Real.exp (-(lamb ρ κ σ * t)) * M t ω) := by
  obtain ⟨heq, hrx, hrπ, hbx, hbπ⟩ := isStochEqm_of_martingale hσ hκ T 0 0 hMc hMm hmart hζb
  have ex : zX σ κ ρ T 0 0 0 (fun t ω => Real.exp (-(lamb ρ κ σ * t)) * M t ω) =
      fun t ω => lamf ρ κ σ / κ * (Real.exp (-(lamb ρ κ σ * t)) * M t ω) := by
    funext t ω
    simp [zX, swtrack_wX_zero]
  have eπ : zPi σ κ ρ T 0 0 0 (fun t ω => Real.exp (-(lamb ρ κ σ * t)) * M t ω) =
      fun t ω => Real.exp (-(lamb ρ κ σ * t)) * M t ω := by
    funext t ω
    simp [zPi, swtrack_wPi_zero]
  simp only [ex, eπ] at heq hrx hrπ hbx hbπ
  have hbadd : ∀ {Z Z' : ℝ → Ω → ℝ}, BddL1 P Z → BddL1 P Z' →
      BddL1 P (fun t ω => Z t ω + Z' t ω) := by
    intro Z Z' h1 h2
    obtain ⟨K, hK⟩ := h1
    obtain ⟨K', hK'⟩ := h2
    refine ⟨K + K', fun t ht => ⟨(hK t ht).1.add (hK' t ht).1, ?_⟩⟩
    calc ∫ ω, |Z t ω + Z' t ω| ∂P ≤ ∫ ω, (|Z t ω| + |Z' t ω|) ∂P :=
          integral_mono ((hK t ht).1.add (hK' t ht).1).abs
            ((hK t ht).1.abs.add (hK' t ht).1.abs) fun ω => abs_add_le _ _
      _ = ∫ ω, |Z t ω| ∂P + ∫ ω, |Z' t ω| ∂P :=
          integral_add (hK t ht).1.abs (hK' t ht).1.abs
      _ ≤ K + K' := add_le_add (hK t ht).2 (hK' t ht).2
  exact ⟨swtrack_add_isStochEqm hνc hx'.1 hπ'.1 hrx.1 hrπ.1 h' heq,
    swtrack_regular_add hx' hrx, swtrack_regular_add hπ' hrπ, hbadd hxb' hbx, hbadd hπb' hbπ⟩

/-! ## Added stable innovations on the Brownian filtration -/

variable {W : ℝ≥0 → Ω → ℝ}

/-- **Cochrane (2023), §20.2.2, p. 474, under the tracking rule: a constant stable-direction
innovation loading.** On the natural Brownian filtration, for a regular `L²`-bounded shock `ν`
with `E_t dν = −ην dt` (`η ≥ 0`), every `π_T` and every loading `b`, the processes
`π = trackPi(π_T) + ζ^b`, `x = trackX(π_T) + (λ^f/κ)ζ^b`, with `ζ^b = ouProc λ^b 0 0 b W` (the
innovation `dπ = b dW` beyond the natural-rate response), are a regular tracking equilibrium,
bounded in mean square. -/
theorem swtrack_ou_loading [IsProbabilityMeasure P] (hB : IsPreBrownianReal W P)
    (hW : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous fun t => W t ω)
    (hW0 : ∀ ω, W 0 ω = 0) {σ ρ κ η : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hη : 0 ≤ η)
    (T u g πT b : ℝ) {ν : ℝ → Ω → ℝ} (hν : Regular (bmFiltrationReal W hW) ν)
    (hνb : BddL2 P ν) (hνd : ExpDrift P (bmFiltrationReal W hW) ν (fun r ω => -(η * ν r ω))) :
    IsStochEqmTrack σ ρ κ P (bmFiltrationReal W hW) T u g ν
        (fun t ω => trackX σ κ ρ η T u g πT ν t ω +
          lamf ρ κ σ / κ * ouProc (lamb ρ κ σ) 0 0 b W t ω)
        (fun t ω => trackPi σ κ ρ η T u g πT ν t ω + ouProc (lamb ρ κ σ) 0 0 b W t ω) ∧
      Regular (bmFiltrationReal W hW)
        (fun t ω => trackPi σ κ ρ η T u g πT ν t ω + ouProc (lamb ρ κ σ) 0 0 b W t ω) ∧
      Regular (bmFiltrationReal W hW)
        (fun t ω => trackX σ κ ρ η T u g πT ν t ω +
          lamf ρ κ σ / κ * ouProc (lamb ρ κ σ) 0 0 b W t ω) ∧
      BddL2 P (fun t ω => trackPi σ κ ρ η T u g πT ν t ω + ouProc (lamb ρ κ σ) 0 0 b W t ω) ∧
      BddL2 P (fun t ω => trackX σ κ ρ η T u g πT ν t ω +
          lamf ρ κ σ / κ * ouProc (lamb ρ κ σ) 0 0 b W t ω) := by
  have h0 := isStochEqm_eq (P := P) hB hW hcont hσ hκ (ρ := ρ) T 0 0 0 b
  have ex : eqX σ κ ρ T 0 0 0 b W = fun t ω => lamf ρ κ σ / κ * ouProc (lamb ρ κ σ) 0 0 b W t ω :=
    by funext t ω; simp [eqX, swtrack_wX_zero]
  have eπ : eqPi σ κ ρ T 0 0 0 b W = ouProc (lamb ρ κ σ) 0 0 b W := by
    funext t ω; simp [eqPi, swtrack_wPi_zero]
  have rx := regular_eqX hW hcont hσ hκ (ρ := ρ) T 0 0 0 b
  have rπ := regular_eqPi hW hcont hσ hκ (ρ := ρ) T 0 0 0 b
  have bx := bddL2_eqX hB hW hcont hW0 hσ hκ (ρ := ρ) T 0 0 0 b
  have bπ := bddL2_eqPi hB hW hcont hW0 hσ hκ (ρ := ρ) T 0 0 0 b
  simp only [ex, eπ] at h0 rx bx rπ bπ
  have ht := isStochEqmTrack_trackPi (P := P) (ρ := ρ) hσ hκ hη T u g πT hν hνb.bddL1 hνd
  obtain ⟨tπ, tx, tbπ, tbx⟩ := regular_bddL2_track (P := P) (ρ := ρ) hW hσ hκ hη T u g πT hν hνb
  exact ⟨swtrack_add_isStochEqm hν.1 tx.1 tπ.1 rx.1 rπ.1 ht h0, swtrack_regular_add tπ rπ,
    swtrack_regular_add tx rx, BddL2.add tbπ bπ, BddL2.add tbx bx⟩

/-- **Cochrane (2023), §20.2.2, p. 474, under the tracking rule: time-varying stable
innovation loadings.** On the natural Brownian filtration, with `ν` as in `swtrack_ou_loading`,
for a `C¹` loading `b` (derivative continuous, `|b| ≤ B` on `[0, ∞)`) and every `π_T`, the
processes `trackPi(π_T) + ζ^b`, `trackX(π_T) + (λ^f/κ)ζ^b` (`ζ^b` the Wiener-integral innovation
`TidyR8StochWerningMartingale.zetaB`) are a regular tracking equilibrium bounded in mean
square. -/
theorem swtrack_loading (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) {σ ρ κ η : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hη : 0 ≤ η) (T u g πT : ℝ) {b b' : ℝ → ℝ} (hb : ∀ x, HasDerivAt b (b' x) x)
    (hb'c : Continuous b') {B : ℝ} (hbB : ∀ u, 0 ≤ u → |b u| ≤ B) {ν : ℝ → Ω → ℝ}
    (hν : Regular (bmFiltrationReal W hW) ν) (hνb : BddL2 P ν)
    (hνd : ExpDrift P (bmFiltrationReal W hW) ν (fun r ω => -(η * ν r ω))) :
    IsStochEqmTrack σ ρ κ P (bmFiltrationReal W hW) T u g ν
        (fun t ω => trackX σ κ ρ η T u g πT ν t ω +
          lamf ρ κ σ / κ * zetaB (lamb ρ κ σ) b b' W t ω)
        (fun t ω => trackPi σ κ ρ η T u g πT ν t ω + zetaB (lamb ρ κ σ) b b' W t ω) ∧
      BddL2 P (fun t ω => trackPi σ κ ρ η T u g πT ν t ω + zetaB (lamb ρ κ σ) b b' W t ω) ∧
      BddL2 P (fun t ω => trackX σ κ ρ η T u g πT ν t ω +
          lamf ρ κ σ / κ * zetaB (lamb ρ κ σ) b b' W t ω) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨h0, rπ, rx, bπ, bx⟩ := isStochEqm_loading hB hW hcont hσ hκ (ρ := ρ) T 0 0 0 hb hb'c
    hbB
  have ex : zX σ κ ρ T 0 0 0 (zetaB (lamb ρ κ σ) b b' W) =
      fun t ω => lamf ρ κ σ / κ * zetaB (lamb ρ κ σ) b b' W t ω := by
    funext t ω; simp [zX, swtrack_wX_zero]
  have eπ : zPi σ κ ρ T 0 0 0 (zetaB (lamb ρ κ σ) b b' W) = zetaB (lamb ρ κ σ) b b' W := by
    funext t ω; simp [zPi, swtrack_wPi_zero]
  simp only [ex, eπ] at h0 rx bx rπ bπ
  have ht := isStochEqmTrack_trackPi (P := P) (ρ := ρ) hσ hκ hη T u g πT hν hνb.bddL1 hνd
  obtain ⟨tπ, tx, tbπ, tbx⟩ := regular_bddL2_track (P := P) (ρ := ρ) hW hσ hκ hη T u g πT hν hνb
  exact ⟨swtrack_add_isStochEqm hν.1 tx.1 tπ.1 rx.1 rπ.1 ht h0, BddL2.add tbπ bπ,
    BddL2.add tbx bx⟩

/-! ## `(c, H)` on the completed Brownian filtration -/

/-- **Cochrane (2023), §20.2.2, pp. 474–476, under the tracking rule: which innovations occur.**
Let `W` be pre-Brownian with measurable values and every path continuous,
`𝓕 = bmFiltrationReal W`, `𝓖 = augment P 𝓕`, `σ, κ > 0`, `η ≥ 0`, and `ν` a regular
(for `𝓕`) `L²`-bounded shock with `E_t dν = −ην dt` for `𝓕`. In every regular (for `𝓖`)
`L¹`-bounded tracking equilibrium `(x, π)` for `𝓖` with `π_t ∈ L²` for every `t ≥ 0`,
`π_t = trackPi(0)_t + e^{−λ^b t}(c + ∫_0^t H dW)` and
`x_t = trackX(0)_t + (λ^f/κ)e^{−λ^b t}(c + ∫_0^t H dW)` a.s. for every `t ≥ 0`, with
`c = E[π_0 − trackPi(0)_0]` and ONE `H` in the extended class on every `[0, T']`. The
natural-rate version of `TidyR9StochWerningInnovations.swinnov_eqm_rep`. -/
theorem swtrack_eqm_rep (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) {σ ρ κ η : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hη : 0 ≤ η) {T u g : ℝ} {ν x π : ℝ → Ω → ℝ} (hν : Regular (bmFiltrationReal W hW) ν)
    (hνb : BddL2 P ν) (hνd : ExpDrift P (bmFiltrationReal W hW) ν (fun r ω => -(η * ν r ω)))
    (hx : Regular (augment P (bmFiltrationReal W hW)) x) (hxb : BddL1 P x)
    (hπ : Regular (augment P (bmFiltrationReal W hW)) π) (hπb : BddL1 P π)
    (h : IsStochEqmTrack σ ρ κ P (augment P (bmFiltrationReal W hW)) T u g ν x π)
    (hπ2 : ∀ t, 0 ≤ t → MemLp (π t) 2 P) :
    ∃ H : ℝ → Ω → ℝ, (∀ T', MRepIntegrand P (bmFiltrationReal W hW) H 0 T') ∧
      (∀ t, 0 ≤ t → π t =ᵐ[P] fun ω => trackPi σ κ ρ η T u g 0 ν t ω +
        Real.exp (-(lamb ρ κ σ * t)) * ((∫ ω, (π 0 ω - trackPi σ κ ρ η T u g 0 ν 0 ω) ∂P)
          + mrepInt P (bmFiltrationReal W hW) W H 0 t ω)) ∧
      ∀ t, 0 ≤ t → x t =ᵐ[P] fun ω => trackX σ κ ρ η T u g 0 ν t ω + lamf ρ κ σ / κ *
        (Real.exp (-(lamb ρ κ σ * t)) * ((∫ ω, (π 0 ω - trackPi σ κ ρ η T u g 0 ν 0 ω) ∂P)
          + mrepInt P (bmFiltrationReal W hW) W H 0 t ω)) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨tπ, tx, tbπ, tbx⟩ := regular_bddL2_track (P := P) (ρ := ρ) hW hσ hκ hη T u g 0 hν hνb
  have ht := isStochEqmTrack_trackPi (P := P) (ρ := ρ) (𝓕 := augment P (bmFiltrationReal W hW))
    hσ hκ hη T u g 0 (swinnov_regular_augment hν) hνb.bddL1 (swinnov_expDrift_augment hνd)
  have hD := swtrack_sub_isStochEqm hν.1 hx.1 hπ.1 tx.1 tπ.1 h ht
  have hπ2d : ∀ t, 0 ≤ t → MemLp (fun ω => π t ω - trackPi σ κ ρ η T u g 0 ν t ω) 2 P :=
    fun t ht' => (hπ2 t ht').sub ((Classical.choose_spec tbπ) t ht').1
  obtain ⟨H, hH, hrπ, hrx⟩ := swinnov_eqm_rep hB hW hcont hσ hκ (T := T) (u := 0) (g := 0)
    (swtrack_regular_sub hx (swinnov_regular_augment tx)) (swtrack_bddL1_sub hxb tbx.bddL1)
    (swtrack_regular_sub hπ (swinnov_regular_augment tπ)) (swtrack_bddL1_sub hπb tbπ.bddL1) hD
    hπ2d
  simp only [swtrack_wPi_zero, swtrack_wX_zero, sub_zero, zero_add] at hrπ hrx
  refine ⟨H, hH, fun t ht' => ?_, fun t ht' => ?_⟩
  · filter_upwards [hrπ t ht'] with ω hω
    linarith
  · filter_upwards [hrx t ht'] with ω hω
    linarith

/-- **Cochrane (2023), §20.2.2, pp. 474–476, under the tracking rule: which innovations are
allowed.** With `W`, `𝓕`, `𝓖` and `ν` as in `swtrack_eqm_rep`, for every constant `c` and every
`H` in the extended class on every `[0, T']` with `E∫_0^t H² ≤ K e^{2λ^b t}` for `t ≥ 0`, there is
`M` with every path continuous and `M_t = c + ∫_0^t H dW` a.s. for `t ≥ 0` such that
`(trackX(π_T) + (λ^f/κ)e^{−λ^b t}M, trackPi(π_T) + e^{−λ^b t}M)` is a regular tracking
equilibrium for `𝓖`, bounded in mean square. -/
theorem swtrack_eqm_of_integrand (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) {σ ρ κ η : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hη : 0 ≤ η) (T u g πT c : ℝ) {ν : ℝ → Ω → ℝ} (hν : Regular (bmFiltrationReal W hW) ν)
    (hνb : BddL2 P ν) (hνd : ExpDrift P (bmFiltrationReal W hW) ν (fun r ω => -(η * ν r ω)))
    {H : ℝ → Ω → ℝ} (hH : ∀ T', MRepIntegrand P (bmFiltrationReal W hW) H 0 T') {K : ℝ}
    (hK : ∀ t, 0 ≤ t → ∫ x, Function.uncurry H x ^ 2 ∂mrepMeasure P 0 t
      ≤ K * Real.exp (2 * lamb ρ κ σ * t)) :
    ∃ M : ℝ → Ω → ℝ,
      (∀ t, 0 ≤ t → M t =ᵐ[P] fun ω => c + mrepInt P (bmFiltrationReal W hW) W H 0 t ω) ∧
      (∀ ω, Continuous fun t => M t ω) ∧
      IsStochEqmTrack σ ρ κ P (augment P (bmFiltrationReal W hW)) T u g ν
        (fun t ω => trackX σ κ ρ η T u g πT ν t ω +
          lamf ρ κ σ / κ * innovZeta (lamb ρ κ σ) M t ω)
        (fun t ω => trackPi σ κ ρ η T u g πT ν t ω + innovZeta (lamb ρ κ σ) M t ω) ∧
      Regular (augment P (bmFiltrationReal W hW))
        (fun t ω => trackPi σ κ ρ η T u g πT ν t ω + innovZeta (lamb ρ κ σ) M t ω) ∧
      Regular (augment P (bmFiltrationReal W hW))
        (fun t ω => trackX σ κ ρ η T u g πT ν t ω +
          lamf ρ κ σ / κ * innovZeta (lamb ρ κ σ) M t ω) ∧
      BddL2 P (fun t ω => trackPi σ κ ρ η T u g πT ν t ω + innovZeta (lamb ρ κ σ) M t ω) ∧
      BddL2 P (fun t ω => trackX σ κ ρ η T u g πT ν t ω +
          lamf ρ κ σ / κ * innovZeta (lamb ρ κ σ) M t ω) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨M, hMI, hMc, h0, rx, rπ, bx, bπ⟩ := swinnov_eqm_of_integrand hB hW
    (bmFiltrationReal_isBM hB hW) (ae_of_all _ hcont) hσ hκ (ρ := ρ) T 0 0 c hH hK
  have ex : zX σ κ ρ T 0 0 0 (innovZeta (lamb ρ κ σ) M) =
      fun t ω => lamf ρ κ σ / κ * innovZeta (lamb ρ κ σ) M t ω := by
    funext t ω; simp [zX, swtrack_wX_zero]
  have eπ : zPi σ κ ρ T 0 0 0 (innovZeta (lamb ρ κ σ) M) = innovZeta (lamb ρ κ σ) M := by
    funext t ω; simp [zPi, swtrack_wPi_zero]
  simp only [ex, eπ] at h0 rx bx rπ bπ
  obtain ⟨tπ, tx, tbπ, tbx⟩ := regular_bddL2_track (P := P) (ρ := ρ) hW hσ hκ hη T u g πT hν hνb
  have ht := isStochEqmTrack_trackPi (P := P) (ρ := ρ) (𝓕 := augment P (bmFiltrationReal W hW))
    hσ hκ hη T u g πT (swinnov_regular_augment hν) hνb.bddL1 (swinnov_expDrift_augment hνd)
  exact ⟨M, hMI, hMc, swtrack_add_isStochEqm hν.1 tx.1 tπ.1 rx.1 rπ.1 ht h0,
    swtrack_regular_add (swinnov_regular_augment tπ) rπ,
    swtrack_regular_add (swinnov_regular_augment tx) rx, BddL2.add tbπ bπ, BddL2.add tbx bx⟩

/-! ## `E_s x_t` in the tracking model -/

/-- Cochrane (2023), §20.2.2, p. 474 (tool): conditional expectation of an affine combination,
`E[af + b + dg | m] = aE[f | m] + b + dE[g | m]` almost surely. -/
theorem swtrack_condExp_affine [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (a b d : ℝ) :
    P[fun ω => a * f ω + b + d * g ω | m] =ᵐ[P]
      fun ω => a * P[f | m] ω + b + d * P[g | m] ω := by
  have h1 := condExp_add ((hf.const_mul a).add (integrable_const b)) (hg.const_mul d) m
  have h2 := condExp_add (hf.const_mul a) (integrable_const b) m
  have h3 := condExp_smul (μ := P) a f m
  have h4 := condExp_smul (μ := P) d g m
  have h5 : P[fun _ => b | m] = fun _ => b := condExp_const hm b
  filter_upwards [h1, h2, h3, h4] with ω e1 e2 e3 e4
  change P[(fun ω => a * f ω) + (fun _ => b) + (fun ω => d * g ω) | m] ω = _
  rw [e1, Pi.add_apply, e2, Pi.add_apply, h5]
  change P[a • f | m] ω + b + P[d • g | m] ω = _
  rw [e3, e4]
  simp [smul_eq_mul]

/-- **Cochrane (2023), (20.10), p. 475, under the tracking rule: expected output.** In every
regular `L¹`-bounded tracking equilibrium (shock regular, `L¹`-bounded, `E_t dν = −ην dt`,
`η ≥ 0`), for `0 ≤ s ≤ t`,
`E_s x_t = wX(0)_t + (λ^f/κ)(e^{−λ^b(t−s)}(π_s − wPi(0)_s) + K(s,t)ν_s) − c(t)e^{−η(t−s)}ν_s/κ`
almost surely, with `K = trackK` and `c = trackD`. -/
theorem swtrack_condExp_x [IsProbabilityMeasure P] {σ ρ κ η : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hη : 0 ≤ η) {𝓕 : Filtration ℝ mΩ} {T u g : ℝ} {ν x π : ℝ → Ω → ℝ} (hν : Regular 𝓕 ν)
    (hνb : BddL1 P ν) (hνd : ExpDrift P 𝓕 ν (fun r ω => -(η * ν r ω))) (hx : Regular 𝓕 x)
    (hxb : BddL1 P x) (hπ : Regular 𝓕 π) (hπb : BddL1 P π)
    (h : IsStochEqmTrack σ ρ κ P 𝓕 T u g ν x π) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    P[x t | 𝓕 s] =ᵐ[P] fun ω => wX σ κ ρ T u g 0 t + lamf ρ κ σ / κ *
      (Real.exp (-(lamb ρ κ σ * (t - s))) * (π s ω - wPi σ κ ρ T u g 0 s) +
        trackK (lamb ρ κ σ) η (trackD σ κ ρ η T) s t * ν s ω) -
      trackD σ κ ρ η T t * (Real.exp (-η * (t - s)) * ν s ω) / κ := by
  have ht : 0 ≤ t := hs.trans hst
  have hu := unstable_track hσ hκ hη hν hνb hνd hx hxb hπ hπb h ht
  set L := lamf ρ κ σ * wPi σ κ ρ T u g 0 t - κ * wX σ κ ρ T u g 0 t with hL
  set c := trackD σ κ ρ η T t with hc
  have hxe : x t =ᵐ[P] fun ω => lamf ρ κ σ / κ * π t ω + (-L / κ) + (-c / κ) * ν t ω := by
    filter_upwards [hu] with ω hω
    field_simp
    linarith
  obtain ⟨Kπ, hKπ⟩ := hπb
  obtain ⟨Kν, hKν⟩ := hνb
  have hce := (condExp_congr_ae (m := 𝓕 s) hxe).trans
    (swtrack_condExp_affine (𝓕.le s) (hKπ t ht).1 (hKν t ht).1 _ _ _)
  filter_upwards [hce, condExp_pi_track hσ hκ hη hν ⟨Kν, hKν⟩ hνd hx hxb hπ ⟨Kπ, hKπ⟩ h hs hst,
    condExp_nu hν ⟨Kν, hKν⟩ hνd hs hst] with ω e1 e2 e3
  rw [e1, e2, e3, hL]
  field_simp
  ring

/-! ## Non-vacuity on the constructed Brownian motion -/

open Cochrane.ZeroBound.TidyR7BrownianExist Cochrane.ZeroBound.TidyR7BrownianSchauder

/-- **Cochrane (2023), §20.2.2, p. 474 (non-vacuity): the tracking model with an added stable
innovation.** On bmPath at the book's calibration (`ρ = 0.05`, `σ = κ = 1`, `T = 5`,
`u_r = −2%`), with the OU natural-rate shock `ν = ouProc (1/2) 0 0 (1/100)` of
TidyR8StochWerningNaturalTrack.bmPath_track, the processes with unit stable innovation loading
are a regular tracking equilibrium bounded in mean square, they differ from the equilibrium
without the added innovation, and `E_s x_t` is given by `swtrack_condExp_x`. -/
theorem bmPath_swtrack_loading :
    IsStochEqmTrack 1 (1 / 20) 1 gaussSeq (bmFiltrationReal bmPath measurable_bmPath) 5
        (-2 / 100) 0 (ouProc (1 / 2) 0 0 (1 / 100) bmPath)
        (fun t ω => trackX 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0
          (ouProc (1 / 2) 0 0 (1 / 100) bmPath) t ω +
            lamf (1 / 20) 1 1 / 1 * ouProc (lamb (1 / 20) 1 1) 0 0 1 bmPath t ω)
        (fun t ω => trackPi 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0
          (ouProc (1 / 2) 0 0 (1 / 100) bmPath) t ω +
            ouProc (lamb (1 / 20) 1 1) 0 0 1 bmPath t ω) ∧
      BddL2 gaussSeq (fun t ω => trackPi 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0
          (ouProc (1 / 2) 0 0 (1 / 100) bmPath) t ω +
            ouProc (lamb (1 / 20) 1 1) 0 0 1 bmPath t ω) ∧
      (¬ ∀ t, 0 ≤ t → (fun ω => trackPi 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0
          (ouProc (1 / 2) 0 0 (1 / 100) bmPath) t ω +
            ouProc (lamb (1 / 20) 1 1) 0 0 1 bmPath t ω) =ᵐ[gaussSeq]
          trackPi 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0 (ouProc (1 / 2) 0 0 (1 / 100) bmPath)
            t) ∧
      ∀ s t, 0 ≤ s → s ≤ t →
        gaussSeq[fun ω => trackX 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0
          (ouProc (1 / 2) 0 0 (1 / 100) bmPath) t ω +
            lamf (1 / 20) 1 1 / 1 * ouProc (lamb (1 / 20) 1 1) 0 0 1 bmPath t ω |
          bmFiltrationReal bmPath measurable_bmPath s] =ᵐ[gaussSeq] fun ω =>
          wX 1 1 (1 / 20) 5 (-2 / 100) 0 0 t + lamf (1 / 20) 1 1 / 1 *
            (Real.exp (-(lamb (1 / 20) 1 1 * (t - s))) *
              ((trackPi 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0
                (ouProc (1 / 2) 0 0 (1 / 100) bmPath) s ω +
                  ouProc (lamb (1 / 20) 1 1) 0 0 1 bmPath s ω) -
                wPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 s) +
              trackK (lamb (1 / 20) 1 1) (1 / 2) (trackD 1 1 (1 / 20) (1 / 2) 5) s t *
                ouProc (1 / 2) 0 0 (1 / 100) bmPath s ω) -
          trackD 1 1 (1 / 20) (1 / 2) 5 t * (Real.exp (-(1 / 2) * (t - s)) *
            ouProc (1 / 2) 0 0 (1 / 100) bmPath s ω) / 1 := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have hη : (0 : ℝ) < 1 / 2 := by norm_num
  have hν := regular_ouProc measurable_bmPath continuous_bmPath (1 / 2) 0 0 (1 / 100)
  have hν2 := bddL2_ou hB measurable_bmPath continuous_bmPath bmPath_zero hη (1 / 100)
  have hνd := expDrift_ou hB measurable_bmPath continuous_bmPath (1 / 2) (1 / 100)
  obtain ⟨heq, rπ, rx, bπ, bx⟩ := swtrack_ou_loading hB measurable_bmPath continuous_bmPath
    bmPath_zero one_pos one_pos hη.le (ρ := 1 / 20) 5 (-2 / 100) 0 0 1 hν hν2 hνd
  refine ⟨heq, bπ, fun hall => ?_, fun s t hs hst =>
    swtrack_condExp_x one_pos one_pos hη.le hν hν2.bddL1 hνd rx bx.bddL1 rπ bπ.bddL1 heq hs hst⟩
  have hpos := ouProc_gt_pos hB measurable_bmPath continuous_bmPath bmPath_zero
    (lamb_pos (ρ := 1 / 20) one_pos one_pos) one_ne_zero 0 0 one_pos 0
  have hae : ∀ᵐ ω ∂gaussSeq, ¬ (0 < ouProc (lamb (1 / 20) 1 1) 0 0 1 bmPath 1 ω) := by
    filter_upwards [hall 1 zero_le_one] with ω hω
    have : ouProc (lamb (1 / 20) 1 1) 0 0 1 bmPath 1 ω = 0 := by linarith
    rw [this]
    exact lt_irrefl 0
  exact hpos.ne' (by simpa using ae_iff.1 hae)

/-- **Cochrane (2023), §20.2.2, pp. 474–476 (non-vacuity): the `(c, H)` description of a tracking
equilibrium.** On bmPath at the book's calibration with the OU natural-rate shock, the tracking
equilibrium with unit stable innovation loading has
`π_t = trackPi(0)_t + e^{−λ^b t}(c + ∫_0^t H dW)` a.s. for every `t ≥ 0`, with one `H` in the
extended class on every horizon. -/
theorem bmPath_swtrack_rep :
    ∃ H : ℝ → (ℕ → ℝ) → ℝ,
      (∀ T', MRepIntegrand gaussSeq (bmFiltrationReal bmPath measurable_bmPath) H 0 T') ∧
      ∀ t, 0 ≤ t → (fun ω => trackPi 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0
          (ouProc (1 / 2) 0 0 (1 / 100) bmPath) t ω +
            ouProc (lamb (1 / 20) 1 1) 0 0 1 bmPath t ω) =ᵐ[gaussSeq] fun ω =>
        trackPi 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0 (ouProc (1 / 2) 0 0 (1 / 100) bmPath) t ω +
          Real.exp (-(lamb (1 / 20) 1 1 * t)) *
            ((∫ ω, ((trackPi 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0
              (ouProc (1 / 2) 0 0 (1 / 100) bmPath) 0 ω +
                ouProc (lamb (1 / 20) 1 1) 0 0 1 bmPath 0 ω) -
              trackPi 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0
                (ouProc (1 / 2) 0 0 (1 / 100) bmPath) 0 ω) ∂gaussSeq)
            + mrepInt gaussSeq (bmFiltrationReal bmPath measurable_bmPath) bmPath H 0 t ω) := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have hη : (0 : ℝ) < 1 / 2 := by norm_num
  have hν := regular_ouProc measurable_bmPath continuous_bmPath (1 / 2) 0 0 (1 / 100)
  have hν2 := bddL2_ou hB measurable_bmPath continuous_bmPath bmPath_zero hη (1 / 100)
  have hνd := expDrift_ou hB measurable_bmPath continuous_bmPath (1 / 2) (1 / 100)
  obtain ⟨heq, rπ, rx, bπ, bx⟩ := swtrack_ou_loading hB measurable_bmPath continuous_bmPath
    bmPath_zero one_pos one_pos hη.le (ρ := 1 / 20) 5 (-2 / 100) 0 0 1 hν hν2 hνd
  have heq' : IsStochEqmTrack 1 (1 / 20) 1 gaussSeq
      (augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath)) 5 (-2 / 100) 0
      (ouProc (1 / 2) 0 0 (1 / 100) bmPath) _ _ :=
    ⟨swinnov_expDrift_augment heq.1, swinnov_expDrift_augment heq.2⟩
  obtain ⟨H, hH, hrπ, -⟩ := swtrack_eqm_rep hB measurable_bmPath continuous_bmPath one_pos
    one_pos hη.le hν hν2 hνd (swinnov_regular_augment rx) bx.bddL1 (swinnov_regular_augment rπ)
    bπ.bddL1 heq' (fun t ht => ((Classical.choose_spec bπ) t ht).1)
  exact ⟨H, hH, hrπ⟩

/-- **Cochrane (2023), §20.2.2, pp. 474–476 (non-vacuity): news in a window in the tracking
model.** On bmPath at the book's calibration with the OU natural-rate shock, the innovation
loading `H = 1_{(1,2]}` (news only between dates `1` and `2`, not mean-square continuous) with
`M_0 = c` gives, for every `c`, a regular tracking equilibrium for the completed filtration,
bounded in mean square, with `M_t = c + ∫_0^t 1_{(1,2]} dW` a.s. -/
theorem bmPath_swtrack_window (c : ℝ) :
    ∃ M : ℝ → (ℕ → ℝ) → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[gaussSeq] fun ω => c + mrepInt gaussSeq
        (bmFiltrationReal bmPath measurable_bmPath) bmPath
          (TidyR13MRepCutoff.mrepCut 1 2 fun _ _ => (1 : ℝ)) 0 t ω) ∧
      IsStochEqmTrack 1 (1 / 20) 1 gaussSeq
        (augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath)) 5 (-2 / 100) 0
        (ouProc (1 / 2) 0 0 (1 / 100) bmPath)
        (fun t ω => trackX 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0
          (ouProc (1 / 2) 0 0 (1 / 100) bmPath) t ω +
            lamf (1 / 20) 1 1 / 1 * innovZeta (lamb (1 / 20) 1 1) M t ω)
        (fun t ω => trackPi 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0
          (ouProc (1 / 2) 0 0 (1 / 100) bmPath) t ω + innovZeta (lamb (1 / 20) 1 1) M t ω) ∧
      BddL2 gaussSeq (fun t ω => trackPi 1 1 (1 / 20) (1 / 2) 5 (-2 / 100) 0 0
          (ouProc (1 / 2) 0 0 (1 / 100) bmPath) t ω + innovZeta (lamb (1 / 20) 1 1) M t ω) := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have hη : (0 : ℝ) < 1 / 2 := by norm_num
  have hν := regular_ouProc measurable_bmPath continuous_bmPath (1 / 2) 0 0 (1 / 100)
  have hν2 := bddL2_ou hB measurable_bmPath continuous_bmPath bmPath_zero hη (1 / 100)
  have hνd := expDrift_ou hB measurable_bmPath continuous_bmPath (1 / 2) (1 / 100)
  have hC : ∀ (u : ℝ) (ω : ℕ → ℝ),
      |TidyR13MRepCutoff.mrepCut 1 2 (fun _ _ => (1 : ℝ)) u ω| ≤ (1 : ℝ) := fun u ω => by
    by_cases h : u ∈ Set.Ioc (1 : ℝ) 2 <;> simp [TidyR13MRepCutoff.mrepCut, h]
  obtain ⟨M, hMI, -, heq, -, -, bπ, -⟩ := swtrack_eqm_of_integrand hB measurable_bmPath
    continuous_bmPath one_pos one_pos hη.le (ρ := 1 / 20) 5 (-2 / 100) 0 0 c hν hν2 hνd
    bmPath_window_integrand
    (swinnov_growth_of_bdd (lamb_pos one_pos one_pos) bmPath_window_integrand hC)
  exact ⟨M, hMI, heq, bπ⟩

end Cochrane.ZeroBound.TidyR10StochWerningTrackMart
