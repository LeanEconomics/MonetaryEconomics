/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR8StochWerningLimits

/-!
# Conditional multipliers under the fiscal no-jump selection

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.5, pp. 480–482
(Figure 20.6: "the multiplier in the no-jump `π_0 = 0` equilibrium is small, and clustered
around the frictionless value −1", p. 481), under uncertainty, with the expectational model
(20.5)–(20.6) of p. 474.

TidyR8StochWerningLimits proves that under the fiscal selection `π_0 = 0` the multiplier holds
for the means (`TidyR8StochWerningLimits.nj_mean_multiplier`,
`TidyR8StochWerningLimits.nj_mean_multiplier_bounds`) and that under the new-Keynesian selection
`π_T = 0` it holds state by state (`TidyR8StochWerningLimits.nk_multiplier_stoch`). Here we work
out the **conditional** multiplier `(E_s x_t(g) − E_s x_t(0))/g` at dates `s > 0`, and the
multiplier state by state, under the fiscal selection.

## Main results

* `swcm_condExp_x_innov`, `swcm_condExp_pi_innov` (the innovation form): in every regular
  `L¹`-bounded equilibrium, `E_s x_t = E x_t + (λ^f/κ)e^{−λ^b(t−s)}(π_s − Eπ_s)` and
  `E_s π_t = Eπ_t + e^{−λ^b(t−s)}(π_s − Eπ_s)`.
* **`swcm_condExp_mult`** (the exact conditional multiplier): for equilibria with disturbances
  `g` and `0`, both with `π_0 = 0`,
  `E_s x_t(g) − E_s x_t(0) = g·multNJ_t + (λ^f/κ)e^{−λ^b(t−s)}(ε_s(g) − ε_s(0))` almost surely,
  `ε_s = π_s − Eπ_s` the accumulated inflation innovation; `swcm_state_mult` is the case
  `s = t` (the multiplier state by state).
* **`swcm_condMult_iff`** (where the conditional version fails): the conditional multiplier
  equals the deterministic `multNJ_t` almost surely **iff** the two equilibria have the same
  inflation innovations up to `s` (`ε_s(g) = ε_s(0)` a.s.); **`swcm_condMult_bounds`**: then it
  lies in `(−1, 0)` almost surely during the trap (the precise conditional statement; p. 481
  is about the deterministic, equivalently mean, multiplier).
* **Counterexample** `bmPath_swcm_cex`: on bmPath at the book's calibration
  (`ρ = 0.05`, `σ = κ = 1`, `T = 5`, `u_r = −2%`), with `g = 1`, the no-jump equilibrium with
  unit innovation loading and the no-jump equilibrium with `g = 0` and no innovations have, at
  `s = 1`, `t = 2` (inside the trap), a conditional multiplier that is `≥ 0` with positive
  probability and `≤ −1` with positive probability, so it is not almost surely in `(−1, 0)` and
  not almost surely the deterministic multiplier; the same holds state by state at `t = 1`. The
  conditional multiplier depends on the realised state through `ε_s(g) − ε_s(0)`
  (`swcm_ou_both_signs`).
* **Comparison with the new-Keynesian selection** `swcm_nk_condExp_mult`: with `π_T = 0` the
  conditional multiplier is `multNK_t` almost surely at every `s ≤ T`, whatever the
  innovations, because `π_T = 0` leaves no innovation before `T`
  (TidyR7StochWerningSelect.nk_selection).

The economics: the fiscal selection `π_0 = 0` fixes the initial jump only. The multiplier
question "how does `x_t` respond to `g`" has the no-jump answer state by state only if the
fiscal innovations at later dates (the stable-direction innovations `dπ`, p. 476) do not respond
to `g`; otherwise the response of output to the disturbance includes `λ^f/κ` times the
difference in inflation innovations.
-/

namespace Cochrane.ZeroBound.TidyR10StochWerningCondMult

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR7StochWerningTrap
open Cochrane.ZeroBound.TidyR7StochWerningExist Cochrane.ZeroBound.TidyR7StochWerningSelect
open Cochrane.ZeroBound.TidyR8StochWerningLimits Cochrane.ZeroBound.Multipliers
open Cochrane.ZeroBound.TidyR7OrnsteinUhlenbeck Cochrane.ZeroBound.TidyR7BrownianTools
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ## The innovation form of conditional expectations -/

/-- Cochrane (2023), (20.10), p. 475, and §20.2.5, p. 481, under uncertainty: **the innovation
form of `E_s x_t`.** In every regular `L¹`-bounded equilibrium of the experiment,
`E_s x_t = E x_t + (λ^f/κ)e^{−λ^b(t−s)}(π_s − Eπ_s)` almost surely, `0 ≤ s ≤ t`. -/
theorem swcm_condExp_x_innov [IsProbabilityMeasure P] {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    {𝓕 : Filtration ℝ mΩ} {T u g : ℝ} {x π : ℝ → Ω → ℝ} (hx : Regular 𝓕 x) (hxb : BddL1 P x)
    (hπ : Regular 𝓕 π) (hπb : BddL1 P π)
    (h : IsStochEqm σ ρ κ P 𝓕 (fun _ => 0) (trapStep u T) (trapStep g T) (fun _ _ => 0) x π)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    P[x t | 𝓕 s] =ᵐ[P] fun ω => (∫ ω', x t ω' ∂P) + lamf ρ κ σ / κ *
      (Real.exp (-(lamb ρ κ σ * (t - s))) * (π s ω - ∫ ω', π s ω' ∂P)) := by
  have hc := condExp_x_eq hσ hκ hx hxb hπ hπb h hs hst
  obtain ⟨Kπ, hKπ⟩ := hπb
  have hπs := (hKπ s hs).1
  have hmean : ∫ ω, x t ω ∂P = wX σ κ ρ T u g 0 t + lamf ρ κ σ / κ *
      (Real.exp (-(lamb ρ κ σ * (t - s))) * ((∫ ω, π s ω ∂P) - wPi σ κ ρ T u g 0 s)) := by
    have i1 : Integrable (fun ω => lamf ρ κ σ / κ * (Real.exp (-(lamb ρ κ σ * (t - s))) *
        (π s ω - wPi σ κ ρ T u g 0 s))) P :=
      ((hπs.sub (integrable_const _)).const_mul _).const_mul _
    rw [← integral_condExp (𝓕.le s), integral_congr_ae hc, integral_add (integrable_const _) i1,
      integral_const_mul, integral_const_mul, integral_sub hπs (integrable_const _),
      integral_const, integral_const]
    simp
  filter_upwards [hc] with ω hω
  rw [hω, hmean]
  ring

/-- Cochrane (2023), §20.2.2, pp. 474–475, under uncertainty: **the innovation form of
`E_s π_t`.** In every regular `L¹`-bounded equilibrium of the experiment,
`E_s π_t = Eπ_t + e^{−λ^b(t−s)}(π_s − Eπ_s)` almost surely, `0 ≤ s ≤ t`. -/
theorem swcm_condExp_pi_innov [IsProbabilityMeasure P] {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    {𝓕 : Filtration ℝ mΩ} {T u g : ℝ} {x π : ℝ → Ω → ℝ} (hx : Regular 𝓕 x) (hxb : BddL1 P x)
    (hπ : Regular 𝓕 π) (hπb : BddL1 P π)
    (h : IsStochEqm σ ρ κ P 𝓕 (fun _ => 0) (trapStep u T) (trapStep g T) (fun _ _ => 0) x π)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    P[π t | 𝓕 s] =ᵐ[P] fun ω => (∫ ω', π t ω' ∂P) +
      Real.exp (-(lamb ρ κ σ * (t - s))) * (π s ω - ∫ ω', π s ω' ∂P) := by
  have hc := condExp_pi_eq hσ hκ hx hxb hπ hπb h hs hst
  obtain ⟨Kπ, hKπ⟩ := hπb
  have hπs := (hKπ s hs).1
  have hmean : ∫ ω, π t ω ∂P = wPi σ κ ρ T u g 0 t +
      Real.exp (-(lamb ρ κ σ * (t - s))) * ((∫ ω, π s ω ∂P) - wPi σ κ ρ T u g 0 s) := by
    have i1 : Integrable (fun ω => Real.exp (-(lamb ρ κ σ * (t - s))) *
        (π s ω - wPi σ κ ρ T u g 0 s)) P :=
      (hπs.sub (integrable_const _)).const_mul _
    rw [← integral_condExp (𝓕.le s), integral_congr_ae hc, integral_add (integrable_const _) i1,
      integral_const_mul, integral_sub hπs (integrable_const _),
      integral_const, integral_const]
    simp
  filter_upwards [hc] with ω hω
  rw [hω, hmean]
  ring

/-! ## The conditional multiplier under the fiscal selection -/

/-- **Cochrane (2023), §20.2.5, p. 481, under uncertainty: the exact conditional multiplier of
the no-jump selection.** For regular `L¹`-bounded equilibria `(x, π)` with disturbance `g` and
`(x⁰, π⁰)` with disturbance `0`, both with `π_0 = 0` almost surely, and `0 ≤ s ≤ t`:
`E_s x_t − E_s x⁰_t = g·multNJ_t + (λ^f/κ)e^{−λ^b(t−s)}((π_s − Eπ_s) − (π⁰_s − Eπ⁰_s))` almost
surely. The conditional multiplier is the deterministic one plus `λ^f/κ` times the discounted
difference of the accumulated inflation innovations. -/
theorem swcm_condExp_mult [IsProbabilityMeasure P] {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    {𝓕 : Filtration ℝ mΩ} {T u g : ℝ} (hT : 0 ≤ T) {x π x0 π0 : ℝ → Ω → ℝ}
    (hx : Regular 𝓕 x) (hxb : BddL1 P x) (hπ : Regular 𝓕 π) (hπb : BddL1 P π)
    (h : IsStochEqm σ ρ κ P 𝓕 (fun _ => 0) (trapStep u T) (trapStep g T) (fun _ _ => 0) x π)
    (hπ0 : π 0 =ᵐ[P] fun _ => 0) (hx0 : Regular 𝓕 x0) (hxb0 : BddL1 P x0)
    (hπ' : Regular 𝓕 π0) (hπb0 : BddL1 P π0)
    (h0 : IsStochEqm σ ρ κ P 𝓕 (fun _ => 0) (trapStep u T) (trapStep 0 T) (fun _ _ => 0) x0 π0)
    (hπ00 : π0 0 =ᵐ[P] fun _ => 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (fun ω => P[x t | 𝓕 s] ω - P[x0 t | 𝓕 s] ω) =ᵐ[P] fun ω => g * multNJ σ κ ρ T t +
      lamf ρ κ σ / κ * (Real.exp (-(lamb ρ κ σ * (t - s))) *
        ((π s ω - ∫ ω', π s ω' ∂P) - (π0 s ω - ∫ ω', π0 s ω' ∂P))) := by
  have e1 := (nj_mean_multiplier hσ hκ hT hx hxb hπ hπb h hπ0 (hs.trans hst)).2
  have e0 := (nj_mean_multiplier hσ hκ hT hx0 hxb0 hπ' hπb0 h0 hπ00 (hs.trans hst)).2
  filter_upwards [swcm_condExp_x_innov hσ hκ hx hxb hπ hπb h hs hst,
    swcm_condExp_x_innov hσ hκ hx0 hxb0 hπ' hπb0 h0 hs hst] with ω h1 h2
  rw [h1, h2, e1, e0]
  ring

/-- **Cochrane (2023), §20.2.5, p. 481, under uncertainty: the no-jump multiplier state by
state.** Under the hypotheses of `swcm_condExp_mult`, at every `t ≥ 0`,
`x_t − x⁰_t = g·multNJ_t + (λ^f/κ)((π_t − Eπ_t) − (π⁰_t − Eπ⁰_t))` almost surely. -/
theorem swcm_state_mult [IsProbabilityMeasure P] {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    {𝓕 : Filtration ℝ mΩ} {T u g : ℝ} (hT : 0 ≤ T) {x π x0 π0 : ℝ → Ω → ℝ}
    (hx : Regular 𝓕 x) (hxb : BddL1 P x) (hπ : Regular 𝓕 π) (hπb : BddL1 P π)
    (h : IsStochEqm σ ρ κ P 𝓕 (fun _ => 0) (trapStep u T) (trapStep g T) (fun _ _ => 0) x π)
    (hπ0 : π 0 =ᵐ[P] fun _ => 0) (hx0 : Regular 𝓕 x0) (hxb0 : BddL1 P x0)
    (hπ' : Regular 𝓕 π0) (hπb0 : BddL1 P π0)
    (h0 : IsStochEqm σ ρ κ P 𝓕 (fun _ => 0) (trapStep u T) (trapStep 0 T) (fun _ _ => 0) x0 π0)
    (hπ00 : π0 0 =ᵐ[P] fun _ => 0) {t : ℝ} (ht : 0 ≤ t) :
    (fun ω => x t ω - x0 t ω) =ᵐ[P] fun ω => g * multNJ σ κ ρ T t +
      lamf ρ κ σ / κ * ((π t ω - ∫ ω', π t ω' ∂P) - (π0 t ω - ∫ ω', π0 t ω' ∂P)) := by
  have hc := swcm_condExp_mult hσ hκ hT hx hxb hπ hπb h hπ0 hx0 hxb0 hπ' hπb0 h0 hπ00 ht le_rfl
  obtain ⟨Kx, hKx⟩ := hxb
  obtain ⟨Kx0, hKx0⟩ := hxb0
  rw [condExp_of_stronglyMeasurable (𝓕.le t) (hx.2 t) (hKx t ht).1,
    condExp_of_stronglyMeasurable (𝓕.le t) (hx0.2 t) (hKx0 t ht).1] at hc
  filter_upwards [hc] with ω hω
  rw [hω]
  simp

/-- **Cochrane (2023), §20.2.5, p. 481, under uncertainty: where the conditional version fails.**
Under the hypotheses of `swcm_condExp_mult` and `g ≠ 0`, the conditional multiplier
`(E_s x_t − E_s x⁰_t)/g` equals the deterministic no-jump multiplier `multNJ_t` almost surely
**if and only if** the two equilibria have the same accumulated inflation innovations at `s`,
`π_s − Eπ_s = π⁰_s − Eπ⁰_s` almost surely. -/
theorem swcm_condMult_iff [IsProbabilityMeasure P] {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    {𝓕 : Filtration ℝ mΩ} {T u g : ℝ} (hT : 0 ≤ T) {x π x0 π0 : ℝ → Ω → ℝ}
    (hx : Regular 𝓕 x) (hxb : BddL1 P x) (hπ : Regular 𝓕 π) (hπb : BddL1 P π)
    (h : IsStochEqm σ ρ κ P 𝓕 (fun _ => 0) (trapStep u T) (trapStep g T) (fun _ _ => 0) x π)
    (hπ0 : π 0 =ᵐ[P] fun _ => 0) (hx0 : Regular 𝓕 x0) (hxb0 : BddL1 P x0)
    (hπ' : Regular 𝓕 π0) (hπb0 : BddL1 P π0)
    (h0 : IsStochEqm σ ρ κ P 𝓕 (fun _ => 0) (trapStep u T) (trapStep 0 T) (fun _ _ => 0) x0 π0)
    (hπ00 : π0 0 =ᵐ[P] fun _ => 0) (hg : g ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∀ᵐ ω ∂P, (P[x t | 𝓕 s] ω - P[x0 t | 𝓕 s] ω) / g = multNJ σ κ ρ T t) ↔
      ∀ᵐ ω ∂P, π s ω - ∫ ω', π s ω' ∂P = π0 s ω - ∫ ω', π0 s ω' ∂P := by
  have hc := swcm_condExp_mult hσ hκ hT hx hxb hπ hπb h hπ0 hx0 hxb0 hπ' hπb0 h0 hπ00 hs hst
  have hk : 0 < lamf ρ κ σ / κ := div_pos (lamf_pos hκ hσ) hκ
  constructor
  · intro H
    filter_upwards [hc, H] with ω h1 h2
    rw [h1, div_eq_iff hg] at h2
    have h3 : lamf ρ κ σ / κ * (Real.exp (-(lamb ρ κ σ * (t - s))) *
        ((π s ω - ∫ ω', π s ω' ∂P) - (π0 s ω - ∫ ω', π0 s ω' ∂P))) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 hk.ne'
    · rcases mul_eq_zero.1 h4 with h5 | h5
      · exact absurd h5 (Real.exp_pos _).ne'
      · linarith
  · intro H
    filter_upwards [hc, H] with ω h1 h2
    rw [h1, h2, sub_self, mul_zero, mul_zero, add_zero, mul_div_cancel_left₀ _ hg]

/-- **Cochrane (2023), §20.2.5, p. 481, under uncertainty: the precise conditional
statement.** Under the hypotheses of `swcm_condExp_mult`, with `T > 0`, `g ≠ 0`,
`0 ≤ s ≤ t ≤ T` and the same accumulated inflation innovations at `s`
(`π_s − Eπ_s = π⁰_s − Eπ⁰_s` a.s.), the conditional multiplier lies in `(−1, 0)` almost surely:
it is small, as in the deterministic Figure 20.6. -/
theorem swcm_condMult_bounds [IsProbabilityMeasure P] {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    {𝓕 : Filtration ℝ mΩ} {T u g : ℝ} (hT : 0 < T) {x π x0 π0 : ℝ → Ω → ℝ}
    (hx : Regular 𝓕 x) (hxb : BddL1 P x) (hπ : Regular 𝓕 π) (hπb : BddL1 P π)
    (h : IsStochEqm σ ρ κ P 𝓕 (fun _ => 0) (trapStep u T) (trapStep g T) (fun _ _ => 0) x π)
    (hπ0 : π 0 =ᵐ[P] fun _ => 0) (hx0 : Regular 𝓕 x0) (hxb0 : BddL1 P x0)
    (hπ' : Regular 𝓕 π0) (hπb0 : BddL1 P π0)
    (h0 : IsStochEqm σ ρ κ P 𝓕 (fun _ => 0) (trapStep u T) (trapStep 0 T) (fun _ _ => 0) x0 π0)
    (hπ00 : π0 0 =ᵐ[P] fun _ => 0) (hg : g ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (htT : t ≤ T)
    (hinn : ∀ᵐ ω ∂P, π s ω - ∫ ω', π s ω' ∂P = π0 s ω - ∫ ω', π0 s ω' ∂P) :
    ∀ᵐ ω ∂P, -1 < (P[x t | 𝓕 s] ω - P[x0 t | 𝓕 s] ω) / g ∧
      (P[x t | 𝓕 s] ω - P[x0 t | 𝓕 s] ω) / g < 0 := by
  have hm := (swcm_condMult_iff hσ hκ hT.le hx hxb hπ hπb h hπ0 hx0 hxb0 hπ' hπb0 h0 hπ00 hg hs
    hst).2 hinn
  have hb := multNJ_bounds (ρ := ρ) hσ hκ hT (hs.trans hst) htT
  filter_upwards [hm] with ω hω
  rw [hω]
  exact hb

/-! ## Comparison: the new-Keynesian selection -/

/-- **Cochrane (2023), §20.2.5, p. 481, under uncertainty: the new-Keynesian conditional
multiplier is deterministic.** For regular `L¹`-bounded equilibria with disturbances `g` and `0`
and `π_T = 0` almost surely in both, at every `0 ≤ s ≤ T` and `t ≥ s`,
`E_s x_t − E_s x⁰_t = g·multNK_t` almost surely, whatever the innovations (the selection
`π_T = 0` leaves no innovation before `T`). Contrast `swcm_condMult_iff`. -/
theorem swcm_nk_condExp_mult [IsProbabilityMeasure P] {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    {𝓕 : Filtration ℝ mΩ} {T u g : ℝ} {x π x0 π0 : ℝ → Ω → ℝ}
    (hx : Regular 𝓕 x) (hxb : BddL1 P x) (hπ : Regular 𝓕 π) (hπb : BddL1 P π)
    (h : IsStochEqm σ ρ κ P 𝓕 (fun _ => 0) (trapStep u T) (trapStep g T) (fun _ _ => 0) x π)
    (hπT : π T =ᵐ[P] fun _ => 0) (hx0 : Regular 𝓕 x0) (hxb0 : BddL1 P x0)
    (hπ' : Regular 𝓕 π0) (hπb0 : BddL1 P π0)
    (h0 : IsStochEqm σ ρ κ P 𝓕 (fun _ => 0) (trapStep u T) (trapStep 0 T) (fun _ _ => 0) x0 π0)
    (hπ0T : π0 T =ᵐ[P] fun _ => 0) {s t : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (hst : s ≤ t) :
    (fun ω => P[x t | 𝓕 s] ω - P[x0 t | 𝓕 s] ω) =ᵐ[P] fun _ => g * multNK σ κ ρ T t := by
  have hc : P[π T | 𝓕 s] =ᵐ[P] fun _ => (0 : ℝ) := by
    have := condExp_congr_ae (m := 𝓕 s) hπT
    rw [condExp_const (𝓕.le s)] at this
    exact this
  have hc0 : P[π0 T | 𝓕 s] =ᵐ[P] fun _ => (0 : ℝ) := by
    have := condExp_congr_ae (m := 𝓕 s) hπ0T
    rw [condExp_const (𝓕.le s)] at this
    exact this
  have ha := xNK_affine (ρ := ρ) hσ hκ T u g t
  unfold xNK at ha
  filter_upwards [condExp_x_eq_wX hσ hκ hx hxb hπ hπb h hs hsT hst,
    condExp_x_eq_wX hσ hκ hx0 hxb0 hπ' hπb0 h0 hs hsT hst, hc, hc0] with ω h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  linarith

/-! ## The counterexample -/

variable {W : ℝ≥0 → Ω → ℝ}

/-- Cochrane (2023), §20.2.5, p. 481 (tool): **an affine function of an OU innovation takes both
signs.** If `D = a + c ζ_t` almost surely with `ζ = ouProc η 0 0 1 W` (`η > 0`, `t > 0`) and
`c > 0`, then `D ≥ 0` and `D ≤ −1` both have positive probability. Uses
`TidyR7OrnsteinUhlenbeck.ouProc_gt_pos`. -/
theorem swcm_ou_both_signs (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {η : ℝ} (hη : 0 < η)
    {t : ℝ} (ht : 0 < t) {D : Ω → ℝ} {a c : ℝ} (hc : 0 < c)
    (hD : D =ᵐ[P] fun ω => a + c * ouProc η 0 0 1 W t ω) :
    0 < P {ω | 0 ≤ D ω} ∧ 0 < P {ω | D ω ≤ -1} := by
  refine ⟨?_, ?_⟩
  · have hpos := ouProc_gt_pos hB hW hcont hW0 hη one_ne_zero 0 0 ht (-a / c)
    refine hpos.trans_le (measure_mono_ae ?_)
    filter_upwards [hD] with ω hω hmem
    have h1 : -a / c < ouProc η 0 0 1 W t ω := hmem
    have h2 := (div_lt_iff₀ hc).1 h1
    change 0 ≤ D ω
    rw [hω]
    nlinarith
  · have hpos := ouProc_gt_pos hB hW hcont hW0 hη (σ := -1) (by norm_num) 0 0 ht ((1 + a) / c)
    refine hpos.trans_le (measure_mono_ae ?_)
    filter_upwards [hD] with ω hω hmem
    have h1 : (1 + a) / c < ouProc η 0 0 (-1) W t ω := hmem
    rw [ouProc_loading] at h1
    have h2 := (div_lt_iff₀ hc).1 h1
    change D ω ≤ -1
    rw [hω]
    nlinarith

open Cochrane.ZeroBound.TidyR7BrownianExist Cochrane.ZeroBound.TidyR7BrownianSchauder

/-- Cochrane (2023), §20.2.5, p. 481 (non-vacuity, tool): on bmPath at the book's calibration
(`ρ = 0.05`, `σ = κ = 1`, `T = 5`, `u_r = −2%`), the explicit equilibrium with disturbance `g`,
end-of-trap inflation `π_T^{nj}(g)` and innovation loading `b` is a regular `L¹`-bounded
equilibrium with `π_0 = 0` on every path. -/
theorem bmPath_swcm_nj (g b : ℝ) :
    Regular (bmFiltrationReal bmPath measurable_bmPath)
        (eqX 1 1 (1 / 20) 5 (-2 / 100) g (piTnjg 1 1 (1 / 20) 5 (-2 / 100) g) b bmPath) ∧
      BddL1 gaussSeq
        (eqX 1 1 (1 / 20) 5 (-2 / 100) g (piTnjg 1 1 (1 / 20) 5 (-2 / 100) g) b bmPath) ∧
      Regular (bmFiltrationReal bmPath measurable_bmPath)
        (eqPi 1 1 (1 / 20) 5 (-2 / 100) g (piTnjg 1 1 (1 / 20) 5 (-2 / 100) g) b bmPath) ∧
      BddL1 gaussSeq
        (eqPi 1 1 (1 / 20) 5 (-2 / 100) g (piTnjg 1 1 (1 / 20) 5 (-2 / 100) g) b bmPath) ∧
      IsStochEqm 1 (1 / 20) 1 gaussSeq (bmFiltrationReal bmPath measurable_bmPath) (fun _ => 0)
        (trapStep (-2 / 100) 5) (trapStep g 5) (fun _ _ => 0)
        (eqX 1 1 (1 / 20) 5 (-2 / 100) g (piTnjg 1 1 (1 / 20) 5 (-2 / 100) g) b bmPath)
        (eqPi 1 1 (1 / 20) 5 (-2 / 100) g (piTnjg 1 1 (1 / 20) 5 (-2 / 100) g) b bmPath) ∧
      ∀ ω, eqPi 1 1 (1 / 20) 5 (-2 / 100) g (piTnjg 1 1 (1 / 20) 5 (-2 / 100) g) b bmPath 0 ω
        = 0 := by
  have := isProbabilityMeasure_gaussSeq
  refine ⟨regular_eqX measurable_bmPath continuous_bmPath one_pos one_pos _ _ _ _ _,
    (bddL2_eqX isPreBrownianReal_bmPath measurable_bmPath continuous_bmPath bmPath_zero one_pos
      one_pos _ _ _ _ _).bddL1,
    regular_eqPi measurable_bmPath continuous_bmPath one_pos one_pos _ _ _ _ _,
    (bddL2_eqPi isPreBrownianReal_bmPath measurable_bmPath continuous_bmPath bmPath_zero one_pos
      one_pos _ _ _ _ _).bddL1,
    isStochEqm_eq isPreBrownianReal_bmPath measurable_bmPath continuous_bmPath one_pos one_pos
      _ _ _ _ _, fun ω => ?_⟩
  simp only [eqPi, ouProc_zero bmPath_zero]
  rw [nj_g_pi0 (by norm_num : (0 : ℝ) ≤ 5), add_zero]

/-- **Cochrane (2023), §20.2.5, p. 481, under uncertainty: the conditional no-jump multiplier is
not small state by state (counterexample).** On bmPath at the book's calibration (`ρ = 0.05`,
`σ = κ = 1`, `T = 5`, `u_r = −2%`), take the no-jump (`π_0 = 0`) equilibria with disturbance
`g = 1` and innovation loading `1`, and with `g = 0` and loading `0`. At `s = 1`, `t = 2`
(inside the trap) the conditional multiplier `E_1x_2(1) − E_1x_2(0)` (divided by `g = 1`) is
`≥ 0` with positive probability and `≤ −1` with positive probability; in particular it is not
almost surely in `(−1, 0)` (compare `swcm_condMult_bounds`, `nj_mean_multiplier_bounds`). The
same holds state by state for `x_1(1) − x_1(0)`. -/
theorem bmPath_swcm_cex :
    (0 < gaussSeq {ω | 0 ≤
        gaussSeq[eqX 1 1 (1 / 20) 5 (-2 / 100) 1 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 1) 1 bmPath 2
          | bmFiltrationReal bmPath measurable_bmPath 1] ω -
        gaussSeq[eqX 1 1 (1 / 20) 5 (-2 / 100) 0 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 0) 0 bmPath 2
          | bmFiltrationReal bmPath measurable_bmPath 1] ω} ∧
      0 < gaussSeq {ω |
        gaussSeq[eqX 1 1 (1 / 20) 5 (-2 / 100) 1 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 1) 1 bmPath 2
          | bmFiltrationReal bmPath measurable_bmPath 1] ω -
        gaussSeq[eqX 1 1 (1 / 20) 5 (-2 / 100) 0 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 0) 0 bmPath 2
          | bmFiltrationReal bmPath measurable_bmPath 1] ω ≤ -1}) ∧
    ¬ (∀ᵐ ω ∂gaussSeq, -1 <
        gaussSeq[eqX 1 1 (1 / 20) 5 (-2 / 100) 1 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 1) 1 bmPath 2
          | bmFiltrationReal bmPath measurable_bmPath 1] ω -
        gaussSeq[eqX 1 1 (1 / 20) 5 (-2 / 100) 0 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 0) 0 bmPath 2
          | bmFiltrationReal bmPath measurable_bmPath 1] ω ∧
      gaussSeq[eqX 1 1 (1 / 20) 5 (-2 / 100) 1 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 1) 1 bmPath 2
          | bmFiltrationReal bmPath measurable_bmPath 1] ω -
        gaussSeq[eqX 1 1 (1 / 20) 5 (-2 / 100) 0 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 0) 0 bmPath 2
          | bmFiltrationReal bmPath measurable_bmPath 1] ω < 0) ∧
    0 < gaussSeq {ω | 0 ≤
      eqX 1 1 (1 / 20) 5 (-2 / 100) 1 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 1) 1 bmPath 1 ω -
        eqX 1 1 (1 / 20) 5 (-2 / 100) 0 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 0) 0 bmPath 1 ω} ∧
    0 < gaussSeq {ω |
      eqX 1 1 (1 / 20) 5 (-2 / 100) 1 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 1) 1 bmPath 1 ω -
        eqX 1 1 (1 / 20) 5 (-2 / 100) 0 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 0) 0 bmPath 1 ω
          ≤ -1} := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  obtain ⟨rxA, bxA, rπA, bπA, hA, hA0⟩ := bmPath_swcm_nj 1 1
  obtain ⟨rxB, bxB, rπB, bπB, hB', hB0⟩ := bmPath_swcm_nj 0 0
  have hη : 0 < lamb (1 / 20) 1 1 := lamb_pos one_pos one_pos
  have hf : 0 < lamf (1 / 20) 1 1 := lamf_pos one_pos one_pos
  have hπB : ∀ t ω, eqPi 1 1 (1 / 20) 5 (-2 / 100) 0 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 0) 0
      bmPath t ω = wPi 1 1 (1 / 20) 5 (-2 / 100) 0 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 0) t :=
    fun t ω => by
      simp only [eqPi]
      rw [ouProc_loading, zero_mul, add_zero]
  have hc0 : 0 < lamf (1 / 20) 1 1 / 1 * Real.exp (-(lamb (1 / 20) 1 1 * (2 - 1))) :=
    mul_pos (div_pos hf one_pos) (Real.exp_pos _)
  have hcond := swcm_condExp_mult (P := gaussSeq) one_pos one_pos (by norm_num : (0 : ℝ) ≤ 5)
    rxA bxA rπA bπA hA (ae_of_all _ hA0) rxB bxB rπB bπB hB' (ae_of_all _ hB0)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)
  have hD : (fun ω =>
      gaussSeq[eqX 1 1 (1 / 20) 5 (-2 / 100) 1 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 1) 1 bmPath 2
        | bmFiltrationReal bmPath measurable_bmPath 1] ω -
      gaussSeq[eqX 1 1 (1 / 20) 5 (-2 / 100) 0 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 0) 0 bmPath 2
        | bmFiltrationReal bmPath measurable_bmPath 1] ω) =ᵐ[gaussSeq] fun ω =>
      (1 * multNJ 1 1 (1 / 20) 5 2 + lamf (1 / 20) 1 1 / 1 *
        Real.exp (-(lamb (1 / 20) 1 1 * (2 - 1))) * (wPi 1 1 (1 / 20) 5 (-2 / 100) 1
          (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 1) 1 - ∫ ω', eqPi 1 1 (1 / 20) 5 (-2 / 100) 1
            (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 1) 1 bmPath 1 ω' ∂gaussSeq)) +
        lamf (1 / 20) 1 1 / 1 * Real.exp (-(lamb (1 / 20) 1 1 * (2 - 1))) *
          ouProc (lamb (1 / 20) 1 1) 0 0 1 bmPath 1 ω :=
    hcond.trans (Eventually.of_forall fun ω => by
      simp only [hπB, integral_const, probReal_univ, one_smul, sub_self, sub_zero]
      simp only [eqPi]
      ring)
  have hst := swcm_state_mult (P := gaussSeq) one_pos one_pos (by norm_num : (0 : ℝ) ≤ 5)
    rxA bxA rπA bπA hA (ae_of_all _ hA0) rxB bxB rπB bπB hB' (ae_of_all _ hB0)
    (by norm_num : (0 : ℝ) ≤ 1)
  have hS : (fun ω =>
      eqX 1 1 (1 / 20) 5 (-2 / 100) 1 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 1) 1 bmPath 1 ω -
        eqX 1 1 (1 / 20) 5 (-2 / 100) 0 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 0) 0 bmPath 1 ω)
      =ᵐ[gaussSeq] fun ω => (1 * multNJ 1 1 (1 / 20) 5 1 + lamf (1 / 20) 1 1 / 1 *
        (wPi 1 1 (1 / 20) 5 (-2 / 100) 1 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 1) 1 -
          ∫ ω', eqPi 1 1 (1 / 20) 5 (-2 / 100) 1
            (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 1) 1 bmPath 1 ω' ∂gaussSeq)) +
        lamf (1 / 20) 1 1 / 1 * ouProc (lamb (1 / 20) 1 1) 0 0 1 bmPath 1 ω :=
    hst.trans (Eventually.of_forall fun ω => by
      simp only [hπB, integral_const, probReal_univ, one_smul, sub_self, sub_zero]
      simp only [eqPi]
      ring)
  obtain ⟨p1, p2⟩ := swcm_ou_both_signs hB measurable_bmPath continuous_bmPath bmPath_zero hη
    one_pos hc0 hD
  obtain ⟨q1, q2⟩ := swcm_ou_both_signs hB measurable_bmPath continuous_bmPath bmPath_zero hη
    one_pos (div_pos hf one_pos) hS
  refine ⟨⟨p1, p2⟩, fun hae => ?_, q1, q2⟩
  refine p2.ne' (measure_mono_null (fun ω hω => ?_) (ae_iff.1 hae))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro h
  linarith [h.1]

end Cochrane.ZeroBound.TidyR10StochWerningCondMult
