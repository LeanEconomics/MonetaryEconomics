/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.SteadyState
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The phase line of the difference equation (4.16)

Nosal and Rocheteau (2011), Chapter 4, Section 4.1.2, p. 71, and the appendix "Difference
Equation (4.16)", pp. 93–94 (T4.8); and a general toolkit for forward difference equations
`φ_t = Γ(φ_{t+1})` used in Sections 4.1.2–4.1.3 and Ch 5 (5.24), (5.27).

**The phase line of (4.16).** `Γ(φ) = β φ [1 + σ (u'(q)/c'(q) − 1)^+]`, `q = c⁻¹(φ M)`
(`Equilibrium.Gamma`):
* `Γ ≥ 0`, `Γ(φ) = β φ` for `φ M ≥ c(q*)`, and the appendix bound
  `Γ(φ) ≤ M⁻¹ β [(1 − σ) c(q) + σ u(q)]` from `q u'(q) ≤ u(q)` and `q c'(q) ≥ c(q)`
  (`q_deriv_u_le`, `c_le_q_deriv_c`, `Gamma_le`), so `Γ(φ) → 0` as `φ → 0⁺`
  (`tendsto_Gamma_zero`): `φ_t = φ_{t+1} = 0` solves (4.16).
* `Γ(φ) > φ` on `(0, φ^ss)` and `Γ(φ) < φ` above `φ^ss`: the phase line crosses the 45° line
  from below (`lt_Gamma_self`, `Gamma_lt_self`).
* With the second derivatives of the book (mixin `C2Prefs`: `u''` exists and is negative, `c''`
  exists; `c'' ≥ 0` then follows from convexity, `C2Prefs.c2_nonneg`), `Γ` is continuous on
  `[0, ∞)` (`Gamma_continuousOn`) and its slope at the monetary steady state is
  `1 + σ β φ^ss M (u''c' − u'c'')/c'³ < 1` (`hasDerivAt_Gamma_phiss`, `slope_phiss_lt_one`).
  Printed error (p. 93): the factor is printed `φ^s`; it is `φ^ss`, the steady state.
  `u = 2√q`, `c = q` is a `C2Prefs` instance (`sqrtLinear_C2`).

**Toolkit (general `Γ`).** `IsPath Γ φ`: `φ_t = Γ(φ_{t+1})` for all `t`; constant paths are
the steady states `x = Γ(x)` (`isPath_const_iff`).
* Below a steady state `x^ss` (`Γ(0) = 0`, `x < Γ(x)` on `(0, x^ss)`, `Γ ≥ x^ss` on
  `[x^ss, ∞)`): paths starting in `(0, x^ss)` are strictly decreasing and, with `Γ` continuous on
  `[0, x^ss]`, tend to `0` (`path_strictAnti_of_below`, `path_tendsto_zero`).
* Existence: with `Γ` continuous on `[0, x^ss]`, `Γ(0) = 0`, `Γ(x^ss) = x^ss`, every
  `φ_0 ∈ [0, x^ss]` starts a path in `[0, x^ss]` (`exists_path`): a continuum of equilibria.
* Above (`Γ ≤ x^ss` on `[0, x^ss]`, `Γ(x) < x` above `x^ss`, `Γ` continuous there): nonnegative
  paths starting above `x^ss` are strictly increasing and unbounded (`path_unbounded_of_above`),
  so they violate any feasibility bound such as `Equilibrium.feasibility_bound`
  (`le_xss_of_bounded`); an increasing `Γ` satisfies the "above" hypothesis of the first item
  (`le_of_monotoneOn`).
For (4.16) these give `tioli_exists_equilibrium`, `tioli_tendsto_zero` and `tioli_unbounded`
(the last two assume the phase line is increasing, as in example (4.19); it bends backward in
example (4.20)).

**Printed error in (4.19), p. 71.** The book's condition `a < 1` must be `0 < a < 1`: for
`a ≤ 0` the printed phase line `eq419` satisfies `Γ(x) < x` for all `x > 0`, so no monetary
steady state exists (`eq419_lt_self_of_nonpos`); for `0 < a < 1`,
`φ^ss = (1 + r/σ)^(−1/a)/M` is one (`eq419_fixed`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.PhaseLine

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.Equilibrium NosalRocheteau.MoneyInEquilibrium.SteadyState

/-! ### Toolkit for `φ_t = Γ(φ_{t+1})` -/

/-- Nosal and Rocheteau (2011), Ch 4, (4.16), p. 68, and Ch 5 (5.24): `φ` solves the forward
difference equation `φ_t = Γ(φ_{t+1})`. -/
def IsPath (Γ : ℝ → ℝ) (φ : ℕ → ℝ) : Prop := ∀ t, φ t = Γ (φ (t + 1))

variable {Γ : ℝ → ℝ} {φ : ℕ → ℝ} {xss : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, p. 72, Fig. 4.5: a nonnegative path starting in
`(0, x^ss)` stays there and is strictly decreasing, if `Γ(0) = 0`, `x < Γ(x)` on `(0, x^ss)` and
`Γ(x) ≥ x^ss` for `x ≥ x^ss`. -/
theorem path_strictAnti_of_below (h0 : Γ 0 = 0) (habove : ∀ x, xss ≤ x → xss ≤ Γ x)
    (hbelow : ∀ x ∈ Set.Ioo 0 xss, x < Γ x) (hp : IsPath Γ φ) (hnn : ∀ t, 0 ≤ φ t)
    (hφ0 : φ 0 ∈ Set.Ioo 0 xss) : (∀ t, φ t ∈ Set.Ioo 0 xss) ∧ StrictAnti φ := by
  have step : ∀ t, φ t ∈ Set.Ioo 0 xss → φ (t + 1) ∈ Set.Ioo 0 xss := by
    intro t ht
    refine ⟨lt_of_le_of_ne (hnn (t + 1)) (fun he => ?_), lt_of_not_ge (fun hge => ?_)⟩
    · have := hp t
      rw [← he, h0] at this
      exact absurd this ht.1.ne'
    · have := habove _ hge
      rw [← hp t] at this
      exact absurd this (not_le.mpr ht.2)
  have hall : ∀ t, φ t ∈ Set.Ioo 0 xss := by
    intro t
    induction t with
    | zero => exact hφ0
    | succ n ih => exact step n ih
  refine ⟨hall, strictAnti_nat_of_succ_lt (fun t => ?_)⟩
  have := hbelow _ (hall (t + 1))
  rw [← hp t] at this
  exact this

/-- Nosal and Rocheteau (2011), Ch 4, p. 72, Fig. 4.5: under the hypotheses of
`path_strictAnti_of_below` and continuity of `Γ` on `[0, x^ss]`, the path tends to `0` (money
loses its value asymptotically). -/
theorem path_tendsto_zero (h0 : Γ 0 = 0) (habove : ∀ x, xss ≤ x → xss ≤ Γ x)
    (hbelow : ∀ x ∈ Set.Ioo 0 xss, x < Γ x) (hcont : ContinuousOn Γ (Set.Icc 0 xss))
    (hp : IsPath Γ φ) (hnn : ∀ t, 0 ≤ φ t) (hφ0 : φ 0 ∈ Set.Ioo 0 xss) :
    Tendsto φ atTop (𝓝 0) := by
  obtain ⟨hall, hanti⟩ := path_strictAnti_of_below h0 habove hbelow hp hnn hφ0
  have hbdd : BddBelow (Set.range φ) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hnn t⟩
  have hL := tendsto_atTop_ciInf hanti.antitone hbdd
  set L := ⨅ t, φ t with hLdef
  have hL0 : 0 ≤ L := le_ciInf hnn
  have hLx : L < xss := (ciInf_le hbdd 0).trans_lt hφ0.2
  have hLmem : L ∈ Set.Icc 0 xss := ⟨hL0, hLx.le⟩
  have hshift : Tendsto (fun t => φ (t + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  have hwithin : Tendsto (fun t => φ (t + 1)) atTop (𝓝[Set.Icc 0 xss] L) :=
    tendsto_nhdsWithin_iff.mpr ⟨hshift, Eventually.of_forall (fun t =>
      ⟨(hall (t + 1)).1.le, (hall (t + 1)).2.le⟩)⟩
  have hG : Tendsto (fun t => Γ (φ (t + 1))) atTop (𝓝 (Γ L)) := (hcont L hLmem).tendsto.comp hwithin
  have heq : Tendsto φ atTop (𝓝 (Γ L)) := hG.congr (fun t => (hp t).symm)
  have hfix : L = Γ L := tendsto_nhds_unique hL heq
  rcases hL0.lt_or_eq with hpos | hzero
  · exact absurd hfix (hbelow L ⟨hpos, hLx⟩).ne
  · rw [← hzero] at hL; exact hL

/-- Nosal and Rocheteau (2011), Ch 4, p. 72 (a continuum of equilibria): if `Γ` is continuous on
`[0, x^ss]`, `Γ(0) = 0` and `Γ(x^ss) = x^ss`, every `φ_0 ∈ [0, x^ss]` starts a path with values
in `[0, x^ss]`. -/
theorem exists_path (hxss : 0 ≤ xss) (hcont : ContinuousOn Γ (Set.Icc 0 xss)) (h0 : Γ 0 = 0)
    (hss : Γ xss = xss) {y : ℝ} (hy : y ∈ Set.Icc 0 xss) :
    ∃ φ : ℕ → ℝ, φ 0 = y ∧ IsPath Γ φ ∧ ∀ t, φ t ∈ Set.Icc 0 xss := by
  have hpre : ∀ w : Set.Icc 0 xss, ∃ x : Set.Icc 0 xss, Γ x = w := by
    intro w
    have himg := intermediate_value_Icc hxss hcont
    rw [h0, hss] at himg
    obtain ⟨x, hx, hxw⟩ := himg w.2
    exact ⟨⟨x, hx⟩, hxw⟩
  choose f hf using hpre
  refine ⟨fun n => (f^[n] ⟨y, hy⟩ : Set.Icc 0 xss), rfl, fun t => ?_, fun t => (f^[t] ⟨y, hy⟩).2⟩
  change ((f^[t] ⟨y, hy⟩ : Set.Icc 0 xss) : ℝ) = Γ (f^[t + 1] ⟨y, hy⟩)
  rw [Function.iterate_succ_apply', hf]

/-- Nosal and Rocheteau (2011), Ch 4, p. 72, Fig. 4.5: if `Γ ≤ x^ss` on `[0, x^ss]`, `Γ(x) < x`
for `x > x^ss` and `Γ` is continuous on `(x^ss, ∞)`, a nonnegative path starting above `x^ss`
is strictly increasing and unbounded. -/
theorem path_unbounded_of_above (hle : ∀ x ∈ Set.Icc 0 xss, Γ x ≤ xss)
    (hgt : ∀ x, xss < x → Γ x < x) (hcont : ContinuousOn Γ (Set.Ioi xss)) (hp : IsPath Γ φ)
    (hnn : ∀ t, 0 ≤ φ t) (hφ0 : xss < φ 0) : StrictMono φ ∧ Tendsto φ atTop atTop := by
  have step : ∀ t, xss < φ t → xss < φ (t + 1) := by
    intro t ht
    by_contra hle'
    have := hle _ ⟨hnn (t + 1), not_lt.mp hle'⟩
    rw [← hp t] at this
    linarith
  have hall : ∀ t, xss < φ t := by
    intro t
    induction t with
    | zero => exact hφ0
    | succ n ih => exact step n ih
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ (fun t => by
    have := hgt _ (hall (t + 1))
    rw [← hp t] at this
    exact this)
  refine ⟨hmono, (tendsto_atTop_atTop_iff_of_monotone hmono.monotone).mpr (fun b => ?_)⟩
  by_contra hcon
  push Not at hcon
  have hbdd : BddAbove (Set.range φ) := ⟨b, by rintro _ ⟨t, rfl⟩; exact (hcon t).le⟩
  have hL := tendsto_atTop_ciSup hmono.monotone hbdd
  set L := ⨆ t, φ t with hLdef
  have hLx : xss < L := (hall 0).trans_le (le_ciSup hbdd 0)
  have hshift : Tendsto (fun t => φ (t + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  have hG : Tendsto (fun t => Γ (φ (t + 1))) atTop (𝓝 (Γ L)) :=
    ((hcont L hLx).continuousAt (Ioi_mem_nhds hLx)).tendsto.comp hshift
  have heq : Tendsto φ atTop (𝓝 (Γ L)) := hG.congr (fun t => (hp t).symm)
  have hfix : L = Γ L := tendsto_nhds_unique hL heq
  exact absurd hfix (hgt L hLx).ne'

/-- Nosal and Rocheteau (2011), Ch 4, p. 69: a constant sequence `φ_t = x` solves
`φ_t = Γ(φ_{t+1})` iff `x` is a steady state, `x = Γ(x)`. -/
theorem isPath_const_iff {x : ℝ} : IsPath Γ (fun _ => x) ↔ x = Γ x :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 72, Fig. 4.5: if `Γ` is increasing on `[0, ∞)` and
`x^ss = Γ(x^ss) ≥ 0`, then `Γ(x) ≥ x^ss` for `x ≥ x^ss` (hypothesis of
`path_strictAnti_of_below`). -/
theorem le_of_monotoneOn (hmono : MonotoneOn Γ (Set.Ici 0)) (hxss : 0 ≤ xss) (hss : Γ xss = xss)
    {x : ℝ} (hx : xss ≤ x) : xss ≤ Γ x := by
  have := hmono (Set.mem_Ici.mpr hxss) (Set.mem_Ici.mpr (hxss.trans hx)) hx
  rwa [hss] at this

/-- Nosal and Rocheteau (2011), Ch 4, p. 69 and Fig. 4.5: under the hypotheses of
`path_unbounded_of_above`, a nonnegative path that is bounded above (as the feasibility bound
requires) starts at or below `x^ss`. -/
theorem le_xss_of_bounded (hle : ∀ x ∈ Set.Icc 0 xss, Γ x ≤ xss)
    (hgt : ∀ x, xss < x → Γ x < x) (hcont : ContinuousOn Γ (Set.Ioi xss)) (hp : IsPath Γ φ)
    (hnn : ∀ t, 0 ≤ φ t) (hB : ∃ B, ∀ t, φ t ≤ B) : φ 0 ≤ xss := by
  by_contra hlt
  obtain ⟨B, hB⟩ := hB
  obtain ⟨-, htend⟩ := path_unbounded_of_above hle hgt hcont hp hnn (not_le.mp hlt)
  obtain ⟨t, ht⟩ := (htend.eventually_gt_atTop B).exists
  exact absurd (hB t) (not_le.mpr ht)

/-! ### The phase line of (4.16) -/

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93: `q u'(q) ≤ u(q)` for `q > 0`
(`q u'/u ≤ 1`, from concavity and `u(0) = 0`). -/
theorem q_deriv_u_le (hS : P.Smooth) {q : ℝ} (hq : 0 < q) : q * deriv P.u q ≤ P.u q := by
  have hs := P.u_strictConcaveOn.concaveOn.le_slope_of_hasDerivAt (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hq.le) hq (hS.u_differentiableAt q hq).hasDerivAt
  rw [slope_def_field, P.u_zero, sub_zero, sub_zero, le_div_iff₀ hq] at hs
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93: `c(q) ≤ q c'(q)` for `q > 0`
(`q c'/c ≥ 1`, from convexity and `c(0) = 0`). -/
theorem c_le_q_deriv_c (hS : P.Smooth) {q : ℝ} (hq : 0 < q) : P.c q ≤ q * deriv P.c q := by
  have hs := P.c_convexOn.slope_le_of_hasDerivAt (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hq.le) hq (hS.c_differentiableAt q hq).hasDerivAt
  rw [slope_def_field, P.c_zero, sub_zero, sub_zero, div_le_iff₀ hq] at hs
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93: `c(q) u'(q)/c'(q) ≤ u(q)` for `q > 0`. -/
theorem c_mul_ratio_le (hS : P.Smooth) {q : ℝ} (hq : 0 < q) : P.c q * ratio P q ≤ P.u q := by
  have h1 := c_le_q_deriv_c hS hq
  have h2 := q_deriv_u_le hS hq
  have hc := hS.deriv_c_pos hq
  have hu := hS.deriv_u_pos hq
  rw [ratio, mul_div_assoc']
  rw [div_le_iff₀ hc]
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.16), p. 68: `Γ(φ) ≥ 0` for `φ ≥ 0`. -/
theorem Gamma_nonneg {β σ M x : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hx : 0 ≤ x) :
    0 ≤ Gamma P β σ M x :=
  (mul_nonneg hβ hx).trans (le_Gamma hβ hσ hx)

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93: for `0 < φ M < c(q*)`,
`Γ(φ) ≤ M⁻¹ β [(1 − σ) c(q) + σ u(q)]` with `q = c⁻¹(φ M)`, `c(q) = φ M`. -/
theorem Gamma_le (hS : P.Smooth) {β σ M x : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hM : 0 < M)
    (hx : 0 < x * M) (hlt : x * M < P.c P.qstar) :
    Gamma P β σ M x ≤ M⁻¹ * (β * ((1 - σ) * (x * M) + σ * P.u (P.cinv (x * M)))) := by
  rw [Gamma_of_lt hS hx hlt]
  have h := c_mul_ratio_le hS (P.cinv_pos hx)
  rw [P.c_cinv hx.le] at h
  have hb : β * σ * (x * M * ratio P (P.cinv (x * M))) ≤ β * σ * P.u (P.cinv (x * M)) :=
    mul_le_mul_of_nonneg_left h (mul_nonneg hβ hσ)
  have hM' := hM.ne'
  have e1 : β * x * (1 + σ * (ratio P (P.cinv (x * M)) - 1)) =
      β * (1 - σ) * x + M⁻¹ * (β * σ * (x * M * ratio P (P.cinv (x * M)))) := by
    field_simp; ring
  have e2 : M⁻¹ * (β * ((1 - σ) * (x * M) + σ * P.u (P.cinv (x * M)))) =
      β * (1 - σ) * x + M⁻¹ * (β * σ * P.u (P.cinv (x * M))) := by
    field_simp
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hM.le)
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93 (T4.8): `Γ(φ) → 0` as `φ → 0⁺`, so
`φ_t = φ_{t+1} = 0` solves (4.16). -/
theorem tendsto_Gamma_zero (hS : P.Smooth) {β σ M : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hM : 0 < M) :
    Tendsto (Gamma P β σ M) (𝓝[>] 0) (𝓝 0) := by
  have hxM : Tendsto (fun x : ℝ => x * M) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const M
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact mul_pos hx hM
  have hu : Tendsto (fun x : ℝ => P.u (P.cinv (x * M))) (𝓝[>] 0) (𝓝 0) := by
    have hu0 : Tendsto P.u (𝓝[>] 0) (𝓝 0) := by
      have := (P.u_continuousOn 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
      rwa [P.u_zero] at this
    exact hu0.comp (P.tendsto_cinv_nhdsGT.comp hxM)
  have hid : Tendsto (fun x : ℝ => x * M) (𝓝[>] 0) (𝓝 0) := hxM.mono_right nhdsWithin_le_nhds
  have hbound : Tendsto (fun x : ℝ => M⁻¹ * (β * ((1 - σ) * (x * M) + σ * P.u (P.cinv (x * M)))))
      (𝓝[>] 0) (𝓝 0) := by
    have := ((hid.const_mul (1 - σ)).add (hu.const_mul σ)).const_mul β |>.const_mul M⁻¹
    simpa using this
  have hevent : ∀ᶠ x in 𝓝[>] (0 : ℝ), x * M < P.c P.qstar :=
    hid.eventually (gt_mem_nhds (zbar_pos P))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact Gamma_nonneg hβ hσ hx.le
  · filter_upwards [self_mem_nhdsWithin, hevent] with x (hx : 0 < x) hlt
    exact Gamma_le hS hβ hσ hM (mul_pos hx hM) hlt

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 and Fig. 4.5: below the monetary steady state the
phase line lies above the 45° line, `φ < Γ(φ)` for `0 < φ < φ^ss`. -/
theorem lt_Gamma_self (hS : P.Smooth) {β σ M x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ)
    (hM : 0 < M) (hx0 : 0 < x) (hx : x < phiss P σ (Env.rate β) M) : x < Gamma P β σ M x := by
  have hr := Env.rate_pos hβ0 hβ1
  have hq := qss_mem (P := P) hS hσ hr
  have hxM : 0 < x * M := mul_pos hx0 hM
  have hlt1 : x * M < P.c (qss P σ (Env.rate β)) := by
    rw [← phiss_mul (r := Env.rate β) (σ := σ) (P := P) hM]
    exact mul_lt_mul_of_pos_right hx hM
  have hlt2 : P.c (qss P σ (Env.rate β)) < P.c P.qstar :=
    P.c_strictMonoOn (Set.mem_Ici.mpr hq.1.le) (Set.mem_Ici.mpr P.qstar_pos.le) hq.2
  have hqlt : P.cinv (x * M) < qss P σ (Env.rate β) := (P.cinv_lt_iff hxM.le hq.1.le).mpr hlt1
  have hR : 1 + Env.rate β / σ < ratio P (P.cinv (x * M)) := by
    rw [← ratio_qss hS hσ hr]
    exact ratio_strictAntiOn hS (P.cinv_pos hxM) hq.1 hqlt
  have hbr : β * (1 + Env.rate β) = 1 := by rw [Env.rate]; field_simp; ring
  rw [Gamma_of_lt hS hxM (hlt1.trans hlt2)]
  have h1 : Env.rate β < σ * (ratio P (P.cinv (x * M)) - 1) := by
    have := mul_lt_mul_of_pos_left (show Env.rate β / σ < ratio P (P.cinv (x * M)) - 1 by linarith)
      hσ
    rwa [mul_div_cancel₀ _ hσ.ne'] at this
  have h2 : β * x * (1 + Env.rate β) < β * x * (1 + σ * (ratio P (P.cinv (x * M)) - 1)) :=
    mul_lt_mul_of_pos_left (by linarith) (mul_pos hβ0 hx0)
  linarith [show β * x * (1 + Env.rate β) = x by rw [mul_comm β x, mul_assoc, hbr, mul_one]]

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 and Fig. 4.5: above the monetary steady state the
phase line lies below the 45° line, `Γ(φ) < φ` for `φ > φ^ss`. -/
theorem Gamma_lt_self (hS : P.Smooth) {β σ M x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ)
    (hM : 0 < M) (hx : phiss P σ (Env.rate β) M < x) : Gamma P β σ M x < x := by
  have hr := Env.rate_pos hβ0 hβ1
  have hq := qss_mem (P := P) hS hσ hr
  have hx0 : 0 < x := (phiss_pos hS hσ hr hM).trans hx
  have hxM : 0 < x * M := mul_pos hx0 hM
  have hbr : β * (1 + Env.rate β) = 1 := by rw [Env.rate]; field_simp; ring
  rcases lt_or_ge (x * M) (P.c P.qstar) with hlt | hge
  · have hgt1 : P.c (qss P σ (Env.rate β)) < x * M := by
      rw [← phiss_mul (r := Env.rate β) (σ := σ) (P := P) hM]
      exact mul_lt_mul_of_pos_right hx hM
    have hqgt : qss P σ (Env.rate β) < P.cinv (x * M) :=
      (P.lt_cinv_iff hxM.le hq.1.le).mpr hgt1
    have hR : ratio P (P.cinv (x * M)) < 1 + Env.rate β / σ := by
      rw [← ratio_qss hS hσ hr]
      exact ratio_strictAntiOn hS hq.1 (P.cinv_pos hxM) hqgt
    rw [Gamma_of_lt hS hxM hlt]
    have h1 : σ * (ratio P (P.cinv (x * M)) - 1) < Env.rate β := by
      have := mul_lt_mul_of_pos_left (show ratio P (P.cinv (x * M)) - 1 < Env.rate β / σ by
        linarith) hσ
      rwa [mul_div_cancel₀ _ hσ.ne'] at this
    have h2 : β * x * (1 + σ * (ratio P (P.cinv (x * M)) - 1)) < β * x * (1 + Env.rate β) :=
      mul_lt_mul_of_pos_left (by linarith) (mul_pos hβ0 hx0)
    linarith [show β * x * (1 + Env.rate β) = x by rw [mul_comm β x, mul_assoc, hbr, mul_one]]
  · rw [Gamma_of_le hS hxM.le hge]
    nlinarith

variable (P)

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93: the book's second-order assumptions as a
mixin: `u''` and `c''` exist on `(0, ∞)` and `u'' < 0`. -/
structure C2Prefs where
  u2 : ℝ → ℝ
  c2 : ℝ → ℝ
  hasDerivAt_deriv_u : ∀ q, 0 < q → HasDerivAt (deriv P.u) (u2 q) q
  hasDerivAt_deriv_c : ∀ q, 0 < q → HasDerivAt (deriv P.c) (c2 q) q
  u2_neg : ∀ q, 0 < q → u2 q < 0

variable {P}

/-- Nosal and Rocheteau (2011), Ch 1, p. 16 (`c'' ≥ 0`): under `C2Prefs`, convexity of `c` gives
`c''(q) ≥ 0`. -/
theorem C2Prefs.c2_nonneg (hS : P.Smooth) (hC : C2Prefs P) {q : ℝ} (hq : 0 < q) :
    0 ≤ hC.c2 q := by
  have ht := hasDerivAt_iff_tendsto_slope.mp (hC.hasDerivAt_deriv_c q hq)
  refine ge_of_tendsto ht ?_
  have hmem : Set.Ioi 0 ∈ 𝓝[≠] q := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hq)
  filter_upwards [hmem, self_mem_nhdsWithin] with y (hy : 0 < y) (hyq : y ≠ q)
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hyq with h | h
  · exact div_nonneg_of_nonpos (by linarith [hS.deriv_c_mono hy h.le]) (by linarith)
  · exact div_nonneg (by linarith [hS.deriv_c_mono hq h.le]) (by linarith)

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93: under `C2Prefs`, `u'/c'` is continuous on
`(0, ∞)`. -/
theorem C2Prefs.continuousOn_ratio (hS : P.Smooth) (hC : C2Prefs P) :
    ContinuousOn (ratio P) (Set.Ioi 0) := fun q (hq : 0 < q) =>
  ((hC.hasDerivAt_deriv_u q hq).continuousAt.div (hC.hasDerivAt_deriv_c q hq).continuousAt
    (hS.deriv_c_pos hq).ne').continuousWithinAt

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 and appendix p. 93 (T4.8): under `C2Prefs`, the phase
line `Γ` is continuous on `[0, ∞)`. -/
theorem Gamma_continuousOn (hS : P.Smooth) (hC : C2Prefs P) {β σ M : ℝ} (hβ : 0 ≤ β)
    (hσ : 0 ≤ σ) (hM : 0 < M) : ContinuousOn (Gamma P β σ M) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x)
  rcases hx.lt_or_eq with hpos | hzero
  · refine ContinuousAt.continuousWithinAt ?_
    have hxM : 0 < x * M := mul_pos hpos hM
    have hlin : ContinuousAt (fun y : ℝ => y * M) x :=
      (continuous_id.mul continuous_const).continuousAt
    have hcinv : ContinuousAt (fun y : ℝ => P.cinv (y * M)) x :=
      ContinuousAt.comp (g := P.cinv) (f := fun y : ℝ => y * M) (P.cinv_continuousAt hxM) hlin
    have hrat : ContinuousAt (fun y : ℝ => ratio P (P.cinv (y * M))) x :=
      ContinuousAt.comp (g := ratio P) (f := fun y : ℝ => P.cinv (y * M))
        ((hC.continuousOn_ratio hS).continuousAt (Ioi_mem_nhds (P.cinv_pos hxM))) hcinv
    unfold Gamma
    exact (continuousAt_const.mul continuousAt_id).mul
      (continuousAt_const.add (continuousAt_const.mul ((hrat.sub continuousAt_const).max
        continuousAt_const)))
  · subst hzero
    refine continuousWithinAt_Ioi_iff_Ici.mp ?_
    rw [ContinuousWithinAt, Gamma_zero]
    exact tendsto_Gamma_zero hS hβ hσ hM

/-- Nosal and Rocheteau (2011), Ch 4, appendix, pp. 93–94 (T4.8): under `C2Prefs`, the slope of
the phase line at the monetary steady state is
`dφ_t/dφ_{t+1} = 1 + σ β φ^ss M (u''c' − u'c'')/c'³`, evaluated at `q^ss` (printed with `φ^s`;
it is `φ^ss`). -/
theorem hasDerivAt_Gamma_phiss (hS : P.Smooth) (hC : C2Prefs P) {β σ M : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hσ : 0 < σ) (hM : 0 < M) :
    HasDerivAt (Gamma P β σ M)
      (1 + σ * β * phiss P σ (Env.rate β) M * M *
        (hC.u2 (qss P σ (Env.rate β)) * deriv P.c (qss P σ (Env.rate β)) -
          deriv P.u (qss P σ (Env.rate β)) * hC.c2 (qss P σ (Env.rate β))) /
        deriv P.c (qss P σ (Env.rate β)) ^ 3)
      (phiss P σ (Env.rate β) M) := by
  have hr := Env.rate_pos hβ0 hβ1
  have hq := qss_mem (P := P) hS hσ hr
  set q := qss P σ (Env.rate β) with hqdef
  set x0 := phiss P σ (Env.rate β) M with hx0def
  have hx0M : x0 * M = P.c q := phiss_mul hM
  have hcq : 0 < P.c q := P.c_pos hq.1
  have hcqs : P.c q < P.c P.qstar :=
    P.c_strictMonoOn (Set.mem_Ici.mpr hq.1.le) (Set.mem_Ici.mpr P.qstar_pos.le) hq.2
  have hcinv : P.cinv (x0 * M) = q := by rw [hx0M, P.cinv_c hq.1.le]
  have hcp := hS.deriv_c_pos hq.1
  -- derivative of `ratio ∘ cinv ∘ (· M)`
  have hR : HasDerivAt (ratio P)
      ((hC.u2 q * deriv P.c q - deriv P.u q * hC.c2 q) / deriv P.c q ^ 2) q :=
    (hC.hasDerivAt_deriv_u q hq.1).div (hC.hasDerivAt_deriv_c q hq.1) hcp.ne'
  have hci : HasDerivAt P.cinv (deriv P.c q)⁻¹ (x0 * M) := by
    have := hS.hasDerivAt_cinv (y := x0 * M) (by rw [hx0M]; exact hcq)
    rwa [hcinv] at this
  have hlin : HasDerivAt (fun x : ℝ => x * M) M x0 := hasDerivAt_mul_const M
  have hcomp : HasDerivAt (fun x : ℝ => ratio P (P.cinv (x * M)))
      ((hC.u2 q * deriv P.c q - deriv P.u q * hC.c2 q) / deriv P.c q ^ 2 *
        ((deriv P.c q)⁻¹ * M)) x0 := by
    have h1 : HasDerivAt (fun x : ℝ => P.cinv (x * M)) ((deriv P.c q)⁻¹ * M) x0 :=
      HasDerivAt.comp (h₂ := P.cinv) (h := fun x : ℝ => x * M) x0 hci hlin
    have h2 : HasDerivAt (ratio P)
        ((hC.u2 q * deriv P.c q - deriv P.u q * hC.c2 q) / deriv P.c q ^ 2)
        (P.cinv (x0 * M)) := by rw [hcinv]; exact hR
    exact HasDerivAt.comp (h₂ := ratio P) (h := fun x : ℝ => P.cinv (x * M)) x0 h2 h1
  have hF : HasDerivAt (fun x : ℝ => β * x * (1 + σ * (ratio P (P.cinv (x * M)) - 1)))
      (β * 1 * (1 + σ * (ratio P (P.cinv (x0 * M)) - 1)) +
        β * x0 * (σ * ((hC.u2 q * deriv P.c q - deriv P.u q * hC.c2 q) / deriv P.c q ^ 2 *
          ((deriv P.c q)⁻¹ * M)))) x0 :=
    ((hasDerivAt_id x0).const_mul β).mul (((hcomp.sub_const 1).const_mul σ).const_add 1)
  -- `Γ` agrees with this formula near `φ^ss`
  have hev : Gamma P β σ M =ᶠ[𝓝 x0] fun x => β * x * (1 + σ * (ratio P (P.cinv (x * M)) - 1)) := by
    have hcont : ContinuousAt (fun x : ℝ => x * M) x0 :=
      (continuous_id.mul continuous_const).continuousAt
    have hmem : Set.Ioo 0 (P.c P.qstar) ∈ 𝓝 (x0 * M) := by
      rw [hx0M]; exact Ioo_mem_nhds hcq hcqs
    filter_upwards [hcont.preimage_mem_nhds hmem] with x hx
    exact Gamma_of_lt hS hx.1 hx.2
  refine (hF.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hcinv, ratio_qss hS hσ hr]
  have hbr : β * (1 + Env.rate β) = 1 := by rw [Env.rate]; field_simp; ring
  have hs : σ * (1 + Env.rate β / σ - 1) = Env.rate β := by field_simp; ring
  rw [hs, mul_one, hbr]
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 94 (T4.8): the slope of the phase line at the
monetary steady state is `< 1`: in the `(φ_t, φ_{t+1})` plane the phase line crosses the 45° line
from below. -/
theorem slope_phiss_lt_one (hS : P.Smooth) (hC : C2Prefs P) {β σ M : ℝ} (hβ0 : 0 < β)
    (hσ : 0 < σ) (hβ1 : β < 1) (hM : 0 < M) :
    1 + σ * β * phiss P σ (Env.rate β) M * M *
        (hC.u2 (qss P σ (Env.rate β)) * deriv P.c (qss P σ (Env.rate β)) -
          deriv P.u (qss P σ (Env.rate β)) * hC.c2 (qss P σ (Env.rate β))) /
        deriv P.c (qss P σ (Env.rate β)) ^ 3 < 1 := by
  have hr := Env.rate_pos hβ0 hβ1
  have hq := (qss_mem (P := P) hS hσ hr).1
  have hcp := hS.deriv_c_pos hq
  have hup := hS.deriv_u_pos hq
  have hu2 := hC.u2_neg _ hq
  have hc2 := hC.c2_nonneg hS hq
  have hphi := phiss_pos hS hσ hr hM
  have hnum : hC.u2 (qss P σ (Env.rate β)) * deriv P.c (qss P σ (Env.rate β)) -
      deriv P.u (qss P σ (Env.rate β)) * hC.c2 (qss P σ (Env.rate β)) < 0 := by
    have h1 := mul_neg_of_neg_of_pos hu2 hcp
    have h2 := mul_nonneg hup.le hc2
    linarith
  have hk : 0 < σ * β * phiss P σ (Env.rate β) M * M := by positivity
  have : σ * β * phiss P σ (Env.rate β) M * M *
      (hC.u2 (qss P σ (Env.rate β)) * deriv P.c (qss P σ (Env.rate β)) -
        deriv P.u (qss P σ (Env.rate β)) * hC.c2 (qss P σ (Env.rate β))) /
      deriv P.c (qss P σ (Env.rate β)) ^ 3 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk hnum) (by positivity)
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 71: `u = 2√q`, `c = q` has `u'(q) = 1/√q`. -/
theorem sqrtLinear_deriv_u {q : ℝ} (hq : 0 < q) :
    deriv Examples.sqrtLinear.u q = (Real.sqrt q)⁻¹ := by
  have hd : HasDerivAt Examples.sqrtLinear.u (2 * (1 / (2 * Real.sqrt q))) q :=
    HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt hq.ne')
  rw [hd.deriv]
  have := (Real.sqrt_pos.mpr hq).ne'
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4, p. 71: `c(q) = q` has `c' = 1`. -/
theorem sqrtLinear_deriv_c (q : ℝ) : deriv Examples.sqrtLinear.c q = 1 :=
  (hasDerivAt_id q).deriv

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93 (non-vacuity of `C2Prefs`): `u = 2√q`,
`c = q`, with `u''(q) = −(2√q)⁻¹/q < 0` and `c'' = 0`. -/
noncomputable def sqrtLinear_C2 : C2Prefs Examples.sqrtLinear where
  u2 q := -(1 / (2 * Real.sqrt q)) / Real.sqrt q ^ 2
  c2 _ := 0
  hasDerivAt_deriv_u q hq := by
    have hs := (Real.sqrt_pos.mpr hq).ne'
    have h := (Real.hasDerivAt_sqrt hq.ne').inv hs
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hq] with y (hy : 0 < y)
    rw [sqrtLinear_deriv_u hy]
    rfl
  hasDerivAt_deriv_c q _ := by
    have : deriv Examples.sqrtLinear.c = fun _ => (1 : ℝ) := funext sqrtLinear_deriv_c
    rw [this]
    exact hasDerivAt_const q 1
  u2_neg q hq := by
    have hs := Real.sqrt_pos.mpr hq
    have : 0 < 1 / (2 * Real.sqrt q) / Real.sqrt q ^ 2 := by positivity
    linarith [neg_div (Real.sqrt q ^ 2) (1 / (2 * Real.sqrt q))]

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 and Fig. 4.5: a path of (4.16) through every
`φ_0 ∈ [0, φ^ss]`: a continuum of equilibria. -/
theorem tioli_exists_equilibrium (hS : P.Smooth) (hC : C2Prefs P) {β σ M y : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hσ : 0 < σ) (hM : 0 < M) (hy : y ∈ Set.Icc 0 (phiss P σ (Env.rate β) M)) :
    ∃ φ : ℕ → ℝ, φ 0 = y ∧ IsEquilibrium P β σ M φ := by
  have hss := phiss_pos hS hσ (Env.rate_pos hβ0 hβ1) hM
  obtain ⟨φ, h0, hp, hmem⟩ := exists_path hss.le
    ((Gamma_continuousOn hS hC hβ0.le hσ.le hM).mono Set.Icc_subset_Ici_self) Gamma_zero
    ((isSteady_iff hS hβ0 hβ1 hσ hM hss.le).mpr (Or.inr rfl)).symm hy
  exact ⟨φ, h0, fun t => ⟨(hmem t).1, hp t⟩⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 72, Fig. 4.5: if the phase line is increasing (as in
example (4.19)), every equilibrium with `0 < φ_0 < φ^ss` is strictly decreasing and tends to `0`. -/
theorem tioli_tendsto_zero (hS : P.Smooth) (hC : C2Prefs P) {β σ M : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hσ : 0 < σ) (hM : 0 < M) (hmono : MonotoneOn (Gamma P β σ M) (Set.Ici 0))
    {φ : ℕ → ℝ} (he : IsEquilibrium P β σ M φ)
    (hφ0 : φ 0 ∈ Set.Ioo 0 (phiss P σ (Env.rate β) M)) :
    StrictAnti φ ∧ Tendsto φ atTop (𝓝 0) := by
  have hss := phiss_pos hS hσ (Env.rate_pos hβ0 hβ1) hM
  have hfix : Gamma P β σ M (phiss P σ (Env.rate β) M) = phiss P σ (Env.rate β) M :=
    ((isSteady_iff hS hβ0 hβ1 hσ hM hss.le).mpr (Or.inr rfl)).symm
  have habove : ∀ x, phiss P σ (Env.rate β) M ≤ x →
      phiss P σ (Env.rate β) M ≤ Gamma P β σ M x := fun x hx => by
    have := hmono (Set.mem_Ici.mpr hss.le) (Set.mem_Ici.mpr (hss.le.trans hx)) hx
    rwa [hfix] at this
  have hbelow : ∀ x ∈ Set.Ioo 0 (phiss P σ (Env.rate β) M), x < Gamma P β σ M x :=
    fun x hx => lt_Gamma_self hS hβ0 hβ1 hσ hM hx.1 hx.2
  have hp : IsPath (Gamma P β σ M) φ := fun t => (he t).2
  have hnn : ∀ t, 0 ≤ φ t := fun t => (he t).1
  exact ⟨(path_strictAnti_of_below Gamma_zero habove hbelow hp hnn hφ0).2,
    path_tendsto_zero Gamma_zero habove hbelow
      ((Gamma_continuousOn hS hC hβ0.le hσ.le hM).mono Set.Icc_subset_Ici_self) hp hnn hφ0⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 72, Fig. 4.5: if the phase line is increasing on
`[0, φ^ss]`, every equilibrium with `φ_0 > φ^ss` is strictly increasing and unbounded, so it
violates the feasibility bound `φ_t M ≤ σ (u(q*) − c(q*))/(1 − β)`
(`Equilibrium.feasibility_bound`). -/
theorem tioli_unbounded (hS : P.Smooth) (hC : C2Prefs P) {β σ M : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hσ : 0 < σ) (hM : 0 < M)
    (hmono : MonotoneOn (Gamma P β σ M) (Set.Icc 0 (phiss P σ (Env.rate β) M)))
    {φ : ℕ → ℝ} (he : IsEquilibrium P β σ M φ) (hφ0 : phiss P σ (Env.rate β) M < φ 0) :
    StrictMono φ ∧ Tendsto φ atTop atTop ∧
      ∃ t, σ * P.surplus P.qstar / (1 - β) < φ t * M := by
  have hss := phiss_pos hS hσ (Env.rate_pos hβ0 hβ1) hM
  have hfix : Gamma P β σ M (phiss P σ (Env.rate β) M) = phiss P σ (Env.rate β) M :=
    ((isSteady_iff hS hβ0 hβ1 hσ hM hss.le).mpr (Or.inr rfl)).symm
  have hle : ∀ x ∈ Set.Icc 0 (phiss P σ (Env.rate β) M),
      Gamma P β σ M x ≤ phiss P σ (Env.rate β) M := fun x hx =>
    (hmono hx ⟨hss.le, le_rfl⟩ hx.2).trans_eq hfix
  have hgt : ∀ x, phiss P σ (Env.rate β) M < x → Gamma P β σ M x < x :=
    fun x hx => Gamma_lt_self hS hβ0 hβ1 hσ hM hx
  have hcont : ContinuousOn (Gamma P β σ M) (Set.Ioi (phiss P σ (Env.rate β) M)) :=
    (Gamma_continuousOn hS hC hβ0.le hσ.le hM).mono (fun x hx => le_of_lt (hss.trans hx))
  obtain ⟨hmono', htend⟩ := path_unbounded_of_above hle hgt hcont (fun t => (he t).2)
    (fun t => (he t).1) hφ0
  refine ⟨hmono', htend, ?_⟩
  obtain ⟨t, ht⟩ := (htend.eventually_gt_atTop (σ * P.surplus P.qstar / (1 - β) / M)).exists
  exact ⟨t, by rwa [div_lt_iff₀ hM] at ht⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: the printed phase line for `c(q) = q`,
`u(q) = q^(1−a)/(1 − a)`: `φ_t = β[(1 − σ) φ_{t+1} + σ φ_{t+1}^(1−a) M^(−a)]` if `φ_{t+1} M < 1`,
`φ_t = β φ_{t+1}` otherwise. -/
noncomputable def eq419 (a β σ M x : ℝ) : ℝ :=
  if x * M < 1 then β * ((1 - σ) * x + σ * x ^ (1 - a) * M ^ (-a)) else β * x

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: for `x, M > 0`,
`x^(1−a) M^(−a) = x (x M)^(−a)`. -/
theorem rpow_identity {a x M : ℝ} (hx : 0 < x) (hM : 0 < M) :
    x ^ (1 - a) * M ^ (-a) = x * (x * M) ^ (-a) := by
  rw [Real.mul_rpow hx.le hM.le, Real.rpow_sub hx, Real.rpow_one, Real.rpow_neg hx.le]
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71 (printed error: the book writes `a < 1`; it
must be `0 < a < 1`): for `a ≤ 0` the printed phase line lies strictly below the 45° line,
`Γ(x) < x` for every `x > 0`, so there is no monetary steady state. -/
theorem eq419_lt_self_of_nonpos {a β σ M x : ℝ} (ha : a ≤ 0) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hσ0 : 0 ≤ σ) (hM : 0 < M) (hx : 0 < x) : eq419 a β σ M x < x := by
  unfold eq419
  split_ifs with h
  · have hxM : 0 < x * M := mul_pos hx hM
    have hp : (x * M) ^ (-a) ≤ 1 := Real.rpow_le_one hxM.le h.le (by linarith)
    rw [mul_assoc σ, rpow_identity hx hM]
    have h1 : σ * (x * (x * M) ^ (-a)) ≤ σ * x := by
      apply mul_le_mul_of_nonneg_left _ hσ0
      nlinarith [Real.rpow_nonneg hxM.le (-a)]
    nlinarith
  · nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71 (corrected statement, `0 < a < 1`): with
`r = 1/β − 1` and `σ ∈ (0, 1]`, `φ^ss = (1 + r/σ)^(−1/a)/M` is a monetary steady state of the
printed phase line, with `φ^ss M < 1`. -/
theorem eq419_fixed {a β σ M : ℝ} (ha0 : 0 < a) (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ)
    (hM : 0 < M) :
    (1 + Env.rate β / σ) ^ (-1 / a) / M * M < 1 ∧
      eq419 a β σ M ((1 + Env.rate β / σ) ^ (-1 / a) / M) =
        (1 + Env.rate β / σ) ^ (-1 / a) / M := by
  have hr := Env.rate_pos hβ0 hβ1
  set k := 1 + Env.rate β / σ with hk
  have hk1 : 1 < k := by have := div_pos hr hσ0; linarith
  have hk0 : 0 < k := by linarith
  set x := k ^ (-1 / a) / M with hx
  have hxM : x * M = k ^ (-1 / a) := by rw [hx, div_mul_cancel₀ _ hM.ne']
  have hlt : x * M < 1 := by
    rw [hxM]
    exact Real.rpow_lt_one_of_one_lt_of_neg hk1 (div_neg_of_neg_of_pos (by norm_num) ha0)
  have hx0 : 0 < x := div_pos (Real.rpow_pos_of_pos hk0 _) hM
  have hpow : (x * M) ^ (-a) = k := by
    rw [hxM, ← Real.rpow_mul hk0.le]
    have : -1 / a * -a = 1 := by field_simp
    rw [this, Real.rpow_one]
  refine ⟨hlt, ?_⟩
  have hbr : β * (1 + Env.rate β) = 1 := by rw [Env.rate]; field_simp; ring
  unfold eq419
  simp only [hlt, ↓reduceIte]
  rw [mul_assoc σ, rpow_identity hx0 hM, hpow]
  clear_value x k
  have e : (1 - σ) * x + σ * (x * k) = x * (1 + Env.rate β) := by
    rw [hk]; field_simp; ring
  rw [e]
  linear_combination x * hbr

end NosalRocheteau.MoneyInEquilibrium.PhaseLine
