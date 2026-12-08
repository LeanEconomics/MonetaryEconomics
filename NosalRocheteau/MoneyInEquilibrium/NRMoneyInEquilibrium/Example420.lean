/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.PhaseLine
import NREnvironment.Examples
import Mathlib.Analysis.Convex.Deriv

/-!
# Example (4.20): a backward-bending phase line

Nosal and Rocheteau (2011), Chapter 4, Section 4.1.2, pp. 72–74, eqs. (4.20)–(4.22),
Figs. 4.6–4.7 (T4.10).

**Preferences.** `σ = 1`, `c(q) = q` and `u(q) = [(q + b)^(1−a) − b^(1−a)]/(1 − a)`
(`Examples.correctedU`) with `a > 1`, `0 < b < 1`. Then `u(0) = 0`, `u'(q) = (q + b)^(−a)`
(`hasDerivAt_u`), `u` is strictly increasing and strictly concave on `[0, ∞)`
(`u_strictMonoOn`, `u_strictConcaveOn`), and `u'(q) = c'(q) = 1` iff `q = q* = 1 − b`
(`deriv_u_eq_one_iff`). But `u'(0) = b^(−a)` is finite (`hasDerivAt_u` at `0`), so the Inada
condition fails (`not_inada`) and `u` is NOT the utility of any `DMPrefs` (`not_dmPrefs`): the
results of this file carry their own hypotheses and do not use the general (4.16) machinery.

**(4.20) is the (4.16) phase line.** With `c = q`, (4.16) reads
`Γ(x) = β x [1 + σ (u'(q) − 1)]`, `q = min(x M, q*)` (`phaseLine`); for these preferences and
`σ = 1` this is the printed (4.20) `eq420` on `[0, ∞)` (`eq420_eq_phaseLine`).

**Steady state and slope.** For `a > 0`, `0 < β < 1`, `M > 0`, `0 < b < β^(1/a)`:
* `φ^ss = (β^(1/a) − b)/M` (`phiss`) is the unique positive steady state of (4.20)
  (`eq420_phiss`, `eq_phiss_of_fixed`), positive iff `b < β^(1/a)` (`phiss_pos_iff`);
* (4.21)–(4.22): `Γ` is strictly differentiable at `φ^ss` with
  `Γ'(φ^ss) = 1 − a (β^(1/a) − b)/β^(1/a)` (`slopeSS`, `hasStrictDerivAt_phiss`), and
  `Γ'(φ^ss) < 1` (`slope_lt_one`);
* for `a > 1` the slope is negative iff `a b/(a − 1) < β^(1/a)` (`slope_neg_iff`), and then the
  phase line bends backward: it is not monotone (`not_monotoneOn`);
* `|Γ'(φ^ss)| > 1` iff `a (β^(1/a) − b) > 2 β^(1/a)` (the condition of Fig. 4.6,
  `one_lt_abs_slope_iff`), and `|Γ'(φ^ss)| < 1` otherwise (`abs_slope_lt_one_iff`);
* as `b → 0`, `Γ'(φ^ss) → 1 − a` (`tendsto_slope`): for `a > 2` and `b` near `0`,
  `Γ'(φ^ss) < −1`; for `1 < a < 2` and `b` near `0`, `|Γ'(φ^ss)| < 1`
  (`eventually_slope_lt_neg_one`, `eventually_abs_slope_lt_one`);
* for `0 < b < β < 1`, `Γ'(φ^ss)` is strictly decreasing in `a` on `(1, ∞)`: the phase line
  becomes flatter at the steady state (in the book's plot) as `a` increases
  (`slopeSS_strictAntiOn`).

**Fig. 4.7** (`b = r = 0.1`, so `β = 10/11`, `σ = M = 1`): the phase line bends backward for
`a = 1.5, 2.2, 4`; `|Γ'(φ^ss)| < 1` for `a = 1.5` and `a = 2.2` (since `(a − 2) β^(1/a) ≤ a b`
there), and `|Γ'(φ^ss)| > 1` for `a = 4` (`fig47_a15`, `fig47_a22`, `fig47_a4`). Note that at
`a = 2.2` the steady state is locally unstable although `a > 2`: the book's "stable for `a > 2`"
holds only for `b` close to `0`, as the text says.
-/

namespace NosalRocheteau.MoneyInEquilibrium.Example420

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs

/-- Nosal and Rocheteau (2011), Ch 4, (4.20), p. 72: the phase line of the example
(`σ = 1`): `Γ(x) = β x/(x M + b)^a` if `x M < 1 − b`, `Γ(x) = β x` otherwise. -/
noncomputable def eq420 (a β M b x : ℝ) : ℝ :=
  if x * M < 1 - b then β * x / (x * M + b) ^ a else β * x

/-- Nosal and Rocheteau (2011), Ch 4, (4.16), p. 68, with `c(q) = q`: the phase line
`Γ(x) = β x [1 + σ (u'(q) − 1)]` with `q = min(x M, q*)`, for a marginal utility `du`. -/
noncomputable def phaseLine (du : ℝ → ℝ) (β σ M qstar x : ℝ) : ℝ :=
  β * x * (1 + σ * (du (min (x * M) qstar) - 1))

variable {a b : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: `u(q) = [(q + b)^(1−a) − b^(1−a)]/(1 − a)` has
derivative `(q + b)^(−a)` at every `q > −b` (`a ≠ 1`); in particular `u'(0) = b^(−a)` is
finite. -/
theorem hasDerivAt_u (ha : a ≠ 1) {q : ℝ} (hq : 0 < q + b) :
    HasDerivAt (Examples.correctedU a b) ((q + b) ^ (-a)) q := by
  have h1 : (1 : ℝ) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  have hd : HasDerivAt (fun y : ℝ => y + b) 1 q := (hasDerivAt_id q).add_const b
  have hp : HasDerivAt (fun y : ℝ => (y + b) ^ (1 - a)) (1 * (1 - a) * (q + b) ^ (1 - a - 1)) q :=
    hd.rpow_const (Or.inl hq.ne')
  have h := (hp.sub_const (b ^ (1 - a))).div_const (1 - a)
  exact h.congr_deriv (by rw [show (1 : ℝ) - a - 1 = -a by ring]; field_simp)

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: `u(0) = 0`. -/
theorem u_zero : Examples.correctedU a b 0 = 0 := by simp [Examples.correctedU]

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: for `a > 1`, `b > 0`, `u` is strictly increasing
on `[0, ∞)`. -/
theorem u_strictMonoOn (ha : 1 < a) (hb : 0 < b) :
    StrictMonoOn (Examples.correctedU a b) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (_ : 0 ≤ y) hxy
  have h := Real.rpow_lt_rpow_of_neg (by linarith : 0 < x + b) (by linarith : x + b < y + b)
    (by linarith : 1 - a < 0)
  unfold Examples.correctedU
  have key : ((x + b) ^ (1 - a) - b ^ (1 - a)) / (1 - a) - ((y + b) ^ (1 - a) - b ^ (1 - a)) /
      (1 - a) = ((x + b) ^ (1 - a) - (y + b) ^ (1 - a)) / (1 - a) := by ring
  have : ((x + b) ^ (1 - a) - (y + b) ^ (1 - a)) / (1 - a) < 0 :=
    div_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: for `a > 1`, `b > 0`, `u` is strictly concave on
`[0, ∞)` (`u'(q) = (q + b)^(−a)` is strictly decreasing). -/
theorem u_strictConcaveOn (ha : 1 < a) (hb : 0 < b) :
    StrictConcaveOn ℝ (Set.Ici 0) (Examples.correctedU a b) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) ?_ ?_
  · intro x (hx : 0 ≤ x)
    exact (hasDerivAt_u ha.ne' (by linarith : 0 < x + b)).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    intro x (hx : 0 < x) y (_ : 0 < y) hxy
    rw [(hasDerivAt_u ha.ne' (by linarith : 0 < x + b)).deriv,
      (hasDerivAt_u ha.ne' (by linarith : 0 < y + b)).deriv]
    exact Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) (by linarith)

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: for `a > 0`, `b > 0` and `q > −b`,
`u'(q) = c'(q) = 1` iff `q = q* = 1 − b`. -/
theorem deriv_u_eq_one_iff (ha : 1 < a) {q : ℝ} (hq : 0 < q + b) :
    deriv (Examples.correctedU a b) q = 1 ↔ q = 1 - b := by
  rw [(hasDerivAt_u ha.ne' hq).deriv]
  constructor
  · intro h
    have h2 := congrArg (fun y => y ^ (-a)⁻¹) h
    simp only [Real.one_rpow] at h2
    rw [Real.rpow_rpow_inv hq.le (by linarith)] at h2
    linarith
  · intro h
    rw [show q + b = 1 by linarith, Real.one_rpow]

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: for `a > 1`, `b > 0` the Inada condition fails:
`u(q)/q → b^(−a) < ∞`, so `u(q)/q` does not tend to `∞` as `q → 0⁺`. -/
theorem not_inada (ha : 1 < a) (hb : 0 < b) :
    ¬ Tendsto (fun q => Examples.correctedU a b q / q) (𝓝[>] 0) atTop := by
  have h := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_u ha.ne' (by linarith : 0 < 0 + b))
  have h' := h.mono_left (nhdsWithin_mono _ (fun x (hx : 0 < x) => hx.ne'))
  have he : slope (Examples.correctedU a b) 0 = fun q => Examples.correctedU a b q / q := by
    funext q
    rw [slope_def_field, u_zero, sub_zero, sub_zero]
  rw [he] at h'
  exact not_tendsto_atTop_of_tendsto_nhds h'

/-- Nosal and Rocheteau (2011), Ch 4, p. 72 (T4.10): the utility of example (4.20) is not the
utility of any `DMPrefs` (it violates the Inada condition `u'(0) = ∞`). -/
theorem not_dmPrefs (ha : 1 < a) (hb : 0 < b) : ¬ ∃ P : DMPrefs, P.u = Examples.correctedU a b := by
  rintro ⟨P, hP⟩
  have := P.u_inada
  rw [hP] at this
  exact not_inada ha hb this

/-- Nosal and Rocheteau (2011), Ch 4, (4.16) and (4.20), pp. 68 and 72: for `a > 1`,
`0 < b < 1`, `M > 0` and `x ≥ 0`, the (4.16) phase line with `c(q) = q`,
`u = Examples.correctedU a b`, `σ = 1` and `q* = 1 − b` is the printed (4.20). -/
theorem eq420_eq_phaseLine (ha : 1 < a) (hb : 0 < b) {β M x : ℝ} (hM : 0 < M) (hx : 0 ≤ x) :
    eq420 a β M b x = phaseLine (deriv (Examples.correctedU a b)) β 1 M (1 - b) x := by
  have hxM : 0 ≤ x * M := mul_nonneg hx hM.le
  unfold eq420 phaseLine
  split_ifs with h
  · rw [min_eq_left h.le, (hasDerivAt_u ha.ne' (by linarith : 0 < x * M + b)).deriv,
      Real.rpow_neg (by linarith), div_eq_mul_inv]
    ring
  · rw [min_eq_right (not_lt.mp h), (deriv_u_eq_one_iff ha (by linarith)).mpr rfl]
    ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: the steady state `φ^ss = (β^(1/a) − b)/M` of (4.20). -/
noncomputable def phiss (a β M b : ℝ) : ℝ := (β ^ (1 / a) - b) / M

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: for `M > 0`, `φ^ss > 0` iff `b < β^(1/a)`. -/
theorem phiss_pos_iff {β M : ℝ} (hM : 0 < M) : 0 < phiss a β M b ↔ b < β ^ (1 / a) := by
  rw [phiss, div_pos_iff_of_pos_right hM, sub_pos]

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: `φ^ss M = β^(1/a) − b`. -/
theorem phiss_mul {β M : ℝ} (hM : 0 < M) : phiss a β M b * M = β ^ (1 / a) - b := by
  rw [phiss, div_mul_cancel₀ _ hM.ne']

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: `(β^(1/a))^a = β` for `β ≥ 0`, `a ≠ 0`. -/
theorem rpow_one_div_rpow {β : ℝ} (ha : a ≠ 0) (hβ : 0 ≤ β) : (β ^ (1 / a)) ^ a = β := by
  rw [← Real.rpow_mul hβ, one_div_mul_cancel ha, Real.rpow_one]

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: for `a > 0`, `0 < β < 1`, `β^(1/a) < 1`. -/
theorem rpow_one_div_lt_one {β : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β < 1) :
    β ^ (1 / a) < 1 :=
  Real.rpow_lt_one hβ0.le hβ1 (by positivity)

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: for `a ≥ 1`, `0 < β < 1`, `β ≤ β^(1/a)`. -/
theorem le_rpow_one_div {β : ℝ} (ha : 1 ≤ a) (hβ0 : 0 < β) (hβ1 : β < 1) :
    β ≤ β ^ (1 / a) := by
  have h := Real.rpow_le_rpow_of_exponent_ge hβ0 hβ1.le
    (show 1 / a ≤ 1 by rw [div_le_one (by linarith)]; exact ha)
  rwa [Real.rpow_one] at h

/-- Nosal and Rocheteau (2011), Ch 4, p. 72: at `φ^ss`, the argument `φ^ss M` lies in the
nonlinear region `[0, 1 − b)`. -/
theorem phiss_mul_lt {β M : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) :
    phiss a β M b * M < 1 - b := by
  rw [phiss_mul hM]; linarith [rpow_one_div_lt_one ha hβ0 hβ1]

/-- Nosal and Rocheteau (2011), Ch 4, p. 72 (T4.10): for `a > 0`, `0 < β < 1`, `M > 0`,
`φ^ss = (β^(1/a) − b)/M` is a steady state of (4.20). -/
theorem eq420_phiss {β M : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) :
    eq420 a β M b (phiss a β M b) = phiss a β M b := by
  have hlt := phiss_mul_lt (b := b) ha hβ0 hβ1 hM
  unfold eq420
  simp only [hlt, ↓reduceIte]
  rw [phiss_mul hM, sub_add_cancel, rpow_one_div_rpow ha.ne' hβ0.le]
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4, p. 72 (T4.10): for `a > 0`, `β < 1`, `M > 0`, `b ≥ 0`,
every positive steady state of (4.20) is `φ^ss`. -/
theorem eq_phiss_of_fixed {β M x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hβ1 : β < 1) (hM : 0 < M)
    (hx : 0 < x) (hfix : eq420 a β M b x = x) : x = phiss a β M b := by
  unfold eq420 at hfix
  split_ifs at hfix with h
  · have hy : 0 < x * M + b := by have := mul_pos hx hM; linarith
    have hp : (x * M + b) ^ a = β := by
      have hp0 := Real.rpow_pos_of_pos hy a
      field_simp at hfix
      nlinarith
    have h2 : x * M + b = β ^ (1 / a) := by
      rw [← hp, ← Real.rpow_mul hy.le, mul_one_div_cancel ha.ne', Real.rpow_one]
    rw [phiss, ← h2]
    field_simp
    ring
  · nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.22), p. 73: the slope of (4.20) at the steady state,
`Γ'(φ^ss) = 1 − a (β^(1/a) − b)/β^(1/a)`. -/
noncomputable def slopeSS (a β b : ℝ) : ℝ := 1 - a * (β ^ (1 / a) - b) / β ^ (1 / a)

/-- Nosal and Rocheteau (2011), Ch 4, (4.21)–(4.22), p. 73 (T4.10): for `a > 0`, `0 < β < 1`,
`M > 0`, the phase line (4.20) is strictly differentiable at `φ^ss` with derivative
`1 − a (β^(1/a) − b)/β^(1/a)`. -/
theorem hasStrictDerivAt_phiss {β M : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hM : 0 < M) : HasStrictDerivAt (eq420 a β M b) (slopeSS a β b) (phiss a β M b) := by
  set x0 := phiss a β M b with hx0
  set y := β ^ (1 / a) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hβ0 _
  have hx0M : x0 * M + b = y := by rw [hx0, phiss_mul hM]; ring
  have hlt : x0 * M < 1 - b := phiss_mul_lt ha hβ0 hβ1 hM
  have haff : HasStrictDerivAt (fun x : ℝ => x * M + b) M x0 :=
    ((hasStrictDerivAt_id x0).mul_const M).add_const b |>.congr_deriv (one_mul M)
  have hpow : HasStrictDerivAt (fun x : ℝ => (x * M + b) ^ (-a))
      (-a * (x0 * M + b) ^ (-a - 1) * M) x0 :=
    HasStrictDerivAt.comp (h₂ := fun z : ℝ => z ^ (-a)) x0
      (Real.hasStrictDerivAt_rpow_const_of_ne (by rw [hx0M]; exact hy0.ne') (-a)) haff
  have hF : HasStrictDerivAt (fun x : ℝ => β * x * (x * M + b) ^ (-a))
      (β * 1 * (x0 * M + b) ^ (-a) + β * x0 * (-a * (x0 * M + b) ^ (-a - 1) * M)) x0 :=
    ((hasStrictDerivAt_id x0).const_mul β).mul hpow
  have hev : eq420 a β M b =ᶠ[𝓝 x0] fun x : ℝ => β * x * (x * M + b) ^ (-a) := by
    have hc : ContinuousAt (fun x : ℝ => x * M + b) x0 := haff.hasStrictFDerivAt.continuousAt
    have hmem : Set.Ioo 0 1 ∈ 𝓝 (x0 * M + b) := by
      rw [hx0M]; exact Ioo_mem_nhds hy0 (rpow_one_div_lt_one ha hβ0 hβ1)
    filter_upwards [hc.preimage_mem_nhds hmem] with x hx
    have hx' : x * M < 1 - b := by have := hx.2; simp only at this; linarith
    unfold eq420
    simp only [hx', ↓reduceIte]
    rw [Real.rpow_neg hx.1.le, div_eq_mul_inv]
  refine (hF.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hya : y ^ a = β := rpow_one_div_rpow ha.ne' hβ0.le
  have h1 : y ^ (-a) = β⁻¹ := by rw [Real.rpow_neg hy0.le, hya]
  have h2 : y ^ (-a - 1) = β⁻¹ * y⁻¹ := by
    rw [Real.rpow_sub hy0, Real.rpow_one, h1, div_eq_mul_inv]
  have hxM : x0 * M = y - b := by linarith
  rw [hx0M, h1, h2, slopeSS]
  field_simp
  linear_combination (-(a * y)) * hxM

/-- Nosal and Rocheteau (2011), Ch 4, (4.22), p. 73: for `a > 0`, `0 < β`, `b < β^(1/a)`, the
slope at the steady state is `< 1`. -/
theorem slope_lt_one {β : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hb : b < β ^ (1 / a)) :
    slopeSS a β b < 1 := by
  have hy0 : 0 < β ^ (1 / a) := Real.rpow_pos_of_pos hβ0 _
  have : 0 < a * (β ^ (1 / a) - b) / β ^ (1 / a) := div_pos (mul_pos ha (by linarith)) hy0
  rw [slopeSS]; linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (T4.10): for `a > 1`, `β > 0`, the slope at the
steady state is negative iff `a b/(a − 1) < β^(1/a)`. -/
theorem slope_neg_iff {β : ℝ} (ha : 1 < a) (hβ0 : 0 < β) :
    slopeSS a β b < 0 ↔ a * b / (a - 1) < β ^ (1 / a) := by
  have hy0 : 0 < β ^ (1 / a) := Real.rpow_pos_of_pos hβ0 _
  have ha1 : 0 < a - 1 := by linarith
  rw [slopeSS, sub_neg, one_lt_div hy0, div_lt_iff₀ ha1]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 and Fig. 4.6 (T4.10): for `a > 0`, `β > 0`,
`b < β^(1/a)`, `|Γ'(φ^ss)| > 1` iff `a (β^(1/a) − b) > 2 β^(1/a)`. -/
theorem one_lt_abs_slope_iff {β : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hb : b < β ^ (1 / a)) :
    1 < |slopeSS a β b| ↔ 2 * β ^ (1 / a) < a * (β ^ (1 / a) - b) := by
  have hy0 : 0 < β ^ (1 / a) := Real.rpow_pos_of_pos hβ0 _
  have hs := slope_lt_one ha hβ0 hb
  have he : slopeSS a β b < -1 ↔ 2 * β ^ (1 / a) < a * (β ^ (1 / a) - b) := by
    rw [slopeSS, show (1 : ℝ) - a * (β ^ (1 / a) - b) / β ^ (1 / a) < -1 ↔
      2 < a * (β ^ (1 / a) - b) / β ^ (1 / a) by constructor <;> intro h <;> linarith,
      lt_div_iff₀ hy0]
  rw [← he, lt_abs]
  constructor
  · rintro (h | h)
    · linarith
    · linarith
  · intro h; right; linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (T4.10): for `a > 0`, `β > 0`, `b < β^(1/a)`,
`|Γ'(φ^ss)| < 1` iff `a (β^(1/a) − b) < 2 β^(1/a)`. -/
theorem abs_slope_lt_one_iff {β : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hb : b < β ^ (1 / a)) :
    |slopeSS a β b| < 1 ↔ a * (β ^ (1 / a) - b) < 2 * β ^ (1 / a) := by
  have hy0 : 0 < β ^ (1 / a) := Real.rpow_pos_of_pos hβ0 _
  have hs := slope_lt_one ha hβ0 hb
  rw [abs_lt, slopeSS]
  constructor
  · rintro ⟨h, -⟩
    have : a * (β ^ (1 / a) - b) / β ^ (1 / a) < 2 := by linarith
    rwa [div_lt_iff₀ hy0] at this
  · intro h
    refine ⟨?_, by rw [← slopeSS]; exact hs⟩
    have : a * (β ^ (1 / a) - b) / β ^ (1 / a) < 2 := by rwa [div_lt_iff₀ hy0]
    linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73: as `b → 0`, `Γ'(φ^ss) → 1 − a` ("if `b` is close to
zero, then `∂φ_t/∂φ_{t+1} ≈ 1 − a`"), for `β > 0`. -/
theorem tendsto_slope {β : ℝ} (hβ0 : 0 < β) :
    Tendsto (fun b => slopeSS a β b) (𝓝 0) (𝓝 (1 - a)) := by
  have hy0 : β ^ (1 / a) ≠ 0 := (Real.rpow_pos_of_pos hβ0 _).ne'
  have hc : Continuous fun b : ℝ => slopeSS a β b := by
    unfold slopeSS; fun_prop (disch := exact hy0)
  have := hc.tendsto 0
  convert this using 2
  rw [slopeSS, sub_zero, mul_div_assoc, div_self hy0, mul_one]

/-- Nosal and Rocheteau (2011), Ch 4, p. 73: for `a > 2` and `b` close to `0`, `Γ'(φ^ss) < −1`
(the steady state is a "stable" spiral). -/
theorem eventually_slope_lt_neg_one {β : ℝ} (ha : 2 < a) (hβ0 : 0 < β) :
    ∀ᶠ b in 𝓝 0, slopeSS a β b < -1 :=
  (tendsto_slope (a := a) hβ0).eventually (gt_mem_nhds (by linarith))

/-- Nosal and Rocheteau (2011), Ch 4, p. 73: for `1 < a < 2` and `b` close to `0`,
`|Γ'(φ^ss)| < 1` (the steady state is an "unstable" spiral). -/
theorem eventually_abs_slope_lt_one {β : ℝ} (ha1 : 1 < a) (ha2 : a < 2) (hβ0 : 0 < β) :
    ∀ᶠ b in 𝓝 0, |slopeSS a β b| < 1 := by
  have h := tendsto_slope (a := a) hβ0
  filter_upwards [h.eventually (gt_mem_nhds (by linarith : 1 - a < 1)),
    h.eventually (lt_mem_nhds (by linarith : -1 < 1 - a))] with b h1 h2
  exact abs_lt.mpr ⟨h2, h1⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (T4.10, "the phase line bends backwards"): for
`a > 0`, `0 < β < 1`, `M > 0`, `φ^ss > 0`, if `Γ'(φ^ss) < 0` then just above `φ^ss` the phase line
lies below `φ^ss`, so it is not monotone on `[0, ∞)`. -/
theorem not_monotoneOn {β M : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hM : 0 < M) (hneg : slopeSS a β b < 0) (hpos : 0 < phiss a β M b) :
    ¬ MonotoneOn (eq420 a β M b) (Set.Ici 0) := by
  intro hmono
  have h := hasDerivAt_iff_tendsto_slope.mp
    (hasStrictDerivAt_phiss (b := b) ha hβ0 hβ1 hM).hasDerivAt
  have h' : Tendsto (_root_.slope (eq420 a β M b) (phiss a β M b)) (𝓝[>] (phiss a β M b))
      (𝓝 (slopeSS a β b)) :=
    h.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt (Set.mem_Ioi.mp hx)))
  obtain ⟨x, hx, hs⟩ :=
    (eventually_mem_nhdsWithin.and (h'.eventually (gt_mem_nhds hneg))).exists
  rw [slope_def_field] at hs
  have hx' : phiss a β M b < x := hx
  have hle := hmono (Set.mem_Ici.mpr hpos.le) (Set.mem_Ici.mpr (hpos.le.trans hx'.le)) hx'.le
  have : 0 ≤ (eq420 a β M b x - eq420 a β M b (phiss a β M b)) / (x - phiss a β M b) :=
    div_nonneg (by linarith) (by linarith)
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 ("as `a` increases above one, the phase line bends
backward, and it becomes flatter at the steady state as `a` increases"): for `0 < b < β < 1`,
`a ↦ Γ'(φ^ss)` is strictly decreasing on `(1, ∞)`; where it is negative, `|Γ'(φ^ss)|` increases,
i.e. the plotted slope `1/Γ'(φ^ss)` in the `(φ_t, φ_{t+1})` plane flattens. -/
theorem slopeSS_strictAntiOn {β : ℝ} (hb : 0 < b) (hbβ : b < β) (hβ1 : β < 1) :
    StrictAntiOn (fun a => slopeSS a β b) (Set.Ioi 1) := by
  have hβ0 : 0 < β := hb.trans hbβ
  set g : ℝ → ℝ := fun a => 1 - a + a * b * β ^ (-a⁻¹) with hg
  have heq : Set.EqOn (fun a => slopeSS a β b) g (Set.Ioi 1) := by
    intro a (ha : 1 < a)
    have hy0 : 0 < β ^ a⁻¹ := Real.rpow_pos_of_pos hβ0 _
    simp only [hg, slopeSS]
    rw [Real.rpow_neg hβ0.le, one_div]
    field_simp
    ring
  have hderiv : ∀ a, 0 < a →
      HasDerivAt g (-1 + b * β ^ (-a⁻¹) * (1 + Real.log β / a)) a := by
    intro a ha
    have h1 : HasDerivAt (fun a : ℝ => -a⁻¹) (-(-(a ^ 2)⁻¹)) a :=
      (hasDerivAt_inv ha.ne').fun_neg
    have h2 := h1.const_rpow (a := β) hβ0
    have h3 := ((hasDerivAt_id' a).mul_const b).fun_mul h2
    have h4 := ((hasDerivAt_const a (1 : ℝ)).fun_sub (hasDerivAt_id' a)).fun_add h3
    refine h4.congr_deriv ?_
    field_simp
    ring
  have hlog : Real.log β < 0 := Real.log_neg hβ0 hβ1
  have hanti : StrictAntiOn g (Set.Ioi 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 1)
      (fun x (hx : 1 < x) => (hderiv x (by linarith)).continuousAt.continuousWithinAt)
      (fun x hx => ?_)
    rw [interior_Ioi] at hx
    have hx1 : 1 < x := hx
    rw [(hderiv x (by linarith)).deriv]
    have hE : 0 < β ^ (-x⁻¹) := Real.rpow_pos_of_pos hβ0 _
    have hy := le_rpow_one_div hx1.le hβ0 hβ1
    have hbE : b * β ^ (-x⁻¹) < 1 := by
      have key : b * β ^ (-x⁻¹) = b / β ^ (1 / x) := by
        rw [Real.rpow_neg hβ0.le, one_div, div_eq_mul_inv]
      rw [key, div_lt_one (Real.rpow_pos_of_pos hβ0 _)]
      linarith
    have ht : Real.log β / x < 0 := div_neg_of_neg_of_pos hlog (by linarith)
    have hbE0 : 0 < b * β ^ (-x⁻¹) := mul_pos hb hE
    rcases le_or_gt (1 + Real.log β / x) 0 with h | h
    · nlinarith
    · nlinarith
  exact hanti.congr heq.symm

/-- Nosal and Rocheteau (2011), Ch 4, p. 73, Fig. 4.7: with `b = r = 0.1` (`β = 10/11`), the
steady state is positive for every `a ≥ 1`. -/
theorem fig47_phiss_pos (ha : 1 ≤ a) : (0.1 : ℝ) < (10 / 11 : ℝ) ^ (1 / a) := by
  have := le_rpow_one_div ha (by norm_num : (0 : ℝ) < 10 / 11) (by norm_num)
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73, Fig. 4.7 (top right, `a = 1.5`, `b = 0.1`,
`β = 10/11`): the phase line bends backward and `|Γ'(φ^ss)| < 1`. -/
theorem fig47_a15 :
    slopeSS 1.5 (10 / 11) 0.1 < 0 ∧ |slopeSS 1.5 (10 / 11) 0.1| < 1 := by
  have hy := le_rpow_one_div (a := 1.5) (by norm_num) (by norm_num : (0 : ℝ) < 10 / 11)
    (by norm_num)
  have hy1 := rpow_one_div_lt_one (a := 1.5) (by norm_num) (by norm_num : (0 : ℝ) < 10 / 11)
    (by norm_num)
  refine ⟨(slope_neg_iff (by norm_num) (by norm_num)).mpr ?_,
    (abs_slope_lt_one_iff (by norm_num) (by norm_num) ?_).mpr ?_⟩
  · norm_num at hy ⊢; linarith
  · norm_num at hy ⊢; linarith
  · norm_num at hy hy1 ⊢; linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73, Fig. 4.7 (bottom left, `a = 2.2`, `b = 0.1`,
`β = 10/11`): the phase line bends backward and `|Γ'(φ^ss)| < 1` (locally unstable although
`a > 2`; `|Γ'| > 1` would need `β^(1/a) > a b/(a − 2) = 1.1`). -/
theorem fig47_a22 :
    slopeSS 2.2 (10 / 11) 0.1 < 0 ∧ |slopeSS 2.2 (10 / 11) 0.1| < 1 := by
  have hy := le_rpow_one_div (a := 2.2) (by norm_num) (by norm_num : (0 : ℝ) < 10 / 11)
    (by norm_num)
  have hy1 := rpow_one_div_lt_one (a := 2.2) (by norm_num) (by norm_num : (0 : ℝ) < 10 / 11)
    (by norm_num)
  refine ⟨(slope_neg_iff (by norm_num) (by norm_num)).mpr ?_,
    (abs_slope_lt_one_iff (by norm_num) (by norm_num) ?_).mpr ?_⟩
  · norm_num at hy ⊢; linarith
  · norm_num at hy ⊢; linarith
  · norm_num at hy hy1 ⊢; linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73, Fig. 4.7 (bottom right, `a = 4`, `b = 0.1`,
`β = 10/11`): the phase line bends backward and `|Γ'(φ^ss)| > 1`. -/
theorem fig47_a4 :
    slopeSS 4 (10 / 11) 0.1 < 0 ∧ 1 < |slopeSS 4 (10 / 11) 0.1| := by
  have hy := le_rpow_one_div (a := 4) (by norm_num) (by norm_num : (0 : ℝ) < 10 / 11)
    (by norm_num)
  refine ⟨(slope_neg_iff (by norm_num) (by norm_num)).mpr ?_,
    (one_lt_abs_slope_iff (by norm_num) (by norm_num) ?_).mpr ?_⟩
  · norm_num at hy ⊢; linarith
  · norm_num at hy ⊢; linarith
  · norm_num at hy ⊢; linarith

end NosalRocheteau.MoneyInEquilibrium.Example420
