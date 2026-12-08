/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.Example420
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Local stability of the backward map `φ_t = Γ(φ_{t+1})`

Nosal and Rocheteau (2011), Chapter 4, Section 4.1.2, p. 73, eq. (4.21) and Fig. 4.6 (T4.11);
part of the difference-equation toolkit C6 (`PhaseLine.IsPath`).

Let `Γ(x^ss) = x^ss` and let `Γ` have derivative `D` at `x^ss`.
* **`|D| > 1`: a continuum of equilibria converging to `x^ss`.** With a strict derivative,
  `Γ` has a local inverse `g` (`HasStrictDerivAt.localInverse`) with `|g'(x^ss)| = 1/|D| < 1`, so
  `g` is a contraction towards `x^ss` near it; for every `φ_0` within `δ` of `x^ss` the forward
  orbit `φ_{t+1} = g(φ_t)` solves `φ_t = Γ(φ_{t+1})`, stays within `δ` and converges to `x^ss`
  geometrically (`exists_path_tendsto`).
* **`|D| < 1`: paths leave.** There is `δ > 0` such that every path with `φ_0 ≠ x^ss` leaves the
  `δ`-neighbourhood of `x^ss` (`exists_leave`): `|φ_0 − x^ss| ≤ k^t |φ_t − x^ss|` with `k < 1`.
* **`D < 0`: fluctuations.** Near `x^ss`, `Γ(x) − x^ss` and `x − x^ss` have opposite signs
  (`eventually_sign_flip`), so a path near `x^ss` with `φ_0 ≠ x^ss` alternates around `x^ss`
  (`oscillates`): "along any one of these equilibrium paths the value of money fluctuates".

**Printed error (p. 73).** The solution of the linearised equation
`φ_{t+1} − φ^ss = (φ_t − φ^ss)/Γ'(φ^ss)` is printed
`φ_{t+1} = φ^ss + (1/Γ'(φ^ss))^t (φ_0 − φ^ss)`; it is
`φ_t = φ^ss + (1/Γ'(φ^ss))^t (φ_0 − φ^ss)` (`linear_path_eq`); the printed formula fails at
`t = 0` for `Γ(x) = 2x` (`printed_linear_solution_false`). The stability conclusions are
unaffected.

**Example (4.20)** (`σ = 1`, `c = q`, `a > 1`): if `a (β^(1/a) − b) > 2 β^(1/a)`, every `φ_0`
near `φ^ss` starts an equilibrium that converges to `φ^ss` while fluctuating around it
(`eq420_stable`), e.g. in Fig. 4.7 with `a = 4`, `b = r = 0.1` (`fig47_a4_stable`); if
`a (β^(1/a) − b) < 2 β^(1/a)`, all paths starting near but not at `φ^ss` leave a neighbourhood
of it (`eq420_unstable`), e.g. `a = 2.2` and `a = 1.5` in Fig. 4.7 (`fig47_a22_unstable`,
`fig47_a15_unstable`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.LocalStability

open Filter Topology NosalRocheteau.MoneyInEquilibrium.PhaseLine
open NosalRocheteau.MoneyInEquilibrium.Example420

variable {Γ : ℝ → ℝ} {D xss : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, (4.21), p. 73: the first-order Taylor approximation, as a
little-o bound: `|Γ(y) − Γ(x) − D (y − x)| ≤ ε |y − x|` for `y` near `x`. -/
theorem eventually_taylor (hD : HasDerivAt Γ D xss) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 xss, |Γ y - Γ xss - D * (y - xss)| ≤ ε * |y - xss| := by
  filter_upwards [hD.isLittleO.def hε] with y hy
  simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using hy

/-- Nosal and Rocheteau (2011), Ch 4, (4.21), p. 73: if `Γ(x^ss) = x^ss` and `|Γ'(x^ss)| < k`,
then `|Γ(y) − x^ss| ≤ k |y − x^ss|` near `x^ss`. -/
theorem eventually_abs_le (hD : HasDerivAt Γ D xss) (hss : Γ xss = xss) {k : ℝ} (hk : |D| < k) :
    ∀ᶠ y in 𝓝 xss, |Γ y - xss| ≤ k * |y - xss| := by
  filter_upwards [eventually_taylor hD (sub_pos.mpr hk)] with y hy
  rw [hss] at hy
  have h1 : |D * (y - xss)| = |D| * |y - xss| := abs_mul _ _
  calc |Γ y - xss| = |(Γ y - xss - D * (y - xss)) + D * (y - xss)| := by ring_nf
    _ ≤ |Γ y - xss - D * (y - xss)| + |D * (y - xss)| := abs_add_le _ _
    _ ≤ (k - |D|) * |y - xss| + |D| * |y - xss| := by rw [h1]; linarith
    _ = k * |y - xss| := by ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 and Fig. 4.6 (T4.11): if `Γ(x^ss) = x^ss` and `Γ`
has a strict derivative `D` with `|D| > 1` at `x^ss`, there is `δ > 0` such that every `φ_0`
within `δ` of `x^ss` starts a path of `φ_t = Γ(φ_{t+1})` that never gets farther from `x^ss`
than `φ_0` and converges to it: a continuum of equilibria converging to the steady state. -/
theorem exists_path_tendsto (hD : HasStrictDerivAt Γ D xss) (hss : Γ xss = xss) (h1 : 1 < |D|) :
    ∃ δ > 0, ∀ y, |y - xss| < δ → ∃ φ : ℕ → ℝ, φ 0 = y ∧ IsPath Γ φ ∧
      (∀ t, |φ t - xss| ≤ |y - xss|) ∧ Tendsto φ atTop (𝓝 xss) := by
  have hD0 : D ≠ 0 := by rintro rfl; simp at h1; linarith
  set g := hD.localInverse Γ D xss hD0 with hgdef
  have hg : HasStrictDerivAt g D⁻¹ xss := by
    have := hD.to_localInverse hD0
    rwa [hss] at this
  have hright : ∀ᶠ y in 𝓝 xss, Γ (g y) = y := by
    have := hD.eventually_right_inverse hD0
    rwa [hss] at this
  have hgss : g xss = xss := by
    have := (hD.eventually_left_inverse hD0).self_of_nhds
    rwa [hss] at this
  have hDinv : |D⁻¹| < 1 := by
    rw [abs_inv]; exact inv_lt_one_of_one_lt₀ h1
  set k := (|D⁻¹| + 1) / 2 with hk
  have hk1 : k < 1 := by rw [hk]; linarith
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hkD : |D⁻¹| < k := by rw [hk]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hright.and (eventually_abs_le hg.hasDerivAt hgss hkD))
  refine ⟨δ, hδ, fun y hy => ?_⟩
  set φ : ℕ → ℝ := fun n => g^[n] y with hφ
  have hbound : ∀ n, |φ n - xss| ≤ k ^ n * |y - xss| := by
    intro n
    induction n with
    | zero => simp [hφ]
    | succ n ih =>
      have hin : |φ n - xss| < δ := by
        have : k ^ n * |y - xss| ≤ |y - xss| :=
          mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hk0 hk1.le)
        linarith
      have hstep := (hball (by rwa [Real.dist_eq])).2
      have heq : φ (n + 1) = g (φ n) := by
        simp only [hφ]; rw [Function.iterate_succ_apply']
      rw [heq]
      calc |g (φ n) - xss| ≤ k * |φ n - xss| := hstep
        _ ≤ k * (k ^ n * |y - xss|) := mul_le_mul_of_nonneg_left ih hk0
        _ = k ^ (n + 1) * |y - xss| := by ring
  have hle : ∀ n, |φ n - xss| ≤ |y - xss| := fun n =>
    (hbound n).trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hk0 hk1.le))
  refine ⟨φ, rfl, fun t => ?_, hle, ?_⟩
  · have heq : φ (t + 1) = g (φ t) := by
      simp only [hφ]; rw [Function.iterate_succ_apply']
    rw [heq, (hball (by rw [Real.dist_eq]; exact (hle t).trans_lt hy)).1]
  · have hpow : Tendsto (fun n : ℕ => k ^ n * |y - xss|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const |y - xss|
    have h0 : Tendsto (fun n => φ n - xss) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hbound n) hpow
    simpa using h0.add_const xss

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (T4.11): if `Γ(x^ss) = x^ss` and `Γ` has a
derivative `D` with `|D| < 1` at `x^ss`, there is `δ > 0` such that every path of
`φ_t = Γ(φ_{t+1})` with `φ_0 ≠ x^ss` leaves the `δ`-neighbourhood of `x^ss`. -/
theorem exists_leave (hD : HasDerivAt Γ D xss) (hss : Γ xss = xss) (h1 : |D| < 1) :
    ∃ δ > 0, ∀ φ : ℕ → ℝ, IsPath Γ φ → φ 0 ≠ xss → ∃ t, δ ≤ |φ t - xss| := by
  set k := (|D| + 1) / 2 with hk
  have hk1 : k < 1 := by rw [hk]; linarith
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hkD : |D| < k := by rw [hk]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_abs_le hD hss hkD)
  refine ⟨δ, hδ, fun φ hp hφ0 => ?_⟩
  by_contra hcon
  push Not at hcon
  have hgrow : ∀ n, |φ 0 - xss| ≤ k ^ n * |φ n - xss| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : |φ n - xss| ≤ k * |φ (n + 1) - xss| := by
        rw [hp n]; exact hball (by rw [Real.dist_eq]; exact hcon (n + 1))
      calc |φ 0 - xss| ≤ k ^ n * |φ n - xss| := ih
        _ ≤ k ^ n * (k * |φ (n + 1) - xss|) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg hk0 n)
        _ = k ^ (n + 1) * |φ (n + 1) - xss| := by ring
  have hpos : 0 < |φ 0 - xss| := abs_pos.mpr (sub_ne_zero.mpr hφ0)
  have hpow : Tendsto (fun n : ℕ => k ^ n * δ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const δ
  obtain ⟨n, hn⟩ := (hpow.eventually (gt_mem_nhds hpos)).exists
  have := hgrow n
  have := mul_le_mul_of_nonneg_left (hcon n).le (pow_nonneg hk0 n)
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (T4.11): if `Γ(x^ss) = x^ss` and `Γ'(x^ss) = D < 0`,
then near `x^ss`, `Γ(x) − x^ss` and `x − x^ss` have opposite signs. -/
theorem eventually_sign_flip (hD : HasDerivAt Γ D xss) (hss : Γ xss = xss) (hneg : D < 0) :
    ∃ δ > 0, ∀ x, |x - xss| < δ → x ≠ xss → (Γ x - xss) * (x - xss) < 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_taylor hD (by linarith : 0 < -D / 2))
  refine ⟨δ, hδ, fun x hx hne => ?_⟩
  have h := hball (by rw [Real.dist_eq]; exact hx)
  rw [hss] at h
  have hsq : 0 < (x - xss) ^ 2 := by positivity
  have habs : |(Γ x - xss - D * (x - xss)) * (x - xss)| ≤ -D / 2 * (x - xss) ^ 2 := by
    rw [abs_mul, show (x - xss) ^ 2 = |x - xss| * |x - xss| by rw [← sq_abs, sq]]
    have := mul_le_mul_of_nonneg_right h (abs_nonneg (x - xss))
    linarith
  have := (abs_le.mp habs).2
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (T4.11): a path whose next value equals the steady
state was already at the steady state; hence a path with `φ_0 ≠ x^ss` never reaches it. -/
theorem ne_xss_of_ne {φ : ℕ → ℝ} (hss : Γ xss = xss) (hp : IsPath Γ φ) (hφ0 : φ 0 ≠ xss)
    (t : ℕ) : φ t ≠ xss := by
  induction t with
  | zero => exact hφ0
  | succ n ih =>
    intro h
    exact ih (by rw [hp n, h, hss])

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (T4.11): if `Γ'(x^ss) < 0`, a path that stays close
to `x^ss` with `φ_0 ≠ x^ss` alternates around `x^ss`: the value of money fluctuates. -/
theorem oscillates (hD : HasDerivAt Γ D xss) (hss : Γ xss = xss) (hneg : D < 0) :
    ∃ δ > 0, ∀ φ : ℕ → ℝ, IsPath Γ φ → φ 0 ≠ xss → (∀ t, |φ t - xss| < δ) →
      ∀ t, (φ t - xss) * (φ (t + 1) - xss) < 0 := by
  obtain ⟨δ, hδ, h⟩ := eventually_sign_flip hD hss hneg
  refine ⟨δ, hδ, fun φ hp hφ0 hin t => ?_⟩
  have := h (φ (t + 1)) (hin (t + 1)) (ne_xss_of_ne hss hp hφ0 (t + 1))
  rwa [← hp t] at this

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (corrected solution of the linearised equation):
if `Γ(x) = x^ss + D (x − x^ss)` with `D ≠ 0`, every path satisfies
`φ_t = x^ss + (1/D)^t (φ_0 − x^ss)`. -/
theorem linear_path_eq {φ : ℕ → ℝ} (hD : D ≠ 0)
    (hp : IsPath (fun x => xss + D * (x - xss)) φ) (t : ℕ) :
    φ t = xss + (1 / D) ^ t * (φ 0 - xss) := by
  induction t with
  | zero => simp
  | succ n ih =>
    have h := hp n
    simp only at h
    have : φ (n + 1) - xss = (φ n - xss) / D := by
      field_simp; linarith
    rw [pow_succ]
    calc φ (n + 1) = xss + (φ n - xss) / D := by linarith
      _ = xss + (1 / D) ^ n * (1 / D) * (φ 0 - xss) := by rw [ih]; field_simp; ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (printed error): the printed solution
`φ_{t+1} = φ^ss + (1/Γ'(φ^ss))^t (φ_0 − φ^ss)` of the linearised equation is false: for
`Γ(x) = 2x` (`φ^ss = 0`, `Γ' = 2`) the path `φ_t = (1/2)^t` has `φ_1 = 1/2`, while the printed
formula gives `φ_1 = (1/2)^0 φ_0 = 1`. -/
theorem printed_linear_solution_false :
    IsPath (fun x => 0 + 2 * (x - 0)) (fun t => (1 / 2 : ℝ) ^ t) ∧
      ¬ ∀ t : ℕ, (1 / 2 : ℝ) ^ (t + 1) = 0 + (1 / 2) ^ t * ((1 / 2 : ℝ) ^ 0 - 0) := by
  refine ⟨fun t => by simp only; rw [pow_succ]; ring, fun h => ?_⟩
  have := h 0
  norm_num at this

variable {a b β M : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 and Fig. 4.6 (T4.11 for (4.20)): for `a > 1`,
`0 < β < 1`, `M > 0`, `0 < b < β^(1/a)` and `a (β^(1/a) − b) > 2 β^(1/a)`, there is `δ > 0`
such that every `φ_0` within `δ` of `φ^ss` starts an equilibrium (a nonnegative solution of
(4.20)) that converges to `φ^ss` and fluctuates around it when `φ_0 ≠ φ^ss`. -/
theorem eq420_stable (ha : 1 < a) (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M)
    (hb : b < β ^ (1 / a)) (h2 : 2 * β ^ (1 / a) < a * (β ^ (1 / a) - b)) :
    ∃ δ > 0, ∀ y, |y - phiss a β M b| < δ → ∃ φ : ℕ → ℝ, φ 0 = y ∧ (∀ t, 0 ≤ φ t) ∧
      IsPath (eq420 a β M b) φ ∧ Tendsto φ atTop (𝓝 (phiss a β M b)) ∧
      (y ≠ phiss a β M b →
        ∀ t, (φ t - phiss a β M b) * (φ (t + 1) - phiss a β M b) < 0) := by
  have ha0 : 0 < a := by linarith
  have hD := hasStrictDerivAt_phiss (b := b) ha0 hβ0 hβ1 hM
  have hss := eq420_phiss (b := b) ha0 hβ0 hβ1 hM
  have hpos : 0 < phiss a β M b := (phiss_pos_iff hM).mpr hb
  have habs := (one_lt_abs_slope_iff ha0 hβ0 hb).mpr h2
  have hneg : slopeSS a β b < 0 := by
    have := slope_lt_one ha0 hβ0 hb
    rcases lt_abs.mp habs with h | h <;> linarith
  obtain ⟨δ1, hδ1, hpath⟩ := exists_path_tendsto hD hss habs
  obtain ⟨δ2, hδ2, hosc⟩ := oscillates hD.hasDerivAt hss hneg
  refine ⟨min δ1 (min δ2 (phiss a β M b)), lt_min hδ1 (lt_min hδ2 hpos), fun y hy => ?_⟩
  have hy1 : |y - phiss a β M b| < δ1 := hy.trans_le (min_le_left _ _)
  obtain ⟨φ, h0, hp, hin, htend⟩ := hpath y hy1
  have hle : ∀ t, |φ t - phiss a β M b| < min δ1 (min δ2 (phiss a β M b)) :=
    fun t => (hin t).trans_lt hy
  refine ⟨φ, h0, fun t => ?_, hp, htend, fun hne => ?_⟩
  · have := (abs_lt.mp ((hle t).trans_le ((min_le_right _ _).trans (min_le_right _ _)))).1
    linarith
  · exact hosc φ hp (by rw [h0]; exact hne)
      (fun t => (hle t).trans_le ((min_le_right _ _).trans (min_le_left _ _)))

/-- Nosal and Rocheteau (2011), Ch 4, p. 73 (T4.11 for (4.20)): for `a > 0`, `0 < β < 1`,
`M > 0`, `b < β^(1/a)` and `a (β^(1/a) − b) < 2 β^(1/a)`, there is `δ > 0` such that every
solution of (4.20) with `φ_0 ≠ φ^ss` leaves the `δ`-neighbourhood of `φ^ss`. -/
theorem eq420_unstable (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M)
    (hb : b < β ^ (1 / a)) (h2 : a * (β ^ (1 / a) - b) < 2 * β ^ (1 / a)) :
    ∃ δ > 0, ∀ φ : ℕ → ℝ, IsPath (eq420 a β M b) φ → φ 0 ≠ phiss a β M b →
      ∃ t, δ ≤ |φ t - phiss a β M b| :=
  exists_leave (hasStrictDerivAt_phiss ha hβ0 hβ1 hM).hasDerivAt (eq420_phiss ha hβ0 hβ1 hM)
    ((abs_slope_lt_one_iff ha hβ0 hb).mpr h2)

/-- Nosal and Rocheteau (2011), Ch 4, p. 73, Fig. 4.7 (bottom right, `a = 4`, `b = r = 0.1`,
`β = 10/11`, `M = 1`): a continuum of equilibria converges to `φ^ss`, fluctuating around it. -/
theorem fig47_a4_stable :
    ∃ δ > 0, ∀ y, |y - phiss 4 (10 / 11) 1 0.1| < δ → ∃ φ : ℕ → ℝ, φ 0 = y ∧ (∀ t, 0 ≤ φ t) ∧
      IsPath (eq420 4 (10 / 11) 1 0.1) φ ∧ Tendsto φ atTop (𝓝 (phiss 4 (10 / 11) 1 0.1)) ∧
      (y ≠ phiss 4 (10 / 11) 1 0.1 →
        ∀ t, (φ t - phiss 4 (10 / 11) 1 0.1) * (φ (t + 1) - phiss 4 (10 / 11) 1 0.1) < 0) := by
  have hpos := fig47_phiss_pos (a := 4) (by norm_num)
  have habs := fig47_a4.2
  refine eq420_stable (by norm_num) (by norm_num) (by norm_num) one_pos hpos
    ((one_lt_abs_slope_iff (by norm_num) (by norm_num) hpos).mp habs)

/-- Nosal and Rocheteau (2011), Ch 4, p. 73, Fig. 4.7 (bottom left, `a = 2.2`, `b = r = 0.1`,
`β = 10/11`, `M = 1`): every path starting near but not at `φ^ss` leaves a neighbourhood of it. -/
theorem fig47_a22_unstable :
    ∃ δ > 0, ∀ φ : ℕ → ℝ, IsPath (eq420 2.2 (10 / 11) 1 0.1) φ →
      φ 0 ≠ phiss 2.2 (10 / 11) 1 0.1 → ∃ t, δ ≤ |φ t - phiss 2.2 (10 / 11) 1 0.1| := by
  have hpos := fig47_phiss_pos (a := 2.2) (by norm_num)
  exact eq420_unstable (by norm_num) (by norm_num) (by norm_num) one_pos hpos
    ((abs_slope_lt_one_iff (by norm_num) (by norm_num) hpos).mp fig47_a22.2)

/-- Nosal and Rocheteau (2011), Ch 4, p. 73, Fig. 4.7 (top right, `a = 1.5`, `b = r = 0.1`,
`β = 10/11`, `M = 1`): every path starting near but not at `φ^ss` leaves a neighbourhood of it. -/
theorem fig47_a15_unstable :
    ∃ δ > 0, ∀ φ : ℕ → ℝ, IsPath (eq420 1.5 (10 / 11) 1 0.1) φ →
      φ 0 ≠ phiss 1.5 (10 / 11) 1 0.1 → ∃ t, δ ≤ |φ t - phiss 1.5 (10 / 11) 1 0.1| := by
  have hpos := fig47_phiss_pos (a := 1.5) (by norm_num)
  exact eq420_unstable (by norm_num) (by norm_num) (by norm_num) one_pos hpos
    ((abs_slope_lt_one_iff (by norm_num) (by norm_num) hpos).mp fig47_a15.2)

end NosalRocheteau.MoneyInEquilibrium.LocalStability
