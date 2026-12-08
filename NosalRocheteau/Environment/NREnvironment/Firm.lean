/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The firm reinterpretation of the DM cost

Nosal and Rocheteau (2011), Ch 1 Section 1.1, p. 18: sellers reinterpreted as firms that invest
`k` units of the general good to obtain one unit of an intermediate good, which produces the DM
good one-for-one or the CM good by `f(x)`; the opportunity cost of producing `q` in the DM is
`c(q) = f(1) − f(1 − q)`, `q ∈ [0, 1]`, and free entry is `−k + β f(1) = 0`.

The book states only `f(0) = 0`, `f'(0) = +∞`, `f'(1) = 0`. Under these alone `c` need not be
increasing, positive or convex (`counterexample_not_monotone`). With `f` strictly increasing and
strictly concave on `[0, 1]` (`FirmTech`), `c(0) = 0`, `c` is strictly increasing and strictly
convex on `[0, 1]` and `c'(0) = f'(1) = 0`, as the benchmark assumes (on `[0, 1]` only).
-/

namespace NosalRocheteau.Environment.Firm

open Filter Topology

/-- Nosal and Rocheteau (2011), p. 18: the firm's technology `f` for the CM good, with the
hypotheses needed: `f(0) = 0`, `f` strictly increasing and strictly concave on `[0, 1]`,
`f'(1) = 0` and `f'(0⁺) = +∞`. -/
structure FirmTech where
  f : ℝ → ℝ
  f_zero : f 0 = 0
  f_strictMonoOn : StrictMonoOn f (Set.Icc 0 1)
  f_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc 0 1) f
  hasDerivAt_one : HasDerivAt f 0 1
  deriv_tendsto : Tendsto (deriv f) (𝓝[>] 0) atTop

/-- Nosal and Rocheteau (2011), p. 18: the opportunity cost `c(q) = f(1) − f(1 − q)` of producing
`q` units of the DM good. -/
def firmCost (f : ℝ → ℝ) (q : ℝ) : ℝ := f 1 - f (1 - q)

/-- Nosal and Rocheteau (2011), p. 18: free entry `−k + β f(1) = 0` iff `k = β f(1)`. -/
theorem zero_profit_iff (k β f1 : ℝ) : -k + β * f1 = 0 ↔ k = β * f1 := by
  constructor <;> intro h <;> linarith

namespace FirmTech

variable (F : FirmTech)

/-- Nosal and Rocheteau (2011), p. 18: `c(0) = 0`. -/
theorem firmCost_zero : firmCost F.f 0 = 0 := by simp [firmCost]

/-- Nosal and Rocheteau (2011), p. 18 (`c' > 0`): `c` is strictly increasing on `[0, 1]`. -/
theorem firmCost_strictMonoOn : StrictMonoOn (firmCost F.f) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have := F.f_strictMonoOn (⟨by linarith [hy.2], by linarith [hy.1]⟩ : 1 - y ∈ Set.Icc (0 : ℝ) 1)
    (⟨by linarith [hx.2], by linarith [hx.1]⟩ : 1 - x ∈ Set.Icc (0 : ℝ) 1) (by linarith)
  unfold firmCost
  linarith

/-- Nosal and Rocheteau (2011), p. 18 (`c'' > 0`): `c` is strictly convex on `[0, 1]`. -/
theorem firmCost_strictConvexOn : StrictConvexOn ℝ (Set.Icc 0 1) (firmCost F.f) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hx' : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hne : 1 - x ≠ 1 - y := fun h => hxy (by linarith)
  have key := F.f_strictConcaveOn.2 hx' hy' hne ha hb hab
  simp only [smul_eq_mul] at key ⊢
  have hpt : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    rw [← sub_eq_zero]; linear_combination hab
  rw [hpt] at key
  unfold firmCost
  linear_combination key - (F.f 1) * hab

/-- Nosal and Rocheteau (2011), p. 18 (`c'(0) = f'(1) = 0`): `c` has derivative `0` at `0`. -/
theorem firmCost_hasDerivAt_zero : HasDerivAt (firmCost F.f) 0 0 := by
  have h : HasDerivAt (fun q => F.f (1 - q)) (-0) 0 := by
    have := F.hasDerivAt_one
    rw [← sub_zero (1 : ℝ)] at this
    exact HasDerivAt.comp_const_sub 1 0 this
  have := HasDerivAt.sub (hasDerivAt_const (0 : ℝ) (F.f 1)) h
  simp only [neg_zero, sub_zero] at this
  exact this

/-- Nosal and Rocheteau (2011), p. 18: `c(q) > 0` for `q ∈ (0, 1]`. -/
theorem firmCost_pos {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) : 0 < firmCost F.f q := by
  have := F.firmCost_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨hq.le, hq1⟩ hq
  rwa [F.firmCost_zero] at this

end FirmTech

/-- Nosal and Rocheteau (2011), p. 18: an instance, `f(x) = 2√x − x`, satisfying every
hypothesis of `FirmTech` (`f'(x) = 1/√x − 1`, so `f'(1) = 0` and `f'(0⁺) = ∞`). -/
noncomputable def sqrtFirm : FirmTech where
  f x := 2 * Real.sqrt x - x
  f_zero := by simp
  f_strictMonoOn := by
    intro x hx y hy hxy
    have ha := Real.sqrt_nonneg x
    have hab : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx.1 hxy
    have hb1 : Real.sqrt y ≤ 1 := Real.sqrt_le_one.mpr hy.2
    have hxx := Real.sq_sqrt hx.1
    have hyy := Real.sq_sqrt hy.1
    simp only
    nlinarith
  f_strictConcaveOn := by
    have h2 : StrictConcaveOn ℝ (Set.Ici 0) (fun x => 2 * Real.sqrt x) := by
      refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
      have := Real.strictConcaveOn_sqrt.2 hx hy hxy ha hb hab
      simp only [smul_eq_mul] at this ⊢
      linarith
    exact (h2.sub_convexOn (convexOn_id (convex_Ici 0))).subset Set.Icc_subset_Ici_self
      (convex_Icc 0 1)
  hasDerivAt_one := by
    have h := HasDerivAt.sub (HasDerivAt.const_mul 2
      (Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0))) (hasDerivAt_id' 1)
    simp only [Real.sqrt_one] at h
    convert h using 1
    norm_num
  deriv_tendsto := by
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        (fun x => (Real.sqrt x)⁻¹ - 1) x = deriv (fun x => 2 * Real.sqrt x - x) x := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have h := HasDerivAt.sub (HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt hx.ne'))
        (hasDerivAt_id' x)
      have h' : HasDerivAt (fun x => 2 * Real.sqrt x - x) (2 * (1 / (2 * Real.sqrt x)) - 1) x := h
      rw [h'.deriv]
      have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      field_simp
    refine Tendsto.congr' hev ?_
    have hsq : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := Real.continuous_sqrt.tendsto 0
        rw [Real.sqrt_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        exact Real.sqrt_pos.mpr hx
    exact (tendsto_inv_nhdsGT_zero.comp hsq).atTop_add tendsto_const_nhds

/-- Nosal and Rocheteau (2011), p. 18, the counterexample function `f(x) = √x − 9x/2 + 2x²`. -/
noncomputable def badF (x : ℝ) : ℝ := Real.sqrt x - 9 / 2 * x + 2 * x ^ 2

/-- Nosal and Rocheteau (2011), p. 18 (printed hypotheses insufficient): `f(x) = √x − 9x/2 + 2x²`
satisfies the book's stated `f(0) = 0`, `f'(1) = 0` and `f'(0⁺) = +∞`, but its cost
`c(q) = f(1) − f(1 − q)` has `c(3/4) = −1 < 0 = c(0)`: `c` is neither increasing nor
nonnegative on `[0, 1]`, so the cost assumptions fail without monotonicity and concavity of `f`. -/
theorem counterexample_not_monotone :
    badF 0 = 0 ∧ HasDerivAt badF 0 1 ∧ Tendsto (deriv badF) (𝓝[>] 0) atTop ∧
      firmCost badF (3 / 4) = -1 ∧ ¬ StrictMonoOn (firmCost badF) (Set.Icc 0 1) := by
  have hc : firmCost badF (3 / 4) = -1 := by
    unfold firmCost badF
    have h14 : Real.sqrt (1 - 3 / 4) = 1 / 2 := by
      rw [show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h14, Real.sqrt_one]
    norm_num
  refine ⟨by simp [badF], ?_, ?_, hc, ?_⟩
  · have h := HasDerivAt.add (HasDerivAt.sub (Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0))
      (HasDerivAt.const_mul (9 / 2) (hasDerivAt_id' (1 : ℝ))))
      (HasDerivAt.const_mul 2 (hasDerivAt_pow 2 (1 : ℝ)))
    simp only [Real.sqrt_one] at h
    have h' : HasDerivAt badF (1 / (2 * 1) - 9 / 2 * 1 + 2 * (↑2 * 1 ^ (2 - 1))) 1 := h
    convert h' using 1
    norm_num
  · have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        (fun x => (2 * Real.sqrt x)⁻¹ + (4 * x - 9 / 2)) x = deriv badF x := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have h := HasDerivAt.add (HasDerivAt.sub (Real.hasDerivAt_sqrt hx.ne')
        (HasDerivAt.const_mul (9 / 2) (hasDerivAt_id' x)))
        (HasDerivAt.const_mul 2 (hasDerivAt_pow 2 x))
      have h' : HasDerivAt badF (1 / (2 * Real.sqrt x) - 9 / 2 * 1 + 2 * (↑2 * x ^ (2 - 1))) x :=
        h
      rw [h'.deriv]
      push_cast
      ring
    refine Tendsto.congr' hev ?_
    have hsq : Tendsto (fun x => 2 * Real.sqrt x) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (Real.continuous_sqrt.tendsto 0).const_mul 2
        rw [Real.sqrt_zero, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        exact (mul_pos two_pos (Real.sqrt_pos.mpr hx) : _)
    have hlin : Tendsto (fun x : ℝ => 4 * x - 9 / 2) (𝓝[>] 0) (𝓝 (4 * 0 - 9 / 2)) :=
      (((continuous_const.mul continuous_id).sub continuous_const).tendsto 0).mono_left
        nhdsWithin_le_nhds
    exact (tendsto_inv_nhdsGT_zero.comp hsq).atTop_add hlin
  · intro hmono
    have h := hmono ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (0 : ℝ) < 3 / 4)
    rw [hc] at h
    simp [firmCost] at h
    linarith

end NosalRocheteau.Environment.Firm
