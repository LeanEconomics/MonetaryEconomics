/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NREnvironment.Prefs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The book's functional forms as instances of the preferences

Nosal and Rocheteau (2011), Ch 1 p. 16 (the example DM utility) and the functional forms used
throughout the book (`u(q) = 2√q`, `c(q) = q` in Ch 9; `u(q) = q^(1−a)/(1−a)`,
`c(q) = q^(1+b)/(1+b)` in Ch 4, 6, 10–11). Each is a proved instance of `DMPrefs` (non-vacuity),
of the `DMPrefs.Smooth` mixin and, when `b > 0`, of the `DMPrefs.BookCost` mixin; the efficient
quantities are computed (`q* = 1` in both families, `q̄ = 4` for `2√q` and `q`).

Printed error (p. 16): the example `u(q) = (q + b)^(1−a) − b^(1−a)` lacks the factor `1/(1 − a)`:
for `a = 2`, `b = 1` it is decreasing (`printed_not_strictMono`). With the factor
(`correctedU`) it is increasing, but for `b > 0` its slope at `0` is finite, contradicting the
book's own `u'(0) = +∞` (`corrected_not_inada_a2`, `corrected_not_inada_half`); with `b = 0` and
`a ∈ (0, 1)` it is the power utility of `powerPrefs`. Also `c(q) = q` violates the book's `c'' > 0`
and `c'(0) = 0` (`sqrtLinear_not_slope_zero`), which is why those two are a separate mixin.
-/

namespace NosalRocheteau.Environment.Examples

open Filter Topology NosalRocheteau.Environment.Prefs

/-- Nosal and Rocheteau (2011), p. 16 (scaling of functional forms): a positive multiple of a
strictly concave function is strictly concave. -/
theorem strictConcaveOn_const_mul {s : Set ℝ} {f : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hf : StrictConcaveOn ℝ s f) : StrictConcaveOn ℝ s (fun x => k * f x) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have := hf.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at this ⊢
  nlinarith

/-- Nosal and Rocheteau (2011), p. 16 (scaling of functional forms): a positive multiple of a
convex function is convex. -/
theorem convexOn_const_mul {s : Set ℝ} {f : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hf : ConvexOn ℝ s f) : ConvexOn ℝ s (fun x => k * f x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  have := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at this ⊢
  nlinarith

/-- Nosal and Rocheteau (2011), p. 16 (scaling of functional forms): a positive multiple of a
strictly convex function is strictly convex. -/
theorem strictConvexOn_const_mul {s : Set ℝ} {f : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hf : StrictConvexOn ℝ s f) : StrictConvexOn ℝ s (fun x => k * f x) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have := hf.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at this ⊢
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 9 and passim: `√q → 0⁺` as `q → 0⁺`. -/
theorem tendsto_sqrt_nhdsGT : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact Real.sqrt_pos.mpr hx

/-- Nosal and Rocheteau (2011), Ch 9 (and Ch 4–11 examples): `u(q) = 2√q`, `c(q) = q` satisfy
assumption (A) of p. 16 in the form of `DMPrefs`. -/
noncomputable def sqrtLinear : DMPrefs where
  u q := 2 * Real.sqrt q
  c q := q
  u_zero := by simp
  c_zero := rfl
  u_strictMonoOn := by
    intro x (hx : 0 ≤ x) y _ hxy
    have := Real.sqrt_lt_sqrt hx hxy
    simp only
    linarith
  u_strictConcaveOn := strictConcaveOn_const_mul two_pos Real.strictConcaveOn_sqrt
  c_strictMonoOn := fun _ _ _ _ h => h
  c_convexOn := convexOn_id (convex_Ici 0)
  u_continuousOn := (continuous_const.mul Real.continuous_sqrt).continuousOn
  c_continuousOn := continuousOn_id
  u_inada := by
    have h := (tendsto_inv_nhdsGT_zero.comp tendsto_sqrt_nhdsGT).const_mul_atTop two_pos
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    have hs := Real.sqrt_pos.mpr hq
    have hqq := Real.mul_self_sqrt hq.le
    simp only [Function.comp_apply]
    field_simp
    linarith
  exists_crossing := ⟨4, by norm_num, by
    change (4 : ℝ) = 2 * Real.sqrt 4
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num⟩

/-- Nosal and Rocheteau (2011), Ch 9: with `u = 2√q` and `c = q`, `q* = 1`. -/
theorem sqrtLinear_qstar : sqrtLinear.qstar = 1 := by
  refine (sqrtLinear.qstar_unique zero_le_one (fun q (hq : 0 ≤ q) => ?_)).symm
  change 2 * Real.sqrt q - q ≤ 2 * Real.sqrt 1 - 1
  rw [Real.sqrt_one]
  have hqq := Real.sq_sqrt hq
  nlinarith [sq_nonneg (Real.sqrt q - 1)]

/-- Nosal and Rocheteau (2011), p. 16: with `u = 2√q` and `c = q`, `q̄ = 4`. -/
theorem sqrtLinear_qbar : sqrtLinear.qbar = 4 := by
  refine (sqrtLinear.qbar_unique (by norm_num) ?_).symm
  change (4 : ℝ) = 2 * Real.sqrt 4
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Nosal and Rocheteau (2011), p. 16–17: `u = 2√q`, `c = q` satisfy the `DMPrefs.Smooth` mixin
(`u'(q) = 1/√q → ∞`). -/
theorem sqrtLinear_smooth : sqrtLinear.Smooth where
  u_differentiableAt q hq :=
    (HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt hq.ne')).differentiableAt
  c_differentiableAt _ _ := differentiableAt_id
  deriv_u_tendsto := by
    have h := tendsto_inv_nhdsGT_zero.comp tendsto_sqrt_nhdsGT
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    have hd := HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt hq.ne')
    have hd' : HasDerivAt sqrtLinear.u (2 * (1 / (2 * Real.sqrt q))) q := hd
    rw [hd'.deriv]
    have hs := (Real.sqrt_pos.mpr hq).ne'
    simp only [Function.comp_apply]
    field_simp

/-- Nosal and Rocheteau (2011), p. 16: `c(q) = q` violates the book's `c'(0) = 0` (and `c'' > 0`):
its secant slope `c(q)/q` does not tend to `0`, so `c = q` is not a `DMPrefs.BookCost` instance. -/
theorem sqrtLinear_not_slope_zero :
    ¬ Tendsto (fun q => sqrtLinear.c q / q) (𝓝[>] 0) (𝓝 0) := by
  intro h
  have h1 : Tendsto (fun q => sqrtLinear.c q / q) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    change 1 = q / q
    rw [div_self hq.ne']
  have := tendsto_nhds_unique h1 h
  norm_num at this

/-- Nosal and Rocheteau (2011), Ch 4, 6, 10–11: `u(q) = q^(1−a)/(1−a)` with `a ∈ (0, 1)` and
`c(q) = q^(1+b)/(1+b)` with `b ≥ 0` satisfy assumption (A) as `DMPrefs`
(`b = 0` gives `c(q) = q`). -/
noncomputable def powerPrefs (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b) : DMPrefs where
  u q := (1 - a)⁻¹ * q ^ (1 - a)
  c q := (1 + b)⁻¹ * q ^ (1 + b)
  u_zero := by simp [Real.zero_rpow (by linarith : (1 - a) ≠ 0)]
  c_zero := by simp [Real.zero_rpow (by linarith : (1 + b) ≠ 0)]
  u_strictMonoOn := by
    intro x (hx : 0 ≤ x) y _ hxy
    have := Real.rpow_lt_rpow hx hxy (by linarith : (0 : ℝ) < 1 - a)
    have hk : 0 < (1 - a)⁻¹ := inv_pos.mpr (by linarith)
    exact mul_lt_mul_of_pos_left this hk
  u_strictConcaveOn := strictConcaveOn_const_mul (inv_pos.mpr (by linarith))
    (Real.strictConcaveOn_rpow (by linarith) (by linarith))
  c_strictMonoOn := by
    intro x (hx : 0 ≤ x) y _ hxy
    have := Real.rpow_lt_rpow hx hxy (by linarith : (0 : ℝ) < 1 + b)
    have hk : 0 < (1 + b)⁻¹ := inv_pos.mpr (by linarith)
    exact mul_lt_mul_of_pos_left this hk
  c_convexOn := convexOn_const_mul (inv_pos.mpr (by linarith)) (convexOn_rpow (by linarith))
  u_continuousOn :=
    (continuous_const.mul (Real.continuous_rpow_const (by linarith))).continuousOn
  c_continuousOn :=
    (continuous_const.mul (Real.continuous_rpow_const (by linarith))).continuousOn
  u_inada := by
    have h := (tendsto_rpow_neg_nhdsGT_zero (by linarith : -a < 0)).const_mul_atTop
      (inv_pos.mpr (by linarith : (0 : ℝ) < 1 - a))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    have := Real.rpow_sub_one hq.ne' (1 - a)
    rw [show (1 - a) - 1 = -a by ring] at this
    rw [this, mul_div_assoc]
  exists_crossing := by
    have hab : 0 < a + b := by linarith
    have hr : 0 < (1 + b) / (1 - a) := div_pos (by linarith) (by linarith)
    set qb := ((1 + b) / (1 - a)) ^ (a + b)⁻¹ with hqb
    have hqb0 : 0 < qb := Real.rpow_pos_of_pos hr _
    refine ⟨qb, hqb0, ?_⟩
    have hpow : qb ^ (a + b) = (1 + b) / (1 - a) := Real.rpow_inv_rpow hr.le hab.ne'
    have hsplit : qb ^ (1 + b) = qb ^ (1 - a) * qb ^ (a + b) := by
      rw [← Real.rpow_add hqb0]; ring_nf
    change (1 + b)⁻¹ * qb ^ (1 + b) = (1 - a)⁻¹ * qb ^ (1 - a)
    rw [hsplit, hpow]
    have h1 : (1 : ℝ) - a ≠ 0 := by linarith
    have h2 : (1 : ℝ) + b ≠ 0 := by linarith
    field_simp

/-- Nosal and Rocheteau (2011), Ch 4 (power utility): `u(q) = q^(1−a)/(1−a)` has derivative
`q^(−a)` at every `q > 0`. -/
theorem powerPrefs_hasDerivAt_u {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b) {q : ℝ}
    (hq : 0 < q) : HasDerivAt (powerPrefs a b ha0 ha1 hb).u (q ^ (-a)) q := by
  have h := HasDerivAt.const_mul (1 - a)⁻¹
    (Real.hasDerivAt_rpow_const (p := 1 - a) (Or.inl hq.ne'))
  have h1 : (1 : ℝ) - a ≠ 0 := by linarith
  have h' : HasDerivAt (powerPrefs a b ha0 ha1 hb).u
      ((1 - a)⁻¹ * ((1 - a) * q ^ (1 - a - 1))) q := h
  convert h' using 1
  rw [show (1 - a) - 1 = -a by ring]
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4 (power cost): `c(q) = q^(1+b)/(1+b)` has derivative `q^b`
at every `q > 0`. -/
theorem powerPrefs_hasDerivAt_c {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b) {q : ℝ}
    (hq : 0 < q) : HasDerivAt (powerPrefs a b ha0 ha1 hb).c (q ^ b) q := by
  have h := HasDerivAt.const_mul (1 + b)⁻¹
    (Real.hasDerivAt_rpow_const (p := 1 + b) (Or.inl hq.ne'))
  have h1 : (1 : ℝ) + b ≠ 0 := by linarith
  have h' : HasDerivAt (powerPrefs a b ha0 ha1 hb).c
      ((1 + b)⁻¹ * ((1 + b) * q ^ (1 + b - 1))) q := h
  convert h' using 1
  rw [show (1 + b) - 1 = b by ring]
  field_simp

/-- Nosal and Rocheteau (2011), p. 16–17: the power family satisfies the `DMPrefs.Smooth` mixin
(`u'(q) = q^(−a) → ∞`). -/
theorem powerPrefs_smooth (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b) :
    (powerPrefs a b ha0 ha1 hb).Smooth where
  u_differentiableAt _ hq := (powerPrefs_hasDerivAt_u ha0 ha1 hb hq).differentiableAt
  c_differentiableAt _ hq := (powerPrefs_hasDerivAt_c ha0 ha1 hb hq).differentiableAt
  deriv_u_tendsto := by
    refine (tendsto_rpow_neg_nhdsGT_zero (by linarith : -a < 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    exact (powerPrefs_hasDerivAt_u ha0 ha1 hb hq).deriv.symm

/-- Nosal and Rocheteau (2011), p. 17: for the power family, `u'(1) = c'(1) = 1`, so `q* = 1`. -/
theorem powerPrefs_qstar {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b) :
    (powerPrefs a b ha0 ha1 hb).qstar = 1 := by
  refine (((powerPrefs_smooth a b ha0 ha1 hb).deriv_eq_iff one_pos).mp ?_).symm
  rw [(powerPrefs_hasDerivAt_u ha0 ha1 hb one_pos).deriv,
    (powerPrefs_hasDerivAt_c ha0 ha1 hb one_pos).deriv, Real.one_rpow, Real.one_rpow]

/-- Nosal and Rocheteau (2011), p. 16: for `b > 0` the power cost satisfies the book's `c'' > 0`
and `c'(0) = 0` (the `DMPrefs.BookCost` mixin). -/
theorem powerPrefs_bookCost (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) :
    (powerPrefs a b ha0 ha1 hb.le).BookCost where
  c_strictConvexOn := strictConvexOn_const_mul (inv_pos.mpr (by linarith))
    (strictConvexOn_rpow (by linarith))
  c_slope_tendsto := by
    have hc : Tendsto (fun q : ℝ => (1 + b)⁻¹ * q ^ b) (𝓝 0) (𝓝 ((1 + b)⁻¹ * 0 ^ b)) :=
      ((continuous_const.mul (Real.continuous_rpow_const hb.le)).tendsto 0)
    rw [Real.zero_rpow hb.ne', mul_zero] at hc
    refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    have := Real.rpow_sub_one hq.ne' (1 + b)
    rw [show (1 + b) - 1 = b by ring] at this
    change (1 + b)⁻¹ * q ^ b = (1 + b)⁻¹ * q ^ (1 + b) / q
    rw [this, mul_div_assoc]

/-- Nosal and Rocheteau (2011), p. 16: a CM utility instance, `v(x) = 2√x` with `x* = 1`
(`v'(1) = 1`). -/
noncomputable def sqrtCM : CMUtility where
  v x := 2 * Real.sqrt x
  xstar := 1
  xstar_pos := one_pos
  v_concaveOn := (strictConcaveOn_const_mul two_pos Real.strictConcaveOn_sqrt).concaveOn
  hasDerivAt_xstar := by
    have h := HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0))
    rw [Real.sqrt_one] at h
    convert h using 1
    norm_num

/-- Nosal and Rocheteau (2011), p. 16, the example DM utility as printed:
`u(q) = (q + b)^(1−a) − b^(1−a)`. -/
noncomputable def printedU (a b q : ℝ) : ℝ := (q + b) ^ (1 - a) - b ^ (1 - a)

/-- Nosal and Rocheteau (2011), p. 16, the example DM utility with the missing normalisation:
`u(q) = [(q + b)^(1−a) − b^(1−a)]/(1 − a)`. -/
noncomputable def correctedU (a b q : ℝ) : ℝ := ((q + b) ^ (1 - a) - b ^ (1 - a)) / (1 - a)

/-- Nosal and Rocheteau (2011), p. 16 (printed error): for `a = 2`, `b = 1` the printed utility
`(q + 1)^(−1) − 1` has `u(1) = −1/2 < 0 = u(0)`: it is decreasing, not increasing. -/
theorem printed_not_strictMono :
    printedU 2 1 1 = -1 / 2 ∧ ¬ StrictMonoOn (printedU 2 1) (Set.Ici 0) := by
  have h1 : printedU 2 1 1 = -1 / 2 := by
    unfold printedU
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    norm_num
  refine ⟨h1, fun hm => ?_⟩
  have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_lt_one
  rw [h1] at this
  unfold printedU at this
  simp at this
  linarith

/-- Nosal and Rocheteau (2011), p. 16 (corrected form): for `a = 2`, `b = 1` the normalised
utility is `q/(q + 1)` on `ℝ₊`. -/
theorem correctedU_two_one {q : ℝ} (hq : 0 ≤ q) : correctedU 2 1 q = q / (q + 1) := by
  unfold correctedU
  have hq1 : q + 1 ≠ 0 := by linarith
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 16 (corrected form): with the factor `1/(1 − a)` the example
is strictly increasing for `a = 2`, `b = 1`. -/
theorem corrected_strictMono_a2 : StrictMonoOn (correctedU 2 1) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rw [correctedU_two_one hx, correctedU_two_one hy, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 16 (printed error, `b > 0`): for `a = 2`, `b = 1` the
corrected utility has `u(q)/q = 1/(q + 1) ≤ 1`, so `u'(0) = +∞` fails. -/
theorem corrected_not_inada_a2 :
    ¬ Tendsto (fun q => correctedU 2 1 q / q) (𝓝[>] 0) atTop := by
  intro h
  have hb : ∀ᶠ q in 𝓝[>] (0 : ℝ), correctedU 2 1 q / q ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    rw [correctedU_two_one hq.le, div_div, div_le_one (by positivity)]
    nlinarith
  obtain ⟨q, h1, h2⟩ := ((h.eventually_gt_atTop 1).and hb).exists
  linarith

/-- Nosal and Rocheteau (2011), p. 16 (printed error, `b > 0` even with `a ∈ (0, 1)`): for
`a = 1/2`, `b = 1` the corrected utility `2(√(q + 1) − 1)` has `u(q)/q ≤ 1`, so `u'(0) = +∞`
fails: "b > 0 but small" contradicts the book's own assumption. -/
theorem corrected_not_inada_half :
    ¬ Tendsto (fun q => correctedU (1 / 2) 1 q / q) (𝓝[>] 0) atTop := by
  intro h
  have hb : ∀ᶠ q in 𝓝[>] (0 : ℝ), correctedU (1 / 2) 1 q / q ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    unfold correctedU
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.one_rpow, ← Real.sqrt_eq_rpow,
      div_le_one hq]
    have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ q + 1)
    nlinarith [sq_nonneg (Real.sqrt (q + 1) - 1)]
  obtain ⟨q, h1, h2⟩ := ((h.eventually_gt_atTop 1).and hb).exists
  linarith

/-- Nosal and Rocheteau (2011), p. 16–17: with `b = 0` the corrected example is the power utility
`q^(1−a)/(1−a)` of `powerPrefs` (which satisfies all of (A) for `a ∈ (0, 1)`). -/
theorem correctedU_b_zero {a : ℝ} (ha1 : a < 1) (q : ℝ) :
    correctedU a 0 q = (1 - a)⁻¹ * q ^ (1 - a) := by
  unfold correctedU
  rw [Real.zero_rpow (by linarith : (1 - a) ≠ 0), add_zero, sub_zero, div_eq_inv_mul]

end NosalRocheteau.Environment.Examples
