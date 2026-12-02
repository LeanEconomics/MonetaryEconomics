/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Segment

/-!
# The family head's problem: Kuhn–Tucker conditions for bond savings

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 4, "Family (Head) Optimisation", pp. 4–5.
The family head chooses the bonds `Z^S, Z^H ≥ 0` carried by each island; after the switch the
islands hold `B^S = sZ^S + (1-s)Z^H` and `B^H = hZ^H + (1-h)Z^S` (corrected, see
`mk_bond_rescale_S`). With `W̄(B^S, B^H)` the expected continuation value, whose marginal values
are (envelope condition) `∂W̄/∂B^S = (1-λ)M^S`, `∂W̄/∂B^H = λM^H`, with
`M^j = E_t R_{t+1} U'(C^j_{t+1})`, the Kuhn–Tucker conditions are the ones printed on p. 5, with
`U'(C^H_t)` in the H complementary-slackness condition.

The envelope condition itself is part of the dynamic-programming argument the book does not give;
it enters here as the derivative of `W̄`.

## Main results

* `fh_kt` (p. 4): if `z ≥ 0` maximises `F` locally on `[0, ∞)` and `F'(z) = d`, then `d ≤ 0` and
  `z d = 0` (the one-dimensional Kuhn–Tucker conditions).
* `fh_kt_saver` (p. 5): the S saving condition `U'(C^S) ≥ β[sM^S + (1-s)M^H]` with
  complementary slackness.
* `fh_kt_htm` (p. 5, corrected): the H saving condition `U'(C^H) ≥ β[(1-h)M^S + hM^H]` with
  complementary slackness `Z^H[U'(C^H) - β(…)] = 0`.
* `fh_printed_htm_false` (p. 5, printed error): an instance (log utility, linear continuation
  value) where both choices are optimal, `Z^H = 1 > 0`, and the printed slackness
  `Z^H[U'(C^S) - β(…)] = 0` fails.

## Departures

* p. 5: the H complementary-slackness condition is printed with `U'(C^S_t)`; it is `U'(C^H_t)`.
* The derivation uses the corrected bond flows of p. 4 and the flow balance
  `λ(1-h) = (1-λ)(1-s)` (`mk_balance`), taken here as a hypothesis on `λ`.
-/

namespace Bilbiie.THANK

/-- Bilbiie, Ch 4, p. 4: the Kuhn–Tucker conditions in one dimension. If `z ≥ 0` is a local
maximum of `F` on `[0, ∞)` and `F` has derivative `d` at `z`, then `d ≤ 0` and `z d = 0`. -/
theorem fh_kt {F : ℝ → ℝ} {d z : ℝ} (hz : 0 ≤ z) (hmax : IsLocalMaxOn F (Set.Ici 0) z)
    (hF : HasDerivAt F d z) : d ≤ 0 ∧ z * d = 0 := by
  have hW : HasFDerivWithinAt F (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d)
      (Set.Ici 0) z := hF.hasFDerivAt.hasFDerivWithinAt
  have hup : (1 : ℝ) ∈ posTangentConeAt (Set.Ici (0 : ℝ)) z := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [segment_eq_Icc (by linarith)]
    intro x hx
    exact le_trans hz hx.1
  have hdown : (-z) ∈ posTangentConeAt (Set.Ici (0 : ℝ)) z := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [add_neg_cancel, segment_symm, segment_eq_Icc hz]
    intro x hx
    exact hx.1
  have h1 := hmax.hasFDerivWithinAt_nonpos hW hup
  have h2 := hmax.hasFDerivWithinAt_nonpos hW hdown
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    smul_eq_mul] at h1 h2
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_nonneg hz (by linarith : (0 : ℝ) ≤ -d)]

/-- Bilbiie, Ch 4, p. 5: the S saving decision. Let `Φ(z) = (1-λ)U(X^S - z) +
βW̄(sz + (1-s)Z^H, hZ^H + (1-h)z)`, with `U'(X^S - Z^S) = u^S` and `W̄` differentiable with
`∂W̄/∂B^S = (1-λ)M^S`, `∂W̄/∂B^H = λM^H`. If `Z^S ≥ 0` maximises `Φ` locally on `[0, ∞)`, `λ < 1`
and `λ(1-h) = (1-λ)(1-s)`, then `u^S ≥ β[sM^S + (1-s)M^H]` with complementary slackness. -/
theorem fh_kt_saver {U : ℝ → ℝ} {W : ℝ × ℝ → ℝ} {W' : ℝ × ℝ →L[ℝ] ℝ}
    {lam s h β XS ZS ZH uS MS MH : ℝ} (hlam : lam < 1)
    (hbal : lam * (1 - h) = (1 - lam) * (1 - s)) (hZ : 0 ≤ ZS)
    (hU : HasDerivAt U uS (XS - ZS))
    (hW : HasFDerivAt W W' (s * ZS + (1 - s) * ZH, h * ZH + (1 - h) * ZS))
    (hW1 : W' (1, 0) = (1 - lam) * MS) (hW2 : W' (0, 1) = lam * MH)
    (hmax : IsLocalMaxOn
      (fun z => (1 - lam) * U (XS - z) + β * W (s * z + (1 - s) * ZH, h * ZH + (1 - h) * z))
      (Set.Ici 0) ZS) :
    β * (s * MS + (1 - s) * MH) ≤ uS ∧ ZS * (uS - β * (s * MS + (1 - s) * MH)) = 0 := by
  have hp : HasDerivAt (fun z : ℝ => (s * z + (1 - s) * ZH, h * ZH + (1 - h) * z)) (s, 1 - h)
      ZS := by
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using ((hasDerivAt_id ZS).const_mul s).add_const ((1 - s) * ZH)
    · simpa using ((hasDerivAt_id ZS).const_mul (1 - h)).const_add (h * ZH)
  have hc := hW.comp_hasDerivAt ZS hp
  have hv : (s, 1 - h) = s • ((1 : ℝ), (0 : ℝ)) + (1 - h) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, map_smul, map_smul, hW1, hW2, smul_eq_mul, smul_eq_mul] at hc
  have hu : HasDerivAt (fun z => U (XS - z)) (uS * (0 - 1)) ZS :=
    hU.comp ZS ((hasDerivAt_const ZS XS).sub (hasDerivAt_id ZS))
  have hF := (hu.const_mul (1 - lam)).add (hc.const_mul β)
  obtain ⟨h1, h2⟩ := fh_kt hZ hmax hF
  have key : (1 - lam) * (uS * (0 - 1)) + β * (s * ((1 - lam) * MS) + (1 - h) * (lam * MH)) =
      (1 - lam) * (β * (s * MS + (1 - s) * MH) - uS) := by
    linear_combination β * MH * hbal
  rw [key] at h1 h2
  have hl : 0 < 1 - lam := by linarith
  refine ⟨by nlinarith, ?_⟩
  have : ZS * (β * (s * MS + (1 - s) * MH) - uS) = 0 := by
    have h3 : (1 - lam) * (ZS * (β * (s * MS + (1 - s) * MH) - uS)) = 0 := by
      linear_combination h2
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · exact h
  linear_combination -this

/-- Bilbiie, Ch 4, p. 5 (corrected): the H saving decision. Let `Φ(z) = λU(X^H - z) +
βW̄(sZ^S + (1-s)z, hz + (1-h)Z^S)`, with `U'(X^H - Z^H) = u^H` and `W̄` as in `fh_kt_saver`.
If `Z^H ≥ 0` maximises `Φ` locally on `[0, ∞)`, `λ > 0` and `λ(1-h) = (1-λ)(1-s)`, then
`u^H ≥ β[(1-h)M^S + hM^H]` and `Z^H[u^H - β((1-h)M^S + hM^H)] = 0`: the slackness condition
involves `U'(C^H)`, not the printed `U'(C^S)`. -/
theorem fh_kt_htm {U : ℝ → ℝ} {W : ℝ × ℝ → ℝ} {W' : ℝ × ℝ →L[ℝ] ℝ}
    {lam s h β XH ZS ZH uH MS MH : ℝ} (hlam : 0 < lam)
    (hbal : lam * (1 - h) = (1 - lam) * (1 - s)) (hZ : 0 ≤ ZH)
    (hU : HasDerivAt U uH (XH - ZH))
    (hW : HasFDerivAt W W' (s * ZS + (1 - s) * ZH, h * ZH + (1 - h) * ZS))
    (hW1 : W' (1, 0) = (1 - lam) * MS) (hW2 : W' (0, 1) = lam * MH)
    (hmax : IsLocalMaxOn
      (fun z => lam * U (XH - z) + β * W (s * ZS + (1 - s) * z, h * z + (1 - h) * ZS))
      (Set.Ici 0) ZH) :
    β * ((1 - h) * MS + h * MH) ≤ uH ∧ ZH * (uH - β * ((1 - h) * MS + h * MH)) = 0 := by
  have hp : HasDerivAt (fun z : ℝ => (s * ZS + (1 - s) * z, h * z + (1 - h) * ZS)) (1 - s, h)
      ZH := by
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using ((hasDerivAt_id ZH).const_mul (1 - s)).const_add (s * ZS)
    · simpa using ((hasDerivAt_id ZH).const_mul h).add_const ((1 - h) * ZS)
  have hc := hW.comp_hasDerivAt ZH hp
  have hv : (1 - s, h) = (1 - s) • ((1 : ℝ), (0 : ℝ)) + h • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, map_smul, map_smul, hW1, hW2, smul_eq_mul, smul_eq_mul] at hc
  have hu : HasDerivAt (fun z => U (XH - z)) (uH * (0 - 1)) ZH :=
    hU.comp ZH ((hasDerivAt_const ZH XH).sub (hasDerivAt_id ZH))
  have hF := (hu.const_mul lam).add (hc.const_mul β)
  obtain ⟨h1, h2⟩ := fh_kt hZ hmax hF
  have key : lam * (uH * (0 - 1)) + β * ((1 - s) * ((1 - lam) * MS) + h * (lam * MH)) =
      lam * (β * ((1 - h) * MS + h * MH) - uH) := by
    linear_combination -(β * MS * hbal)
  rw [key] at h1 h2
  refine ⟨by nlinarith, ?_⟩
  have : ZH * (β * ((1 - h) * MS + h * MH) - uH) = 0 := by
    have h3 : lam * (ZH * (β * ((1 - h) * MS + h * MH) - uH)) = 0 := by
      linear_combination h2
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · exact h
  linear_combination -this

/-- Bilbiie, Ch 4, p. 5 (printed error): with log utility, `λ = s = h = β = 1/2`, the linear
continuation value `W̄(b) = b₁ + b₂` (so `M^S = M^H = 2`), resources `X^S = 1/2`, `X^H = 2` and
`Z^H` held at `1` (`Z^S` at `0`), the choices `Z^S = 0` and `Z^H = 1` are optimal, yet the
printed H slackness `Z^H[U'(C^S) - β((1-h)M^S + hM^H)] = 0` fails (`U'(C^S) = 2`, the bracket
is `1`). -/
theorem fh_printed_htm_false :
    IsLocalMaxOn (fun z : ℝ => 1 / 2 * Real.log (1 / 2 - z) +
        1 / 2 * ((1 / 2 * z + 1 / 2 * 1) + (1 / 2 * 1 + 1 / 2 * z))) (Set.Ici 0) 0 ∧
      IsLocalMaxOn (fun z : ℝ => 1 / 2 * Real.log (2 - z) +
        1 / 2 * ((1 / 2 * 0 + 1 / 2 * z) + (1 / 2 * z + 1 / 2 * 0))) (Set.Ici 0) 1 ∧
      (1 : ℝ) * ((1 / 2 - 0)⁻¹ - 1 / 2 * ((1 - 1 / 2) * 2 + 1 / 2 * 2)) ≠ 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 2))) ?_
    rintro y ⟨hy0, hy1⟩
    simp only [Set.mem_Ici] at hy0
    simp only [Set.mem_Iio] at hy1
    have hpos : 0 < 1 - 2 * y := by linarith
    have hl := Real.log_le_sub_one_of_pos hpos
    have he : Real.log (1 / 2 - y) = Real.log (1 / 2) + Real.log (1 - 2 * y) := by
      rw [← Real.log_mul (by norm_num) hpos.ne']
      ring_nf
    simp only
    rw [he]
    norm_num
    nlinarith
  · refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds
      (by norm_num : (1 : ℝ) < 2))) ?_
    rintro y ⟨-, hy1⟩
    simp only [Set.mem_Iio] at hy1
    have hl := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 - y)
    simp only
    norm_num
    nlinarith

end Bilbiie.THANK
