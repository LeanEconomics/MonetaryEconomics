/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBMultiplierAccelerator.SimpleModel

/-!
# Aggregate-demand complementarity: the multiplier of the multiplier

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 6, "Aggregate Demand Complementarity: 'The
Multiplier of the Multiplier'", pp. 6–8. The K&Y-inequality multiplier `(1-λ)/(1-λχa)` exceeds the
product of the K-inequality multiplier `(1-λ)/(1-λa)` and the Y-inequality multiplier
`(1-λ)/(1-λχ)`. The book shows this "if `η > 1` and `χ > 1`". The exact condition is
`(χ-1)(a-1) > 0`, and, with `I_Y > 0` and `1 - ηI_Y > 0`, `(χ-1)(η-1) > 0`: income and investment
cyclicality on the same side of one.

## Main results

* `cp_gap_eq` (p. 7): `(1-λ)/(1-λχa) - (1-λ)/(1-λa)·(1-λ)/(1-λχ)
  = λ(1-λ)(χ-1)(a-1)/[(1-λχa)(1-λa)(1-λχ)]`.
* `cp_complementarity_iff`, `cp_complementarity_iff_eta` (p. 7): with the three denominators
  positive and `0 < λ < 1`, complementarity iff `(χ-1)(a-1) > 0`, iff `(χ-1)(η-1) > 0`.
* `cp_book_sufficient` (p. 7): the book's statement, `η > 1` and `χ > 1`, needing only
  `1 - λχa > 0` (the other two denominators are then positive).
* `cp_neutral` (p. 7): with `χ = 1` or `η = 1` the joint multiplier is exactly the product.
* `cp_both_procyclical` (p. 7): the book's condition is not necessary: `χ = η = 1/2` (both
  procyclical) also gives a joint multiplier above the product.

## Departures

* p. 7: "if `η > 1` and `χ > 1`" is sufficient only; the exact condition is
  `(χ-1)(η-1) > 0` (`cp_complementarity_iff_eta`).
* p. 7: "hand-to-mouth income is more volatile than aggregate income (`χ`)" lacks "`> 1`".
-/

namespace Bilbiie.MultiplierAccelerator

/-- Bilbiie, Ch 6, p. 7: the gap between the joint multiplier and the product of the separate
ones is `λ(1-λ)(χ-1)(a-1)/[(1-λχa)(1-λa)(1-λχ)]` (nonzero denominators). -/
theorem cp_gap_eq {lam χ IY η : ℝ} (hA : 1 - lam * χ * accel IY η ≠ 0)
    (hB : 1 - lam * accel IY η ≠ 0) (hC : 1 - lam * χ ≠ 0) :
    multKY lam χ IY η - multK lam IY η * multY lam χ =
      lam * (1 - lam) * ((χ - 1) * (accel IY η - 1)) /
        ((1 - lam * χ * accel IY η) * (1 - lam * accel IY η) * (1 - lam * χ)) := by
  unfold multKY multK multY
  field_simp
  ring

/-- Bilbiie, Ch 6, p. 7: the multiplier of the multiplier. For `0 < λ < 1` and positive
denominators `1 - λχa`, `1 - λa`, `1 - λχ`, the joint multiplier exceeds the product of the
K-inequality and Y-inequality multipliers iff `(χ-1)(a-1) > 0`. -/
theorem cp_complementarity_iff {lam χ IY η : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (hA : 0 < 1 - lam * χ * accel IY η) (hB : 0 < 1 - lam * accel IY η) (hC : 0 < 1 - lam * χ) :
    multK lam IY η * multY lam χ < multKY lam χ IY η ↔ 0 < (χ - 1) * (accel IY η - 1) := by
  rw [← sub_pos, cp_gap_eq hA.ne' hB.ne' hC.ne',
    div_pos_iff_of_pos_right (mul_pos (mul_pos hA hB) hC),
    mul_pos_iff_of_pos_left (mul_pos hl0 (sub_pos.mpr hl1))]

/-- Bilbiie, Ch 6, p. 7: with `I_Y > 0` and `1 - ηI_Y > 0`, the complementarity holds iff
`(χ-1)(η-1) > 0`: income inequality and investment are both more than one-for-one cyclical, or
both less. -/
theorem cp_complementarity_iff_eta {lam χ IY η : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (hI : 0 < IY) (hηI : 0 < 1 - η * IY) (hA : 0 < 1 - lam * χ * accel IY η)
    (hB : 0 < 1 - lam * accel IY η) (hC : 0 < 1 - lam * χ) :
    multK lam IY η * multY lam χ < multKY lam χ IY η ↔ 0 < (χ - 1) * (η - 1) := by
  rw [cp_complementarity_iff hl0 hl1 hA hB hC, sm_accel_sub_one hηI.ne',
    show (χ - 1) * (IY * (η - 1) / (1 - η * IY)) = (χ - 1) * (η - 1) * (IY / (1 - η * IY)) by
      ring,
    mul_pos_iff_of_pos_right (div_pos hI hηI)]

/-- Bilbiie, Ch 6, p. 7: the book's statement. If `η > 1` and `χ > 1` (with `0 < λ < 1`,
`I_Y > 0`, `1 - ηI_Y > 0` and `1 - λχa > 0`), the joint multiplier exceeds the product of the
separate multipliers. -/
theorem cp_book_sufficient {lam χ IY η : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (hI : 0 < IY)
    (hηI : 0 < 1 - η * IY) (hA : 0 < 1 - lam * χ * accel IY η) (hη : 1 < η) (hχ : 1 < χ) :
    multK lam IY η * multY lam χ < multKY lam χ IY η := by
  have ha : 1 < accel IY η := (sm_one_lt_accel_iff hI hηI).mpr hη
  have hla : 0 < lam * accel IY η := mul_pos hl0 (by linarith)
  have hB : 0 < 1 - lam * accel IY η := by nlinarith
  have hC : 0 < 1 - lam * χ := by nlinarith [mul_pos hl0 (by linarith : (0 : ℝ) < χ)]
  rw [cp_complementarity_iff_eta hl0 hl1 hI hηI hA hB hC]
  exact mul_pos (by linarith) (by linarith)

/-- Bilbiie, Ch 6, p. 7: with acyclical income inequality (`χ = 1`) or `a = 1` (`η = 1`) the
joint multiplier is exactly the product of the separate ones (nonzero denominators). -/
theorem cp_neutral {lam χ IY η : ℝ} (hA : 1 - lam * χ * accel IY η ≠ 0)
    (hB : 1 - lam * accel IY η ≠ 0) (hC : 1 - lam * χ ≠ 0) (h : χ = 1 ∨ accel IY η = 1) :
    multK lam IY η * multY lam χ = multKY lam χ IY η := by
  have hg := cp_gap_eq hA hB hC
  have hz : (χ - 1) * (accel IY η - 1) = 0 := by
    rcases h with h | h <;> simp [h]
  rw [hz, mul_zero, zero_div, sub_eq_zero] at hg
  exact hg.symm

/-- Bilbiie, Ch 6, p. 7: the book's condition is not necessary: at `λ = I_Y = 1/2` and
`χ = η = 1/2` (procyclical income and investment), the joint multiplier `3/5` exceeds the
product `3/4 · 2/3 = 1/2`. -/
theorem cp_both_procyclical :
    multK (1 / 2) (1 / 2) (1 / 2) * multY (1 / 2) (1 / 2) <
      multKY (1 / 2) (1 / 2) (1 / 2) (1 / 2) := by
  unfold multK multY multKY accel
  norm_num

end Bilbiie.MultiplierAccelerator
