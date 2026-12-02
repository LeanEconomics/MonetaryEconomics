/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBMultiplierAccelerator.SimpleModel

/-!
# Income and consumption inequality: simple testable predictions

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 6, "Simple Testable Predictions", p. 8. In the
simple model with capital (pp. 4–5), income and consumption inequality are
`y^S_t - y^H_t = (1-χ)/((1-λ)Y^S_Y) y_t` and
`c^S_t - c^H_t = (1-χC_Y-ηI_Y)/((1-λ)C_Y) y_t`, `C_Y = 1 - I_Y`. Income inequality is
countercyclical iff `χ > 1`; consumption inequality iff `C_Y(χ-1) + I_Y(η-1) > 0`.

The book's second prediction, "consumption inequality is more countercyclical than income
inequality if `η > 1`", is false as printed: it also needs `χ ≥ 1`. "More countercyclical" is
read as a smaller (signed) coefficient on `y_t`. The exact condition, for `0 ≤ λ < 1` and
`0 < I_Y < 1`, is `λC_Y(χ-1) + (1-λC_Y)(η-1) > 0`.

## Main results

* `iq_income_ineq`, `iq_cons_ineq` (p. 8): the two closed forms, derived from the budget
  constraints and the aggregation of incomes.
* `iq_income_counter_iff` (p. 8): income inequality countercyclical iff `χ > 1`.
* `iq_cons_counter_iff` (p. 8): consumption inequality countercyclical iff
  `C_Y(χ-1) + I_Y(η-1) > 0`.
* `iq_cons_counter_acyclical_income` (p. 8): with `χ = 1` and `η > 1` income inequality is
  acyclical but consumption inequality countercyclical.
* `iq_more_counter_iff` (p. 8): the exact condition for consumption inequality to be more
  countercyclical; `iq_more_counter_of`: it holds for `χ ≥ 1`, `η > 1` (the corrected statement);
  `iq_more_counter_printed_false`: counterexample with `η > 1`, `χ = 1/2`;
  `iq_more_counter_univ_iff`: "`η > 1` suffices" holds for every admissible `λ, I_Y, η` iff
  `χ ≥ 1`.

## Departures

* p. 8: "more countercyclical … if `η > 1`" needs `χ ≥ 1`; see the counterexample.
-/

namespace Bilbiie.MultiplierAccelerator

/-- Bilbiie, Ch 6, p. 8: the coefficient of income inequality on output,
`(1-χ)/((1-λ)Y^S_Y)`. -/
noncomputable def incCoef (lam χ IY : ℝ) : ℝ := (1 - χ) / ((1 - lam) * ysShare lam IY)

/-- Bilbiie, Ch 6, p. 8: the coefficient of consumption inequality on output,
`(1-χC_Y-ηI_Y)/((1-λ)C_Y)`, `C_Y = 1 - I_Y`. -/
noncomputable def consCoef (lam χ IY η : ℝ) : ℝ :=
  (1 - χ * (1 - IY) - η * IY) / ((1 - lam) * (1 - IY))

/-- Bilbiie, Ch 6, p. 8: income inequality. With `y = λC_Y y^H + (1-λ)Y^S_Y y^S` and
`y^H = χy`, `y^S - y^H = (1-χ)/((1-λ)Y^S_Y) y` (for `λ ≠ 1`, `1 - λC_Y ≠ 0`). -/
theorem iq_income_ineq {lam χ IY y yH yS : ℝ} (hlam : lam ≠ 1) (hd : 1 - lam * (1 - IY) ≠ 0)
    (hy : y = lam * (1 - IY) * yH + (1 - lam) * ysShare lam IY * yS) (hH : yH = χ * y) :
    yS - yH = incCoef lam χ IY * y := by
  have hm := sm_ysShare_mul (IY := IY) hlam
  unfold incCoef
  rw [hm, div_mul_eq_mul_div, eq_div_iff hd, hH]
  rw [hH] at hy
  linear_combination -hy - yS * hm

/-- Bilbiie, Ch 6, p. 8: consumption inequality. With in addition the saver budget
`C_Y c^S + I_Y/(1-λ) i = Y^S_Y y^S`, `c^H = y^H` and `i = ηy`,
`c^S - c^H = (1-χC_Y-ηI_Y)/((1-λ)C_Y) y` (for `λ ≠ 1`, `I_Y ≠ 1`). -/
theorem iq_cons_ineq {lam χ IY η y yH yS cH cS i : ℝ} (hlam : lam ≠ 1) (hI : IY ≠ 1)
    (hy : y = lam * (1 - IY) * yH + (1 - lam) * ysShare lam IY * yS) (hH : yH = χ * y)
    (hS : (1 - IY) * cS + IY / (1 - lam) * i = ysShare lam IY * yS) (hcH : cH = yH)
    (hi : i = η * y) :
    cS - cH = consCoef lam χ IY η * y := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have hI1 : 1 - IY ≠ 0 := sub_ne_zero.mpr (Ne.symm hI)
  have e : (1 - lam) * (IY / (1 - lam) * i) = IY * i := by field_simp
  unfold consCoef
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h1 hI1), hcH, hH]
  rw [hH] at hy
  linear_combination (1 - lam) * hS - e - hy - IY * hi

/-- Bilbiie, Ch 6, p. 8: for `0 ≤ λ < 1` and `I_Y ≥ 0` the denominator `(1-λ)Y^S_Y` is
positive. -/
theorem iq_denom_pos {lam IY : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hI0 : 0 ≤ IY) :
    0 < (1 - lam) * ysShare lam IY := by
  rw [sm_ysShare_mul hl1.ne]
  nlinarith

/-- Bilbiie, Ch 6, p. 8: income inequality is countercyclical (negative coefficient) iff `χ > 1`
(for `0 ≤ λ < 1`, `I_Y ≥ 0`). -/
theorem iq_income_counter_iff {lam χ IY : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hI0 : 0 ≤ IY) :
    incCoef lam χ IY < 0 ↔ 1 < χ := by
  unfold incCoef
  rw [div_lt_iff₀ (iq_denom_pos hl0 hl1 hI0), zero_mul]
  constructor <;> intro h <;> linarith

/-- Bilbiie, Ch 6, p. 8: consumption inequality is countercyclical iff
`C_Y(χ-1) + I_Y(η-1) > 0` (for `λ < 1`, `I_Y < 1`). -/
theorem iq_cons_counter_iff {lam χ IY η : ℝ} (hl1 : lam < 1) (hI1 : IY < 1) :
    consCoef lam χ IY η < 0 ↔ 0 < (1 - IY) * (χ - 1) + IY * (η - 1) := by
  unfold consCoef
  rw [div_lt_iff₀ (mul_pos (sub_pos.mpr hl1) (sub_pos.mpr hI1)), zero_mul]
  constructor <;> intro h <;> linarith

/-- Bilbiie, Ch 6, p. 8: consumption inequality can be countercyclical when income inequality is
not: with `χ = 1` and `η > 1` (`0 ≤ λ < 1`, `0 < I_Y < 1`) income inequality is acyclical and
consumption inequality countercyclical. -/
theorem iq_cons_counter_acyclical_income {lam IY η : ℝ} (hl1 : lam < 1) (hI0 : 0 < IY)
    (hI1 : IY < 1) (hη : 1 < η) :
    incCoef lam 1 IY = 0 ∧ consCoef lam 1 IY η < 0 := by
  refine ⟨by simp [incCoef], (iq_cons_counter_iff hl1 hI1).mpr ?_⟩
  nlinarith

/-- Bilbiie, Ch 6, p. 8: income minus consumption coefficient,
`I_Y[λC_Y(χ-1) + (1-λC_Y)(η-1)]/((1-λ)C_Y(1-λC_Y))` (for `λ ≠ 1`, `I_Y ≠ 1`,
`1 - λC_Y ≠ 0`). -/
theorem iq_coef_gap {lam χ IY η : ℝ} (hlam : lam ≠ 1) (hI : IY ≠ 1)
    (hd : 1 - lam * (1 - IY) ≠ 0) :
    incCoef lam χ IY - consCoef lam χ IY η =
      IY * (lam * (1 - IY) * (χ - 1) + (1 - lam * (1 - IY)) * (η - 1)) /
        ((1 - lam) * (1 - IY) * (1 - lam * (1 - IY))) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have hI1 : 1 - IY ≠ 0 := sub_ne_zero.mpr (Ne.symm hI)
  unfold incCoef consCoef
  rw [sm_ysShare_mul hlam]
  field_simp
  ring

/-- Bilbiie, Ch 6, p. 8 (corrected): consumption inequality is more countercyclical than income
inequality iff `λC_Y(χ-1) + (1-λC_Y)(η-1) > 0` (for `0 ≤ λ < 1`, `0 < I_Y < 1`). -/
theorem iq_more_counter_iff {lam χ IY η : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hI0 : 0 < IY)
    (hI1 : IY < 1) :
    consCoef lam χ IY η < incCoef lam χ IY ↔
      0 < lam * (1 - IY) * (χ - 1) + (1 - lam * (1 - IY)) * (η - 1) := by
  have hd : 0 < 1 - lam * (1 - IY) := by nlinarith
  rw [← sub_pos, iq_coef_gap hl1.ne hI1.ne hd.ne',
    div_pos_iff_of_pos_right (mul_pos (mul_pos (sub_pos.mpr hl1) (sub_pos.mpr hI1)) hd),
    mul_pos_iff_of_pos_left hI0]

/-- Bilbiie, Ch 6, p. 8 (corrected statement): with `χ ≥ 1` and `η > 1` (`0 ≤ λ < 1`,
`0 < I_Y < 1`) consumption inequality is more countercyclical than income inequality. -/
theorem iq_more_counter_of {lam χ IY η : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hI0 : 0 < IY)
    (hI1 : IY < 1) (hχ : 1 ≤ χ) (hη : 1 < η) :
    consCoef lam χ IY η < incCoef lam χ IY := by
  rw [iq_more_counter_iff hl0 hl1 hI0 hI1]
  have hd : 0 < 1 - lam * (1 - IY) := by nlinarith
  have h1 : 0 ≤ lam * (1 - IY) * (χ - 1) :=
    mul_nonneg (mul_nonneg hl0 (by linarith)) (by linarith)
  nlinarith [mul_pos hd (by linarith : (0 : ℝ) < η - 1)]

/-- Bilbiie, Ch 6, p. 8: the printed claim "more countercyclical if `η > 1`" is false: at
`λ = 3/10`, `I_Y = 1/5`, `η = 11/10 > 1`, `χ = 1/2` (with `1 - ηI_Y > 0`) the consumption
coefficient `19/28` exceeds the income coefficient `25/38`. -/
theorem iq_more_counter_printed_false :
    0 < 1 - (11 / 10 : ℝ) * (1 / 5) ∧
      incCoef (3 / 10) (1 / 2) (1 / 5) < consCoef (3 / 10) (1 / 2) (1 / 5) (11 / 10) := by
  unfold incCoef consCoef ysShare
  norm_num

/-- Bilbiie, Ch 6, p. 8: "`η > 1` implies consumption inequality is more countercyclical" holds
for every `0 ≤ λ < 1`, `0 < I_Y < 1` and `η > 1` with `1 - ηI_Y > 0` iff `χ ≥ 1`. -/
theorem iq_more_counter_univ_iff {χ : ℝ} :
    (∀ lam IY η : ℝ, 0 ≤ lam → lam < 1 → 0 < IY → IY < 1 → 0 < 1 - η * IY → 1 < η →
      consCoef lam χ IY η < incCoef lam χ IY) ↔ 1 ≤ χ := by
  constructor
  · intro H
    by_contra hc
    set d := 1 - χ with hd
    have hd0 : 0 < d := by linarith [not_le.mp hc]
    have hq : d / (3 + d) ≤ d / 3 := div_le_div_of_nonneg_left hd0.le (by norm_num) (by linarith)
    have hq1 : d / (3 + d) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hq0 : 0 < d / (3 + d) := div_pos hd0 (by linarith)
    have h := (iq_more_counter_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp
      (H (1 / 2) (1 / 2) (1 + d / (3 + d)) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by linarith) (by linarith))
    linarith
  · intro hχ lam IY η hl0 hl1 hI0 hI1 _ hη
    exact iq_more_counter_of hl0 hl1 hI0 hI1 hχ hη

end Bilbiie.MultiplierAccelerator
