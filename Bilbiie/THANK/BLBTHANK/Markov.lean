/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The two-state THANK structure: the Markov chain, bond flows, shares

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 4, "Ingredients of the Two-State, Two-Asset
THANK Model", pp. 2–4, the share conditions of p. 5, and footnote 10, p. 24. Households switch
between hand-to-mouth (H) and saver (S) states with the transition matrix
`[[h, 1-h], [1-s, s]]`; the stationary mass of H is `λ = (1-s)/(2-s-h)`.

Here `lam` stands for the book's `λ` (a reserved token in Lean).

## Main results

* `mk_stationary`, `mk_stationary_unique`, `mk_vecMul` (p. 3): `λ = (1-s)/(2-s-h)` is the
  stationary distribution of the chain, and the only one when `s + h ≠ 2`; `mk_tank_any`: in
  TANK (`s = h = 1`) every distribution is stationary.
* `mk_mem_Icc`, `mk_pos_iff`, `mk_lt_one_iff` (p. 3): `0 ≤ λ ≤ 1`; `λ > 0` iff `s < 1`;
  `λ < 1` iff `h < 1`.
* `mk_balance` (p. 4): the flow balance `λ(1-h) = (1-λ)(1-s)`.
* `mk_s_zero`, `mk_s_zero_eq_half_iff`, `mk_oscillating` (pp. 7, 9): at `s = 0`,
  `λ = 1/(2-h)`, which is `1/2` iff `h = 0` (the book's "s = 0 … λ = 1/2" needs `h = 0`).
* `mk_iid` (fn 10, p. 24): i.i.d. switching (`h = 1-s`) gives `λ = 1-s`, i.e. `s = 1-λ`.
* `mk_bond_rescale_S`, `mk_bond_rescale_H` (p. 4): rescaling the bond flows gives
  `B^S = sZ^S + (1-s)Z^H` and `B^H = hZ^H + (1-h)Z^S`; `mk_bond_printed_false`: the printed
  `B^S = sZ^S + (1-s)λZ^H` is false; `mk_bond_total`: the flows conserve the bond stock.
* `mk_shares` (p. 5): share-market clearing `(1-λ)Θ = 1` iff `Θ = (1-λ)⁻¹`.

## Departures

* p. 4 (twice, also in the family problem): the rescaled saver flow is printed
  `B^S = sZ^S + (1-s)λZ^H`; the extra `λ` is wrong (`mk_bond_rescale_S`,
  `mk_bond_printed_false`).
* p. 7 and p. 9: "no income risk when `s = 0` … stationary mass `λ = 1/2`" holds only for
  `h = 0` (`mk_s_zero_eq_half_iff`).
-/

namespace Bilbiie.THANK

/-- Bilbiie, Ch 4, p. 3: the stationary mass of hand-to-mouth households,
`λ = (1-s)/(2-s-h)`. -/
noncomputable def lamStat (s h : ℝ) : ℝ := (1 - s) / (2 - s - h)

/-- Bilbiie, Ch 4, p. 3: `λ = (1-s)/(2-s-h)` is stationary: the mass of H next period,
`λh + (1-λ)(1-s)`, is `λ`, and the mass of S, `λ(1-h) + (1-λ)s`, is `1-λ` (for `s + h ≠ 2`). -/
theorem mk_stationary {s h : ℝ} (hd : 2 - s - h ≠ 0) :
    lamStat s h * h + (1 - lamStat s h) * (1 - s) = lamStat s h ∧
      lamStat s h * (1 - h) + (1 - lamStat s h) * s = 1 - lamStat s h := by
  unfold lamStat
  constructor <;> field_simp <;> ring

/-- Bilbiie, Ch 4, p. 3: for `s + h ≠ 2` the stationary distribution is unique: a mass `x` of
hand-to-mouth households reproduces itself iff `x = (1-s)/(2-s-h)`. -/
theorem mk_stationary_unique {s h : ℝ} (hd : 2 - s - h ≠ 0) (x : ℝ) :
    x * h + (1 - x) * (1 - s) = x ↔ x = lamStat s h := by
  unfold lamStat
  rw [eq_div_iff hd]
  constructor <;> intro e <;> linear_combination (-1 : ℝ) * e

/-- Bilbiie, Ch 4, p. 3: the row vector `(λ, 1-λ)` is a left eigenvector of the transition
matrix `[[h, 1-h], [1-s, s]]` with eigenvalue one. -/
theorem mk_vecMul {s h : ℝ} (hd : 2 - s - h ≠ 0) :
    Matrix.vecMul ![lamStat s h, 1 - lamStat s h] !![h, 1 - h; 1 - s, s] =
      ![lamStat s h, 1 - lamStat s h] := by
  obtain ⟨h1, h2⟩ := mk_stationary hd
  ext i
  fin_cases i
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, h1]
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, h2]

/-- Bilbiie, Ch 4, pp. 3, 5: in TANK (`s = h = 1`, no switching) every distribution is
stationary, so `λ` is a free parameter. -/
theorem mk_tank_any (x : ℝ) : x * 1 + (1 - x) * (1 - 1) = x := by ring

/-- Bilbiie, Ch 4, p. 3: for probabilities `s, h ≤ 1`, not both one, `0 ≤ λ ≤ 1`. -/
theorem mk_mem_Icc {s h : ℝ} (hs1 : s ≤ 1) (hh1 : h ≤ 1) (hd : s + h < 2) :
    0 ≤ lamStat s h ∧ lamStat s h ≤ 1 := by
  have hpos : 0 < 2 - s - h := by linarith
  unfold lamStat
  refine ⟨div_nonneg (by linarith) hpos.le, ?_⟩
  rw [div_le_one hpos]
  linarith

/-- Bilbiie, Ch 4, p. 3: for `s + h < 2`, there are hand-to-mouth households (`λ > 0`) iff
savers face idiosyncratic risk (`s < 1`). -/
theorem mk_pos_iff {s h : ℝ} (hd : s + h < 2) : 0 < lamStat s h ↔ s < 1 := by
  have hpos : 0 < 2 - s - h := by linarith
  unfold lamStat
  rw [div_pos_iff_of_pos_right hpos]
  constructor <;> intro e <;> linarith

/-- Bilbiie, Ch 4, p. 3: for `s + h < 2`, `λ < 1` iff hand-to-mouth households leave the state
with positive probability (`h < 1`). -/
theorem mk_lt_one_iff {s h : ℝ} (hd : s + h < 2) : lamStat s h < 1 ↔ h < 1 := by
  have hpos : 0 < 2 - s - h := by linarith
  unfold lamStat
  rw [div_lt_one hpos]
  constructor <;> intro e <;> linarith

/-- Bilbiie, Ch 4, p. 4: the flows between the islands balance in the stationary distribution,
`λ(1-h) = (1-λ)(1-s)`. -/
theorem mk_balance {s h : ℝ} (hd : 2 - s - h ≠ 0) :
    lamStat s h * (1 - h) = (1 - lamStat s h) * (1 - s) := by
  unfold lamStat
  field_simp
  ring

/-- Bilbiie, Ch 4, pp. 7, 9: with no saver persistence (`s = 0`), `λ = 1/(2-h)`. -/
theorem mk_s_zero (h : ℝ) : lamStat 0 h = 1 / (2 - h) := by
  unfold lamStat
  ring_nf

/-- Bilbiie, Ch 4, p. 7 and p. 9 (corrected): at `s = 0` (and `h < 2`) the stationary mass is
`1/2` iff `h = 0`; the book's "`s = 0` … `λ = 1/2`" needs `h = 0` too. -/
theorem mk_s_zero_eq_half_iff {h : ℝ} (hh : h < 2) : lamStat 0 h = 1 / 2 ↔ h = 0 := by
  rw [mk_s_zero]
  have : 2 - h ≠ 0 := by linarith
  rw [div_eq_div_iff this two_ne_zero]
  constructor <;> intro e <;> linarith

/-- Bilbiie, Ch 4, p. 9: oscillating THANK, `s = h = 0`, has `λ = 1/2`. -/
theorem mk_oscillating : lamStat 0 0 = 1 / 2 := by
  norm_num [lamStat]

/-- Bilbiie, Ch 4, fn 10, p. 24: with i.i.d. switching (the probability of becoming H is the same
from both states, `h = 1-s`), the stationary mass is `λ = 1-s`, i.e. `s = 1-λ`. -/
theorem mk_iid (s : ℝ) : lamStat s (1 - s) = 1 - s := by
  unfold lamStat
  ring_nf

/-- Bilbiie, Ch 4, p. 4 (corrected): dividing the S-island flow
`(1-λ)B^S = s(1-λ)Z^S + (1-h)λZ^H` by `1-λ` and using the definition of `λ` gives
`B^S = sZ^S + (1-s)Z^H` (for `s + h ≠ 2`, `λ ≠ 1`). -/
theorem mk_bond_rescale_S {s h ZS ZH BS : ℝ} (hd : 2 - s - h ≠ 0) (hl : lamStat s h ≠ 1)
    (hflow : (1 - lamStat s h) * BS =
      s * (1 - lamStat s h) * ZS + (1 - h) * lamStat s h * ZH) :
    BS = s * ZS + (1 - s) * ZH := by
  have h1 : 1 - lamStat s h ≠ 0 := sub_ne_zero.mpr (Ne.symm hl)
  have hb := mk_balance hd
  apply mul_left_cancel₀ h1
  linear_combination hflow + ZH * hb

/-- Bilbiie, Ch 4, p. 4: dividing the H-island flow `λB^H = hλZ^H + (1-s)(1-λ)Z^S` by `λ` gives
`B^H = hZ^H + (1-h)Z^S` (for `s + h ≠ 2`, `λ ≠ 0`). -/
theorem mk_bond_rescale_H {s h ZS ZH BH : ℝ} (hd : 2 - s - h ≠ 0) (hl : lamStat s h ≠ 0)
    (hflow : lamStat s h * BH = h * lamStat s h * ZH + (1 - s) * (1 - lamStat s h) * ZS) :
    BH = h * ZH + (1 - h) * ZS := by
  have hb := mk_balance hd
  apply mul_left_cancel₀ hl
  linear_combination hflow - ZS * hb

/-- Bilbiie, Ch 4, p. 4 (printed error): the printed rescaled flow `B^S = sZ^S + (1-s)λZ^H` is
false: with `s = h = 1/2` (so `λ = 1/2`), `Z^S = 0`, `Z^H = 1`, the flow gives `B^S = 1/2`
while the printed formula gives `1/4`. -/
theorem mk_bond_printed_false :
    ∃ s h ZS ZH BS : ℝ, 2 - s - h ≠ 0 ∧
      (1 - lamStat s h) * BS = s * (1 - lamStat s h) * ZS + (1 - h) * lamStat s h * ZH ∧
      BS ≠ s * ZS + (1 - s) * lamStat s h * ZH := by
  refine ⟨1 / 2, 1 / 2, 0, 1, 1 / 2, by norm_num, ?_, ?_⟩ <;> norm_num [lamStat]

/-- Bilbiie, Ch 4, p. 4: the bond flows conserve the stock: bonds on the islands after the
switch, `(1-λ)B^S + λB^H`, equal the bonds chosen before it, `(1-λ)Z^S + λZ^H`. -/
theorem mk_bond_total {s h ZS ZH BS BH : ℝ}
    (hS : (1 - lamStat s h) * BS = s * (1 - lamStat s h) * ZS + (1 - h) * lamStat s h * ZH)
    (hH : lamStat s h * BH = h * lamStat s h * ZH + (1 - s) * (1 - lamStat s h) * ZS) :
    (1 - lamStat s h) * BS + lamStat s h * BH =
      (1 - lamStat s h) * ZS + lamStat s h * ZH := by
  linear_combination hS + hH

/-- Bilbiie, Ch 4, p. 5: the shares are held by the savers only, so share-market clearing
`(1-λ)Θ = 1` holds iff `Θ = (1-λ)⁻¹` (for `λ ≠ 1`). -/
theorem mk_shares {lam Θ : ℝ} (hl : lam ≠ 1) : (1 - lam) * Θ = 1 ↔ Θ = (1 - lam)⁻¹ := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hl)
  constructor
  · exact eq_inv_of_mul_eq_one_right
  · intro h
    rw [h, mul_inv_cancel₀ h1]

end Bilbiie.THANK
