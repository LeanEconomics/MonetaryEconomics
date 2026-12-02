import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import BLBTANK.Core
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Segment
import KeynesianStickyPrices.ForwardSolution
import BLBRANKCross.ForwardGuidance
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The THANK aggregate Euler equation: discounting and compounding, the NK cross

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 4, "Aggregate Demand in THANK" and
"Approximating HANK", pp. 8–12. With `c^H = χy`, `c^S = (1-λχ)/(1-λ) y` (the TANK split, Ch 3)
and the log-linear self-insurance Euler equation `c^S_t = s E_t c^S_{t+1} + (1-s) E_t c^H_{t+1}
- σ r_t`, aggregate consumption obeys
`c_t = δ E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t`, `δ = 1 + (χ-1)(1-s)/(1-λχ)`.

Rational expectations are the `ExpectationSystem` of the Cochrane `KeynesianStickyPrices`
project, as in the Ch 2 and Ch 3 projects; `lam` stands for `λ`. The TANK objects (`saverCoef`,
`eulerCoef`, `peSlope`, `peShift`, `totalEffect`) come from `BLBTANK.Core`.

## Main results

* `ae_agg_euler_iff` (p. 8): the self-insurance Euler equation is equivalent to the aggregate
  Euler equation with coefficient `δ`.
* `ae_delta_tank`, `ae_delta_eq_one_iff`, `ae_one_lt_delta_iff`, `ae_delta_lt_one_iff`
  (pp. 8–9): `δ = 1` iff `s = 1` (TANK) or `χ = 1`; compounding `δ > 1` iff `χ > 1` and
  discounting `δ < 1` iff `χ < 1` (for `s < 1`, `λχ < 1`).
* `ae_oscillating_delta`, `ae_oscillating_euler`, `ae_oscillating_one_lt_iff`,
  `ae_oscillating_printed_false` (pp. 9–10): oscillating THANK (`s = h = 0`, `λ = 1/2`) has
  `δ = χ/(2-χ)` and real-rate coefficient `σ/(2-χ)`; the printed `χ/(1-χ)` is wrong.
* `ae_delta_mul` and `ae_pe_curve` (p. 10): the saver consumption function with self-insurance
  aggregates to the THANK PE curve
  `c_t = [1-β(1-λχ)] y_t - (1-λ)βσ r_t + βδ(1-λχ) E_t c_{t+1}`; `ae_pe_equilibrium`: at
  `y = c` it is the aggregate Euler equation.
* `ae_table1_Omega`, `ae_table1_solution`, `ae_table1_omega`, `ae_table1_cross` (Table 1,
  p. 10): `Ω_THANK = σ/(1-δp)·(1-λ)/(1-λχ)` and `ω_THANK = (1-β(1-λχ))/(1-βδp(1-λχ))` are the
  TANK objects at persistence `δp`; `ae_table1_p_zero`: they coincide with TANK for `p = 0`;
  `ae_table1_Omega_gt_iff`, `ae_table1_omega_gt_iff` (p. 11): THANK exceeds TANK iff `δ > 1`.
* `ae_table2_kmv_tank`, `ae_table2_mns_one`, `ae_table2_mns_twenty` (Table 2, p. 11): exact
  arithmetic on the printed implied parameters.

## Departures

* p. 10: the oscillating-THANK Euler equation is printed `c_t = χ/(1-χ) E_t c_{t+1} -
  σ/(2-χ)`; the coefficient is `χ/(2-χ)` (as the next display says) and `r_t` is missing.
* p. 10: the PE curve is stated without derivation; it is derived here from the saver
  consumption function `c^S_t = (1-β)y^S_t - σβr_t + βE_t[s c^S_{t+1} + (1-s)c^H_{t+1}]`, the
  THANK analogue of the TANK one (Ch 3, p. 11).
* Table 2 (MNS row): under the reading `Ω^F_T/Ω* = (1-λ)/(1-λχ)·δ^T` (the fixed-real-rate
  forward-guidance response of p. 23 relative to RANK's `σ`), the printed implied parameters
  `χ = 0.3`, `λ = 0.21`, `1-s = 0.04` give `0.818` for `T = 1` (printed 0.8) but `0.460` for
  `T = 20` (printed 0.4). The KMV THANK row needs the shock persistence, which is not printed.
-/

namespace Bilbiie.THANK

open Cochrane.KeynesianStickyPrices Bilbiie.TANK

/-- Bilbiie, Ch 4, p. 8: the coefficient on expected future consumption in the THANK aggregate
Euler equation, `δ = 1 + (χ-1)(1-s)/(1-λχ)`. -/
noncomputable def delta (s lam χ : ℝ) : ℝ := 1 + (χ - 1) * (1 - s) / (1 - lam * χ)

/-- Bilbiie, Ch 4, p. 10: `δ(1-λχ) = s(1-λχ) + (1-s)(1-λ)χ` (for `λχ ≠ 1`): the THANK
coefficient averages the saver and hand-to-mouth elasticities with the transition weights. -/
theorem ae_delta_mul {s lam χ : ℝ} (hlc : 1 - lam * χ ≠ 0) :
    delta s lam χ * (1 - lam * χ) = s * (1 - lam * χ) + (1 - s) * (1 - lam) * χ := by
  unfold delta
  rw [add_mul, div_mul_cancel₀ _ hlc]
  ring

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 4, p. 8: with `c = λc^H + (1-λ)c^S` and `c^H = χc` at every date, the
self-insurance Euler equation `c^S_t = s E_t c^S_{t+1} + (1-s) E_t c^H_{t+1} - σ r_t` holds at
every date iff the aggregate Euler equation `c_t = δ E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t` does
(`λ ≠ 1`, `λχ ≠ 1`). -/
theorem ae_agg_euler_iff {s σ lam χ : ℝ} (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0)
    {c cH cS r : ℕ → Ω → ℝ} (hagg : ∀ t, c t = lam • cH t + (1 - lam) • cS t)
    (hH : ∀ t, cH t = χ • c t) :
    (∀ t, cS t = s • 𝔼.E t (cS (t + 1)) + (1 - s) • 𝔼.E t (cH (t + 1)) - σ • r t) ↔
      ∀ t, c t = delta s lam χ • 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have hS : ∀ u, cS u = saverCoef lam χ • c u := by
    intro u
    funext ω
    have ha := congrFun (hagg u) ω
    have hh := congrFun (hH u) ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hh ⊢
    exact core_saver_split hlam ha hh
  have hsc : saverCoef lam χ * (1 - lam) = 1 - lam * χ := by
    unfold saverCoef; field_simp
  have hδ := ae_delta_mul (s := s) hlc
  have ha : eulerCoef σ lam χ * (1 - lam * χ) = σ * (1 - lam) := by
    unfold eulerCoef; field_simp
  refine forall_congr' fun t => ?_
  rw [hS t, hS (t + 1), hH (t + 1), map_smul, map_smul, funext_iff, funext_iff]
  refine forall_congr' fun ω => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  set E := 𝔼.E t (c (t + 1)) ω
  set sc := saverCoef lam χ
  set D := delta s lam χ
  set a := eulerCoef σ lam χ
  constructor
  · intro h
    apply mul_left_cancel₀ hlc
    linear_combination (1 - lam) * h - c t ω * hsc + s * E * hsc - E * hδ + r t ω * ha
  · intro h
    apply mul_left_cancel₀ h1
    linear_combination (1 - lam * χ) * h + E * hδ - r t ω * ha + c t ω * hsc - s * E * hsc

/-- Bilbiie, Ch 4, pp. 5, 8: in TANK (`s = 1`, no idiosyncratic risk) `δ = 1`. -/
theorem ae_delta_tank (lam χ : ℝ) : delta 1 lam χ = 1 := by
  simp [delta]

/-- Bilbiie, Ch 4, pp. 8–9: `δ = 1` iff there is no risk (`s = 1`) or no cyclical inequality
(`χ = 1`). -/
theorem ae_delta_eq_one_iff {s lam χ : ℝ} (hlc : 1 - lam * χ ≠ 0) :
    delta s lam χ = 1 ↔ s = 1 ∨ χ = 1 := by
  unfold delta
  rw [add_eq_left, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inr h
    · exact Or.inl h.symm
    · exact absurd h hlc
  · rintro (h | h)
    · exact Or.inl (Or.inr h.symm)
    · exact Or.inl (Or.inl h)

/-- Bilbiie, Ch 4, pp. 8–9: with risk (`s < 1`) and `λχ < 1`, THANK compounds (`δ > 1`) iff
inequality is countercyclical (`χ > 1`). -/
theorem ae_one_lt_delta_iff {s lam χ : ℝ} (hs : s < 1) (hlc : lam * χ < 1) :
    1 < delta s lam χ ↔ 1 < χ := by
  unfold delta
  rw [lt_add_iff_pos_right, div_pos_iff_of_pos_right (by linarith),
    mul_pos_iff_of_pos_right (by linarith), sub_pos]

/-- Bilbiie, Ch 4, p. 9: with risk (`s < 1`) and `λχ < 1`, THANK discounts (`δ < 1`) iff
inequality is procyclical (`χ < 1`). -/
theorem ae_delta_lt_one_iff {s lam χ : ℝ} (hs : s < 1) (hlc : lam * χ < 1) :
    delta s lam χ < 1 ↔ χ < 1 := by
  unfold delta
  rw [add_lt_iff_neg_left, div_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith
    · by_contra hc
      have : 0 ≤ (χ - 1) * (1 - s) := mul_nonneg (by linarith) (by linarith)
      linarith
  · intro h
    exact Or.inr ⟨mul_neg_of_neg_of_pos (by linarith) (by linarith), by linarith⟩

/-- Bilbiie, Ch 4, p. 9: oscillating THANK (`s = h = 0`, so `λ = 1/2`) has
`δ = χ/(2-χ)` (for `χ ≠ 2`). -/
theorem ae_oscillating_delta {χ : ℝ} (hχ : χ ≠ 2) :
    delta 0 (lamStat 0 0) χ = χ / (2 - χ) := by
  have h2 : 2 - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm hχ)
  rw [mk_oscillating]
  unfold delta
  have h3 : 1 - 1 / 2 * χ ≠ 0 := by
    intro h; apply h2; linear_combination 2 * h
  field_simp
  ring

/-- Bilbiie, Ch 4, p. 10 (corrected): the oscillating-THANK aggregate Euler equation is
`c_t = χ/(2-χ) E_t c_{t+1} - σ/(2-χ) r_t`: its coefficients are `δ` and `σ(1-λ)/(1-λχ)` at
`s = 0`, `λ = 1/2`. -/
theorem ae_oscillating_euler {σ χ : ℝ} (hχ : χ ≠ 2) :
    delta 0 (lamStat 0 0) χ = χ / (2 - χ) ∧ eulerCoef σ (lamStat 0 0) χ = σ / (2 - χ) := by
  refine ⟨ae_oscillating_delta hχ, ?_⟩
  have h2 : 2 - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm hχ)
  rw [mk_oscillating]
  unfold eulerCoef
  have h3 : 1 - 1 / 2 * χ ≠ 0 := by
    intro h; apply h2; linear_combination 2 * h
  field_simp
  ring

/-- Bilbiie, Ch 4, p. 10: even without risk, oscillating THANK compounds iff `χ > 1` and
discounts iff `χ < 1` (in the region `χ < 2`, i.e. `λχ < 1`). -/
theorem ae_oscillating_one_lt_iff {χ : ℝ} (hχ : χ < 2) :
    (1 < χ / (2 - χ) ↔ 1 < χ) ∧ (χ / (2 - χ) < 1 ↔ χ < 1) := by
  have h2 : 0 < 2 - χ := by linarith
  rw [one_lt_div h2, div_lt_one h2]
  constructor <;> constructor <;> intro h <;> linarith

/-- Bilbiie, Ch 4, p. 10 (printed error): the printed coefficient `χ/(1-χ)` differs from the true
`χ/(2-χ)` whenever `χ ∉ {0, 1, 2}`. -/
theorem ae_oscillating_printed_false {χ : ℝ} (h0 : χ ≠ 0) (h1 : χ ≠ 1) (h2 : χ ≠ 2) :
    χ / (1 - χ) ≠ χ / (2 - χ) := by
  have a1 : 1 - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have a2 : 2 - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
  rw [Ne, div_eq_div_iff a1 a2]
  intro h
  apply h0
  linear_combination h

/-- Bilbiie, Ch 4, p. 10: the saver consumption function with self-insurance,
`c^S_t = (1-β) y^S_t - σβ r_t + β E_t[s c^S_{t+1} + (1-s) c^H_{t+1}]`, aggregation
`c = λc^H + (1-λ)c^S` (today and tomorrow), `y = λy^H + (1-λ)y^S`, `c^H_t = y^H_t = χ y_t` and
`E_t c^H_{t+1} = χ E_t c_{t+1}` give the THANK PE curve
`c_t = [1-β(1-λχ)] y_t - (1-λ)βσ r_t + βδ(1-λχ) E_t c_{t+1}` (`λ ≠ 1`, `λχ ≠ 1`). -/
theorem ae_pe_curve {s σ β lam χ : ℝ} (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0)
    {c cH cS y yH yS r : ℕ → Ω → ℝ} {t : ℕ}
    (hS : cS t = (1 - β) • yS t - (σ * β) • r t +
      β • (s • 𝔼.E t (cS (t + 1)) + (1 - s) • 𝔼.E t (cH (t + 1))))
    (hagg : ∀ u, c u = lam • cH u + (1 - lam) • cS u)
    (hy : y t = lam • yH t + (1 - lam) • yS t) (hHy : cH t = yH t) (hH : cH t = χ • y t)
    (hH1 : 𝔼.E t (cH (t + 1)) = χ • 𝔼.E t (c (t + 1))) :
    c t = (1 - β * (1 - lam * χ)) • y t - ((1 - lam) * β * σ) • r t +
      (β * delta s lam χ * (1 - lam * χ)) • 𝔼.E t (c (t + 1)) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have hE : 𝔼.E t (c (t + 1)) = lam • 𝔼.E t (cH (t + 1)) + (1 - lam) • 𝔼.E t (cS (t + 1)) := by
    rw [hagg (t + 1), map_add, map_smul, map_smul]
  have hd := ae_delta_mul (s := s) hlc
  funext ω
  have e1 := congrFun hS ω
  have e2 := congrFun (hagg t) ω
  have e3 := congrFun hy ω
  have e4 := congrFun hHy ω
  have e5 := congrFun hH ω
  have e6 := congrFun hH1 ω
  have e7 := congrFun hE ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3 e4 e5 e6 e7 ⊢
  set D := delta s lam χ
  have eS : (1 - lam) * 𝔼.E t (cS (t + 1)) ω = (1 - lam * χ) * 𝔼.E t (c (t + 1)) ω := by
    linear_combination -e7 - lam * e6
  linear_combination e2 + (1 - lam) * e1 - (1 - β) * e3 + (1 - β) * lam * e4 + β * lam * e5 +
    β * s * eS + β * (1 - s) * (1 - lam) * e6 - β * 𝔼.E t (c (t + 1)) ω * hd

/-- Bilbiie, Ch 4, p. 10: in equilibrium (`y = c`) the THANK PE curve is the aggregate Euler
equation `c_t = δ E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t` (`β ≠ 0`, `λχ ≠ 1`). -/
theorem ae_pe_equilibrium {s σ β lam χ : ℝ} (hβ : β ≠ 0) (hlc : 1 - lam * χ ≠ 0)
    {c r : ℕ → Ω → ℝ} {t : ℕ} :
    c t = (1 - β * (1 - lam * χ)) • c t - ((1 - lam) * β * σ) • r t +
      (β * delta s lam χ * (1 - lam * χ)) • 𝔼.E t (c (t + 1)) ↔
      c t = delta s lam χ • 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t := by
  rw [funext_iff, funext_iff]
  refine forall_congr' fun ω => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eulerCoef]
  have hb : β * (1 - lam * χ) ≠ 0 := mul_ne_zero hβ hlc
  constructor
  · intro h
    field_simp
    apply mul_left_cancel₀ hb
    linear_combination (1 - lam * χ) * h
  · intro h
    rw [h]
    field_simp
    ring

/-- Bilbiie, Ch 4, Table 1, p. 10: the THANK total effect of a real-rate cut of persistence `p`
solves `Ω = δpΩ + σ(1-λ)/(1-λχ)`, so `Ω = σ/(1-δp)·(1-λ)/(1-λχ)`: the TANK total effect at
persistence `δp` (for `δp ≠ 1`, `λχ ≠ 1`). -/
theorem ae_table1_Omega {s σ p lam χ Om : ℝ} (hdp : delta s lam χ * p ≠ 1)
    (hlc : 1 - lam * χ ≠ 0) :
    Om = delta s lam χ * p * Om + eulerCoef σ lam χ ↔
      Om = totalEffect σ (delta s lam χ * p) lam χ := by
  have h1 : 1 - delta s lam χ * p ≠ 0 := sub_ne_zero.mpr (Ne.symm hdp)
  have ha : eulerCoef σ lam χ * (1 - lam * χ) = σ * (1 - lam) := by
    unfold eulerCoef; field_simp
  have hT : totalEffect σ (delta s lam χ * p) lam χ * ((1 - delta s lam χ * p) * (1 - lam * χ))
      = σ * (1 - lam) := by
    unfold totalEffect; field_simp
  have hk : (1 - delta s lam χ * p) * (1 - lam * χ) ≠ 0 := mul_ne_zero h1 hlc
  set D := delta s lam χ
  set a := eulerCoef σ lam χ
  set T := totalEffect σ (D * p) lam χ
  constructor
  · intro h
    apply mul_right_cancel₀ hk
    linear_combination (1 - lam * χ) * h + ha - hT
  · intro h
    apply mul_right_cancel₀ hlc
    rw [h]
    linear_combination hT - ha

/-- Bilbiie, Ch 4, Table 1, p. 10: for an AR(1) real-rate cut `r = -ε` of persistence `p`,
`c = Ω ε` with `Ω = σ/(1-δp)·(1-λ)/(1-λχ)` solves the THANK aggregate Euler equation. -/
theorem ae_table1_solution {s σ p lam χ : ℝ} (hdp : delta s lam χ * p ≠ 1)
    (hlc : 1 - lam * χ ≠ 0) {ε : ℕ → Ω → ℝ} (hε : 𝔼.IsAR1 p ε) (t : ℕ) :
    totalEffect σ (delta s lam χ * p) lam χ • ε t =
      delta s lam χ • 𝔼.E t (totalEffect σ (delta s lam χ * p) lam χ • ε (t + 1)) -
        eulerCoef σ lam χ • (-ε t) := by
  have hO := (ae_table1_Omega (σ := σ) (Om := totalEffect σ (delta s lam χ * p) lam χ) hdp
    hlc).mpr rfl
  rw [map_smul, hε.2 t]
  funext ω
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination ε t ω * hO

/-- Bilbiie, Ch 4, Table 1, p. 10: with `E_t c_{t+1} = p c_t` the THANK PE curve reads
`c = ω y - Ω_D r` with the indirect share `ω = (1-β(1-λχ))/(1-βδp(1-λχ))` and direct effect
`Ω_D = σβ(1-λ)/(1-βδp(1-λχ))`: the TANK objects at persistence `δp`. -/
theorem ae_table1_omega {s σ β p lam χ c y r : ℝ}
    (hD : 1 - β * (delta s lam χ * p) * (1 - lam * χ) ≠ 0)
    (hpe : c = (1 - β * (1 - lam * χ)) * y - (1 - lam) * β * σ * r +
      β * delta s lam χ * (1 - lam * χ) * (p * c)) :
    c = peSlope β (delta s lam χ * p) lam χ * y - peShift σ β (delta s lam χ * p) lam χ * r := by
  unfold peSlope peShift
  set D := delta s lam χ
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, eq_div_iff hD]
  linear_combination hpe

/-- Bilbiie, Ch 4, Table 1, pp. 10–11: the THANK NK cross: `Ω = Ω_D/(1-ω)` at persistence `δp`
(`β ≠ 0`, `λχ ≠ 1`, `δp ≠ 1`, `1-βδp(1-λχ) ≠ 0`). -/
theorem ae_table1_cross {s σ β p lam χ : ℝ} (hβ : β ≠ 0) (hlc : 1 - lam * χ ≠ 0)
    (hdp : delta s lam χ * p ≠ 1) (hD : 1 - β * (delta s lam χ * p) * (1 - lam * χ) ≠ 0) :
    totalEffect σ (delta s lam χ * p) lam χ =
      peShift σ β (delta s lam χ * p) lam χ / (1 - peSlope β (delta s lam χ * p) lam χ) :=
  core_totalEffect_eq_div hβ hlc hdp hD

/-- Bilbiie, Ch 4, p. 11: for a purely transitory shock (`p = 0`) the THANK multiplier and
indirect share are the TANK ones. -/
theorem ae_table1_p_zero (s σ β lam χ : ℝ) :
    totalEffect σ (delta s lam χ * 0) lam χ = totalEffect σ 0 lam χ ∧
      peSlope β (delta s lam χ * 0) lam χ = peSlope β 0 lam χ := by
  simp

/-- Bilbiie, Ch 4, p. 11: for a persistent shock (`0 < p < 1`, `δp < 1`) and `σ > 0`, `λ < 1`,
`λχ < 1`, the THANK multiplier exceeds the TANK one iff `δ > 1`: `δ` acts like extra
persistence. -/
theorem ae_table1_Omega_gt_iff {s σ p lam χ : ℝ} (hσ : 0 < σ) (hlam : lam < 1)
    (hlc : lam * χ < 1) (hp0 : 0 < p) (hp1 : p < 1) (hdp : delta s lam χ * p < 1) :
    totalEffect σ p lam χ < totalEffect σ (delta s lam χ * p) lam χ ↔ 1 < delta s lam χ := by
  have ha : 0 < (1 - lam) / (1 - lam * χ) := div_pos (by linarith) (by linarith)
  unfold totalEffect
  rw [mul_lt_mul_iff_of_pos_right ha, div_lt_div_iff_of_pos_left hσ (by linarith)
    (by linarith)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Bilbiie, Ch 4, p. 11: with `0 < β(1-λχ) < 1`, `p > 0` and `βδp(1-λχ) < 1`, the THANK
indirect share exceeds the TANK one iff `δ > 1`. -/
theorem ae_table1_omega_gt_iff {s β p lam χ : ℝ} (hB0 : 0 < β * (1 - lam * χ))
    (hB1 : β * (1 - lam * χ) < 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hdp : β * (delta s lam χ * p) * (1 - lam * χ) < 1) :
    peSlope β p lam χ < peSlope β (delta s lam χ * p) lam χ ↔ 1 < delta s lam χ := by
  have hBp : 0 < 1 - β * p * (1 - lam * χ) := by nlinarith
  have hpos : 0 < β * (1 - lam * χ) * p := mul_pos hB0 hp0
  unfold peSlope
  rw [div_lt_div_iff_of_pos_left (by linarith) hBp (by linarith)]
  set D := delta s lam χ
  constructor
  · intro h
    by_contra hc
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp hc) hpos.le]
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h hpos]

/-- Bilbiie, Ch 4, Table 2, p. 11 (KMV row, TANK): the implied `χ = 1.48`, `λ = 0.41` give the
multiplier ratio `Ω/Ω* = (1-λ)/(1-λχ) ∈ (1.50, 1.501)`, matching the printed `1.5`. -/
theorem ae_table2_kmv_tank :
    1.5 < eulerCoef 1 0.41 1.48 ∧ eulerCoef 1 0.41 1.48 < 1.501 := by
  norm_num [eulerCoef]

/-- Bilbiie, Ch 4, Table 2, p. 11 (MNS row, THANK, one period ahead): with `χ = 0.3`,
`λ = 0.21`, `1-s = 0.04`, `(1-λ)/(1-λχ)·δ ∈ (0.81, 0.82)` (printed `0.8`). -/
theorem ae_table2_mns_one :
    0.81 < eulerCoef 1 0.21 0.3 * delta 0.96 0.21 0.3 ∧
      eulerCoef 1 0.21 0.3 * delta 0.96 0.21 0.3 < 0.82 := by
  norm_num [eulerCoef, delta]

/-- Bilbiie, Ch 4, Table 2, p. 11 (MNS row, THANK, twenty periods ahead): with the same
parameters, `(1-λ)/(1-λχ)·δ²⁰ ∈ (0.45, 0.47)`, not the printed `0.4`. -/
theorem ae_table2_mns_twenty :
    0.45 < eulerCoef 1 0.21 0.3 * delta 0.96 0.21 0.3 ^ 20 ∧
      eulerCoef 1 0.21 0.3 * delta 0.96 0.21 0.3 ^ 20 < 0.47 := by
  norm_num [eulerCoef, delta]

end Bilbiie.THANK

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Income inequality and risk: the conditional variance and its cyclicality

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 4, "Income Inequality and Risk: Cyclicality",
pp. 6–7, and the self-insurance Euler equation, p. 5. Conditional on being a saver, next period's
log income is `ln Y^S` with probability `s` and `ln Y^H` with probability `1-s`; with inequality
`Γ = Y^S/Y^H` its variance is `s(1-s)(ln Γ)²`. With `s = s(Y)` and `Γ = Γ(Y)` the derivative
splits into a pure-risk (skewness) term and an inequality term.

The variances are derived "in the appendix of Bilbiie (2018)" (fn 4), which is not available;
they are derived here from the two-point distribution.

## Main results

* `rk_var_two_point`, `rk_var_log` (p. 6): the variance of a two-point distribution,
  `s a² + (1-s) b² - (s a + (1-s) b)² = s(1-s)(a-b)²`, and for log income
  `s(1-s)(ln Γ)²` (`condVar`).
* `rk_no_risk` (p. 7): no income risk when `s = 1` or `s = 0`, and none in levels when `Γ = 1`.
* `rk_hasDerivAt` (p. 7): for differentiable `s(Y)`, `Γ(Y) > 0`,
  `d var/dY = s_Y(1-2s)(ln Γ)² + s(1-s)·2 ln Γ·Γ_Y/Γ`; `rk_bracket`: the book's bracketed form
  `(1-s)/Y {(-s_Y Y/(1-s))(2s-1)(ln Γ)² + (Γ_Y Y/Γ) s·2 ln Γ}`; `rk_two_log`: `2 ln Γ = ln(Γ²)`.
* `rk_printed_ineq_false`, `rk_printed_risk_false` (p. 7, printed errors): read as
  `(Γ_Y Y/Γ) s (ln Γ)²` the inequality term is wrong, and the pure-risk term
  `(-s_Y/(1-s))(2s-1)(ln Γ)²` misses a factor `Y`.
* `rk_acyclical`, `rk_gammaY_one_false` (p. 7, corrected): with acyclical inequality `Γ_Y = 0`
  only the pure-risk term remains; at `Γ_Y = 1` (as printed) the inequality term is not zero.
* `rk_sY_zero`, `rk_gamma_one` (p. 7): with `s_Y = 0` only the inequality term remains; at
  `Γ = 1` the variance is acyclical to first order.
* `rk_pure_risk_neg`, `rk_ineq_neg` (p. 7): with `s > 1/2` and `s_Y > 0` the pure-risk term is
  negative (countercyclical); with `Γ > 1` and `Γ_Y < 0` the inequality term is negative.
* `rk_marginal_utility`, `rk_euler_residual_zero`, `rk_euler_loglin`, `rk_euler_loglin_iff`
  (p. 5, p. 8): log-linearising the self-insurance Euler equation
  `(C^S_t)^{-1/σ} = βE_t(1+r_t)[s(C^S_{t+1})^{-1/σ} + (1-s)(C^H_{t+1})^{-1/σ}]` around a
  symmetric steady state (`C^S = C^H`, `β(1+r) = 1`) gives
  `c^S_t = s c^S_{t+1} + (1-s) c^H_{t+1} - σ r_t`.

## Departures

* p. 7: the inequality term is printed `(Γ_Y Y/Γ) s ln(Γ)²`. Read as `(ln Γ)²` (the notation of
  the first term) it is wrong; it must be `2 ln Γ`, which is `ln(Γ²)` — so the printed formula
  is right only if `ln(Γ)²` means `ln(Γ²)`. The pure-risk term is printed
  `(-s_Y/(1-s))(2s-1)(ln Γ)²` inside `(1-s)/Y {…}`; it must be `(-s_Y Y/(1-s))(2s-1)(ln Γ)²`
  (the elasticity `s_Y Y/(1-s)` of p. 12).
* p. 7: "When inequality is acyclical `Γ_Y = 1`" should be `Γ_Y = 0`.
* p. 7: "no income risk when `s = 0` … `λ = 1/2`": see `mk_s_zero_eq_half_iff` (needs `h = 0`).
* p. 5: the log-linearisation is done along one-dimensional perturbations (the first-order
  condition of the residual), with expectations dropped (the residual is linear in the
  perturbations, so `E_t` passes through).
-/

namespace Bilbiie.THANK

/-- Bilbiie, Ch 4, p. 6: the conditional variance of log income of a saver,
`s(1-s)(ln Γ)²`. -/
noncomputable def condVar (s Γ : ℝ) : ℝ := s * (1 - s) * Real.log Γ ^ 2

/-- Bilbiie, Ch 4, p. 6: the variance of a two-point distribution (`a` with probability `s`,
`b` with probability `1-s`) is `s(1-s)(a-b)²`. -/
theorem rk_var_two_point (s a b : ℝ) :
    s * a ^ 2 + (1 - s) * b ^ 2 - (s * a + (1 - s) * b) ^ 2 = s * (1 - s) * (a - b) ^ 2 := by
  ring

/-- Bilbiie, Ch 4, p. 6 (derivation in the absent appendix of Bilbiie 2018): with log income
`ln Y^S` (prob. `s`) or `ln Y^H` (prob. `1-s`), `Y^S, Y^H > 0`, the conditional variance is
`s(1-s)(ln Γ)²` with `Γ = Y^S/Y^H`. -/
theorem rk_var_log {s YS YH : ℝ} (hS : 0 < YS) (hH : 0 < YH) :
    s * Real.log YS ^ 2 + (1 - s) * Real.log YH ^ 2 -
      (s * Real.log YS + (1 - s) * Real.log YH) ^ 2 = condVar s (YS / YH) := by
  rw [rk_var_two_point, condVar, Real.log_div hS.ne' hH.ne']

/-- Bilbiie, Ch 4, p. 7: no income risk in TANK (`s = 1`) or with deterministic oscillation
(`s = 0`), and no risk in levels without inequality (`Γ = 1`). -/
theorem rk_no_risk (s Γ : ℝ) : condVar 1 Γ = 0 ∧ condVar 0 Γ = 0 ∧ condVar s 1 = 0 := by
  simp [condVar]

/-- Bilbiie, Ch 4, p. 7: for `s(Y)`, `Γ(Y)` differentiable at `Y` with `Γ(Y) > 0`,
`d var/dY = s_Y(1-2s)(ln Γ)² + s(1-s)·2 ln Γ·Γ_Y/Γ`. -/
theorem rk_hasDerivAt {sF ΓF : ℝ → ℝ} {Y sY ΓY : ℝ} (hs : HasDerivAt sF sY Y)
    (hΓ : HasDerivAt ΓF ΓY Y) (hΓ0 : 0 < ΓF Y) :
    HasDerivAt (fun y => condVar (sF y) (ΓF y))
      (sY * (1 - 2 * sF Y) * Real.log (ΓF Y) ^ 2 +
        sF Y * (1 - sF Y) * (2 * Real.log (ΓF Y) * ΓY / ΓF Y)) Y := by
  have h1 : HasDerivAt (fun y => 1 - sF y) (0 - sY) Y := (hasDerivAt_const Y 1).sub hs
  have hl : HasDerivAt (fun y => Real.log (ΓF y)) (ΓY / ΓF Y) Y := hΓ.log hΓ0.ne'
  have hl2 := hl.pow 2
  have h := (hs.mul h1).mul hl2
  unfold condVar
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  push_cast
  ring

/-- Bilbiie, Ch 4, p. 7: the derivative in the book's bracketed form (for `Y ≠ 0`, `s ≠ 1`,
`Γ ≠ 0`), `(1-s)/Y {(-s_Y Y/(1-s))(2s-1)(ln Γ)² + (Γ_Y Y/Γ) s·2 ln Γ}`. -/
theorem rk_bracket {s sY Γ ΓY Y : ℝ} (hY : Y ≠ 0) (hs : s ≠ 1) (hΓ : Γ ≠ 0) :
    sY * (1 - 2 * s) * Real.log Γ ^ 2 + s * (1 - s) * (2 * Real.log Γ * ΓY / Γ) =
      (1 - s) / Y * ((-sY * Y / (1 - s)) * (2 * s - 1) * Real.log Γ ^ 2 +
        ΓY * Y / Γ * s * (2 * Real.log Γ)) := by
  have h1 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  field_simp
  ring

/-- Bilbiie, Ch 4, p. 7: `2 ln Γ = ln(Γ²)`: the printed `ln(Γ)²` gives the right inequality term
only when read as `ln(Γ²)`. -/
theorem rk_two_log (Γ : ℝ) : 2 * Real.log Γ = Real.log (Γ ^ 2) := by
  rw [Real.log_pow]
  norm_num

/-- Bilbiie, Ch 4, p. 7: the printed derivative, with the inequality term read as
`(Γ_Y Y/Γ) s (ln Γ)²` and the pure-risk term `(-s_Y/(1-s))(2s-1)(ln Γ)²`. -/
noncomputable def printedDVar (s sY Γ ΓY Y : ℝ) : ℝ :=
  (1 - s) / Y * ((-sY / (1 - s)) * (2 * s - 1) * Real.log Γ ^ 2 +
    ΓY * Y / Γ * s * Real.log Γ ^ 2)

/-- Bilbiie, Ch 4, p. 7 (printed error, inequality term): with `s ≡ 1/2` and `Γ(Y) = Y`, at
`Y = e` the variance has derivative `1/(2e)`, while the printed formula with `(ln Γ)²` gives
`1/(4e)`. -/
theorem rk_printed_ineq_false :
    HasDerivAt (fun y => condVar ((fun _ => (1 : ℝ) / 2) y) (id y)) (1 / (2 * Real.exp 1))
      (Real.exp 1) ∧
      printedDVar (1 / 2) 0 (Real.exp 1) 1 (Real.exp 1) ≠ 1 / (2 * Real.exp 1) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  constructor
  · have h := rk_hasDerivAt (sF := fun _ => (1 : ℝ) / 2) (ΓF := id) (sY := 0)
      (hasDerivAt_const (Real.exp 1) _) (hasDerivAt_id (Real.exp 1)) he
    have hl : Real.log (id (Real.exp 1)) = 1 := Real.log_exp 1
    rw [hl] at h
    refine h.congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  · unfold printedDVar
    rw [Real.log_exp]
    field_simp
    norm_num

/-- Bilbiie, Ch 4, p. 7 (printed error, pure-risk term): with `s(Y) = Y/8` and `Γ ≡ e`, at
`Y = 2` the variance has derivative `1/16`, while the printed formula gives `1/32` (the term
misses a factor `Y`). -/
theorem rk_printed_risk_false :
    HasDerivAt (fun y => condVar ((fun y : ℝ => y / 8) y) ((fun _ => Real.exp 1) y)) (1 / 16) 2 ∧
      printedDVar (2 / 8) (1 / 8) (Real.exp 1) 0 2 ≠ 1 / 16 := by
  constructor
  · refine (rk_hasDerivAt ((hasDerivAt_id (2 : ℝ)).div_const 8) (hasDerivAt_const _ _)
      (Real.exp_pos 1)).congr_deriv ?_
    simp only [Real.log_exp]
    norm_num
  · unfold printedDVar
    rw [Real.log_exp]
    norm_num

/-- Bilbiie, Ch 4, p. 7 (corrected): with acyclical inequality, `Γ_Y = 0` (printed `Γ_Y = 1`),
only the pure-risk term remains: `d var/dY = s_Y(1-2s)(ln Γ)²`. -/
theorem rk_acyclical (s sY Γ : ℝ) :
    sY * (1 - 2 * s) * Real.log Γ ^ 2 + s * (1 - s) * (2 * Real.log Γ * 0 / Γ) =
      sY * (1 - 2 * s) * Real.log Γ ^ 2 := by
  simp

/-- Bilbiie, Ch 4, p. 7 (printed error): at the printed `Γ_Y = 1` the inequality term
`s(1-s)·2 ln Γ/Γ` does not vanish (for `0 < s < 1`, `Γ > 0`, `Γ ≠ 1`). -/
theorem rk_gammaY_one_false {s Γ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hΓ0 : 0 < Γ) (hΓ1 : Γ ≠ 1) :
    s * (1 - s) * (2 * Real.log Γ * 1 / Γ) ≠ 0 := by
  have hl : Real.log Γ ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h | h | h <;> [linarith; exact hΓ1 h; linarith]
  have : 1 - s ≠ 0 := by linarith
  have : s ≠ 0 := hs0.ne'
  positivity

/-- Bilbiie, Ch 4, p. 7: with constant transition probabilities (`s_Y = 0`) only the inequality
term remains. -/
theorem rk_sY_zero (s Γ ΓY : ℝ) :
    0 * (1 - 2 * s) * Real.log Γ ^ 2 + s * (1 - s) * (2 * Real.log Γ * ΓY / Γ) =
      s * (1 - s) * (2 * Real.log Γ * ΓY / Γ) := by
  ring

/-- Bilbiie, Ch 4, p. 7: without inequality in levels (`Γ = 1`) income risk is acyclical to first
order: the derivative is zero. -/
theorem rk_gamma_one (s sY ΓY : ℝ) :
    sY * (1 - 2 * s) * Real.log 1 ^ 2 + s * (1 - s) * (2 * Real.log 1 * ΓY / 1) = 0 := by
  simp

/-- Bilbiie, Ch 4, p. 7: with negative skewness (`s > 1/2`) and `s_Y > 0` the pure-risk term is
negative (pure risk countercyclical), for `Γ > 0`, `Γ ≠ 1`. -/
theorem rk_pure_risk_neg {s sY Γ : ℝ} (hs : 1 / 2 < s) (hsY : 0 < sY) (hΓ0 : 0 < Γ)
    (hΓ1 : Γ ≠ 1) : sY * (1 - 2 * s) * Real.log Γ ^ 2 < 0 := by
  have hl : Real.log Γ ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h | h | h <;> [linarith; exact hΓ1 h; linarith]
  have h2 : 0 < Real.log Γ ^ 2 := by positivity
  have : sY * (1 - 2 * s) < 0 := mul_neg_of_pos_of_neg hsY (by linarith)
  exact mul_neg_of_neg_of_pos this h2

/-- Bilbiie, Ch 4, p. 7: with steady-state inequality `Γ > 1`, `0 < s < 1` and countercyclical
inequality `Γ_Y < 0`, the inequality term is negative (risk more countercyclical). -/
theorem rk_ineq_neg {s Γ ΓY : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hΓ : 1 < Γ) (hΓY : ΓY < 0) :
    s * (1 - s) * (2 * Real.log Γ * ΓY / Γ) < 0 := by
  have hl : 0 < Real.log Γ := Real.log_pos hΓ
  have h1 : 0 < s * (1 - s) := mul_pos hs0 (by linarith)
  have h2 : 2 * Real.log Γ * ΓY / Γ < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hΓY) (by linarith)
  exact mul_neg_of_pos_of_neg h1 h2

/-- Bilbiie, Ch 4, p. 5: CRRA marginal utility in logs, `C^{-1/σ} = exp(-(ln C)/σ)` for `C > 0`.
-/
theorem rk_marginal_utility {C σ : ℝ} (hC : 0 < C) :
    C ^ (-1 / σ) = Real.exp (-(Real.log C) / σ) := by
  rw [Real.rpow_def_of_pos hC]
  ring_nf

/-- Bilbiie, Ch 4, p. 5: the self-insurance Euler residual along a perturbation `ε` of a steady
state with `ln C^S = ln C^H = k` and `β(1+r) = 1`: log consumption `k + εa` today, `k + εb`
(saver) and `k + εd` (hand-to-mouth) tomorrow, and `ln β(1+r_t) = ερ`. -/
noncomputable def eulerResidual (σ s k a b d ρ ε : ℝ) : ℝ :=
  Real.exp (-(k + ε * a) / σ) -
    Real.exp (ε * ρ) * (s * Real.exp (-(k + ε * b) / σ) + (1 - s) * Real.exp (-(k + ε * d) / σ))

/-- Bilbiie, Ch 4, p. 5: the symmetric steady state solves the self-insurance Euler equation. -/
theorem rk_euler_residual_zero (σ s k a b d ρ : ℝ) : eulerResidual σ s k a b d ρ 0 = 0 := by
  simp [eulerResidual]
  ring

/-- Bilbiie, Ch 4, pp. 5, 8: the derivative of the Euler residual at the steady state is
`exp(-k/σ)·((s b + (1-s) d - a)/σ - ρ)`. -/
theorem rk_euler_loglin (σ s k a b d ρ : ℝ) :
    HasDerivAt (eulerResidual σ s k a b d ρ)
      (Real.exp (-k / σ) * ((s * b + (1 - s) * d - a) / σ - ρ)) 0 := by
  have hx : ∀ c : ℝ, HasDerivAt (fun ε : ℝ => Real.exp (-(k + ε * c) / σ))
      (Real.exp (-(k + 0 * c) / σ) * (-c / σ)) 0 := fun c =>
    (((hasDerivAt_mul_const c).const_add k).neg.div_const σ).exp
  have hr : HasDerivAt (fun ε : ℝ => Real.exp (ε * ρ)) (Real.exp (0 * ρ) * ρ) 0 :=
    (hasDerivAt_mul_const ρ).exp
  have h := (hx a).sub (hr.mul (((hx b).const_mul s).add ((hx d).const_mul (1 - s))))
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, zero_mul, add_zero, Real.exp_zero, one_mul]
  ring

/-- Bilbiie, Ch 4, p. 8: the first-order condition of the Euler residual is the log-linear
self-insurance Euler equation: the derivative vanishes iff `a = s b + (1-s) d - σρ`
(for `σ ≠ 0`). -/
theorem rk_euler_loglin_iff {σ s k a b d ρ : ℝ} (hσ : σ ≠ 0) :
    Real.exp (-k / σ) * ((s * b + (1 - s) * d - a) / σ - ρ) = 0 ↔
      a = s * b + (1 - s) * d - σ * ρ := by
  rw [mul_eq_zero, or_iff_right (Real.exp_pos _).ne']
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp
    ring

end Bilbiie.THANK

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Cyclical risk and the decompositions of the aggregate Euler equation

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 4, "A Different Cyclical-Risk Channel"
(pp. 12–13) and "The Aggregate Euler Equation of THANK: Inequality and Risk" (pp. 14–16).
With a cyclical probability `1 - s(Y_{t+1})` and a steady state with inequality `Γ > 1`, the
aggregate Euler equation becomes `c_t = (δ̃ + η) E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t` with

* `1 - s̃ = (1-s)Γ^{1/σ}/(s + (1-s)Γ^{1/σ})` (`sTilde`),
* `δ̃ = 1 + (χ-1)(1-s̃)/(1-λχ)` (`deltaTilde`),
* `η = (s_Y Y/(1-s))(1-Γ^{-1/σ})(1-s̃)σ(1-λ)/(1-λχ)` (`eta`).

The book states this equation without derivation (Bilbiie 2024, appendix not available): `δ̃`,
`s̃` and `η` are taken here as definitions, written in `G = Γ^{1/σ}` (so `Γ^{-1/σ} = G⁻¹`,
`cr_rpow_neg`), and their identities and signs are proved. `e` stands for `s_Y Y`.

## Main results

* `cr_one_sub_sTilde`, `cr_deltaTilde_eq` (p. 12): `1 - s̃` as printed, and
  `δ̃ = δ + (Γ^{1/σ} - 1)(δ - 1)s̃`.
* `cr_rpow_neg`, `cr_one_lt_G` (p. 12): `Γ^{-1/σ} = (Γ^{1/σ})⁻¹`; `Γ > 1`, `σ > 0` give
  `Γ^{1/σ} > 1`.
* `cr_gamma_one` (p. 13): at `Γ = 1` (`G = 1`), `s̃ = s`, `δ̃ = δ` and `η = 0`: the pure-risk
  channel needs steady-state inequality.
* `cr_delta_lt_deltaTilde_iff` (p. 12): with `0 < s < 1`, `G > 1`, `δ̃ > δ` iff `δ > 1`.
* `cr_eta_pos_iff`, `cr_eta_neg_iff` (pp. 12–13): with `Γ > 1`, `η` has the sign of `s_Y`:
  countercyclical risk compounds, procyclical risk discounts.
* `cr_campbell_mankiw` (p. 13): at `χ = 1`, `δ̃ = δ = 1` but `η ≠ 0` (for `s_Y ≠ 0`, `Γ ≠ 1`).
* `eq_4_1` (eq. (1), p. 14): the wedge decomposition
  `c = E c' - σr - σλ(χ-1)/(1-λχ) r + (δ̃-1)E c' + ηE c'` is the cyclical-risk Euler equation.
* `eq_4_2` (eq. (2), p. 15, at `Γ = 1`): with `γ = c^S - c^H` and `c = λc^H + (1-λ)c^S` the
  self-insurance Euler equation is equivalent to
  `c_t = E_t c_{t+1} - σ r_t - λ(γ_t - E_t γ_{t+1}) - (1-s) E_t γ_{t+1}`, for any inequality
  process; `cr_eq2_tank`: with `γ = (1-χ)/(1-λ) c` this is the THANK aggregate Euler equation;
  `cr_ineq_one`: at `χ = 1` both wedges vanish.

## Departures

* p. 14: eq. (1) is printed with `δ` where the general model has `δ̃` (they agree at `Γ = 1`).
* p. 20, fn 8: "`δ̃ ≡ δ + η`" clashes with `δ̃` of p. 12, where `δ̃ + η` is the coefficient.
* p. 13: "the η in the TANK model" means THANK.
* p. 15: eq. (2) is derived here at `Γ = 1` (`λ̃ = λ`), where its third wedge
  `(Γ-1)s'(Y)E_t y_{t+1}` vanishes; the general case rests on the absent appendix of Bilbiie
  (2024). Also p. 15 "when transition probabilities are constant, `s'(Y)`" means `s'(Y) = 0`, and
  p. 16 "not on average `Γ - 1`" means `Γ ≠ 1`.
* p. 13: "η is proportional to the third derivative of the utility function, σ" is interpretive
  and not formalised.
-/

namespace Bilbiie.THANK

open Cochrane.KeynesianStickyPrices Bilbiie.TANK

/-- Bilbiie, Ch 4, p. 12: the risk-adjusted persistence `s̃ = s/(s + (1-s)G)`, `G = Γ^{1/σ}`. -/
noncomputable def sTilde (s G : ℝ) : ℝ := s / (s + (1 - s) * G)

/-- Bilbiie, Ch 4, p. 12: `δ̃ = 1 + (χ-1)(1-s̃)/(1-λχ)`. -/
noncomputable def deltaTilde (s lam χ G : ℝ) : ℝ := 1 + (χ - 1) * (1 - sTilde s G) / (1 - lam * χ)

/-- Bilbiie, Ch 4, p. 12: the pure cyclical-risk coefficient
`η = (e/(1-s))(1 - G⁻¹)(1-s̃)σ(1-λ)/(1-λχ)`, with `e = s_Y Y` and `G⁻¹ = Γ^{-1/σ}`. -/
noncomputable def eta (e s σ lam χ G : ℝ) : ℝ :=
  e / (1 - s) * (1 - G⁻¹) * (1 - sTilde s G) * σ * (1 - lam) / (1 - lam * χ)

/-- Bilbiie, Ch 4, p. 12: `Γ^{-1/σ} = (Γ^{1/σ})⁻¹` for `Γ ≥ 0`. -/
theorem cr_rpow_neg {Γ σ : ℝ} (hΓ : 0 ≤ Γ) : Γ ^ (-1 / σ) = (Γ ^ (1 / σ))⁻¹ := by
  rw [← Real.rpow_neg hΓ, neg_div]

/-- Bilbiie, Ch 4, p. 12: with steady-state inequality `Γ > 1` and `σ > 0`, `G = Γ^{1/σ} > 1`. -/
theorem cr_one_lt_G {Γ σ : ℝ} (hΓ : 1 < Γ) (hσ : 0 < σ) : 1 < Γ ^ (1 / σ) :=
  Real.one_lt_rpow hΓ (by positivity)

/-- Bilbiie, Ch 4, p. 12: `1 - s̃ = (1-s)G/(s + (1-s)G)`. -/
theorem cr_one_sub_sTilde {s G : ℝ} (hD : s + (1 - s) * G ≠ 0) :
    1 - sTilde s G = (1 - s) * G / (s + (1 - s) * G) := by
  unfold sTilde
  field_simp
  ring

/-- Bilbiie, Ch 4, p. 12: `δ̃ = δ + (G - 1)(δ - 1)s̃` (for `s + (1-s)G ≠ 0`). -/
theorem cr_deltaTilde_eq {s lam χ G : ℝ} (hD : s + (1 - s) * G ≠ 0) :
    deltaTilde s lam χ G = delta s lam χ + (G - 1) * (delta s lam χ - 1) * sTilde s G := by
  unfold deltaTilde delta sTilde
  field_simp
  ring

/-- Bilbiie, Ch 4, p. 13: without steady-state inequality (`G = 1`), `s̃ = s`, `δ̃ = δ` and
`η = 0`: the pure-risk channel operates only with inequality in levels. -/
theorem cr_gamma_one (e s σ lam χ : ℝ) :
    sTilde s 1 = s ∧ deltaTilde s lam χ 1 = delta s lam χ ∧ eta e s σ lam χ 1 = 0 := by
  have hs : sTilde s 1 = s := by simp [sTilde]
  refine ⟨hs, ?_, ?_⟩
  · simp [deltaTilde, delta, hs]
  · simp [eta]

/-- Bilbiie, Ch 4, p. 12: with risk (`0 < s < 1`) and steady-state inequality (`G > 1`), the
level of inequality adds compounding (`δ̃ > δ`) iff `δ > 1`. -/
theorem cr_delta_lt_deltaTilde_iff {s lam χ G : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hG : 1 < G) :
    delta s lam χ < deltaTilde s lam χ G ↔ 1 < delta s lam χ := by
  have hD : 0 < s + (1 - s) * G := by nlinarith
  have hst : 0 < sTilde s G := div_pos hs0 hD
  have hk : 0 < (G - 1) * sTilde s G := mul_pos (by linarith) hst
  rw [cr_deltaTilde_eq hD.ne']
  constructor
  · intro h
    by_contra hc
    nlinarith [mul_le_mul_of_nonneg_left (sub_nonpos.mpr (not_lt.mp hc)) hk.le]
  · intro h
    nlinarith [mul_pos hk (sub_pos.mpr h)]

/-- Bilbiie, Ch 4, p. 12: under the maintained signs (`s < 1`, `G > 1`, `σ > 0`, `λ < 1`,
`λχ < 1`) the coefficient multiplying `s_Y Y` in `η` is positive. -/
theorem cr_eta_coef_pos {s σ lam χ G : ℝ} (hs1 : s < 1) (hG : 1 < G)
    (hσ : 0 < σ) (hlam : lam < 1) (hlc : lam * χ < 1) :
    0 < 1 / (1 - s) * (1 - G⁻¹) * (1 - sTilde s G) * σ * (1 - lam) / (1 - lam * χ) := by
  have hD : 0 < s + (1 - s) * G := by nlinarith
  have h1 : 0 < 1 - G⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hG)
  have h2 : 0 < 1 - sTilde s G := by
    rw [cr_one_sub_sTilde hD.ne']
    exact div_pos (mul_pos (by linarith) (by linarith)) hD
  have h3 : 0 < 1 / (1 - s) := by
    have : 0 < 1 - s := by linarith
    positivity
  have h4 : 0 < 1 - lam := by linarith
  have h5 : 0 < 1 - lam * χ := by linarith
  positivity

/-- Bilbiie, Ch 4, p. 12: `η = s_Y Y · K` with `K` the coefficient of `cr_eta_coef_pos`. -/
theorem cr_eta_eq_mul (e s σ lam χ G : ℝ) :
    eta e s σ lam χ G =
      e * (1 / (1 - s) * (1 - G⁻¹) * (1 - sTilde s G) * σ * (1 - lam) / (1 - lam * χ)) := by
  unfold eta
  ring

/-- Bilbiie, Ch 4, pp. 12–13: with `Γ > 1` (and the maintained signs), countercyclical risk
`s_Y > 0` is exactly `η > 0` (more compounding). -/
theorem cr_eta_pos_iff {e s σ lam χ G : ℝ} (hs1 : s < 1) (hG : 1 < G)
    (hσ : 0 < σ) (hlam : lam < 1) (hlc : lam * χ < 1) :
    0 < eta e s σ lam χ G ↔ 0 < e := by
  rw [cr_eta_eq_mul]
  exact mul_pos_iff_of_pos_right (cr_eta_coef_pos hs1 hG hσ hlam hlc)

/-- Bilbiie, Ch 4, p. 13: with `Γ > 1`, procyclical risk `s_Y < 0` is exactly `η < 0` (more
discounting). -/
theorem cr_eta_neg_iff {e s σ lam χ G : ℝ} (hs1 : s < 1) (hG : 1 < G)
    (hσ : 0 < σ) (hlam : lam < 1) (hlc : lam * χ < 1) :
    eta e s σ lam χ G < 0 ↔ e < 0 := by
  rw [cr_eta_eq_mul]
  have hK := cr_eta_coef_pos hs1 hG hσ hlam hlc
  constructor
  · intro h
    by_contra hc
    nlinarith [mul_nonneg (not_lt.mp hc) hK.le]
  · intro h
    exact mul_neg_of_neg_of_pos h hK

/-- Bilbiie, Ch 4, p. 13: in the Campbell–Mankiw benchmark `χ = 1` the inequality channel is
off (`δ̃ = δ = 1`) but the cyclical-risk channel still operates: `η ≠ 0` for `s_Y Y ≠ 0`,
`G > 1` and the maintained signs. -/
theorem cr_campbell_mankiw {e s σ lam G : ℝ} (hs1 : s < 1) (hG : 1 < G)
    (hσ : 0 < σ) (hlam : lam < 1) (he : e ≠ 0) :
    deltaTilde s lam 1 G = 1 ∧ delta s lam 1 = 1 ∧ eta e s σ lam 1 G ≠ 0 := by
  refine ⟨by simp [deltaTilde], by simp [delta], ?_⟩
  rw [cr_eta_eq_mul]
  exact mul_ne_zero he (cr_eta_coef_pos hs1 hG hσ hlam (by linarith)).ne'

/-- Bilbiie, Ch 4, eq. (1), p. 14: the wedge decomposition. For `λχ ≠ 1`,
`E c' - σr - σλ(χ-1)/(1-λχ) r + (δ̃-1)E c' + ηE c' = (δ̃+η)E c' - σ(1-λ)/(1-λχ) r`: RANK, the
TANK cyclical-inequality wedge, the THANK inequality-and-risk wedge and the pure cyclical-risk
wedge add up to the aggregate Euler equation. -/
theorem eq_4_1 {σ lam χ Dt η Ec r : ℝ} (hlc : 1 - lam * χ ≠ 0) :
    Ec - σ * r - σ * (lam * (χ - 1) / (1 - lam * χ)) * r + (Dt - 1) * Ec + η * Ec =
      (Dt + η) * Ec - eulerCoef σ lam χ * r := by
  unfold eulerCoef
  field_simp
  ring

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 4, eq. (2), p. 15 (at `Γ = 1`, where `λ̃ = λ`): with `c = λc^H + (1-λ)c^S` and
consumption inequality `γ = c^S - c^H` at every date, the self-insurance Euler equation
`c^S_t = s E_t c^S_{t+1} + (1-s) E_t c^H_{t+1} - σ r_t` holds at `t` iff
`c_t = E_t c_{t+1} - σ r_t - λ(γ_t - E_t γ_{t+1}) - (1-s) E_t γ_{t+1}`, whatever determines
inequality. -/
theorem eq_4_2 {s σ lam : ℝ} {c cH cS γ r : ℕ → Ω → ℝ}
    (hagg : ∀ t, c t = lam • cH t + (1 - lam) • cS t) (hγ : ∀ t, γ t = cS t - cH t) (t : ℕ) :
    cS t = s • 𝔼.E t (cS (t + 1)) + (1 - s) • 𝔼.E t (cH (t + 1)) - σ • r t ↔
      c t = 𝔼.E t (c (t + 1)) - σ • r t - lam • (γ t - 𝔼.E t (γ (t + 1))) -
        (1 - s) • 𝔼.E t (γ (t + 1)) := by
  have hE : 𝔼.E t (c (t + 1)) = lam • 𝔼.E t (cH (t + 1)) + (1 - lam) • 𝔼.E t (cS (t + 1)) := by
    rw [hagg (t + 1), map_add, map_smul, map_smul]
  have hEγ : 𝔼.E t (γ (t + 1)) = 𝔼.E t (cS (t + 1)) - 𝔼.E t (cH (t + 1)) := by
    rw [hγ (t + 1), map_sub]
  rw [hagg t, hγ t, hE, hEγ, funext_iff, funext_iff]
  refine forall_congr' fun ω => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> linear_combination h

/-- Bilbiie, Ch 4, pp. 14–15: in THANK, where `γ = (1-χ)/(1-λ) c` (Ch 3, eq. (1)), the form (2)
`c = E c' - σr - λ(γ - Eγ') - (1-s)Eγ'` is the aggregate Euler equation
`c = δ E c' - σ(1-λ)/(1-λχ) r` (`λ ≠ 1`, `λχ ≠ 1`). -/
theorem cr_eq2_tank {s σ lam χ c Ec r : ℝ} (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0) :
    c = Ec - σ * r - lam * (ineqCoef lam χ * c - ineqCoef lam χ * Ec) -
        (1 - s) * (ineqCoef lam χ * Ec) ↔
      c = delta s lam χ * Ec - eulerCoef σ lam χ * r := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have hk : ineqCoef lam χ * (1 - lam) = 1 - χ := by unfold ineqCoef; field_simp
  have hδ := ae_delta_mul (s := s) hlc
  have ha : eulerCoef σ lam χ * (1 - lam * χ) = σ * (1 - lam) := by
    unfold eulerCoef; field_simp
  set k := ineqCoef lam χ
  set D := delta s lam χ
  set a := eulerCoef σ lam χ
  constructor
  · intro h
    apply mul_left_cancel₀ hlc
    linear_combination (1 - lam) * h - (lam * c - lam * Ec + (1 - s) * Ec) * hk - Ec * hδ +
      r * ha
  · intro h
    apply mul_left_cancel₀ h1
    linear_combination (1 - lam * χ) * h + (lam * c - lam * Ec + (1 - s) * Ec) * hk + Ec * hδ -
      r * ha

/-- Bilbiie, Ch 4, p. 16: in the Campbell–Mankiw benchmark `χ = 1` consumption inequality is
acyclical (`(1-χ)/(1-λ) = 0`), so the first two wedges of eq. (2) vanish. -/
theorem cr_ineq_one (lam : ℝ) : ineqCoef lam 1 = 0 := by
  simp [ineqCoef]

end Bilbiie.THANK

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The three-equation THANK model: determinacy and the HANK Taylor principle

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 4, "The Three-Equation THANK Model",
pp. 19–21. With `c_t = δ E_t c_{t+1} - a(i_t - E_t π_{t+1})`, `a = σ(1-λ)/(1-λχ)`, the static
Phillips curve `π_t = κ c_t` and the rule `i_t = φ π_t`, consumption obeys the one-equation THANK
model `(1 + φκa) c_t = (δ + κa) E_t c_{t+1}`. By the scalar determinacy theorem of the Cochrane
`KeynesianStickyPrices` project (`scalar_determinate_iff`), the equilibrium is determinate iff
`|δ + κa| < |1 + φκa|`; in the region `κ, a > 0`, `φ ≥ 0`, `δ + κa ≥ 0` this is the HANK Taylor
principle `φ > 1 + (δ-1)/(κa)`, and under a peg `δ + κa < 1`.

The book writes `θ` for `σ` in this section (pp. 20–23; `θ` is never defined); we use `σ`.

## Main results

* `dt_one_equation` (p. 20): the three equations give the scalar equation
  `(1 + φκa) c_t = (δ + κa) E_t c_{t+1}`.
* `dt_determinate_iff` (p. 20): determinacy iff `|δ + κa| < |1 + φκa|`.
* `dt_hank_taylor_iff` (p. 20): for `κ, a > 0`, `φ ≥ 0`, `δ + κa ≥ 0`, determinacy iff
  `φ > 1 + (δ-1)/(κa)`.
* `dt_tank` (p. 20): with `δ = 1` (TANK) the threshold is the Taylor principle `φ > 1`.
* `dt_taylor_sufficient_iff` (p. 20): the Taylor principle `φ > 1` suffices iff `δ ≤ 1`;
  `dt_threshold_gt_one_iff` (pp. 20–21): the threshold exceeds one iff `δ > 1`, iff `χ > 1` with
  risk (`s < 1`, `λχ < 1`).
* `dt_peg_iff`, `dt_peg_discounting`, `dt_peg_rank` (p. 21): under a peg determinacy iff
  `δ + κa < 1`, which needs discounting `δ < 1` (procyclical inequality `χ < 1`) when `κa > 0`;
  in RANK/TANK (`δ = 1`) the peg is indeterminate (Sargent–Wallace).

## Departures

* p. 20: "determinacy requires that the coefficient on expected future consumption is less than
  one" — in absolute value; the HANK Taylor principle is the exact condition only in the region
  `δ + κa ≥ 0` (`dt_hank_taylor_iff`), the general one is `dt_determinate_iff`.
-/

namespace Bilbiie.THANK

open Cochrane.KeynesianStickyPrices

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 4, p. 20: substituting `π_t = κ c_t` and `i_t = φ π_t` into
`c_t = δ E_t c_{t+1} - a(i_t - E_t π_{t+1})` gives the one-equation THANK model
`(1 + φκa) c_t = (δ + κa) E_t c_{t+1}`. -/
theorem dt_one_equation {δ a κ φ : ℝ} {c π i : ℕ → Ω → ℝ}
    (heu : ∀ t, c t = δ • 𝔼.E t (c (t + 1)) - a • (i t - 𝔼.E t (π (t + 1))))
    (hpc : ∀ t, π t = κ • c t) (hrule : ∀ t, i t = φ • π t) :
    ForwardSolution.ScalarEq 𝔼 (1 + φ * κ * a) (δ + κ * a) 0 c := by
  intro t
  have h := heu t
  rw [hrule t, hpc t, hpc (t + 1), map_smul] at h
  rw [Pi.zero_apply, add_zero]
  funext ω
  have e := congrFun h ω
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
  linear_combination e

/-- Bilbiie, Ch 4, p. 20: the one-equation THANK model has exactly one bounded solution for every
bounded adapted forcing iff `|δ + κa| < |1 + φκa|` (Cochrane project, `scalar_determinate_iff`).
-/
theorem dt_determinate_iff [Nonempty Ω] {δ a κ φ : ℝ}
    (hAB : 1 + φ * κ * a ≠ 0 ∨ δ + κ * a ≠ 0) :
    (∀ f : ℕ → Ω → ℝ, BoundedProc f → 𝔼.Adapted f →
      ∃! z, BoundedProc z ∧ ForwardSolution.ScalarEq 𝔼 (1 + φ * κ * a) (δ + κ * a) f z) ↔
      |δ + κ * a| < |1 + φ * κ * a| :=
  ForwardSolution.scalar_determinate_iff 𝔼 hAB

/-- Bilbiie, Ch 4, p. 20: the HANK Taylor principle. For `κ, a > 0`, `φ ≥ 0` and `δ + κa ≥ 0`,
`|δ + κa| < |1 + φκa|` iff `φ > 1 + (δ-1)/(κa)`. -/
theorem dt_hank_taylor_iff {δ a κ φ : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hφ : 0 ≤ φ)
    (hv : 0 ≤ δ + κ * a) :
    |δ + κ * a| < |1 + φ * κ * a| ↔ 1 + (δ - 1) / (κ * a) < φ := by
  have hka : 0 < κ * a := mul_pos hκ ha
  have hA : 0 ≤ 1 + φ * κ * a := by
    have : 0 ≤ φ * κ * a := by rw [mul_assoc]; exact mul_nonneg hφ hka.le
    linarith
  rw [abs_of_nonneg hv, abs_of_nonneg hA]
  have e : 1 + (δ - 1) / (κ * a) < φ ↔ δ - 1 < (φ - 1) * (κ * a) := by
    rw [← div_lt_iff₀ hka]
    constructor <;> intro h <;> linarith
  rw [e]
  constructor <;> intro h <;> linarith

/-- Bilbiie, Ch 4, p. 20: in TANK (`δ = 1`) the threshold is the Taylor principle: `φ > 1`. -/
theorem dt_tank (κ a : ℝ) : 1 + (1 - 1) / (κ * a) = 1 := by
  simp

/-- Bilbiie, Ch 4, p. 20: for `κ, a > 0` the Taylor principle `φ > 1` is sufficient for the HANK
threshold iff `δ ≤ 1`. -/
theorem dt_taylor_sufficient_iff {δ a κ : ℝ} (hκ : 0 < κ) (ha : 0 < a) :
    (∀ φ : ℝ, 1 < φ → 1 + (δ - 1) / (κ * a) < φ) ↔ δ ≤ 1 := by
  have hka : 0 < κ * a := mul_pos hκ ha
  constructor
  · intro h
    by_contra hc
    have hpos : 0 < (δ - 1) / (κ * a) := div_pos (by linarith) hka
    have := h (1 + (δ - 1) / (κ * a)) (by linarith)
    linarith
  · intro h φ hφ
    have : (δ - 1) / (κ * a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hka.le
    linarith

/-- Bilbiie, Ch 4, pp. 20–21: for `κ, a > 0` the determinacy threshold exceeds the Taylor
principle iff THANK compounds (`δ > 1`); with risk (`s < 1`) and `λχ < 1` iff inequality is
countercyclical (`χ > 1`). -/
theorem dt_threshold_gt_one_iff {s lam χ a κ : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hs : s < 1)
    (hlc : lam * χ < 1) :
    (1 < 1 + (delta s lam χ - 1) / (κ * a) ↔ 1 < delta s lam χ) ∧
      (1 < delta s lam χ ↔ 1 < χ) := by
  refine ⟨?_, ae_one_lt_delta_iff hs hlc⟩
  rw [lt_add_iff_pos_right, div_pos_iff_of_pos_right (mul_pos hκ ha), sub_pos]

/-- Bilbiie, Ch 4, p. 21: under an interest-rate peg (`φ = 0`) with `δ + κa ≥ 0`, determinacy
`|δ + κa| < |1 + 0·κa|` holds iff `δ + κa < 1`. -/
theorem dt_peg_iff {δ a κ : ℝ} (hv : 0 ≤ δ + κ * a) :
    |δ + κ * a| < |1 + 0 * κ * a| ↔ δ + κ * a < 1 := by
  rw [abs_of_nonneg hv]
  simp

/-- Bilbiie, Ch 4, p. 21: determinacy under a peg with `κa > 0` requires discounting `δ < 1`,
i.e. (with risk, `λχ < 1`) procyclical inequality `χ < 1`. -/
theorem dt_peg_discounting {s lam χ a κ : ℝ} (hka : 0 < κ * a) (hs : s < 1) (hlc : lam * χ < 1)
    (hpeg : delta s lam χ + κ * a < 1) : delta s lam χ < 1 ∧ χ < 1 := by
  have h : delta s lam χ < 1 := by linarith
  exact ⟨h, (ae_delta_lt_one_iff hs hlc).mp h⟩

/-- Bilbiie, Ch 4, p. 21 (Sargent–Wallace): with `δ = 1` (RANK, TANK) and `κa > 0`, the peg is
indeterminate: `|1 + κa| ≥ |1 + 0·κa|`. -/
theorem dt_peg_rank {a κ : ℝ} (hka : 0 < κ * a) : ¬ |1 + κ * a| < |1 + 0 * κ * a| := by
  rw [abs_of_pos (by linarith)]
  simp only [zero_mul, add_zero, abs_one, not_lt]
  linarith

end Bilbiie.THANK

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Catch 22: no puzzle, no amplification?

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 4, "Catch 22: No Puzzle, No Amplification?",
pp. 22–25, and footnote 10. Under an exogenous nominal rate `i*` and `π = κc`, THANK consumption
obeys `c_t = v₀ E_t c_{t+1} - a i*_t`, `v₀ = δ + κa`, `a = σ(1-λ)/(1-λχ)`; iterating, an
announced cut at `t+T` moves `c_t` by `a v₀ᵀ`, which falls with the horizon iff `0 < v₀ < 1`.
The iteration and the response are the Ch 2 results (`BLBRANKCross`, `fg_iterate`,
`fg_response`) with `v₀` and `a`.

## Main results

* `v0`, `cz_euler` (p. 23): the Euler-IS equation under an exogenous rate.
* `cz_iterate`, `cz_response` (p. 23): `c_t = v₀ᵀE_t c_{t+T} - a∑ v₀ʲE_t i*_{t+j}` and the
  response `a v₀ᵀ ε` to a cut `ε` announced for `t+T`.
* `cz_strictAnti_iff` (p. 23): the response falls with the horizon iff `0 < v₀ < 1`.
* `cz_v0_peg` (p. 23): `v₀ < 1` is the peg-determinacy condition of p. 21.
* `cz_v0_lt_one_iff` (p. 23, an exact iff where the book says "sufficient"): for `s ≤ 1`,
  `λ < 1`, `λχ < 1`, `σκ ≥ 0`, `v₀ < 1` iff `s < 1` and `χ < 1 - σκ(1-λ)/(1-s)`;
  `cz_bound_lt_one`: the bound is below one when `σκ > 0`.
* `cz_catch22`, `cz_cure_needs_procyclical` (pp. 23–24): countercyclical inequality (`χ ≥ 1`)
  never cures the puzzle: the cure needs procyclical inequality (the book's "sufficient
  countercyclical inequality" on p. 24 is a misprint); `cz_procyclical_not_sufficient`:
  procyclical inequality alone is not enough.
* `cz_mns` (fn 10, p. 24): with i.i.d. risk (`1-s = λ`) and fixed low-state income (`χ = 0`),
  the puzzle is cured iff `σκ(1-λ) < λ`.
* `cz_risk_cure_iff`, `cz_risk_cure_needs_procyclical`, `cz_risk_cure_exists` (pp. 24–25): with
  cyclical risk the fixed-price coefficient `δ̃ + η` is below one iff `η < 1 - δ̃`; when `χ > 1`
  this needs `η < 0`, i.e. procyclical risk; for every `χ`, sufficiently procyclical risk works.
* `eq_4_3` (eq. (3), p. 25): `c = δ̃E c' + ηc - ar` iff `c = δ̃/(1-η) E c' - a/(1-η) r`.
* `cz_eq3_conditions`, `cz_resolved_iff`, `cz_interval_signs`, `cz_interval_nonempty_iff`
  (p. 25): with `1 - η > 0`, discounting and amplification hold iff
  `η ∈ (λ(1-χ)/(1-λχ), (1-χ)(1-s̃)/(1-λχ))` (an iff where the book writes `⟹`); in that interval
  `η < 0` if `χ > 1` and `η > 0` if `χ < 1`: one of inequality and risk must be procyclical, the
  other countercyclical.

## Departures

* p. 23: the forward-guidance cure condition is stated as "sufficient"; it is necessary and
  sufficient (`cz_v0_lt_one_iff`).
* p. 24: "sufficient countercyclical inequality" should read procyclical (`cz_catch22`).
* pp. 22–23: the book writes `θ` for `σ`.
* pp. 24–25: the cyclical-risk statement "the coefficient on expected consumption is less than
  one" is about `δ̃ + η` at fixed prices (`κ = 0`); with a Phillips curve add `κa`.
-/

namespace Bilbiie.THANK

open Cochrane.KeynesianStickyPrices Bilbiie.TANK

/-- Bilbiie, Ch 4, p. 23: the coefficient on `E_t c_{t+1}` under an exogenous rate,
`v₀ = δ + κσ(1-λ)/(1-λχ)`. -/
noncomputable def v0 (s σ lam χ κ : ℝ) : ℝ := delta s lam χ + κ * eulerCoef σ lam χ

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 4, p. 23: with `π_t = κc_t`, the THANK Euler-IS equation
`c_t = δE_t c_{t+1} - a(i*_t - E_t π_{t+1})` reads `c_t = v₀ E_t c_{t+1} - a i*_t`. -/
theorem cz_euler {s σ lam χ κ : ℝ} {c π i : ℕ → Ω → ℝ} (hpc : ∀ t, π t = κ • c t)
    (heu : ∀ t, c t = delta s lam χ • 𝔼.E t (c (t + 1)) -
      eulerCoef σ lam χ • (i t - 𝔼.E t (π (t + 1)))) (t : ℕ) :
    c t = v0 s σ lam χ κ • 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • i t := by
  rw [heu t, hpc (t + 1), map_smul, v0]
  module

/-- Bilbiie, Ch 4, p. 23: iterating `T` periods,
`c_t = v₀ᵀ E_t c_{t+T} - a ∑_{j<T} v₀ʲ E_t i*_{t+j}` (Ch 2 `fg_iterate`). -/
theorem cz_iterate {s σ lam χ κ : ℝ} {c i : ℕ → Ω → ℝ} (hi : 𝔼.Adapted i)
    (hc : ∀ t, c t = v0 s σ lam χ κ • 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • i t) (t T : ℕ) :
    c t = v0 s σ lam χ κ ^ T • 𝔼.E t (c (t + T)) -
      eulerCoef σ lam χ • ∑ j ∈ Finset.range T, v0 s σ lam χ κ ^ j • 𝔼.E t (i (t + j)) :=
  RANKCross.fg_iterate 𝔼 hi hc t T

/-- Bilbiie, Ch 4, p. 23: a cut `ε` in `i*_{t+T}` (horizon `N > T`, same terminal expectation)
raises `c_t` by `∂c_t/∂(-i*_{t+T}) · ε = σ(1-λ)/(1-λχ) v₀ᵀ ε` (Ch 2 `fg_response`). -/
theorem cz_response {s σ lam χ κ ε : ℝ} {c c' i i' : ℕ → Ω → ℝ} (hi : 𝔼.Adapted i)
    (hi' : 𝔼.Adapted i')
    (hc : ∀ t, c t = v0 s σ lam χ κ • 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • i t)
    (hc' : ∀ t, c' t = v0 s σ lam χ κ • 𝔼.E t (c' (t + 1)) - eulerCoef σ lam χ • i' t)
    {t T N : ℕ} (hTN : T < N)
    (hcut : ∀ j < N, i' (t + j) = i (t + j) - fun _ => if j = T then ε else 0)
    (hterm : 𝔼.E t (c' (t + N)) = 𝔼.E t (c (t + N))) :
    c' t - c t = fun _ => eulerCoef σ lam χ * v0 s σ lam χ κ ^ T * ε :=
  RANKCross.fg_response 𝔼 hi hi' hc hc' hTN hcut hterm

/-- Bilbiie, Ch 4, p. 23: for `a > 0` and `ε > 0` the response `a vᵀ ε` is strictly decreasing in
the horizon `T` iff `0 < v < 1`: the forward-guidance puzzle is solved exactly then. -/
theorem cz_strictAnti_iff {a v ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    StrictAnti (fun T : ℕ => a * v ^ T * ε) ↔ 0 < v ∧ v < 1 := by
  have hae : 0 < a * ε := mul_pos ha hε
  constructor
  · intro h
    have h1 := h (Nat.lt_succ_self 0)
    have h2 := h (Nat.lt_succ_self 1)
    simp only [pow_zero, pow_one] at h1 h2
    have hv1 : v < 1 := by nlinarith
    refine ⟨?_, hv1⟩
    by_contra hc
    nlinarith [mul_nonneg (mul_nonneg hae.le (not_lt.mp hc |> neg_nonneg.mpr)) (by linarith :
      (0 : ℝ) ≤ 1 - v)]
  · rintro ⟨hv0, hv1⟩ m n hmn
    have := pow_lt_pow_right_of_lt_one₀ hv0 hv1 hmn
    simp only
    nlinarith

/-- Bilbiie, Ch 4, p. 23: `v₀` is the coefficient of the one-equation model under a peg
(`φ = 0`), so curing the puzzle and determinacy under a peg are the same condition. -/
theorem cz_v0_peg (s σ lam χ κ : ℝ) :
    delta s lam χ + κ * eulerCoef σ lam χ = v0 s σ lam χ κ := rfl

/-- Bilbiie, Ch 4, p. 23: `v₀ = 1 + [(χ-1)(1-s) + σκ(1-λ)]/(1-λχ)`. -/
theorem cz_v0_eq (s σ lam χ κ : ℝ) :
    v0 s σ lam χ κ = 1 + ((χ - 1) * (1 - s) + σ * κ * (1 - lam)) / (1 - lam * χ) := by
  unfold v0 delta eulerCoef
  field_simp
  ring

/-- Bilbiie, Ch 4, p. 23 (an exact iff; the book says "sufficient"): for `s ≤ 1`, `λ < 1`,
`λχ < 1` and `σκ ≥ 0`, the puzzle is cured (`v₀ < 1`) iff there is risk (`s < 1`) and
`χ < 1 - σκ(1-λ)/(1-s)`. -/
theorem cz_v0_lt_one_iff {s σ lam χ κ : ℝ} (hs : s ≤ 1) (hlam : lam < 1) (hlc : lam * χ < 1)
    (hσκ : 0 ≤ σ * κ) :
    v0 s σ lam χ κ < 1 ↔ s < 1 ∧ χ < 1 - σ * κ * (1 - lam) / (1 - s) := by
  have hK : 0 < 1 - lam * χ := by linarith
  rw [cz_v0_eq, add_lt_iff_neg_left, div_neg_iff]
  have hm : 0 ≤ σ * κ * (1 - lam) := mul_nonneg hσκ (by linarith)
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith
    · rcases hs.lt_or_eq with hs1 | hs1
      · refine ⟨hs1, ?_⟩
        have h1 : 0 < 1 - s := by linarith
        rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ h1]
        linarith
      · subst hs1
        simp at h
        linarith
  · rintro ⟨hs1, h⟩
    have h1 : 0 < 1 - s := by linarith
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ h1] at h
    exact Or.inr ⟨by linarith, hK⟩

/-- Bilbiie, Ch 4, p. 23: with `σκ > 0`, `λ < 1` and risk `s < 1`, the bound
`1 - σκ(1-λ)/(1-s)` is below one. -/
theorem cz_bound_lt_one {s σ lam κ : ℝ} (hσκ : 0 < σ * κ) (hlam : lam < 1) (hs : s < 1) :
    1 - σ * κ * (1 - lam) / (1 - s) < 1 := by
  have : 0 < σ * κ * (1 - lam) / (1 - s) :=
    div_pos (mul_pos hσκ (by linarith)) (by linarith)
  linarith

/-- Bilbiie, Ch 4, pp. 23–24 (the Catch-22, corrected wording): under the maintained signs, the
forward-guidance puzzle can be cured only with procyclical inequality: `v₀ < 1` implies
`χ < 1`. -/
theorem cz_cure_needs_procyclical {s σ lam χ κ : ℝ} (hs : s ≤ 1) (hlam : lam < 1)
    (hlc : lam * χ < 1) (hσκ : 0 ≤ σ * κ) (hv : v0 s σ lam χ κ < 1) : χ < 1 := by
  obtain ⟨hs1, h⟩ := (cz_v0_lt_one_iff hs hlam hlc hσκ).mp hv
  have : 0 ≤ σ * κ * (1 - lam) / (1 - s) := div_nonneg (mul_nonneg hσκ (by linarith))
    (by linarith)
  linarith

/-- Bilbiie, Ch 4, pp. 23–24 (the Catch-22): countercyclical inequality (`χ ≥ 1`, needed for
amplification) never cures the puzzle (`v₀ ≥ 1`); p. 24's "sufficient countercyclical
inequality" should read procyclical. -/
theorem cz_catch22 {s σ lam χ κ : ℝ} (hs : s ≤ 1) (hlam : lam < 1) (hlc : lam * χ < 1)
    (hσκ : 0 ≤ σ * κ) (hχ : 1 ≤ χ) : 1 ≤ v0 s σ lam χ κ := by
  by_contra h
  have := cz_cure_needs_procyclical hs hlam hlc hσκ (not_le.mp h)
  linarith

/-- Bilbiie, Ch 4, p. 24: procyclical inequality alone is not enough: with `s = 1/2`, `λ = 0`,
`χ = 1/2`, `σ = κ = 1`, `v₀ = 7/4 > 1`. -/
theorem cz_procyclical_not_sufficient : 1 < v0 (1 / 2) 1 0 (1 / 2) 1 := by
  norm_num [v0, delta, eulerCoef]

/-- Bilbiie, Ch 4, fn 10, p. 24 (McKay–Nakamura–Steinsson): with i.i.d. unemployment risk
(`1 - s = λ`, `mk_iid`) and fixed income in the low state (`χ = 0`), for `0 < λ < 1` and
`σκ ≥ 0`, the puzzle is cured iff `σκ(1-λ) < λ`. -/
theorem cz_mns {σ lam κ : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (hσκ : 0 ≤ σ * κ) :
    v0 (1 - lam) σ lam 0 κ < 1 ↔ σ * κ * (1 - lam) < lam := by
  rw [cz_v0_lt_one_iff (by linarith) hl1 (by simp) hσκ]
  simp only [sub_sub_cancel]
  constructor
  · rintro ⟨-, h⟩
    rw [lt_sub_iff_add_lt, zero_add, div_lt_one hl0] at h
    exact h
  · intro h
    refine ⟨by linarith, ?_⟩
    rw [lt_sub_iff_add_lt, zero_add, div_lt_one hl0]
    exact h

/-- Bilbiie, Ch 4, pp. 24–25: with cyclical risk and fixed prices, the coefficient `δ̃ + η` is
below one iff `η < 1 - δ̃`. -/
theorem cz_risk_cure_iff (Dt η : ℝ) : Dt + η < 1 ↔ η < 1 - Dt := by
  constructor <;> intro h <;> linarith

/-- Bilbiie, Ch 4, p. 25: with countercyclical inequality (`χ > 1`, so `δ̃ > 1` when `1-s̃ > 0`
and `λχ < 1`), the cure `δ̃ + η < 1` needs `η < 1 - δ̃ < 0`: procyclical risk. -/
theorem cz_risk_cure_needs_procyclical {s lam χ G η : ℝ} (hst : 0 < 1 - sTilde s G)
    (hlc : lam * χ < 1) (hχ : 1 < χ) (hc : deltaTilde s lam χ G + η < 1) :
    1 < deltaTilde s lam χ G ∧ η < 0 := by
  have h : 1 < deltaTilde s lam χ G := by
    unfold deltaTilde
    have : 0 < (χ - 1) * (1 - sTilde s G) / (1 - lam * χ) :=
      div_pos (mul_pos (by linarith) hst) (by linarith)
    linarith
  exact ⟨h, by linarith⟩

/-- Bilbiie, Ch 4, p. 25: for any `χ`, sufficiently procyclical risk cures the puzzle: with
`Γ > 1` (`G > 1`) and the maintained signs there is a threshold `ē` such that every
`s_Y Y < ē` gives `δ̃ + η < 1`. -/
theorem cz_risk_cure_exists {s σ lam χ G : ℝ} (hs1 : s < 1) (hG : 1 < G) (hσ : 0 < σ)
    (hlam : lam < 1) (hlc : lam * χ < 1) :
    ∃ eb : ℝ, ∀ e < eb, deltaTilde s lam χ G + eta e s σ lam χ G < 1 := by
  set K := 1 / (1 - s) * (1 - G⁻¹) * (1 - sTilde s G) * σ * (1 - lam) / (1 - lam * χ)
  have hK : 0 < K := cr_eta_coef_pos hs1 hG hσ hlam hlc
  refine ⟨(1 - deltaTilde s lam χ G) / K, fun e he => ?_⟩
  rw [cr_eta_eq_mul]
  rw [lt_div_iff₀ hK] at he
  linarith

/-- Bilbiie, Ch 4, eq. (3), p. 25: when the probability of becoming constrained depends on
today's output, `c_t = δ̃ E_t c_{t+1} + η c_t - a r_t`, which (for `η ≠ 1`) is
`c_t = δ̃/(1-η) E_t c_{t+1} - a/(1-η) r_t`. -/
theorem eq_4_3 {Dt η a c Ec r : ℝ} (hη : 1 - η ≠ 0) :
    c = Dt * Ec + η * c - a * r ↔ c = Dt / (1 - η) * Ec - a / (1 - η) * r := by
  constructor
  · intro h
    field_simp
    linear_combination h
  · intro h
    have h' : (1 - η) * c = Dt * Ec - a * r := by rw [h]; field_simp
    linear_combination h'

/-- Bilbiie, Ch 4, p. 25: with `1 - η > 0`, eq. (3) discounts (`δ̃/(1-η) < 1`) iff
`δ̃ < 1 - η`, and amplifies relative to RANK (`a/(1-η) > σ`, `σ > 0`) iff
`1 - η < (1-λ)/(1-λχ)`. -/
theorem cz_eq3_conditions {Dt η σ lam χ : ℝ} (hη : 0 < 1 - η) (hσ : 0 < σ)
    (hlc : 1 - lam * χ ≠ 0) :
    (Dt / (1 - η) < 1 ↔ Dt < 1 - η) ∧
      (σ < eulerCoef σ lam χ / (1 - η) ↔ 1 - η < (1 - lam) / (1 - lam * χ)) := by
  refine ⟨div_lt_one hη, ?_⟩
  rw [lt_div_iff₀ hη]
  have : eulerCoef σ lam χ = σ * ((1 - lam) / (1 - lam * χ)) := by
    unfold eulerCoef; field_simp
  rw [this]
  exact mul_lt_mul_iff_of_pos_left hσ

/-- Bilbiie, Ch 4, p. 25 (an iff where the book writes `⟹`): for `λχ ≠ 1`,
`δ̃ < 1 - η` and `1 - η < (1-λ)/(1-λχ)` iff
`η ∈ (λ(1-χ)/(1-λχ), (1-χ)(1-s̃)/(1-λχ))`. -/
theorem cz_resolved_iff {s lam χ G η : ℝ} (hlc : 1 - lam * χ ≠ 0) :
    (deltaTilde s lam χ G < 1 - η ∧ 1 - η < (1 - lam) / (1 - lam * χ)) ↔
      lam * (1 - χ) / (1 - lam * χ) < η ∧
        η < (1 - χ) * (1 - sTilde s G) / (1 - lam * χ) := by
  have e1 : 1 - deltaTilde s lam χ G = (1 - χ) * (1 - sTilde s G) / (1 - lam * χ) := by
    unfold deltaTilde; field_simp; ring
  have e2 : 1 - (1 - lam) / (1 - lam * χ) = lam * (1 - χ) / (1 - lam * χ) := by
    field_simp; ring
  rw [← e1, ← e2]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Bilbiie, Ch 4, p. 25: on the resolving interval (with `1 - s̃ > 0`, `λχ < 1`),
`η < 0` (procyclical risk) when inequality is countercyclical (`χ > 1`), and `η > 0`
(countercyclical risk) when inequality is procyclical (`χ < 1`) and `λ > 0`. -/
theorem cz_interval_signs {s lam χ G η : ℝ} (hst : 0 < 1 - sTilde s G)
    (hlc : lam * χ < 1)
    (hI : lam * (1 - χ) / (1 - lam * χ) < η ∧ η < (1 - χ) * (1 - sTilde s G) / (1 - lam * χ)) :
    (1 < χ → η < 0) ∧ (χ < 1 → 0 < lam → 0 < η) := by
  have hK : 0 < 1 - lam * χ := by linarith
  refine ⟨fun hχ => ?_, fun hχ hl => ?_⟩
  · have : (1 - χ) * (1 - sTilde s G) / (1 - lam * χ) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hst) hK
    linarith [hI.2]
  · have : 0 < lam * (1 - χ) / (1 - lam * χ) := div_pos (mul_pos hl (by linarith)) hK
    linarith [hI.1]

/-- Bilbiie, Ch 4, p. 25: the resolving interval is nonempty iff `(1-χ)(1-s̃-λ) > 0` (for
`λχ < 1`); in particular it is empty in the Campbell–Mankiw case `χ = 1`. -/
theorem cz_interval_nonempty_iff {s lam χ G : ℝ} (hlc : lam * χ < 1) :
    lam * (1 - χ) / (1 - lam * χ) < (1 - χ) * (1 - sTilde s G) / (1 - lam * χ) ↔
      0 < (1 - χ) * (1 - sTilde s G - lam) := by
  have hK : 0 < 1 - lam * χ := by linarith
  rw [div_lt_div_iff_of_pos_right hK]
  constructor <;> intro h <;> linarith

end Bilbiie.THANK

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Wicksellian price-level targeting in THANK

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 4, "Virtuous Policies in HANK: Wicksellian
Price-Level Targeting Rule", pp. 27–28, and footnote 11. With
`c_t = δE_t c_{t+1} - a[i_t - (E_t p_{t+1} - p_t)]`, `p_t - p_{t-1} = κc_t` and
`i_t = φ_p p_t + u_t` (the book has `u = 0`), the price level obeys the second-order equation
`E_t p_{t+1} - (1 + v₀⁻¹(1 + aφ_pκ)) p_t + v₀⁻¹ p_{t-1} = v₀⁻¹κa u_t`, `v₀ = δ + κa`, with the
predetermined `p_{t-1}`. Its characteristic polynomial `P(x) = x² - Tx + D` has `P(0) = v₀⁻¹ > 0`
and `P(1) = -v₀⁻¹aφ_pκ < 0`, so one root lies in `(0, 1)` and the other above one: the
equilibrium is determinate for **every** `φ_p > 0` (and every `v₀ > 0`), not only for
`φ_p > 1` as the book says.

Indexing: `p 0` is the given initial price level (the book's `p_{-1}` at the first date) and the
price level of date `t` is `p (t+1)`, known at `t` (`E_t p_{t+1} = p_{t+1}` in our indexing).
Determinacy is proved directly for any `ExpectationSystem`: with roots `μ₁ ∈ (0,1)` and
`μ₂ > 1`, the quasi-difference `w_t = p_{t+1} - μ₁p_t` solves the forward equation
`w_t = μ₂⁻¹E_t w_{t+1} - μ₂⁻¹f_t`, whose bounded solution is unique (`forward_unique` of the
Cochrane project), and `p` is then recovered backward from `p 0`.

## Main results

* `pl_second_order`, `pl_second_order_div` (p. 28): the second-order equation in prices.
* `pl_char_values` (p. 28): `P(0) = v₀⁻¹ > 0` and `P(1) = -v₀⁻¹aφ_pκ < 0`.
* `pl_roots`: `P(0) > 0 > P(1)` gives real roots `0 < μ₁ < 1 < μ₂`.
* `pl_unique`, `pl_exists`, `pl_determinate`: with such roots the equation has exactly one
  bounded adapted solution from every initial price level.
* `pl_plt_determinate` (p. 28, strengthened): determinacy for every `φ_p > 0` (`a, κ, v₀ > 0`).
* `pl_peg_indeterminate` (p. 28): under a peg (`φ_p = 0`) with `v₀ > 1` there are two bounded
  solutions from the same initial price level.
* `pl_rank` (fn 11, p. 28): RANK is `s = 1`, `λ = 0`, with `v₀ = 1 + κσ` (the Ch 2 `fg_v0`).
* `pl_quasi_difference`, `pl_fg_response`, `pl_fg_decay` (p. 28): the effect on `p_t` (given
  `p_{t-1}`) of a rule shock announced for `t+T` is `μ₂⁻¹(μ₂⁻¹)ᵀ` times its size, which falls
  with the horizon: no forward-guidance puzzle.

## Departures

* p. 28: "With `v₀ ≥ 1`, `φ_p > 1` is sufficient": determinacy holds for every `φ_p > 0` and
  every `v₀ > 0` (`pl_plt_determinate`).
* The forward-guidance claim is formalised for the quasi-difference `p_t - μ₁p_{t-1}`, i.e. the
  response of the price level (and of `κc_t = p_t - p_{t-1}`) with `p_{t-1}` given.
-/

namespace Bilbiie.THANK

open Cochrane.KeynesianStickyPrices Bilbiie.TANK

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 4, p. 28: from `c_t = δE_t c_{t+1} - a[i_t - (E_t p_{t+1} - p_t)]`,
`p_t - p_{t-1} = κc_t` and `i_t = φ_p p_t + u_t` (indices shifted, see the module docstring),
`v₀E_t p_{t+1} - (1 + v₀ + aφ_pκ) p_t + p_{t-1} = κa u_t` with `v₀ = δ + κa`. -/
theorem pl_second_order {δ a κ φ : ℝ} {c i u p : ℕ → Ω → ℝ}
    (hadp : ∀ t, 𝔼.E t (p (t + 1)) = p (t + 1))
    (heu : ∀ t, c t = δ • 𝔼.E t (c (t + 1)) - a • (i t - (𝔼.E t (p (t + 2)) - p (t + 1))))
    (hpc : ∀ t, p (t + 1) - p t = κ • c t) (hrule : ∀ t, i t = φ • p (t + 1) + u t) (t : ℕ) :
    (δ + κ * a) • 𝔼.E t (p (t + 2)) - (1 + (δ + κ * a) + a * φ * κ) • p (t + 1) + p t =
      (κ * a) • u t := by
  have hEc : 𝔼.E t (p (t + 2)) - p (t + 1) = κ • 𝔼.E t (c (t + 1)) := by
    have h := hpc (t + 1)
    rw [← map_smul, ← h, map_sub, hadp t]
  have e := heu t
  rw [hrule t] at e
  funext ω
  have e1 := congrFun e ω
  have e2 := congrFun (hpc t) ω
  have e3 := congrFun hEc ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3 ⊢
  linear_combination (-κ) * e1 - e2 + δ * e3

/-- Bilbiie, Ch 4, p. 28: dividing by `v₀ ≠ 0`, the book's form
`E_t p_{t+1} - (1 + v₀⁻¹(1 + aφ_pκ)) p_t + v₀⁻¹ p_{t-1} = v₀⁻¹κa u_t`. -/
theorem pl_second_order_div {v a κ φ : ℝ} (hv : v ≠ 0) {u p : ℕ → Ω → ℝ} {t : ℕ}
    (h : v • 𝔼.E t (p (t + 2)) - (1 + v + a * φ * κ) • p (t + 1) + p t = (κ * a) • u t) :
    𝔼.E t (p (t + 2)) - (1 + v⁻¹ * (1 + a * φ * κ)) • p (t + 1) + v⁻¹ • p t =
      (v⁻¹ * (κ * a)) • u t := by
  have hi : v⁻¹ * v = 1 := inv_mul_cancel₀ hv
  funext ω
  have e := congrFun h ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
  linear_combination v⁻¹ * e - (𝔼.E t (p (t + 2)) ω - p (t + 1) ω) * hi

/-- Bilbiie, Ch 4, p. 28: the characteristic polynomial `x² - Tx + D`, `T = 1 + v₀⁻¹(1 + aφ_pκ)`,
`D = v₀⁻¹`, is positive at `0` and negative at `1`: `P(1) = -v₀⁻¹aφ_pκ` (for `v₀ > 0`,
`aφ_pκ > 0`). -/
theorem pl_char_values {v a φ κ : ℝ} (hv : 0 < v) (haφκ : 0 < a * φ * κ) :
    0 < v⁻¹ ∧ 1 - (1 + v⁻¹ * (1 + a * φ * κ)) + v⁻¹ = -(v⁻¹ * (a * φ * κ)) ∧
      1 - (1 + v⁻¹ * (1 + a * φ * κ)) + v⁻¹ < 0 := by
  have hi : 0 < v⁻¹ := inv_pos.mpr hv
  have e : 1 - (1 + v⁻¹ * (1 + a * φ * κ)) + v⁻¹ = -(v⁻¹ * (a * φ * κ)) := by ring
  refine ⟨hi, e, ?_⟩
  rw [e]
  exact neg_neg_of_pos (mul_pos hi haφκ)

/-- Bilbiie, Ch 4, p. 28: if `x² - Tx + D` is positive at `0` and negative at `1`, its roots are
real with `0 < μ₁ < 1 < μ₂` (`μ₁ + μ₂ = T`, `μ₁μ₂ = D`). -/
theorem pl_roots {T D : ℝ} (hD : 0 < D) (h1 : 1 - T + D < 0) :
    ∃ μ1 μ2 : ℝ, 0 < μ1 ∧ μ1 < 1 ∧ 1 < μ2 ∧ μ1 + μ2 = T ∧ μ1 * μ2 = D := by
  have hT : 1 + D < T := by linarith
  have hT0 : 0 ≤ 1 + D := by linarith
  have hdisc : 0 < T ^ 2 - 4 * D := by
    nlinarith [sq_nonneg (1 - D), mul_self_lt_mul_self hT0 hT]
  set r := Real.sqrt (T ^ 2 - 4 * D) with hr
  have hr2 : r ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hdisc.le
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨(T - r) / 2, (T + r) / 2, ?_, ?_, ?_, by ring, by linear_combination (-1 / 4) * hr2⟩
  · have : r < T := by nlinarith
    linarith
  · by_contra hc
    have h2 : r ≤ T - 2 := by linarith
    nlinarith [mul_self_le_mul_self hr0 h2]
  · by_contra hc
    have h2 : r ≤ 2 - T := by linarith
    nlinarith [mul_self_le_mul_self hr0 h2]

/-- Bilbiie, Ch 4, p. 28: uniqueness. If `μ₁ + μ₂ = T`, `μ₁μ₂ = D` and `μ₂ > 1`, two bounded
adapted solutions of `E_t p_{t+2} - T p_{t+1} + D p_t = f_t` with the same initial value
coincide. -/
theorem pl_unique {T D μ1 μ2 : ℝ} (hsum : μ1 + μ2 = T) (hprod : μ1 * μ2 = D) (hμ2 : 1 < μ2)
    {f p q : ℕ → Ω → ℝ}
    (hp : ∀ t, 𝔼.E t (p (t + 2)) - T • p (t + 1) + D • p t = f t)
    (hq : ∀ t, 𝔼.E t (q (t + 2)) - T • q (t + 1) + D • q t = f t)
    (hpa : ∀ t, 𝔼.E t (p (t + 1)) = p (t + 1)) (hqa : ∀ t, 𝔼.E t (q (t + 1)) = q (t + 1))
    (hpb : BoundedProc p) (hqb : BoundedProc q) (h0 : p 0 = q 0) : p = q := by
  subst hsum hprod
  set d : ℕ → Ω → ℝ := fun t => p t - q t with hd
  have hdrec : ∀ t, 𝔼.E t (d (t + 2)) - (μ1 + μ2) • d (t + 1) + (μ1 * μ2) • d t = 0 := by
    intro t
    simp only [hd, map_sub]
    funext ω
    have e1 := congrFun (hp t) ω
    have e2 := congrFun (hq t) ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 ⊢
    linear_combination e1 - e2
  have hda : ∀ t, 𝔼.E t (d (t + 1)) = d (t + 1) := by
    intro t
    simp only [hd, map_sub, hpa t, hqa t]
  set w : ℕ → Ω → ℝ := fun t => d (t + 1) - μ1 • d t with hw
  have hμ0 : μ2 ≠ 0 := by linarith
  have hinv : μ2⁻¹ * μ2 = 1 := inv_mul_cancel₀ hμ0
  have hwrec : ∀ t, w t = μ2⁻¹ • 𝔼.E t (w (t + 1)) + (0 : ℕ → Ω → ℝ) t := by
    intro t
    have hw1 : w (t + 1) = d (t + 2) - μ1 • d (t + 1) := rfl
    rw [hw1, map_sub, map_smul, hda t]
    funext ω
    have e1 := congrFun (hdrec t) ω
    simp only [hw, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      at e1 ⊢
    linear_combination (-(d (t + 1) ω - μ1 * d t ω)) * hinv - μ2⁻¹ * e1
  have hzero : ∀ t, (0 : ℕ → Ω → ℝ) t = μ2⁻¹ • 𝔼.E t ((0 : ℕ → Ω → ℝ) (t + 1)) +
      (0 : ℕ → Ω → ℝ) t := by
    intro t
    simp
  have habs : |μ2⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_lt_one_of_one_lt₀ hμ2
  obtain ⟨Mp, hMp⟩ := hpb
  obtain ⟨Mq, hMq⟩ := hqb
  have hwb : BoundedProc w := by
    refine ⟨(1 + |μ1|) * (Mp + Mq), fun t ω => ?_⟩
    have hd' : ∀ s, |d s ω| ≤ Mp + Mq := fun s => by
      simp only [hd]
      exact (abs_sub _ _).trans (add_le_add (hMp s ω) (hMq s ω))
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc |d (t + 1) ω - μ1 * d t ω| ≤ |d (t + 1) ω| + |μ1| * |d t ω| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ (Mp + Mq) + |μ1| * (Mp + Mq) := by
          gcongr
          · exact hd' (t + 1)
          · exact hd' t
      _ = (1 + |μ1|) * (Mp + Mq) := by ring
  have hw0 : w = 0 := 𝔼.forward_unique habs hwrec hzero hwb ⟨0, fun _ _ => by simp⟩
  have hd0 : ∀ t, d t = 0 := by
    intro t
    induction t with
    | zero => simp [hd, h0]
    | succ n ih =>
      have e := congrFun hw0 n
      simp only [hw, Pi.zero_apply, ih, smul_zero, sub_zero] at e
      exact e
  funext t ω
  have := congrFun (hd0 t) ω
  simp only [hd, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
  exact this

/-- Bilbiie, Ch 4, p. 28: existence. If `μ₁² - Tμ₁ + D = 0` with `|μ₁| ≤ 1`, then from a bounded
initial price level `p₀` known at date `0`, `p_t = μ₁ᵗ p₀` is a bounded adapted solution of the
homogeneous equation. -/
theorem pl_exists {T D μ1 : ℝ} (hroot : μ1 ^ 2 - T * μ1 + D = 0) (hμ1 : |μ1| ≤ 1)
    {p0 : Ω → ℝ} (hp0 : 𝔼.E 0 p0 = p0) {M : ℝ} (hM : ∀ ω, |p0 ω| ≤ M) :
    let p : ℕ → Ω → ℝ := fun t => μ1 ^ t • p0
    BoundedProc p ∧ (∀ t, 𝔼.E t (p (t + 1)) = p (t + 1)) ∧ p 0 = p0 ∧
      ∀ t, 𝔼.E t (p (t + 2)) - T • p (t + 1) + D • p t = 0 := by
  intro p
  have hE : ∀ t, 𝔼.E t p0 = p0 := fun t => by
    rw [← hp0, 𝔼.known (Nat.zero_le t)]
  refine ⟨⟨M, fun t ω => ?_⟩, fun t => ?_, by simp [p], fun t => ?_⟩
  · simp only [p, Pi.smul_apply, smul_eq_mul, abs_mul, abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hμ1)).trans (hM ω)
  · simp only [p, map_smul, hE]
  · simp only [p, map_smul, hE]
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination μ1 ^ t * p0 ω * hroot

/-- Bilbiie, Ch 4, p. 28: determinacy. If `P(x) = x² - Tx + D` has `P(0) = D > 0` and
`P(1) < 0`, then from every bounded initial price level `p₀` known at date `0` the homogeneous
equation has exactly one bounded adapted solution. -/
theorem pl_determinate {T D : ℝ} (hD : 0 < D) (h1 : 1 - T + D < 0) {p0 : Ω → ℝ}
    (hp0 : 𝔼.E 0 p0 = p0) {M : ℝ} (hM : ∀ ω, |p0 ω| ≤ M) :
    ∃! p : ℕ → Ω → ℝ, BoundedProc p ∧ (∀ t, 𝔼.E t (p (t + 1)) = p (t + 1)) ∧ p 0 = p0 ∧
      ∀ t, 𝔼.E t (p (t + 2)) - T • p (t + 1) + D • p t = 0 := by
  obtain ⟨μ1, μ2, h0, h1', h2, hs, hp⟩ := pl_roots hD h1
  have hroot : μ1 ^ 2 - T * μ1 + D = 0 := by rw [← hs, ← hp]; ring
  have hab : |μ1| ≤ 1 := by rw [abs_of_pos h0]; exact h1'.le
  refine ⟨_, pl_exists 𝔼 hroot hab hp0 hM, ?_⟩
  rintro q ⟨hqb, hqa, hq0, hq⟩
  obtain ⟨hpb, hpa, hp0', hpr⟩ := pl_exists 𝔼 hroot hab hp0 hM
  exact pl_unique 𝔼 hs hp h2 hq hpr hqa hpa hqb hpb (hq0.trans hp0'.symm)

/-- Bilbiie, Ch 4, p. 28 (strengthened): under Wicksellian price-level targeting the THANK
equilibrium is determinate for **every** `φ_p > 0` (with `a, κ > 0` and `v₀ > 0`; the book
states `φ_p > 1` for `v₀ ≥ 1`), including compounding `δ > 1` and the region where a Taylor rule
needs a large response. -/
theorem pl_plt_determinate {v a φ κ : ℝ} (hv : 0 < v) (ha : 0 < a) (hφ : 0 < φ) (hκ : 0 < κ)
    {p0 : Ω → ℝ} (hp0 : 𝔼.E 0 p0 = p0) {M : ℝ} (hM : ∀ ω, |p0 ω| ≤ M) :
    ∃! p : ℕ → Ω → ℝ, BoundedProc p ∧ (∀ t, 𝔼.E t (p (t + 1)) = p (t + 1)) ∧ p 0 = p0 ∧
      ∀ t, 𝔼.E t (p (t + 2)) - (1 + v⁻¹ * (1 + a * φ * κ)) • p (t + 1) + v⁻¹ • p t = 0 := by
  obtain ⟨hD, -, h1⟩ := pl_char_values hv (mul_pos (mul_pos ha hφ) hκ)
  exact pl_determinate 𝔼 hD h1 hp0 hM

/-- Bilbiie, Ch 4, p. 28: under a peg (`φ_p = 0`) with `v₀ > 1` the equation is indeterminate:
`p ≡ 0` and `p_t = 1 - v₀^{-t}` are two different bounded adapted solutions from `p₀ = 0`. -/
theorem pl_peg_indeterminate [Nonempty Ω] {v a κ : ℝ} (hv : 1 < v) :
    ∃ p q : ℕ → Ω → ℝ, p ≠ q ∧ p 0 = q 0 ∧ BoundedProc p ∧ BoundedProc q ∧
      (∀ t, 𝔼.E t (p (t + 1)) = p (t + 1)) ∧ (∀ t, 𝔼.E t (q (t + 1)) = q (t + 1)) ∧
      (∀ t, 𝔼.E t (p (t + 2)) - (1 + v⁻¹ * (1 + a * 0 * κ)) • p (t + 1) + v⁻¹ • p t = 0) ∧
      ∀ t, 𝔼.E t (q (t + 2)) - (1 + v⁻¹ * (1 + a * 0 * κ)) • q (t + 1) + v⁻¹ • q t = 0 := by
  have hx0 : 0 < v⁻¹ := inv_pos.mpr (by linarith)
  have hx1 : v⁻¹ < 1 := inv_lt_one_of_one_lt₀ hv
  refine ⟨0, fun t _ => 1 - v⁻¹ ^ t, ?_, by funext ω; simp, ⟨0, fun _ _ => by simp⟩,
    ⟨2, fun t _ => ?_⟩, fun t => by funext ω; simp, fun t => by rw [𝔼.const],
    fun t => by funext ω; simp, fun t => ?_⟩
  · intro h
    obtain ⟨ω⟩ := ‹Nonempty Ω›
    have := congrFun (congrFun h 1) ω
    simp only [Pi.zero_apply, pow_one] at this
    linarith
  · have h0 : 0 ≤ v⁻¹ ^ t := pow_nonneg hx0.le t
    have h1 : v⁻¹ ^ t ≤ 1 := pow_le_one₀ hx0.le hx1.le
    rw [abs_le]
    constructor <;> linarith
  · rw [𝔼.const]
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring

/-- Bilbiie, Ch 4, fn 11, p. 28: RANK (no risk `s = 1`, no hand-to-mouth `λ = 0`) has
`v₀ = 1 + κσ`, the Ch 2 peg coefficient, which is positive for `κσ ≥ 0`, so price-level
targeting is determinate there too (`pl_plt_determinate`). -/
theorem pl_rank (σ χ κ : ℝ) : v0 1 σ 0 χ κ = RANKCross.fg_v0 κ σ := by
  simp [v0, delta, eulerCoef, RANKCross.fg_v0]

/-- Bilbiie, Ch 4, p. 28: the quasi-difference `w_t = p_{t+1} - μ₁p_t` of a solution of
`E_t p_{t+2} - T p_{t+1} + D p_t = f_t` (roots `μ₁, μ₂`, `μ₂ ≠ 0`) solves the forward equation
`w_t = μ₂⁻¹E_t w_{t+1} - μ₂⁻¹f_t`. -/
theorem pl_quasi_difference {T D μ1 μ2 : ℝ} (hsum : μ1 + μ2 = T) (hprod : μ1 * μ2 = D)
    (hμ0 : μ2 ≠ 0) {f p : ℕ → Ω → ℝ}
    (hp : ∀ t, 𝔼.E t (p (t + 2)) - T • p (t + 1) + D • p t = f t)
    (hpa : ∀ t, 𝔼.E t (p (t + 1)) = p (t + 1)) (t : ℕ) :
    p (t + 1) - μ1 • p t =
      μ2⁻¹ • 𝔼.E t (p (t + 2) - μ1 • p (t + 1)) - μ2⁻¹ • f t := by
  subst hsum hprod
  have hinv : μ2⁻¹ * μ2 = 1 := inv_mul_cancel₀ hμ0
  rw [map_sub, map_smul, hpa t]
  funext ω
  have e1 := congrFun (hp t) ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 ⊢
  linear_combination (-(p (t + 1) ω - μ1 * p t ω)) * hinv - μ2⁻¹ * e1

/-- Bilbiie, Ch 4, p. 28: forward guidance under price-level targeting. For two solutions whose
forcings differ by `ε` at `t+T` only (horizon `N > T`, same terminal expectation of the
quasi-difference), the quasi-difference `p_{t+1} - μ₁p_t` (the date-`t` price level given the
predetermined one) moves by `μ₂⁻¹(μ₂⁻¹)ᵀε` (Ch 2 `fg_response`). -/
theorem pl_fg_response {T D μ1 μ2 ε : ℝ} (hsum : μ1 + μ2 = T) (hprod : μ1 * μ2 = D)
    (hμ0 : μ2 ≠ 0) {f f' p p' : ℕ → Ω → ℝ} (hf : 𝔼.Adapted f) (hf' : 𝔼.Adapted f')
    (hp : ∀ t, 𝔼.E t (p (t + 2)) - T • p (t + 1) + D • p t = f t)
    (hp' : ∀ t, 𝔼.E t (p' (t + 2)) - T • p' (t + 1) + D • p' t = f' t)
    (hpa : ∀ t, 𝔼.E t (p (t + 1)) = p (t + 1)) (hpa' : ∀ t, 𝔼.E t (p' (t + 1)) = p' (t + 1))
    {t Th N : ℕ} (hTN : Th < N)
    (hcut : ∀ j < N, f' (t + j) = f (t + j) - fun _ => if j = Th then ε else 0)
    (hterm : 𝔼.E t (p' (t + N + 1) - μ1 • p' (t + N)) = 𝔼.E t (p (t + N + 1) - μ1 • p (t + N))) :
    (p' (t + 1) - μ1 • p' t) - (p (t + 1) - μ1 • p t) = fun _ => μ2⁻¹ * μ2⁻¹ ^ Th * ε :=
  RANKCross.fg_response 𝔼 (c := fun s => p (s + 1) - μ1 • p s)
    (c' := fun s => p' (s + 1) - μ1 • p' s) hf hf'
    (fun s => pl_quasi_difference 𝔼 hsum hprod hμ0 hp hpa s)
    (fun s => pl_quasi_difference 𝔼 hsum hprod hμ0 hp' hpa' s) hTN hcut hterm

/-- Bilbiie, Ch 4, p. 28: with `μ₂ > 1` the response `μ₂⁻¹(μ₂⁻¹)ᵀε` (`ε > 0`) strictly falls
with the horizon `T`: price-level targeting avoids the forward-guidance puzzle. -/
theorem pl_fg_decay {μ2 ε : ℝ} (hμ2 : 1 < μ2) (hε : 0 < ε) :
    StrictAnti (fun T : ℕ => μ2⁻¹ * μ2⁻¹ ^ T * ε) :=
  (cz_strictAnti_iff (inv_pos.mpr (by linarith)) hε).mpr
    ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hμ2⟩

end Bilbiie.THANK

set_option linter.style.longLine false
#print axioms Bilbiie.THANK.lamStat
#print axioms Bilbiie.THANK.mk_stationary
#print axioms Bilbiie.THANK.mk_stationary_unique
#print axioms Bilbiie.THANK.mk_vecMul
#print axioms Bilbiie.THANK.mk_tank_any
#print axioms Bilbiie.THANK.mk_mem_Icc
#print axioms Bilbiie.THANK.mk_pos_iff
#print axioms Bilbiie.THANK.mk_lt_one_iff
#print axioms Bilbiie.THANK.mk_balance
#print axioms Bilbiie.THANK.mk_s_zero
#print axioms Bilbiie.THANK.mk_s_zero_eq_half_iff
#print axioms Bilbiie.THANK.mk_oscillating
#print axioms Bilbiie.THANK.mk_iid
#print axioms Bilbiie.THANK.mk_bond_rescale_S
#print axioms Bilbiie.THANK.mk_bond_rescale_H
#print axioms Bilbiie.THANK.mk_bond_printed_false
#print axioms Bilbiie.THANK.mk_bond_total
#print axioms Bilbiie.THANK.mk_shares
#print axioms Bilbiie.THANK.delta
#print axioms Bilbiie.THANK.ae_delta_mul
#print axioms Bilbiie.THANK.ae_agg_euler_iff
#print axioms Bilbiie.THANK.ae_delta_tank
#print axioms Bilbiie.THANK.ae_delta_eq_one_iff
#print axioms Bilbiie.THANK.ae_one_lt_delta_iff
#print axioms Bilbiie.THANK.ae_delta_lt_one_iff
#print axioms Bilbiie.THANK.ae_oscillating_delta
#print axioms Bilbiie.THANK.ae_oscillating_euler
#print axioms Bilbiie.THANK.ae_oscillating_one_lt_iff
#print axioms Bilbiie.THANK.ae_oscillating_printed_false
#print axioms Bilbiie.THANK.ae_pe_curve
#print axioms Bilbiie.THANK.ae_pe_equilibrium
#print axioms Bilbiie.THANK.ae_table1_Omega
#print axioms Bilbiie.THANK.ae_table1_solution
#print axioms Bilbiie.THANK.ae_table1_omega
#print axioms Bilbiie.THANK.ae_table1_cross
#print axioms Bilbiie.THANK.ae_table1_p_zero
#print axioms Bilbiie.THANK.ae_table1_Omega_gt_iff
#print axioms Bilbiie.THANK.ae_table1_omega_gt_iff
#print axioms Bilbiie.THANK.ae_table2_kmv_tank
#print axioms Bilbiie.THANK.ae_table2_mns_one
#print axioms Bilbiie.THANK.ae_table2_mns_twenty
#print axioms Bilbiie.THANK.condVar
#print axioms Bilbiie.THANK.rk_var_two_point
#print axioms Bilbiie.THANK.rk_var_log
#print axioms Bilbiie.THANK.rk_no_risk
#print axioms Bilbiie.THANK.rk_hasDerivAt
#print axioms Bilbiie.THANK.rk_bracket
#print axioms Bilbiie.THANK.rk_two_log
#print axioms Bilbiie.THANK.printedDVar
#print axioms Bilbiie.THANK.rk_printed_ineq_false
#print axioms Bilbiie.THANK.rk_printed_risk_false
#print axioms Bilbiie.THANK.rk_acyclical
#print axioms Bilbiie.THANK.rk_gammaY_one_false
#print axioms Bilbiie.THANK.rk_sY_zero
#print axioms Bilbiie.THANK.rk_gamma_one
#print axioms Bilbiie.THANK.rk_pure_risk_neg
#print axioms Bilbiie.THANK.rk_ineq_neg
#print axioms Bilbiie.THANK.rk_marginal_utility
#print axioms Bilbiie.THANK.eulerResidual
#print axioms Bilbiie.THANK.rk_euler_residual_zero
#print axioms Bilbiie.THANK.rk_euler_loglin
#print axioms Bilbiie.THANK.rk_euler_loglin_iff
#print axioms Bilbiie.THANK.fh_kt
#print axioms Bilbiie.THANK.fh_kt_saver
#print axioms Bilbiie.THANK.fh_kt_htm
#print axioms Bilbiie.THANK.fh_printed_htm_false
#print axioms Bilbiie.THANK.sTilde
#print axioms Bilbiie.THANK.deltaTilde
#print axioms Bilbiie.THANK.eta
#print axioms Bilbiie.THANK.cr_rpow_neg
#print axioms Bilbiie.THANK.cr_one_lt_G
#print axioms Bilbiie.THANK.cr_one_sub_sTilde
#print axioms Bilbiie.THANK.cr_deltaTilde_eq
#print axioms Bilbiie.THANK.cr_gamma_one
#print axioms Bilbiie.THANK.cr_delta_lt_deltaTilde_iff
#print axioms Bilbiie.THANK.cr_eta_coef_pos
#print axioms Bilbiie.THANK.cr_eta_eq_mul
#print axioms Bilbiie.THANK.cr_eta_pos_iff
#print axioms Bilbiie.THANK.cr_eta_neg_iff
#print axioms Bilbiie.THANK.cr_campbell_mankiw
#print axioms Bilbiie.THANK.eq_4_1
#print axioms Bilbiie.THANK.eq_4_2
#print axioms Bilbiie.THANK.cr_eq2_tank
#print axioms Bilbiie.THANK.cr_ineq_one
#print axioms Bilbiie.THANK.dt_one_equation
#print axioms Bilbiie.THANK.dt_determinate_iff
#print axioms Bilbiie.THANK.dt_hank_taylor_iff
#print axioms Bilbiie.THANK.dt_tank
#print axioms Bilbiie.THANK.dt_taylor_sufficient_iff
#print axioms Bilbiie.THANK.dt_threshold_gt_one_iff
#print axioms Bilbiie.THANK.dt_peg_iff
#print axioms Bilbiie.THANK.dt_peg_discounting
#print axioms Bilbiie.THANK.dt_peg_rank
#print axioms Bilbiie.THANK.v0
#print axioms Bilbiie.THANK.cz_euler
#print axioms Bilbiie.THANK.cz_iterate
#print axioms Bilbiie.THANK.cz_response
#print axioms Bilbiie.THANK.cz_strictAnti_iff
#print axioms Bilbiie.THANK.cz_v0_peg
#print axioms Bilbiie.THANK.cz_v0_eq
#print axioms Bilbiie.THANK.cz_v0_lt_one_iff
#print axioms Bilbiie.THANK.cz_bound_lt_one
#print axioms Bilbiie.THANK.cz_cure_needs_procyclical
#print axioms Bilbiie.THANK.cz_catch22
#print axioms Bilbiie.THANK.cz_procyclical_not_sufficient
#print axioms Bilbiie.THANK.cz_mns
#print axioms Bilbiie.THANK.cz_risk_cure_iff
#print axioms Bilbiie.THANK.cz_risk_cure_needs_procyclical
#print axioms Bilbiie.THANK.cz_risk_cure_exists
#print axioms Bilbiie.THANK.eq_4_3
#print axioms Bilbiie.THANK.cz_eq3_conditions
#print axioms Bilbiie.THANK.cz_resolved_iff
#print axioms Bilbiie.THANK.cz_interval_signs
#print axioms Bilbiie.THANK.cz_interval_nonempty_iff
#print axioms Bilbiie.THANK.pl_second_order
#print axioms Bilbiie.THANK.pl_second_order_div
#print axioms Bilbiie.THANK.pl_char_values
#print axioms Bilbiie.THANK.pl_roots
#print axioms Bilbiie.THANK.pl_unique
#print axioms Bilbiie.THANK.pl_exists
#print axioms Bilbiie.THANK.pl_determinate
#print axioms Bilbiie.THANK.pl_plt_determinate
#print axioms Bilbiie.THANK.pl_peg_indeterminate
#print axioms Bilbiie.THANK.pl_rank
#print axioms Bilbiie.THANK.pl_quasi_difference
#print axioms Bilbiie.THANK.pl_fg_response
#print axioms Bilbiie.THANK.pl_fg_decay
