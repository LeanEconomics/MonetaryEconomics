/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Tactic.NormNum
import BLBTHANK.Markov

/-!
# A tractable HANK with capital: redistribution and the quantitative comparisons

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 6, "A Tractable HANK with Capital" and
"Quantifying the Complementarity", pp. 11–15. Only parts of the quantitative model of Bilbiie,
Känzig and Surico (2022, Appendix B, not available) are printed: the stationary hand-to-mouth
share, capital accumulation, the bond Euler equation, the Tobin's-Q condition, the H budget and
the redistribution scheme. Formalised here: the stationary share (Ch 4 `lamStat`), the
redistribution scheme `τ^D = τ^K = λ` equalising incomes, and the exact arithmetic of the
comparisons the text draws from the tables.

Savers hold the firms and the capital; aggregate dividends `D` and capital income `r^K K` are
taxed at `τ^D`, `τ^K` and the revenue goes to the mass `λ` of hand-to-mouth households,
`λT^H = τ^D D + τ^K r^K K`; everybody earns the same labour income `wN` (one union).

## Main results

* `qt_htm_share` (p. 11): `λ = (1-s)/(2-s-h)` is the stationary share (Ch 4 `mk_stationary`).
* `qt_income_aggregate` (p. 12): the per-capita incomes average to aggregate income.
* `qt_perfect_redistribution`, `qt_perfect_redistribution_iff` (p. 12): incomes are equal for
  all dividends and capital income iff `τ^D = τ^K = λ`, and then equal aggregate income (`χ = 1`).
* `qt_printed_budget_false` (p. 12): with the printed budget `λT^H = τ^D + τ^K r^K K` the scheme
  does not equalise incomes.
* `qt_complementarity_arith`, `qt_ratio_arith` (pp. 13, 15): `2.25 > 1.51 × 1.11`,
  `1.77 > 1.53 × 1.01`, `1.53/0.94 ≈ 1.63`, `1.11/0.66 ≈ 1.68`.

## Departures

* p. 12: the H transfer budget is printed `λT^H_t = τ^D + τ^K r^K_t K_t`; it should read
  `λT^H_t = τ^D D_t + τ^K r^K_t K_t`, as the text says in words.
* pp. 12–15: the tables are labelled Tables 1–3 but cited as Tables 4–6; Table 3 has a stray
  "1.53‘". The table entries come from the numerical model and are not formalised.
-/

namespace Bilbiie.MultiplierAccelerator

open Bilbiie.THANK

/-- Bilbiie, Ch 6, p. 11: the stationary hand-to-mouth share is `λ = (1-s)/(2-s-h)`
(Ch 4 `lamStat`, `mk_stationary`; for `s + h ≠ 2`). -/
theorem qt_htm_share {s h : ℝ} (hd : 2 - s - h ≠ 0) :
    lamStat s h = (1 - s) / (2 - s - h) ∧
      (lamStat s h * h + (1 - lamStat s h) * (1 - s) = lamStat s h ∧
        lamStat s h * (1 - h) + (1 - lamStat s h) * s = 1 - lamStat s h) :=
  ⟨rfl, mk_stationary hd⟩

/-- Bilbiie, Ch 6, p. 12: hand-to-mouth income `wN + T^H`, with `λT^H = τ^D D + τ^K X`
(`X = r^K K`). -/
noncomputable def htmIncome (lam wN τD τK D X : ℝ) : ℝ := wN + (τD * D + τK * X) / lam

/-- Bilbiie, Ch 6, p. 12: saver income per capita, `wN + [(1-τ^D)D + (1-τ^K)X]/(1-λ)`. -/
noncomputable def saverIncome (lam wN τD τK D X : ℝ) : ℝ :=
  wN + ((1 - τD) * D + (1 - τK) * X) / (1 - lam)

/-- Bilbiie, Ch 6, p. 12: the per-capita incomes average to aggregate income,
`λ·(H income) + (1-λ)·(S income) = wN + D + X` (for `λ ≠ 0, 1`). -/
theorem qt_income_aggregate {lam wN τD τK D X : ℝ} (hl0 : lam ≠ 0) (hl1 : lam ≠ 1) :
    lam * htmIncome lam wN τD τK D X + (1 - lam) * saverIncome lam wN τD τK D X =
      wN + D + X := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hl1)
  unfold htmIncome saverIncome
  field_simp
  ring

/-- Bilbiie, Ch 6, p. 12: under the perfect redistribution scheme `τ^D = τ^K = λ` both types
receive aggregate income `wN + D + X`: incomes are equal (`χ = 1`). -/
theorem qt_perfect_redistribution {lam wN D X : ℝ} (hl0 : lam ≠ 0) (hl1 : lam ≠ 1) :
    htmIncome lam wN lam lam D X = wN + D + X ∧ saverIncome lam wN lam lam D X = wN + D + X := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hl1)
  unfold htmIncome saverIncome
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- Bilbiie, Ch 6, p. 12: incomes are equal for all dividends and capital income iff
`τ^D = τ^K = λ` (for `λ ≠ 0, 1`). -/
theorem qt_perfect_redistribution_iff {lam wN τD τK : ℝ} (hl0 : lam ≠ 0) (hl1 : lam ≠ 1) :
    (∀ D X : ℝ, htmIncome lam wN τD τK D X = saverIncome lam wN τD τK D X) ↔
      τD = lam ∧ τK = lam := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hl1)
  constructor
  · intro h
    have hD := h 1 0
    have hX := h 0 1
    unfold htmIncome saverIncome at hD hX
    field_simp at hD hX
    constructor
    · linear_combination hD
    · linear_combination hX
  · rintro ⟨rfl, rfl⟩ D X
    rw [(qt_perfect_redistribution hl0 hl1).1, (qt_perfect_redistribution hl0 hl1).2]

/-- Bilbiie, Ch 6, p. 12: with the printed budget `λT^H = τ^D + τ^K X` (dividends `D` missing),
the scheme `τ^D = τ^K = λ` does not equalise incomes: at `λ = 1/2`, `wN = 0`, `D = 2`, `X = 0`,
hand-to-mouth income is `1` and saver income `2`; with the corrected budget both are `2`. -/
theorem qt_printed_budget_false :
    (0 + ((1 / 2 : ℝ) + 1 / 2 * 0) / (1 / 2)) = 1 ∧
      saverIncome (1 / 2) 0 (1 / 2) (1 / 2) 2 0 = 2 ∧
        htmIncome (1 / 2) 0 (1 / 2) (1 / 2) 2 0 = 2 := by
  unfold saverIncome htmIncome
  norm_num

/-- Bilbiie, Ch 6, pp. 13, 15: the printed amplification factors satisfy the complementarity
inequalities `2.25 > 1.51 × 1.11` (sticky prices) and `1.77 > 1.53 × 1.01` (sticky wages). -/
theorem qt_complementarity_arith :
    (1.51 : ℝ) * 1.11 < 2.25 ∧ (1.53 : ℝ) * 1.01 < 1.77 := by
  norm_num

/-- Bilbiie, Ch 6, p. 15: capital inequality alone amplifies by about 63% with sticky wages
(`1.53/0.94 ∈ (1.62, 1.63)`) and about 68% with sticky prices (`1.11/0.66 ∈ (1.68, 1.69)`). -/
theorem qt_ratio_arith :
    (1.62 : ℝ) < 1.53 / 0.94 ∧ (1.53 : ℝ) / 0.94 < 1.63 ∧ (1.68 : ℝ) < 1.11 / 0.66 ∧
      (1.11 : ℝ) / 0.66 < 1.69 := by
  norm_num

end Bilbiie.MultiplierAccelerator
