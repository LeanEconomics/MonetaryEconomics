import Mathlib.Analysis.SpecificLimits.Normed
import BLBTHANK.AggregateEuler
import BLBTHANK.CatchTwentyTwo
import Mathlib.Tactic.NormNum
import BLBTHANK.Markov
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A simple heterogeneous-agent model with capital: the multiplier-accelerator

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 6, "A Simple Heterogeneous-Agent Model with
Capital", pp. 4–7. A share `λ` of hand-to-mouth households (H) consume their income,
`c^H_t = y^H_t = χ y_t`; savers (S) obey `c^S_t = E_t c^S_{t+1} - r_t` and do all the investing,
with budget `C_Y c^S_t + I_Y/(1-λ) i_t = Y^S_Y y^S_t`, where `Y^S_Y = C_Y + I_Y/(1-λ)` and
`Y^H_Y = C_Y`. Investment follows the isoelastic rule `i_t = η y_t`, goods markets clear,
`y_t = C_Y c_t + I_Y i_t`, with `C_Y + I_Y = 1`. Then `c_t = (1-ηI_Y)/(1-I_Y) y_t`, so
`y_t = a c_t` with `a = (1-I_Y)/(1-ηI_Y)` (`accel`), `c^H_t = χa c_t`, and aggregate consumption
obeys `c_t = E_t c_{t+1} - (1-λ)/(1-λχa) r_t`.

Rational expectations are the `ExpectationSystem` of the Cochrane `KeynesianStickyPrices`
project, as in the Ch 2–4 projects; `lam` stands for `λ`, `IY` for `I_Y`. The aggregate Euler
equation is the THANK one (`Bilbiie.THANK.ae_agg_euler_iff`, Ch 4) with no risk (`s = 1`) and
effective cyclicality `χa`; the multipliers are TANK Euler coefficients (`Bilbiie.TANK.eulerCoef`,
Ch 3) at `σ = 1`.

## Main results

* `sm_ss_shares`, `sm_cons_share`, `sm_output_eq` (p. 5): `λY^H_Y + (1-λ)Y^S_Y = 1`;
  `c = (1-ηI_Y)/(1-I_Y) y`; `y = a c`.
* `sm_budgets_goods` (pp. 4–5): the two budget constraints aggregate to goods-market clearing.
* `sm_equal_incomes` (p. 5): with `χ = 1` incomes are proportional, `y^S = y^H = y`.
* `sm_htm_eq`, `sm_agg_euler_iff`, `sm_agg_euler_K` (pp. 5, 7): the aggregate Euler equation with
  the K&Y-inequality multiplier `(1-λ)/(1-λχa)`, and with the K-inequality multiplier
  `(1-λ)/(1-λa)` when `χ = 1`.
* `sm_accel_sub_one`, `sm_one_lt_accel_iff`, `sm_one_lt_multK_iff` (p. 6): capital inequality
  amplifies (`(1-λ)/(1-λa) > 1`) iff `η > 1`, under the explicit positivity conditions
  `1 - ηI_Y > 0` and `1 - λa > 0`; `sm_multK_needs_investment_pos`, `sm_multK_needs_denominator`:
  without them the claim fails.
* `sm_cross_fixed_point`, `sm_cross_series` (p. 6): the Keynesian-cross reading: the multiplier is
  the fixed point of `c = λχa c + (1-λ)x` and the sum of the rounds `(1-λ)∑(λχa)ⁿ`.

## Departures

* The positivity conditions `1 - ηI_Y > 0` and `1 - λa > 0` (resp. `1 - λχa > 0`) are implicit
  in the book; they are hypotheses here, and the iff of p. 6 is false without them.
* The book derives `c^S = (c - λχy)/(1-λ)` from aggregation only; that the saver budget is
  consistent with it (the budgets imply goods-market clearing) is proved in `sm_budgets_goods`.
-/

namespace Bilbiie.MultiplierAccelerator

open Cochrane.KeynesianStickyPrices Bilbiie.TANK Bilbiie.THANK

/-- Bilbiie, Ch 6, p. 5: the accelerator `a = (1-I_Y)/(1-ηI_Y)`: output per unit of aggregate
consumption under the investment rule `i = ηy`. -/
noncomputable def accel (IY η : ℝ) : ℝ := (1 - IY) / (1 - η * IY)

/-- Bilbiie, Ch 6, p. 4: the savers' steady-state income share `Y^S_Y = C_Y + I_Y/(1-λ)`, with
`C_Y = 1 - I_Y`. -/
noncomputable def ysShare (lam IY : ℝ) : ℝ := (1 - IY) + IY / (1 - lam)

/-- Bilbiie, Ch 6, p. 6: the capital-inequality multiplier `(1-λ)/(1-λa)` (`χ = 1`). -/
noncomputable def multK (lam IY η : ℝ) : ℝ := (1 - lam) / (1 - lam * accel IY η)

/-- Bilbiie, Ch 6, p. 7: the capital-and-income-inequality multiplier `(1-λ)/(1-λχa)`. -/
noncomputable def multKY (lam χ IY η : ℝ) : ℝ := (1 - lam) / (1 - lam * χ * accel IY η)

/-- Bilbiie, Ch 6, p. 7: the income-inequality multiplier `(1-λ)/(1-λχ)` (TANK, Ch 3). -/
noncomputable def multY (lam χ : ℝ) : ℝ := (1 - lam) / (1 - lam * χ)

/-- Bilbiie, Ch 6, p. 7: the income-inequality multiplier is the TANK Euler coefficient at
`σ = 1` (Ch 3). -/
theorem sm_multY_eq (lam χ : ℝ) : multY lam χ = eulerCoef 1 lam χ := by
  unfold multY eulerCoef
  ring

/-- Bilbiie, Ch 6, p. 7: the K&Y multiplier is the TANK Euler coefficient at `σ = 1` and
effective cyclicality `χa`. -/
theorem sm_multKY_eq (lam χ IY η : ℝ) : multKY lam χ IY η = eulerCoef 1 lam (χ * accel IY η) := by
  unfold multKY eulerCoef
  ring

/-- Bilbiie, Ch 6, pp. 6–7: the K multiplier is the K&Y multiplier at `χ = 1`. -/
theorem sm_multK_eq (lam IY η : ℝ) : multK lam IY η = multKY lam 1 IY η := by
  unfold multK multKY
  ring

/-- Bilbiie, Ch 6, p. 5 (steady state): the income shares aggregate to one,
`λY^H_Y + (1-λ)Y^S_Y = 1` with `Y^H_Y = C_Y = 1 - I_Y` (for `λ ≠ 1`). -/
theorem sm_ss_shares {lam IY : ℝ} (hlam : lam ≠ 1) :
    lam * (1 - IY) + (1 - lam) * ysShare lam IY = 1 := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  unfold ysShare
  field_simp
  ring

/-- Bilbiie, Ch 6, p. 5: `(1-λ)Y^S_Y = 1 - λC_Y`. -/
theorem sm_ysShare_mul {lam IY : ℝ} (hlam : lam ≠ 1) :
    (1 - lam) * ysShare lam IY = 1 - lam * (1 - IY) := by
  linarith [sm_ss_shares (IY := IY) hlam]

/-- Bilbiie, Ch 6, p. 5: from goods-market clearing `y = C_Y c + I_Y i`, `C_Y = 1 - I_Y`, and the
investment rule `i = ηy`, aggregate consumption is `c = (1-ηI_Y)/(1-I_Y) y` (for `I_Y ≠ 1`). -/
theorem sm_cons_share {IY η y c i : ℝ} (hI : IY ≠ 1) (hg : y = (1 - IY) * c + IY * i)
    (hi : i = η * y) : c = (1 - η * IY) / (1 - IY) * y := by
  have h1 : 1 - IY ≠ 0 := sub_ne_zero.mpr (Ne.symm hI)
  rw [hi] at hg
  field_simp
  linear_combination -hg

/-- Bilbiie, Ch 6, p. 5: equivalently `y = a c`, `a = (1-I_Y)/(1-ηI_Y)` (for `1 - ηI_Y ≠ 0`). -/
theorem sm_output_eq {IY η y c i : ℝ} (hηI : 1 - η * IY ≠ 0) (hg : y = (1 - IY) * c + IY * i)
    (hi : i = η * y) : y = accel IY η * c := by
  unfold accel
  rw [hi] at hg
  rw [div_mul_eq_mul_div, eq_div_iff hηI]
  linear_combination hg

/-- Bilbiie, Ch 6, pp. 4–5: the budget constraints `C_Y c^S + I_Y/(1-λ) i = Y^S_Y y^S` and
`c^H = y^H`, with the aggregations `c = λc^H + (1-λ)c^S` and `y = λY^H_Y y^H + (1-λ)Y^S_Y y^S`,
imply goods-market clearing `y = C_Y c + I_Y i` (for `λ ≠ 1`). -/
theorem sm_budgets_goods {lam IY y yH yS c cH cS i : ℝ} (hlam : lam ≠ 1)
    (hS : (1 - IY) * cS + IY / (1 - lam) * i = ysShare lam IY * yS) (hH : cH = yH)
    (hc : c = lam * cH + (1 - lam) * cS)
    (hy : y = lam * (1 - IY) * yH + (1 - lam) * ysShare lam IY * yS) :
    y = (1 - IY) * c + IY * i := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have e : (1 - lam) * (IY / (1 - lam) * i) = IY * i := by field_simp
  rw [hy, hc, hH, mul_assoc (1 - lam), ← hS]
  linear_combination e

/-- Bilbiie, Ch 6, p. 5: with `χ = 1` (`y^H = y`) incomes are proportional: `y^S = y` too
(for `λ ≠ 1` and `1 - λC_Y ≠ 0`). -/
theorem sm_equal_incomes {lam IY y yH yS : ℝ} (hlam : lam ≠ 1) (hd : 1 - lam * (1 - IY) ≠ 0)
    (hy : y = lam * (1 - IY) * yH + (1 - lam) * ysShare lam IY * yS) (hH : yH = y) :
    yS = y := by
  have hm := sm_ysShare_mul (IY := IY) hlam
  rw [hH] at hy
  apply mul_left_cancel₀ hd
  linear_combination -hy - yS * hm

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 6, pp. 5, 7: with `c^H_t = χ y_t`, goods-market clearing and `i_t = ηy_t`,
hand-to-mouth consumption is `c^H_t = χa c_t` at every date (for `1 - ηI_Y ≠ 0`). -/
theorem sm_htm_eq {χ IY η : ℝ} (hηI : 1 - η * IY ≠ 0) {y c cH i : ℕ → Ω → ℝ}
    (hH : ∀ t, cH t = χ • y t) (hg : ∀ t, y t = (1 - IY) • c t + IY • i t)
    (hi : ∀ t, i t = η • y t) : ∀ t, cH t = (χ * accel IY η) • c t := by
  intro t
  funext ω
  have e1 := congrFun (hH t) ω
  have e2 := congrFun (hg t) ω
  have e3 := congrFun (hi t) ω
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3 ⊢
  rw [e1, sm_output_eq hηI e2 e3, mul_assoc]

/-- Bilbiie, Ch 6, p. 7: with `c = λc^H + (1-λ)c^S`, `c^H = χy`, goods-market clearing and the
investment rule, the saver Euler equation `c^S_t = E_t c^S_{t+1} - r_t` holds at every date iff
the aggregate Euler equation `c_t = E_t c_{t+1} - (1-λ)/(1-λχa) r_t` does (for `λ ≠ 1`,
`1 - ηI_Y ≠ 0`, `1 - λχa ≠ 0`). -/
theorem sm_agg_euler_iff {lam χ IY η : ℝ} (hlam : lam ≠ 1) (hηI : 1 - η * IY ≠ 0)
    (hlc : 1 - lam * χ * accel IY η ≠ 0) {y c cH cS i r : ℕ → Ω → ℝ}
    (hagg : ∀ t, c t = lam • cH t + (1 - lam) • cS t) (hH : ∀ t, cH t = χ • y t)
    (hg : ∀ t, y t = (1 - IY) • c t + IY • i t) (hi : ∀ t, i t = η • y t) :
    (∀ t, cS t = 𝔼.E t (cS (t + 1)) - r t) ↔
      ∀ t, c t = 𝔼.E t (c (t + 1)) - multKY lam χ IY η • r t := by
  have hlc' : 1 - lam * (χ * accel IY η) ≠ 0 := by rwa [← mul_assoc]
  have h := ae_agg_euler_iff 𝔼 (s := 1) (σ := 1) (r := r) hlam hlc' hagg (sm_htm_eq hηI hH hg hi)
  simp only [one_smul, sub_self, zero_smul, add_zero, ae_delta_tank] at h
  rw [sm_multKY_eq]
  exact h

/-- Bilbiie, Ch 6, p. 5: with proportional incomes (`χ = 1`) the aggregate Euler equation is
`c_t = E_t c_{t+1} - (1-λ)/(1-λa) r_t`. -/
theorem sm_agg_euler_K {lam IY η : ℝ} (hlam : lam ≠ 1) (hηI : 1 - η * IY ≠ 0)
    (hla : 1 - lam * accel IY η ≠ 0) {y c cH cS i r : ℕ → Ω → ℝ}
    (hagg : ∀ t, c t = lam • cH t + (1 - lam) • cS t) (hH : ∀ t, cH t = y t)
    (hg : ∀ t, y t = (1 - IY) • c t + IY • i t) (hi : ∀ t, i t = η • y t) :
    (∀ t, cS t = 𝔼.E t (cS (t + 1)) - r t) ↔
      ∀ t, c t = 𝔼.E t (c (t + 1)) - multK lam IY η • r t := by
  have hH' : ∀ t, cH t = (1 : ℝ) • y t := fun t => by rw [one_smul, hH t]
  rw [sm_multK_eq]
  exact sm_agg_euler_iff 𝔼 hlam hηI (by rwa [mul_one]) hagg hH' hg hi

/-- Bilbiie, Ch 6, p. 6: `a - 1 = I_Y(η-1)/(1-ηI_Y)` (for `1 - ηI_Y ≠ 0`). -/
theorem sm_accel_sub_one {IY η : ℝ} (hηI : 1 - η * IY ≠ 0) :
    accel IY η - 1 = IY * (η - 1) / (1 - η * IY) := by
  unfold accel
  rw [div_sub_one hηI]
  congr 1
  ring

/-- Bilbiie, Ch 6, p. 6: for `I_Y > 0` and `1 - ηI_Y > 0`, `a > 1` iff `η > 1`. -/
theorem sm_one_lt_accel_iff {IY η : ℝ} (hI : 0 < IY) (hηI : 0 < 1 - η * IY) :
    1 < accel IY η ↔ 1 < η := by
  rw [← sub_pos, sm_accel_sub_one hηI.ne', div_pos_iff_of_pos_right hηI,
    mul_pos_iff_of_pos_left hI, sub_pos]

/-- Bilbiie, Ch 6, p. 6: capital inequality amplifies the response to the real rate,
`(1-λ)/(1-λa) > 1`, iff investment is more than one-for-one procyclical, `η > 1` (for
`λ > 0`, `I_Y > 0`, and the implicit positivity conditions `1 - ηI_Y > 0`, `1 - λa > 0`). -/
theorem sm_one_lt_multK_iff {lam IY η : ℝ} (hl0 : 0 < lam) (hI : 0 < IY)
    (hηI : 0 < 1 - η * IY) (hla : 0 < 1 - lam * accel IY η) :
    1 < multK lam IY η ↔ 1 < η := by
  rw [← sm_one_lt_accel_iff hI hηI, multK, one_lt_div hla]
  constructor
  · intro h
    by_contra hc
    nlinarith [not_lt.mp hc]
  · intro h
    nlinarith

/-- Bilbiie, Ch 6, p. 6: the condition `1 - ηI_Y > 0` cannot be dropped: at `λ = I_Y = 1/2`,
`η = 3 > 1` (so `1 - ηI_Y < 0` and `a = -1`) the multiplier is `1/3 < 1`. -/
theorem sm_multK_needs_investment_pos :
    1 - (3 : ℝ) * (1 / 2) < 0 ∧ multK (1 / 2) (1 / 2) 3 = 1 / 3 := by
  unfold multK accel
  norm_num

/-- Bilbiie, Ch 6, p. 6: the condition `1 - λa > 0` cannot be dropped: at `λ = I_Y = 1/2`,
`η = 9/5 > 1` (`a = 5`, `1 - λa < 0`) the multiplier is `-1/3 < 1`. -/
theorem sm_multK_needs_denominator :
    1 - (1 / 2 : ℝ) * accel (1 / 2) (9 / 5) < 0 ∧ multK (1 / 2) (1 / 2) (9 / 5) = -1 / 3 := by
  unfold multK accel
  norm_num

/-- Bilbiie, Ch 6, p. 6 (the Keynesian cross): with `x = E_t c^S_{t+1} - r_t` the saver
consumption, aggregate demand `c = λχa c + (1-λ)x` holds iff `c = (1-λ)/(1-λχa) x`
(for `1 - λχa ≠ 0`). -/
theorem sm_cross_fixed_point {lam χ IY η c x : ℝ} (hlc : 1 - lam * χ * accel IY η ≠ 0) :
    c = lam * χ * accel IY η * c + (1 - lam) * x ↔ c = multKY lam χ IY η * x := by
  unfold multKY
  rw [div_mul_eq_mul_div, eq_div_iff hlc]
  constructor <;> intro h <;> linarith

/-- Bilbiie, Ch 6, p. 6: the rounds of the multiplier-accelerator: a unit of saver demand creates
`(1-λ)(λχa)ⁿ` in round `n`, and the rounds sum to `(1-λ)/(1-λχa)` (for `|λχa| < 1`). -/
theorem sm_cross_series {lam χ IY η : ℝ} (h : |lam * χ * accel IY η| < 1) :
    HasSum (fun n : ℕ => (1 - lam) * (lam * χ * accel IY η) ^ n) (multKY lam χ IY η) := by
  have hs := (hasSum_geometric_of_abs_lt_one h).mul_left (1 - lam)
  unfold multKY
  rwa [div_eq_mul_inv]

end Bilbiie.MultiplierAccelerator

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# THANK with capital: compounding, forward guidance and determinacy

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 6, "Policy Implications: Determinacy and
Forward Guidance", pp. 9–11. With idiosyncratic risk the savers' self-insurance Euler equation is
`c^S_t = s E_t c^S_{t+1} + (1-s) E_t c^H_{t+1} - r_t`; with the simple model's `c^H = χy`,
`i = ηy` and goods-market clearing, aggregate consumption obeys `c_t = Θ E_t c_{t+1} - Ω r_t`,
`Θ = 1 + (1-s)(χa-1)/(1-λχa)`, `Ω = (1-λ)/(1-λχa)`, `a = (1-I_Y)/(1-ηI_Y)`. This is the Ch 4
THANK aggregate Euler equation (`Bilbiie.THANK.ae_agg_euler_iff`) at effective cyclicality `χa`
and `σ = 1`: `Θ = δ(s, λ, χa)`.

Rational expectations are the `ExpectationSystem` of the Cochrane `KeynesianStickyPrices`
project. Forward guidance uses the Ch 2 iteration (`Bilbiie.RANKCross.fg_iterate`,
`fg_response`); determinacy uses the Ch 4 one-equation THANK results (`dt_one_equation`,
`dt_determinate_iff`, `dt_hank_taylor_iff`), which rest on the scalar determinacy theorem of
the Cochrane project.

## Main results

* `tk_thetaK_eq`, `tk_agg_euler_iff` (p. 9): the aggregate Euler equation with `Θ` and `Ω`.
* `tk_one_lt_theta_iff`, `tk_chi_accel_iff`, `tk_compounding_iff` (p. 9): compounding `Θ > 1` iff
  `χa > 1` iff `η > 1 + (1-χ)(1-I_Y)/I_Y` (an iff where the book writes `⇒`).
* `tk_compounding_acyclical`, `tk_fg_puzzle_procyclical` (p. 10): compounding (hence the
  forward-guidance puzzle) with acyclical (`χ = 1`, `η > 1`) or procyclical (`χ = 1/2`) income
  inequality.
* `tk_fg_iterate`, `tk_fg_response` (p. 10): `∂c_t/∂(-r_{t+T}) = Θᵀ Ω`.
* `tk_fg_strictMono_iff` (p. 10): the response increases with the horizon iff `Θ > 1` (printed
  "`Ω > 1`"); `tk_omega_iff_theta`: with risk (`s < 1`) and `λ > 0` the two are equivalent;
  `tk_omega_printed_tank`: without risk `Ω > 1` does not make the response increase.
* `tk_one_equation`, `tk_determinate_iff` (p. 10): with `r_t + E_t π_{t+1} = φ_π π_t` and
  `π_t = κc_t`, `(1 + φκΩ)c_t = (Θ + κΩ)E_t c_{t+1}`, determinate iff `|Θ + κΩ| < |1 + φκΩ|`.
* `tk_taylor_iff`, `tk_taylor_principle_K` (p. 10): `φ_π > 1 + (Θ-1)/(κΩ)` under explicit
  conditions on the primitives; `tk_determinacy_two_branch`: the full condition also admits
  `φ_π < -1 - (Θ+1)/(κΩ)`.
* `tk_threshold_gt_one_iff` (p. 11): the threshold exceeds the Taylor principle iff `Θ > 1`, iff
  `η > 1 + (1-χ)(1-I_Y)/I_Y`.

## Departures

* p. 10: "sufficiently procyclical such that `Ω > 1`" should read `Θ > 1`; under the section's
  maintained assumptions (`λ > 0`, `s < 1`, `1 - λχa > 0`) the two conditions are equivalent
  (`tk_omega_iff_theta`), but `Ω` is the impact multiplier, not the growth rate of the response.
* p. 10: "the coefficient on expected consumption must be less than one" — in absolute value; the
  printed threshold is the exact condition only for `1 + φκΩ ≥ 0`
  (`tk_determinacy_two_branch`).
* p. 9: the compounding condition is an iff, not only `⇒`.
-/

namespace Bilbiie.MultiplierAccelerator

open Cochrane.KeynesianStickyPrices Bilbiie.TANK Bilbiie.THANK

/-- Bilbiie, Ch 6, p. 9: the coefficient on expected consumption,
`Θ = 1 + (1-s)(χa-1)/(1-λχa)`. -/
noncomputable def thetaK (s lam χ IY η : ℝ) : ℝ :=
  1 + (1 - s) * (χ * accel IY η - 1) / (1 - lam * χ * accel IY η)

/-- Bilbiie, Ch 6, p. 9: `Θ` is the Ch 4 THANK coefficient `δ` at effective cyclicality `χa`. -/
theorem tk_thetaK_eq (s lam χ IY η : ℝ) : thetaK s lam χ IY η = delta s lam (χ * accel IY η) := by
  unfold thetaK delta
  ring

/-- Bilbiie, Ch 6, p. 9: without risk (`s = 1`) `Θ = 1`. -/
theorem tk_theta_tank (lam χ IY η : ℝ) : thetaK 1 lam χ IY η = 1 := by
  simp [thetaK]

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 6, p. 9: with `c = λc^H + (1-λ)c^S`, `c^H = χy`, goods-market clearing and
`i = ηy`, the self-insurance Euler equation
`c^S_t = s E_t c^S_{t+1} + (1-s) E_t c^H_{t+1} - r_t` holds at every date iff
`c_t = Θ E_t c_{t+1} - Ω r_t` does (for `λ ≠ 1`, `1 - ηI_Y ≠ 0`, `1 - λχa ≠ 0`). -/
theorem tk_agg_euler_iff {s lam χ IY η : ℝ} (hlam : lam ≠ 1) (hηI : 1 - η * IY ≠ 0)
    (hlc : 1 - lam * χ * accel IY η ≠ 0) {y c cH cS i r : ℕ → Ω → ℝ}
    (hagg : ∀ t, c t = lam • cH t + (1 - lam) • cS t) (hH : ∀ t, cH t = χ • y t)
    (hg : ∀ t, y t = (1 - IY) • c t + IY • i t) (hi : ∀ t, i t = η • y t) :
    (∀ t, cS t = s • 𝔼.E t (cS (t + 1)) + (1 - s) • 𝔼.E t (cH (t + 1)) - r t) ↔
      ∀ t, c t = thetaK s lam χ IY η • 𝔼.E t (c (t + 1)) - multKY lam χ IY η • r t := by
  have hlc' : 1 - lam * (χ * accel IY η) ≠ 0 := by rwa [← mul_assoc]
  have h := ae_agg_euler_iff 𝔼 (s := s) (σ := 1) (r := r) hlam hlc' hagg (sm_htm_eq hηI hH hg hi)
  simp only [one_smul] at h
  rw [tk_thetaK_eq, sm_multKY_eq]
  exact h

/-- Bilbiie, Ch 6, p. 9: with risk (`s < 1`) and `λχa < 1`, compounding `Θ > 1` iff `χa > 1`. -/
theorem tk_one_lt_theta_iff {s lam χ IY η : ℝ} (hs : s < 1) (hlc : lam * χ * accel IY η < 1) :
    1 < thetaK s lam χ IY η ↔ 1 < χ * accel IY η := by
  rw [tk_thetaK_eq]
  exact ae_one_lt_delta_iff hs (by rwa [← mul_assoc])

/-- Bilbiie, Ch 6, p. 9: for `I_Y > 0` and `1 - ηI_Y > 0`, `χa > 1` iff
`η > 1 + (1-χ)(1-I_Y)/I_Y`. -/
theorem tk_chi_accel_iff {χ IY η : ℝ} (hI : 0 < IY) (hηI : 0 < 1 - η * IY) :
    1 < χ * accel IY η ↔ 1 + (1 - χ) * (1 - IY) / IY < η := by
  unfold accel
  rw [mul_div_assoc', one_lt_div hηI, ← lt_sub_iff_add_lt', div_lt_iff₀ hI]
  constructor <;> intro h <;> linarith

/-- Bilbiie, Ch 6, p. 9: compounding. With risk, `λχa < 1`, `I_Y > 0` and `1 - ηI_Y > 0`,
`Θ > 1` iff investment is procyclical enough, `η > 1 + (1-χ)(1-I_Y)/I_Y`. -/
theorem tk_compounding_iff {s lam χ IY η : ℝ} (hs : s < 1) (hlc : lam * χ * accel IY η < 1)
    (hI : 0 < IY) (hηI : 0 < 1 - η * IY) :
    1 < thetaK s lam χ IY η ↔ 1 + (1 - χ) * (1 - IY) / IY < η :=
  (tk_one_lt_theta_iff hs hlc).trans (tk_chi_accel_iff hI hηI)

/-- Bilbiie, Ch 6, p. 10: with acyclical income inequality (`χ = 1`) and `η > 1`, the model
compounds (`s < 1`, `λa < 1`, `I_Y > 0`, `1 - ηI_Y > 0`). -/
theorem tk_compounding_acyclical {s lam IY η : ℝ} (hs : s < 1) (hla : lam * accel IY η < 1)
    (hI : 0 < IY) (hηI : 0 < 1 - η * IY) (hη : 1 < η) : 1 < thetaK s lam 1 IY η := by
  rw [tk_compounding_iff hs (by rwa [mul_one]) hI hηI]
  simpa using hη

/-- Bilbiie, Ch 6, p. 10: compounding with procyclical income inequality: at `χ = 1/2`,
`s = 1/2`, `λ = 1/5`, `I_Y = 1/2`, `η = 9/5` (so `1 - ηI_Y = 1/10 > 0`, `a = 5`,
`λχa = 1/2 < 1`) `Θ = 5/2 > 1`. -/
theorem tk_fg_puzzle_procyclical :
    0 < 1 - (9 / 5 : ℝ) * (1 / 2) ∧ (1 / 5 : ℝ) * (1 / 2) * accel (1 / 2) (9 / 5) < 1 ∧
      thetaK (1 / 2) (1 / 5) (1 / 2) (1 / 2) (9 / 5) = 5 / 2 := by
  unfold thetaK accel
  norm_num

/-- Bilbiie, Ch 6, p. 10: iterating `c_t = Θ E_t c_{t+1} - Ω r_t` for `T` periods,
`c_t = Θᵀ E_t c_{t+T} - Ω ∑_{j<T} Θʲ E_t r_{t+j}` (Ch 2 `fg_iterate`). -/
theorem tk_fg_iterate {s lam χ IY η : ℝ} {c r : ℕ → Ω → ℝ} (hr : 𝔼.Adapted r)
    (hc : ∀ t, c t = thetaK s lam χ IY η • 𝔼.E t (c (t + 1)) - multKY lam χ IY η • r t)
    (t T : ℕ) :
    c t = thetaK s lam χ IY η ^ T • 𝔼.E t (c (t + T)) -
      multKY lam χ IY η • ∑ j ∈ Finset.range T, thetaK s lam χ IY η ^ j • 𝔼.E t (r (t + j)) :=
  Bilbiie.RANKCross.fg_iterate 𝔼 hr hc t T

/-- Bilbiie, Ch 6, p. 10: an announced cut `ε` in `r_{t+T}` (horizon `N > T`, same terminal
expectation) raises `c_t` by `Ω Θᵀ ε`: `∂c_t/∂(-r_{t+T}) = ΘᵀΩ` (Ch 2 `fg_response`). -/
theorem tk_fg_response {s lam χ IY η ε : ℝ} {c c' r r' : ℕ → Ω → ℝ} (hr : 𝔼.Adapted r)
    (hr' : 𝔼.Adapted r')
    (hc : ∀ t, c t = thetaK s lam χ IY η • 𝔼.E t (c (t + 1)) - multKY lam χ IY η • r t)
    (hc' : ∀ t, c' t = thetaK s lam χ IY η • 𝔼.E t (c' (t + 1)) - multKY lam χ IY η • r' t)
    {t T N : ℕ} (hTN : T < N)
    (hcut : ∀ j < N, r' (t + j) = r (t + j) - fun _ => if j = T then ε else 0)
    (hterm : 𝔼.E t (c' (t + N)) = 𝔼.E t (c (t + N))) :
    c' t - c t = fun _ => multKY lam χ IY η * thetaK s lam χ IY η ^ T * ε :=
  Bilbiie.RANKCross.fg_response 𝔼 hr hr' hc hc' hTN hcut hterm

/-- Bilbiie, Ch 6, p. 10: for `Ω > 0` and a cut `ε > 0`, the response `ΩΘᵀε` is strictly
increasing in the horizon `T` iff `Θ > 1` (the book prints "`Ω > 1`"). -/
theorem tk_fg_strictMono_iff {θ w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) :
    StrictMono (fun T : ℕ => w * θ ^ T * ε) ↔ 1 < θ := by
  have hwe : 0 < w * ε := mul_pos hw hε
  constructor
  · intro h
    have h1 := h (Nat.lt_succ_self 0)
    simp only [pow_zero, pow_one] at h1
    nlinarith
  · intro h m n hmn
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ h hmn) hw) hε

/-- Bilbiie, Ch 6, p. 10: for `λ > 0` and `1 - λχa > 0`, `Ω > 1` iff `χa > 1`. -/
theorem tk_omega_gt_one_iff {lam χ IY η : ℝ} (hl0 : 0 < lam) (hA : 0 < 1 - lam * χ * accel IY η) :
    1 < multKY lam χ IY η ↔ 1 < χ * accel IY η := by
  rw [multKY, one_lt_div hA, mul_assoc]
  constructor
  · intro h
    by_contra hc
    nlinarith [not_lt.mp hc]
  · intro h
    nlinarith

/-- Bilbiie, Ch 6, p. 10: with risk (`s < 1`), `λ > 0` and `1 - λχa > 0`, the printed condition
`Ω > 1` is equivalent to the correct one, `Θ > 1`. -/
theorem tk_omega_iff_theta {s lam χ IY η : ℝ} (hl0 : 0 < lam) (hs : s < 1)
    (hA : 0 < 1 - lam * χ * accel IY η) :
    1 < multKY lam χ IY η ↔ 1 < thetaK s lam χ IY η :=
  (tk_omega_gt_one_iff hl0 hA).trans (tk_one_lt_theta_iff hs (by linarith)).symm

/-- Bilbiie, Ch 6, p. 10: `Ω > 1` alone does not make the response increase with the horizon:
without risk (`s = 1`) at `λ = I_Y = 1/2`, `χ = 1`, `η = 5/4`, `Ω = 3/2 > 1` but `Θ = 1` and the
response `ΩΘᵀ` is constant. -/
theorem tk_omega_printed_tank :
    multKY (1 / 2) 1 (1 / 2) (5 / 4) = 3 / 2 ∧
      ¬ StrictMono (fun T : ℕ => multKY (1 / 2) 1 (1 / 2) (5 / 4) * thetaK 1 (1 / 2) 1 (1 / 2)
        (5 / 4) ^ T * 1) := by
  refine ⟨by unfold multKY accel; norm_num, fun h => ?_⟩
  have h1 := h (Nat.lt_succ_self 0)
  simp only [tk_theta_tank, one_pow] at h1
  exact lt_irrefl _ h1

/-- Bilbiie, Ch 6, p. 10: substituting the rule `r_t + E_t π_{t+1} = φ_π π_t` and the static
Phillips curve `π_t = κc_t` into `c_t = Θ E_t c_{t+1} - Ω r_t` gives
`(1 + φ_π κΩ) c_t = (Θ + κΩ) E_t c_{t+1}` (Ch 4 `dt_one_equation`). -/
theorem tk_one_equation {s lam χ IY η κ φ : ℝ} {c π r : ℕ → Ω → ℝ}
    (heu : ∀ t, c t = thetaK s lam χ IY η • 𝔼.E t (c (t + 1)) - multKY lam χ IY η • r t)
    (hrule : ∀ t, r t + 𝔼.E t (π (t + 1)) = φ • π t) (hpc : ∀ t, π t = κ • c t) :
    ForwardSolution.ScalarEq 𝔼 (1 + φ * κ * multKY lam χ IY η)
      (thetaK s lam χ IY η + κ * multKY lam χ IY η) 0 c :=
  dt_one_equation 𝔼 (i := fun t => φ • π t)
    (fun t => by rw [← eq_sub_of_add_eq (hrule t)]; exact heu t) hpc (fun _ => rfl)

/-- Bilbiie, Ch 6, p. 10: the equilibrium is determinate (exactly one bounded solution for every
bounded adapted forcing) iff `|Θ + κΩ| < |1 + φ_π κΩ|` (Ch 4 `dt_determinate_iff`). -/
theorem tk_determinate_iff [Nonempty Ω] {s lam χ IY η κ φ : ℝ}
    (hAB : 1 + φ * κ * multKY lam χ IY η ≠ 0 ∨ thetaK s lam χ IY η + κ * multKY lam χ IY η ≠ 0) :
    (∀ f : ℕ → Ω → ℝ, BoundedProc f → 𝔼.Adapted f →
      ∃! z, BoundedProc z ∧ ForwardSolution.ScalarEq 𝔼 (1 + φ * κ * multKY lam χ IY η)
        (thetaK s lam χ IY η + κ * multKY lam χ IY η) f z) ↔
      |thetaK s lam χ IY η + κ * multKY lam χ IY η| < |1 + φ * κ * multKY lam χ IY η| :=
  dt_determinate_iff 𝔼 hAB

/-- Bilbiie, Ch 6, p. 10: for `κ > 0`, `Ω > 0`, `φ_π ≥ 0` and `Θ + κΩ ≥ 0`, determinacy iff
`φ_π > 1 + (Θ-1)/(κΩ)` (Ch 4 `dt_hank_taylor_iff`). -/
theorem tk_taylor_iff {s lam χ IY η κ φ : ℝ} (hκ : 0 < κ) (hw : 0 < multKY lam χ IY η)
    (hφ : 0 ≤ φ) (hv : 0 ≤ thetaK s lam χ IY η + κ * multKY lam χ IY η) :
    |thetaK s lam χ IY η + κ * multKY lam χ IY η| < |1 + φ * κ * multKY lam χ IY η| ↔
      1 + (thetaK s lam χ IY η - 1) / (κ * multKY lam χ IY η) < φ :=
  dt_hank_taylor_iff hκ hw hφ hv

/-- Bilbiie, Ch 6, p. 9: for `0 ≤ s ≤ 1`, `λ ≤ 1`, `χa ≥ 0` and `1 - λχa > 0`, `Θ ≥ 0`. -/
theorem tk_theta_nonneg {s lam χ IY η : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hl1 : lam ≤ 1)
    (hx : 0 ≤ χ * accel IY η) (hA : 0 < 1 - lam * χ * accel IY η) :
    0 ≤ thetaK s lam χ IY η := by
  have hA' : 0 < 1 - lam * (χ * accel IY η) := by rwa [← mul_assoc]
  have h := ae_delta_mul (s := s) hA'.ne'
  rw [tk_thetaK_eq]
  have hr : 0 ≤ s * (1 - lam * (χ * accel IY η)) + (1 - s) * (1 - lam) * (χ * accel IY η) :=
    add_nonneg (mul_nonneg hs0 hA'.le) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hx)
  by_contra hc
  nlinarith [not_le.mp hc]

/-- Bilbiie, Ch 6, p. 10: the determinacy condition from primitives. For `κ > 0`, `φ_π ≥ 0`,
`0 ≤ s ≤ 1`, `0 ≤ λ < 1`, `χ ≥ 0`, `0 < I_Y < 1`, `1 - ηI_Y > 0` and `1 - λχa > 0`, the
equilibrium is determinate iff `φ_π > 1 + (Θ-1)/(κΩ)`. -/
theorem tk_taylor_principle_K {s lam χ IY η κ φ : ℝ} (hκ : 0 < κ) (hφ : 0 ≤ φ) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hl1 : lam < 1) (hχ : 0 ≤ χ) (hI1 : IY < 1) (hηI : 0 < 1 - η * IY)
    (hA : 0 < 1 - lam * χ * accel IY η) :
    |thetaK s lam χ IY η + κ * multKY lam χ IY η| < |1 + φ * κ * multKY lam χ IY η| ↔
      1 + (thetaK s lam χ IY η - 1) / (κ * multKY lam χ IY η) < φ := by
  have ha : 0 < accel IY η := div_pos (by linarith) hηI
  have hw : 0 < multKY lam χ IY η := div_pos (by linarith) hA
  have hθ := tk_theta_nonneg hs0 hs1 hl1.le (mul_nonneg hχ ha.le) hA
  exact tk_taylor_iff hκ hw hφ (add_nonneg hθ (mul_pos hκ hw).le)

/-- Bilbiie, Ch 6, p. 10: the full determinacy region. For `κΩ > 0` and `Θ + κΩ ≥ 0`,
`|Θ + κΩ| < |1 + φκΩ|` iff `φ > 1 + (Θ-1)/(κΩ)` or `φ < -1 - (Θ+1)/(κΩ)`; the book records only
the first branch. -/
theorem tk_determinacy_two_branch {θ w κ φ : ℝ} (hkw : 0 < κ * w) (hv : 0 ≤ θ + κ * w) :
    |θ + κ * w| < |1 + φ * κ * w| ↔
      1 + (θ - 1) / (κ * w) < φ ∨ φ < -1 - (θ + 1) / (κ * w) := by
  have e1 : 1 + (θ - 1) / (κ * w) = (κ * w + θ - 1) / (κ * w) := by
    rw [eq_div_iff hkw.ne', add_mul, div_mul_cancel₀ _ hkw.ne']
    ring
  have e2 : -1 - (θ + 1) / (κ * w) = (-(κ * w) - (θ + 1)) / (κ * w) := by
    rw [eq_div_iff hkw.ne', sub_mul, div_mul_cancel₀ _ hkw.ne']
    ring
  rw [abs_of_nonneg hv, lt_abs, e1, e2, div_lt_iff₀ hkw, lt_div_iff₀ hkw]
  constructor
  · rintro (h | h)
    · left
      linarith
    · right
      linarith
  · rintro (h | h)
    · left
      linarith
    · right
      linarith

/-- Bilbiie, Ch 6, p. 11: for `κΩ > 0` the determinacy threshold exceeds the Taylor principle iff
`Θ > 1`; with risk, `λχa < 1`, `I_Y > 0` and `1 - ηI_Y > 0`, iff
`η > 1 + (1-χ)(1-I_Y)/I_Y`. -/
theorem tk_threshold_gt_one_iff {s lam χ IY η κ : ℝ} (hkw : 0 < κ * multKY lam χ IY η)
    (hs : s < 1) (hlc : lam * χ * accel IY η < 1) (hI : 0 < IY) (hηI : 0 < 1 - η * IY) :
    (1 < 1 + (thetaK s lam χ IY η - 1) / (κ * multKY lam χ IY η) ↔ 1 < thetaK s lam χ IY η) ∧
      (1 < thetaK s lam χ IY η ↔ 1 + (1 - χ) * (1 - IY) / IY < η) := by
  refine ⟨?_, tk_compounding_iff hs hlc hI hηI⟩
  rw [lt_add_iff_pos_right, div_pos_iff_of_pos_right hkw, sub_pos]

end Bilbiie.MultiplierAccelerator

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

set_option linter.style.longLine false
#print axioms Bilbiie.MultiplierAccelerator.accel
#print axioms Bilbiie.MultiplierAccelerator.ysShare
#print axioms Bilbiie.MultiplierAccelerator.multK
#print axioms Bilbiie.MultiplierAccelerator.multKY
#print axioms Bilbiie.MultiplierAccelerator.multY
#print axioms Bilbiie.MultiplierAccelerator.sm_multY_eq
#print axioms Bilbiie.MultiplierAccelerator.sm_multKY_eq
#print axioms Bilbiie.MultiplierAccelerator.sm_multK_eq
#print axioms Bilbiie.MultiplierAccelerator.sm_ss_shares
#print axioms Bilbiie.MultiplierAccelerator.sm_ysShare_mul
#print axioms Bilbiie.MultiplierAccelerator.sm_cons_share
#print axioms Bilbiie.MultiplierAccelerator.sm_output_eq
#print axioms Bilbiie.MultiplierAccelerator.sm_budgets_goods
#print axioms Bilbiie.MultiplierAccelerator.sm_equal_incomes
#print axioms Bilbiie.MultiplierAccelerator.sm_htm_eq
#print axioms Bilbiie.MultiplierAccelerator.sm_agg_euler_iff
#print axioms Bilbiie.MultiplierAccelerator.sm_agg_euler_K
#print axioms Bilbiie.MultiplierAccelerator.sm_accel_sub_one
#print axioms Bilbiie.MultiplierAccelerator.sm_one_lt_accel_iff
#print axioms Bilbiie.MultiplierAccelerator.sm_one_lt_multK_iff
#print axioms Bilbiie.MultiplierAccelerator.sm_multK_needs_investment_pos
#print axioms Bilbiie.MultiplierAccelerator.sm_multK_needs_denominator
#print axioms Bilbiie.MultiplierAccelerator.sm_cross_fixed_point
#print axioms Bilbiie.MultiplierAccelerator.sm_cross_series
#print axioms Bilbiie.MultiplierAccelerator.cp_gap_eq
#print axioms Bilbiie.MultiplierAccelerator.cp_complementarity_iff
#print axioms Bilbiie.MultiplierAccelerator.cp_complementarity_iff_eta
#print axioms Bilbiie.MultiplierAccelerator.cp_book_sufficient
#print axioms Bilbiie.MultiplierAccelerator.cp_neutral
#print axioms Bilbiie.MultiplierAccelerator.cp_both_procyclical
#print axioms Bilbiie.MultiplierAccelerator.incCoef
#print axioms Bilbiie.MultiplierAccelerator.consCoef
#print axioms Bilbiie.MultiplierAccelerator.iq_income_ineq
#print axioms Bilbiie.MultiplierAccelerator.iq_cons_ineq
#print axioms Bilbiie.MultiplierAccelerator.iq_denom_pos
#print axioms Bilbiie.MultiplierAccelerator.iq_income_counter_iff
#print axioms Bilbiie.MultiplierAccelerator.iq_cons_counter_iff
#print axioms Bilbiie.MultiplierAccelerator.iq_cons_counter_acyclical_income
#print axioms Bilbiie.MultiplierAccelerator.iq_coef_gap
#print axioms Bilbiie.MultiplierAccelerator.iq_more_counter_iff
#print axioms Bilbiie.MultiplierAccelerator.iq_more_counter_of
#print axioms Bilbiie.MultiplierAccelerator.iq_more_counter_printed_false
#print axioms Bilbiie.MultiplierAccelerator.iq_more_counter_univ_iff
#print axioms Bilbiie.MultiplierAccelerator.thetaK
#print axioms Bilbiie.MultiplierAccelerator.tk_thetaK_eq
#print axioms Bilbiie.MultiplierAccelerator.tk_theta_tank
#print axioms Bilbiie.MultiplierAccelerator.tk_agg_euler_iff
#print axioms Bilbiie.MultiplierAccelerator.tk_one_lt_theta_iff
#print axioms Bilbiie.MultiplierAccelerator.tk_chi_accel_iff
#print axioms Bilbiie.MultiplierAccelerator.tk_compounding_iff
#print axioms Bilbiie.MultiplierAccelerator.tk_compounding_acyclical
#print axioms Bilbiie.MultiplierAccelerator.tk_fg_puzzle_procyclical
#print axioms Bilbiie.MultiplierAccelerator.tk_fg_iterate
#print axioms Bilbiie.MultiplierAccelerator.tk_fg_response
#print axioms Bilbiie.MultiplierAccelerator.tk_fg_strictMono_iff
#print axioms Bilbiie.MultiplierAccelerator.tk_omega_gt_one_iff
#print axioms Bilbiie.MultiplierAccelerator.tk_omega_iff_theta
#print axioms Bilbiie.MultiplierAccelerator.tk_omega_printed_tank
#print axioms Bilbiie.MultiplierAccelerator.tk_one_equation
#print axioms Bilbiie.MultiplierAccelerator.tk_determinate_iff
#print axioms Bilbiie.MultiplierAccelerator.tk_taylor_iff
#print axioms Bilbiie.MultiplierAccelerator.tk_theta_nonneg
#print axioms Bilbiie.MultiplierAccelerator.tk_taylor_principle_K
#print axioms Bilbiie.MultiplierAccelerator.tk_determinacy_two_branch
#print axioms Bilbiie.MultiplierAccelerator.tk_threshold_gt_one_iff
#print axioms Bilbiie.MultiplierAccelerator.qt_htm_share
#print axioms Bilbiie.MultiplierAccelerator.htmIncome
#print axioms Bilbiie.MultiplierAccelerator.saverIncome
#print axioms Bilbiie.MultiplierAccelerator.qt_income_aggregate
#print axioms Bilbiie.MultiplierAccelerator.qt_perfect_redistribution
#print axioms Bilbiie.MultiplierAccelerator.qt_perfect_redistribution_iff
#print axioms Bilbiie.MultiplierAccelerator.qt_printed_budget_false
#print axioms Bilbiie.MultiplierAccelerator.qt_complementarity_arith
#print axioms Bilbiie.MultiplierAccelerator.qt_ratio_arith
