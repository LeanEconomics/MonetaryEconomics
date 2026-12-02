/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecificLimits.Normed
import BLBTHANK.AggregateEuler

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
