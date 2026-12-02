import BLBTHANK.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Mul
import BLBTHANK.AggregateEuler
import KeynesianStickyPrices.ForwardSolution
import Mathlib.Analysis.Real.Sqrt
import BLBTHANK.PriceLevel
import BLBTANK.Core
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# THANK with bonds: budgets and the steady-state demand for liquidity

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 5, "THANK with Bonds-Liquidity" and "Demand
for Bonds-Liquidity in THANK", pp. 2–6. Government bonds are the only liquid asset; the
hand-to-mouth (H) households choose not to save (`Z^H = 0`), so with the Ch 4 bond flows and
bond-market clearing `B = (1-λ)Z^S` the savers hold `B^S = s/(1-λ) B` and the H households
`B^H = (1-s)/λ B`. In the steady state with a balanced budget `T = (R-1)B` and log utility, the
self-insurance Euler equation pins down the bond demand `B(R)` in closed form.

The stationary mass `λ = (1-s)/(2-s-h)` and its flow balance are the Ch 4 objects
`Bilbiie.THANK.lamStat` and `Bilbiie.THANK.mk_balance`; `lam` stands for `λ`.

## Main results

* `bd_bond_flows`, `bd_budgets` (pp. 2–3): the bond holdings on the islands and the budgets
  `C^H = Ŷ^H + (1-s)/λ RB`, `C^S + B'/(1-λ) = Ŷ^S + s/(1-λ) RB`.
* `bd_ss_budgets`, `bd_resource` (p. 4): the steady-state budgets with `T = (R-1)B` and the
  resource constraint they imply.
* `bd_euler_log`, `bd_euler_subst`, `bd_euler_middle`, `bd_euler_rearranged` (p. 4): the
  steady-state Euler equation with `σ = 1` and its rearrangements;
  `bd_euler_middle_printed_ne` shows that the printed middle display (with `Y^S` for `Y`) is
  wrong whenever there is inequality.
* `bd_yH_share` (p. 5): `Y^H/Y = 1/(λ + (1-λ)Γ) = 1/(1 + (1-λ)(Γ-1))`.
* `bd_closed_form` (p. 5): with `Y = 1` the steady-state Euler equation holds iff `B` is the
  printed bond demand `bondDemand`.
* `bd_bar_eq`, `bd_tendsto` (p. 6): at `R = β⁻¹` the demand is `B̄`, and `B(R) → B̄` as
  `R → β⁻¹`.
* `bd_bar_zero`, `bd_bar_pos_iff_gamma` (p. 6): without inequality `B̄ = 0`; under (1),
  `B̄ > 0` iff `Γ > 1`.
* `bd_denom_pos_iff`, `eq_5_1` (p. 6): with inequality `Γ > 1`, `B̄ > 0` iff condition (1)
  `(1-s)/λ > 1-β`.
* `bd_series`, `bd_cond1_iff_series` (p. 6): `∑ βʲ(1-s) = (1-s)/(1-β)`, and (1) holds iff this
  sum exceeds `λ`.
* `bd_strictMonoOn`, `bd_convexOn` (p. 5): `B(R)` is strictly increasing and convex on every
  interval `[R₀, R₁]` with `B(R₀) ≥ 0` (through `1/C^H - Y^H ≥ 0`), `a(R₁) > 0` and
  `C^H(R₁)` finite, when `λ < s` and `λ ≥ 1-s`; `bd_fig1_instance` checks these hypotheses
  for the Figure 1 parameters on `[β⁻¹, 1.04]`.

## Departures

* p. 4: the middle display has `Y^S` in its numerator where the resource constraint gives `Y`
  (`bd_euler_middle`, `bd_euler_middle_printed_ne`).
* p. 5: "an increasing convex function in the real interest rate" holds on the region where
  the demand is nonnegative, under `λ < s` and `λ ≥ 1-s` (the Figure 1 case); it is proved on
  intervals there (`bd_strictMonoOn`, `bd_convexOn`).
* p. 6: "greater than zero if and only if (1)" needs `Γ > 1`; under (1), `B̄ > 0` iff `Γ > 1`.
-/

namespace Bilbiie.Liquidity

open Filter Topology Bilbiie.THANK

/-- Bilbiie, Ch 5, p. 4: the coefficient on `B` in the steady-state H budget,
`((1-s)/λ - 1)R + 1`. -/
noncomputable def bdCoef (s lam R : ℝ) : ℝ := ((1 - s) / lam - 1) * R + 1

/-- Bilbiie, Ch 5, p. 5: the H share of income, `Y^H/Y = 1/(1 + (1-λ)(Γ-1))`. -/
noncomputable def yHShare (lam Γ : ℝ) : ℝ := 1 / (1 + (1 - lam) * (Γ - 1))

/-- Bilbiie, Ch 5, p. 5: the inverse H consumption implied by the steady-state Euler equation,
`1/C^H = 1 + (1-λ)/(1-s)·(1/(βR) - 1)`. -/
noncomputable def bdInvCH (s lam β R : ℝ) : ℝ := 1 + (1 - lam) / (1 - s) * (1 / (β * R) - 1)

/-- Bilbiie, Ch 5, p. 5: the steady-state bond demand
`B(R) = [1/(1 + (1-λ)/(1-s)(1/(βR) - 1)) - 1/(1 + (1-λ)(Γ-1))] / (1 - (1 - (1-s)/λ)R)`. -/
noncomputable def bondDemand (s lam β Γ R : ℝ) : ℝ :=
  1 / (1 - (1 - (1 - s) / lam) * R) * (1 / bdInvCH s lam β R - yHShare lam Γ)

/-- Bilbiie, Ch 5, p. 6: the bond demand at the complete-markets rate `R = β⁻¹`,
`B̄ = 1/(1 - β⁻¹(1 - (1-s)/λ)) · (1-λ)(Γ-1)/(1 + (1-λ)(Γ-1))`. -/
noncomputable def bondBar (s lam β Γ : ℝ) : ℝ :=
  1 / (1 - β⁻¹ * (1 - (1 - s) / lam)) * ((1 - lam) * (Γ - 1) / (1 + (1 - lam) * (Γ - 1)))

/-- Bilbiie, Ch 5, p. 3: with `Z^H = 0` and bond-market clearing `B = (1-λ)Z^S`, the Ch 4 bond
flows `B^S = sZ^S + (1-s)Z^H`, `B^H = hZ^H + (1-h)Z^S` give `B^S = s/(1-λ) B` and
`B^H = (1-h)/(1-λ) B = (1-s)/λ B` (with `λ = (1-s)/(2-s-h) ∉ {0, 1}`). -/
theorem bd_bond_flows {s h B ZS ZH BS BH : ℝ} (hd : 2 - s - h ≠ 0) (hl0 : lamStat s h ≠ 0)
    (hl1 : lamStat s h ≠ 1) (hZH : ZH = 0) (hclear : B = (1 - lamStat s h) * ZS)
    (hS : BS = s * ZS + (1 - s) * ZH) (hH : BH = h * ZH + (1 - h) * ZS) :
    BS = s / (1 - lamStat s h) * B ∧ BH = (1 - h) / (1 - lamStat s h) * B ∧
      BH = (1 - s) / lamStat s h * B := by
  have h1 : 1 - lamStat s h ≠ 0 := sub_ne_zero.mpr (Ne.symm hl1)
  have hb := mk_balance hd
  subst hZH hclear
  refine ⟨?_, ?_, ?_⟩
  · rw [hS]; field_simp; ring
  · rw [hH]; field_simp; ring
  · rw [hH]
    field_simp
    linear_combination ZS * hb

/-- Bilbiie, Ch 5, p. 3: substituting the bond holdings into the island budgets
`C^H + Z^H' = Ŷ^H + RB^H` (with `Z^H' = 0`) and `C^S + Z^S' = Ŷ^S + RB^S` (with
`B' = (1-λ)Z^S'`) gives `C^H = Ŷ^H + (1-s)/λ RB` and `C^S + B'/(1-λ) = Ŷ^S + s/(1-λ) RB`. -/
theorem bd_budgets {s lam R B B' ZS' YH YS CH CS BH BS : ℝ} (hl1 : 1 - lam ≠ 0)
    (hBH : BH = (1 - s) / lam * B) (hBS : BS = s / (1 - lam) * B) (hclear : B' = (1 - lam) * ZS')
    (hH : CH + 0 = YH + R * BH) (hS : CS + ZS' = YS + R * BS) :
    CH = YH + (1 - s) / lam * R * B ∧ CS + 1 / (1 - lam) * B' = YS + s / (1 - lam) * R * B := by
  constructor
  · rw [hBH] at hH; linear_combination hH
  · rw [hBS] at hS
    have e : 1 / (1 - lam) * B' = ZS' := by rw [hclear]; field_simp
    rw [e]
    linear_combination hS

/-- Bilbiie, Ch 5, p. 4: in the steady state with the balanced budget `T = (R-1)B` paid by both
types (`Ŷ^i = Y^i - T`), the budgets are `C^H = Y^H + [((1-s)/λ - 1)R + 1]B` and
`C^S = Y^S - λ/(1-λ)[((1-s)/λ - 1)R + 1]B`. -/
theorem bd_ss_budgets {s lam R B T YH YS CH CS : ℝ} (hl : lam ≠ 0) (hl1 : 1 - lam ≠ 0)
    (hT : T = (R - 1) * B) (hH : CH = (YH - T) + (1 - s) / lam * R * B)
    (hS : CS + 1 / (1 - lam) * B = (YS - T) + s / (1 - lam) * R * B) :
    CH = YH + bdCoef s lam R * B ∧ CS = YS - lam / (1 - lam) * bdCoef s lam R * B := by
  subst hT
  unfold bdCoef
  constructor
  · rw [hH]; ring
  · field_simp
    field_simp at hS
    linear_combination hS

/-- Bilbiie, Ch 5, p. 4: the steady-state budgets imply the resource constraint
`(1-λ)C^S + λC^H = (1-λ)Y^S + λY^H`. -/
theorem bd_resource {s lam R B YH YS CH CS : ℝ} (hl1 : 1 - lam ≠ 0)
    (hH : CH = YH + bdCoef s lam R * B) (hS : CS = YS - lam / (1 - lam) * bdCoef s lam R * B) :
    (1 - lam) * CS + lam * CH = (1 - lam) * YS + lam * YH := by
  rw [hH, hS]
  field_simp
  ring

/-- Bilbiie, Ch 5, p. 4: with log utility (`σ = 1`, `U'(C) = C⁻¹`) the steady-state
self-insurance Euler equation `(C^S)⁻¹ = βR[s(C^S)⁻¹ + (1-s)(C^H)⁻¹]` is
`1 = βR[s + (1-s)C^S/C^H]`. -/
theorem bd_euler_log {s β R CS CH : ℝ} (hS : CS ≠ 0) (hH : CH ≠ 0) :
    CS⁻¹ = β * R * (s * CS⁻¹ + (1 - s) * CH⁻¹) ↔ 1 = β * R * (s + (1 - s) * (CS / CH)) := by
  have key : β * R * (s * CS⁻¹ + (1 - s) * CH⁻¹) =
      β * R * (s + (1 - s) * (CS / CH)) * CS⁻¹ := by field_simp
  rw [key, eq_comm, mul_eq_right₀ (inv_ne_zero hS), eq_comm]

/-- Bilbiie, Ch 5, p. 4: substituting the steady-state budgets gives
`1 = βR[s + (1-s)(Y^S - λ/(1-λ)aB)/(Y^H + aB)]`, `a = ((1-s)/λ - 1)R + 1`. -/
theorem bd_euler_subst {s lam β R B YH YS CH CS : ℝ} (hH : CH = YH + bdCoef s lam R * B)
    (hS : CS = YS - lam / (1 - lam) * bdCoef s lam R * B) :
    (1 = β * R * (s + (1 - s) * (CS / CH))) ↔
      1 = β * R * (s + (1 - s) * ((YS - lam / (1 - lam) * bdCoef s lam R * B) /
        (YH + bdCoef s lam R * B))) := by
  rw [hH, hS]

/-- Bilbiie, Ch 5, p. 4 (corrected): with `Y = (1-λ)Y^S + λY^H` the Euler bracket is
`s + (1-s)/(1-λ)·(Y - λaB - λY^H)/(Y^H + aB)`; the numerator has `Y`, not the printed `Y^S`. -/
theorem bd_euler_middle {s lam R B Y YH YS : ℝ} (hl1 : 1 - lam ≠ 0)
    (hY : Y = (1 - lam) * YS + lam * YH) :
    s + (1 - s) * ((YS - lam / (1 - lam) * bdCoef s lam R * B) / (YH + bdCoef s lam R * B)) =
      s + (1 - s) / (1 - lam) * ((Y - lam * bdCoef s lam R * B - lam * YH) /
        (YH + bdCoef s lam R * B)) := by
  rw [hY]
  field_simp
  ring

/-- Bilbiie, Ch 5, p. 4 (printed error): the printed middle bracket, with `Y^S` in place of `Y`,
differs from the true one whenever there is risk (`s ≠ 1`), both types exist (`0 < λ < 1`),
`C^H ≠ 0` and incomes differ (`Y^S ≠ Y^H`). -/
theorem bd_euler_middle_printed_ne {s lam R B Y YH YS : ℝ} (hs : s ≠ 1) (hl : lam ≠ 0)
    (hl1 : 1 - lam ≠ 0) (hY : Y = (1 - lam) * YS + lam * YH)
    (hCH : YH + bdCoef s lam R * B ≠ 0) (hne : YS ≠ YH) :
    s + (1 - s) / (1 - lam) * ((YS - lam * bdCoef s lam R * B - lam * YH) /
        (YH + bdCoef s lam R * B)) ≠
      s + (1 - s) / (1 - lam) * ((Y - lam * bdCoef s lam R * B - lam * YH) /
        (YH + bdCoef s lam R * B)) := by
  intro h
  have h1 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  rw [hY] at h
  set C := YH + bdCoef s lam R * B with hC
  have e := sub_eq_zero.mpr h
  have e2 : s + (1 - s) / (1 - lam) * ((YS - lam * bdCoef s lam R * B - lam * YH) / C) -
      (s + (1 - s) / (1 - lam) * (((1 - lam) * YS + lam * YH - lam * bdCoef s lam R * B -
        lam * YH) / C)) = (1 - s) * lam / ((1 - lam) * C) * (YS - YH) := by
    field_simp
    ring
  rw [e2] at e
  rcases mul_eq_zero.mp e with e | e
  · rcases div_eq_zero_iff.mp e with e | e
    · exact (mul_ne_zero h1 hl) e
    · exact (mul_ne_zero hl1 hCH) e
  · exact hne (sub_eq_zero.mp e)

/-- Bilbiie, Ch 5, p. 4: with the resource constraint `(1-λ)C^S + λC^H = Y`, the Euler bracket
is `s + (1-s)C^S/C^H = 1 + (1-s)/(1-λ)(Y/C^H - 1)`, so the Euler equation reads
`1 = βR[1 + (1-s)/(1-λ)(Y/C^H - 1)]`. -/
theorem bd_euler_rearranged {s lam Y CH CS : ℝ} (hl1 : 1 - lam ≠ 0) (hH : CH ≠ 0)
    (hres : (1 - lam) * CS + lam * CH = Y) :
    s + (1 - s) * (CS / CH) = 1 + (1 - s) / (1 - lam) * (Y / CH - 1) := by
  rw [← hres]
  field_simp
  ring

/-- Bilbiie, Ch 5, p. 5: with `Γ = Y^S/Y^H` and `Y = λY^H + (1-λ)Y^S`,
`Y^H/Y = 1/(λ + (1-λ)Γ) = 1/(1 + (1-λ)(Γ-1))`. -/
theorem bd_yH_share {lam YH YS : ℝ} (hH : YH ≠ 0) :
    YH / (lam * YH + (1 - lam) * YS) = 1 / (lam + (1 - lam) * (YS / YH)) ∧
      1 / (lam + (1 - lam) * (YS / YH)) = yHShare lam (YS / YH) := by
  constructor
  · rw [show lam + (1 - lam) * (YS / YH) = (lam * YH + (1 - lam) * YS) / YH by field_simp,
      one_div_div]
  · unfold yHShare
    congr 1
    ring

/-- Bilbiie, Ch 5, p. 5: with output normalised to one (fn 2), `Y^H = 1/(1 + (1-λ)(Γ-1))` and
`Y^S = ΓY^H`, the steady-state Euler equation
`1 = βR[s + (1-s)(Y^S - λ/(1-λ)aB)/(Y^H + aB)]` holds iff `B` is the printed bond demand
`B(R) = [1/(1 + (1-λ)/(1-s)(1/(βR) - 1)) - 1/(1 + (1-λ)(Γ-1))]/(1 - (1 - (1-s)/λ)R)`. -/
theorem bd_closed_form {s lam β Γ R B : ℝ} (hβR : β * R ≠ 0) (hs : 1 - s ≠ 0)
    (hl1 : 1 - lam ≠ 0) (hΓ : 1 + (1 - lam) * (Γ - 1) ≠ 0) (hm : bdInvCH s lam β R ≠ 0)
    (ha : 1 - (1 - (1 - s) / lam) * R ≠ 0) (hCH : yHShare lam Γ + bdCoef s lam R * B ≠ 0) :
    1 = β * R * (s + (1 - s) * ((Γ * yHShare lam Γ - lam / (1 - lam) * bdCoef s lam R * B) /
        (yHShare lam Γ + bdCoef s lam R * B))) ↔ B = bondDemand s lam β Γ R := by
  have hh : yHShare lam Γ * (1 + (1 - lam) * (Γ - 1)) = 1 := by
    unfold yHShare; field_simp
  have hβ0 : β ≠ 0 := left_ne_zero_of_mul hβR
  have hR' : R ≠ 0 := right_ne_zero_of_mul hβR
  have ha' : bdCoef s lam R = 1 - (1 - (1 - s) / lam) * R := by unfold bdCoef; ring
  have hres : (1 - lam) * (Γ * yHShare lam Γ - lam / (1 - lam) * bdCoef s lam R * B) +
      lam * (yHShare lam Γ + bdCoef s lam R * B) = 1 := by
    field_simp
    linear_combination hh
  rw [bd_euler_rearranged hl1 hCH hres]
  unfold bondDemand
  rw [← ha'] at ha ⊢
  set h := yHShare lam Γ
  set a := bdCoef s lam R
  set m := bdInvCH s lam β R with hm_def
  set C := h + a * B with hC
  have hmC : (1 = β * R * (1 + (1 - s) / (1 - lam) * (1 / C - 1))) ↔ C * m = 1 := by
    have i1 : β * R * (1 - s) * (1 - C) - (1 - lam) * (1 - β * R) * C =
        (1 - lam) * C * (β * R * (1 + (1 - s) / (1 - lam) * (1 / C - 1)) - 1) := by
      field_simp
      ring
    have i2 : β * R * (1 - s) * (1 - C) - (1 - lam) * (1 - β * R) * C =
        -((1 - s) * (β * R) * (C * m - 1)) := by
      rw [hm_def]
      unfold bdInvCH
      field_simp
      ring
    constructor
    · intro e
      have hP : β * R * (1 - s) * (1 - C) - (1 - lam) * (1 - β * R) * C = 0 := by
        rw [i1, ← e]; ring
      rw [i2, neg_eq_zero] at hP
      rcases mul_eq_zero.mp hP with h0 | h0
      · exact absurd h0 (mul_ne_zero hs hβR)
      · linarith
    · intro e
      have hP : β * R * (1 - s) * (1 - C) - (1 - lam) * (1 - β * R) * C = 0 := by
        rw [i2, e]; ring
      rw [i1] at hP
      rcases mul_eq_zero.mp hP with h0 | h0
      · exact absurd h0 (mul_ne_zero hl1 hCH)
      · linarith
  rw [hmC]
  constructor
  · intro e
    have hC' : C = 1 / m := by rw [eq_div_iff hm]; exact e
    rw [hC] at hC'
    rw [show (1 : ℝ) / m - h = a * B by linear_combination -hC']
    field_simp
  · intro e
    rw [hC, e]
    field_simp
    ring

/-- Bilbiie, Ch 5, p. 6: at the complete-markets rate `R = β⁻¹` the bond demand is `B̄`. -/
theorem bd_bar_eq {s lam β Γ : ℝ} (hβ : β ≠ 0) (hΓ : 1 + (1 - lam) * (Γ - 1) ≠ 0) :
    bondDemand s lam β Γ β⁻¹ = bondBar s lam β Γ := by
  unfold bondDemand bondBar bdInvCH yHShare
  rw [mul_inv_cancel₀ hβ, mul_comm (1 - (1 - s) / lam) β⁻¹]
  congr 1
  field_simp
  ring

/-- Bilbiie, Ch 5, p. 6: as the real rate approaches the complete-markets rate, the bond demand
approaches `B̄`: `B(R) → B̄` as `R → β⁻¹` (when `1 - β⁻¹(1 - (1-s)/λ) ≠ 0`). -/
theorem bd_tendsto {s lam β Γ : ℝ} (hβ : β ≠ 0) (hΓ : 1 + (1 - lam) * (Γ - 1) ≠ 0)
    (ha : 1 - β⁻¹ * (1 - (1 - s) / lam) ≠ 0) :
    Tendsto (bondDemand s lam β Γ) (𝓝 β⁻¹) (𝓝 (bondBar s lam β Γ)) := by
  rw [← bd_bar_eq hβ hΓ]
  apply ContinuousAt.tendsto
  have h1 : 1 - (1 - (1 - s) / lam) * β⁻¹ ≠ 0 := by rwa [mul_comm]
  have h2 : β * β⁻¹ ≠ 0 := by simp [hβ]
  have h3 : bdInvCH s lam β β⁻¹ ≠ 0 := by
    unfold bdInvCH; rw [mul_inv_cancel₀ hβ]; norm_num
  have hc : ContinuousAt (bdInvCH s lam β) β⁻¹ := by
    unfold bdInvCH
    exact continuousAt_const.add (continuousAt_const.mul
      ((continuousAt_const.div (continuousAt_const.mul continuousAt_id) h2).sub
        continuousAt_const))
  exact (continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
    h1).mul ((continuousAt_const.div hc h3).sub continuousAt_const)

/-- Bilbiie, Ch 5, p. 6: the denominator of `B̄` is positive iff condition (1),
`1 - β⁻¹(1 - (1-s)/λ) > 0 ↔ (1-s)/λ > 1-β` (for `β > 0`). -/
theorem bd_denom_pos_iff {s lam β : ℝ} (hβ : 0 < β) :
    0 < 1 - β⁻¹ * (1 - (1 - s) / lam) ↔ 1 - β < (1 - s) / lam := by
  have e : 1 - β⁻¹ * (1 - (1 - s) / lam) = β⁻¹ * ((1 - s) / lam - (1 - β)) := by
    field_simp
    ring
  rw [e, mul_pos_iff_of_pos_left (inv_pos.mpr hβ), sub_pos]

/-- Bilbiie, Ch 5, eq. (1), p. 6: with steady-state inequality `Γ > 1` (and `λ < 1`, `β > 0`),
steady-state liquidity demand at `R = β⁻¹` is positive iff `(1-s)/λ > 1-β`. -/
theorem eq_5_1 {s lam β Γ : ℝ} (hβ : 0 < β) (hl1 : lam < 1) (hΓ : 1 < Γ) :
    0 < bondBar s lam β Γ ↔ 1 - β < (1 - s) / lam := by
  have hX : 0 < (1 - lam) * (Γ - 1) := mul_pos (by linarith) (by linarith)
  have hF : 0 < (1 - lam) * (Γ - 1) / (1 + (1 - lam) * (Γ - 1)) := div_pos hX (by linarith)
  unfold bondBar
  rw [mul_pos_iff_of_pos_right hF, one_div_pos, bd_denom_pos_iff hβ]

/-- Bilbiie, Ch 5, p. 6: without steady-state inequality (`Γ = 1`) there is no precautionary
saving: `B̄ = 0`. -/
theorem bd_bar_zero (s lam β : ℝ) : bondBar s lam β 1 = 0 := by
  simp [bondBar]

/-- Bilbiie, Ch 5, p. 6: under condition (1) (with `0 < λ < 1`, `Γ > 0`), `B̄ > 0` iff there is
steady-state inequality `Γ > 1`. -/
theorem bd_bar_pos_iff_gamma {s lam β Γ : ℝ} (hβ : 0 < β) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hΓ : 0 < Γ) (h1 : 1 - β < (1 - s) / lam) : 0 < bondBar s lam β Γ ↔ 1 < Γ := by
  have hD : 0 < 1 / (1 - β⁻¹ * (1 - (1 - s) / lam)) :=
    one_div_pos.mpr ((bd_denom_pos_iff hβ).mpr h1)
  have hE : 0 < 1 + (1 - lam) * (Γ - 1) := by nlinarith
  unfold bondBar
  rw [mul_pos_iff_of_pos_left hD, div_pos_iff_of_pos_right hE]
  constructor
  · intro h
    by_contra hc
    have : (1 - lam) * (Γ - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  · intro h
    exact mul_pos (by linarith) (by linarith)

/-- Bilbiie, Ch 5, p. 6: the present discounted sum of idiosyncratic risk,
`∑ⱼ βʲ(1-s) = (1-s)/(1-β)` (for `0 ≤ β < 1`). -/
theorem bd_series {s β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∑' j : ℕ, β ^ j * (1 - s) = (1 - s) / (1 - β) := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, div_eq_inv_mul]

/-- Bilbiie, Ch 5, p. 6: condition (1) `(1-s)/λ > 1-β` holds iff the present discounted sum of
idiosyncratic risk exceeds the unconditional probability of being hand-to-mouth,
`∑ⱼ βʲ(1-s) > λ` (for `0 ≤ β < 1`, `λ > 0`). -/
theorem bd_cond1_iff_series {s lam β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hl : 0 < lam) :
    1 - β < (1 - s) / lam ↔ lam < ∑' j : ℕ, β ^ j * (1 - s) := by
  rw [bd_series hβ0 hβ1, lt_div_iff₀ hl, lt_div_iff₀ (sub_pos.mpr hβ1), mul_comm]

/-- Bilbiie, Ch 5, p. 5: for `R ≠ 0` the inverse of `1/C^H` is
`(1-s)βR/((1-λ) - (s-λ)βR)`. -/
theorem bd_inv_eq {s lam β R : ℝ} (hβ : β ≠ 0) (hR : R ≠ 0) (hs : 1 - s ≠ 0) :
    1 / bdInvCH s lam β R = (1 - s) * β * R / ((1 - lam) - (s - lam) * β * R) := by
  unfold bdInvCH
  rw [show 1 + (1 - lam) / (1 - s) * (1 / (β * R) - 1) =
      ((1 - lam) - (s - lam) * β * R) / ((1 - s) * β * R) by field_simp; ring, one_div_div]

/-- Bilbiie, Ch 5, p. 5: `1/(α - γR)` is convex on a convex set where `α - γR > 0`. -/
theorem bd_convexOn_inv_affine {α γ : ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (hpos : ∀ R ∈ S, 0 < α - γ * R) : ConvexOn ℝ S (fun R => 1 / (α - γ * R)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
  have h := (convexOn_zpow (𝕜 := ℝ) (-1)).2 (Set.mem_Ioi.2 (hpos x hx))
    (Set.mem_Ioi.2 (hpos y hy)) ha hb hab
  have e : α - γ * (a • x + b • y) = a • (α - γ * x) + b • (α - γ * y) := by
    simp only [smul_eq_mul]
    linear_combination α * hab.symm
  simp only [smul_eq_mul, zpow_neg_one, one_div] at h e ⊢
  rw [e]
  exact h

/-- Bilbiie, Ch 5, p. 5: `1/(1/C^H) = (1-s)βR/((1-λ) - (s-λ)βR)` is strictly increasing on
`[R₀, R₁]` when `R₀ > 0`, `(1-λ) - (s-λ)βR₁ > 0`, `λ ≤ s < 1`, `λ < 1` and `β > 0`. -/
theorem bd_invCH_strictMonoOn {s lam β R0 R1 : ℝ} (hβ : 0 < β) (hs : s < 1) (hk : lam ≤ s)
    (hR0 : 0 < R0) (hD1 : 0 < (1 - lam) - (s - lam) * β * R1) :
    StrictMonoOn (fun R => 1 / bdInvCH s lam β R) (Set.Icc R0 R1) := by
  have hD : ∀ R ∈ Set.Icc R0 R1, 0 < (1 - lam) - (s - lam) * β * R := fun R hR => by
    have : (s - lam) * β * R ≤ (s - lam) * β * R1 :=
      mul_le_mul_of_nonneg_left hR.2 (mul_nonneg (by linarith) hβ.le)
    linarith
  intro u hu v hv huv
  simp only
  rw [bd_inv_eq hβ.ne' (by linarith [hu.1]) (by linarith),
    bd_inv_eq hβ.ne' (by linarith [hv.1]) (by linarith), div_lt_div_iff₀ (hD u hu) (hD v hv)]
  have e : (1 - s) * β * v * ((1 - lam) - (s - lam) * β * u) -
      (1 - s) * β * u * ((1 - lam) - (s - lam) * β * v) =
      (1 - s) * β * (1 - lam) * (v - u) := by ring
  have hl1 : 0 < 1 - lam := by linarith
  have : 0 < (1 - s) * β * (1 - lam) * (v - u) :=
    mul_pos (mul_pos (mul_pos (by linarith) hβ) hl1) (by linarith)
  linarith

/-- Bilbiie, Ch 5, p. 5 ("an increasing … function in the real interest rate"): on an
interval `[R₀, R₁]` with `R₀ > 0`, `1 - (1 - (1-s)/λ)R₁ > 0`, `(1-λ) - (s-λ)βR₁ > 0` and
nonnegative demand at `R₀` (`1/C^H(R₀) ≥ Y^H`), the bond demand is strictly increasing, when
`1-s ≤ λ < s < 1` and `β > 0`. -/
theorem bd_strictMonoOn {s lam β Γ R0 R1 : ℝ} (hβ : 0 < β) (hs : s < 1) (hk : lam < s)
    (hc : 1 - s ≤ lam) (hR0 : 0 < R0) (ha1 : 0 < 1 - (1 - (1 - s) / lam) * R1)
    (hD1 : 0 < (1 - lam) - (s - lam) * β * R1)
    (hN0 : 0 ≤ 1 / bdInvCH s lam β R0 - yHShare lam Γ) :
    StrictMonoOn (bondDemand s lam β Γ) (Set.Icc R0 R1) := by
  have hl : 0 < lam := by linarith
  have hc0 : 0 ≤ 1 - (1 - s) / lam := by
    rw [sub_nonneg, div_le_one hl]; exact hc
  have hA : ∀ R ∈ Set.Icc R0 R1, 0 < 1 - (1 - (1 - s) / lam) * R := fun R hR => by
    have : (1 - (1 - s) / lam) * R ≤ (1 - (1 - s) / lam) * R1 :=
      mul_le_mul_of_nonneg_left hR.2 hc0
    linarith
  have hgmono := bd_invCH_strictMonoOn hβ hs hk.le hR0 hD1
  intro u hu v hv huv
  have hNu : 0 ≤ 1 / bdInvCH s lam β u - yHShare lam Γ := by
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h]; exact hN0
    · have := hgmono ⟨le_rfl, hu.1.trans hu.2⟩ hu h
      simp only at this
      linarith
  have hNuv : 1 / bdInvCH s lam β u < 1 / bdInvCH s lam β v := hgmono hu hv huv
  have hAv : 0 < 1 / (1 - (1 - (1 - s) / lam) * v) := one_div_pos.mpr (hA v hv)
  have hAuv : 1 / (1 - (1 - (1 - s) / lam) * u) ≤ 1 / (1 - (1 - (1 - s) / lam) * v) := by
    apply one_div_le_one_div_of_le (hA v hv)
    have : (1 - (1 - s) / lam) * u ≤ (1 - (1 - s) / lam) * v :=
      mul_le_mul_of_nonneg_left huv.le hc0
    linarith
  unfold bondDemand
  nlinarith [mul_pos hAv (sub_pos.mpr hNuv), mul_nonneg (sub_nonneg.mpr hAuv) hNu]

/-- Bilbiie, Ch 5, p. 5 ("an increasing convex function in the real interest rate"): under the
hypotheses of `bd_strictMonoOn` the bond demand is convex on `[R₀, R₁]`. -/
theorem bd_convexOn {s lam β Γ R0 R1 : ℝ} (hβ : 0 < β) (hs : s < 1) (hk : lam < s)
    (hc : 1 - s ≤ lam) (hR0 : 0 < R0) (ha1 : 0 < 1 - (1 - (1 - s) / lam) * R1)
    (hD1 : 0 < (1 - lam) - (s - lam) * β * R1)
    (hN0 : 0 ≤ 1 / bdInvCH s lam β R0 - yHShare lam Γ) :
    ConvexOn ℝ (Set.Icc R0 R1) (bondDemand s lam β Γ) := by
  have hl : 0 < lam := by linarith
  have hc0 : 0 ≤ 1 - (1 - s) / lam := by
    rw [sub_nonneg, div_le_one hl]; exact hc
  have hD : ∀ R ∈ Set.Icc R0 R1, 0 < (1 - lam) - (s - lam) * β * R := fun R hR => by
    have : (s - lam) * β * R ≤ (s - lam) * β * R1 :=
      mul_le_mul_of_nonneg_left hR.2 (mul_nonneg (by linarith) hβ.le)
    linarith
  have hA : ∀ R ∈ Set.Icc R0 R1, 0 < 1 - (1 - (1 - s) / lam) * R := fun R hR => by
    have : (1 - (1 - s) / lam) * R ≤ (1 - (1 - s) / lam) * R1 :=
      mul_le_mul_of_nonneg_left hR.2 hc0
    linarith
  have hgmono := bd_invCH_strictMonoOn hβ hs hk.le hR0 hD1
  have hf : ConvexOn ℝ (Set.Icc R0 R1) (fun R => 1 / (1 - (1 - (1 - s) / lam) * R)) :=
    bd_convexOn_inv_affine (convex_Icc R0 R1) hA
  have hK : 0 ≤ (1 - s) * (1 - lam) / (s - lam) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hg0 : ConvexOn ℝ (Set.Icc R0 R1) (fun R => ((1 - s) * (1 - lam) / (s - lam)) •
      (1 / ((1 - lam) - ((s - lam) * β) * R))) :=
    (bd_convexOn_inv_affine (α := 1 - lam) (γ := (s - lam) * β) (convex_Icc R0 R1)
      (fun R hR => hD R hR)).smul hK
  have hg : ConvexOn ℝ (Set.Icc R0 R1) (fun R => 1 / bdInvCH s lam β R - yHShare lam Γ) := by
    refine (hg0.add_const (-((1 - s) / (s - lam)) - yHShare lam Γ)).congr fun R hR => ?_
    have hDR := hD R hR
    have hsl : s - lam ≠ 0 := by linarith
    have hDR' := hDR.ne'
    simp only [Pi.add_apply, smul_eq_mul]
    rw [bd_inv_eq hβ.ne' (by linarith [hR.1]) (by linarith)]
    field_simp
    ring
  have hf0 : ∀ ⦃R⦄, R ∈ Set.Icc R0 R1 → 0 ≤ 1 / (1 - (1 - (1 - s) / lam) * R) :=
    fun R hR => (one_div_pos.mpr (hA R hR)).le
  have hg0' : ∀ ⦃R⦄, R ∈ Set.Icc R0 R1 → 0 ≤ 1 / bdInvCH s lam β R - yHShare lam Γ := by
    intro R hR
    rcases eq_or_lt_of_le hR.1 with h | h
    · rw [← h]; exact hN0
    · have := hgmono ⟨le_rfl, hR.1.trans hR.2⟩ hR h
      simp only at this
      linarith
  have hmv : MonovaryOn (fun R => 1 / (1 - (1 - (1 - s) / lam) * R))
      (fun R => 1 / bdInvCH s lam β R - yHShare lam Γ) (Set.Icc R0 R1) := by
    intro i hi j hj hij
    have hij' : i < j := by
      rcases lt_trichotomy i j with h | h | h
      · exact h
      · rw [h] at hij; exact absurd hij (lt_irrefl _)
      · have := hgmono hj hi h
        simp only at this hij
        linarith
    apply one_div_le_one_div_of_le (hA j hj)
    have : (1 - (1 - s) / lam) * i ≤ (1 - (1 - s) / lam) * j :=
      mul_le_mul_of_nonneg_left hij'.le hc0
    linarith
  exact hf.mul hg hf0 hg0' hmv

/-- Bilbiie, Ch 5, p. 5, Figure 1: the parameters `(1-s, λ, β, Γ) = (0.04, 0.33, 0.99, 1.2)` on
`[β⁻¹, 1.04]` satisfy the hypotheses of `bd_strictMonoOn` and `bd_convexOn`, so the plotted
demand is increasing and convex there. -/
theorem bd_fig1_instance :
    (0 : ℝ) < 0.99 ∧ (0.96 : ℝ) < 1 ∧ (0.33 : ℝ) < 0.96 ∧ 1 - (0.96 : ℝ) ≤ 0.33 ∧
      (0 : ℝ) < 0.99⁻¹ ∧ 0 < 1 - (1 - (1 - 0.96) / 0.33) * (1.04 : ℝ) ∧
      0 < (1 - 0.33) - (0.96 - 0.33) * 0.99 * (1.04 : ℝ) ∧
      0 ≤ 1 / bdInvCH 0.96 0.33 0.99 0.99⁻¹ - yHShare 0.33 1.2 ∧ (0.99 : ℝ)⁻¹ ≤ 1.04 := by
  unfold bdInvCH yHShare
  norm_num

end Bilbiie.Liquidity

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Debt dynamics: the second-order liquidity equation and its forward–backward solution

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 5, "iMPCs and Intertemporal Propagation" and
"iMPCs in the General THANK", pp. 7–10. Log-linearised around zero liquidity and `R = β⁻¹`, the
budgets are `c^H_t = ŷ^H_t + β⁻¹(1-s)/λ b_t` and `c^S_t + b_{t+1}/(1-λ) = ŷ^S_t + β⁻¹s/(1-λ) b_t`;
substituted into the self-insurance Euler equation they give the second-order equation (3)
`E_t b_{t+2} - Θ b_{t+1} + β⁻¹ b_t = (1-λ)/s [sE_t ŷ^S_{t+1} + (1-s)E_t ŷ^H_{t+1} - ŷ^S_t]`
(plus `-σ(1-λ)/s r_t`), whose characteristic roots are `x_b` and `(βx_b)⁻¹`.

Rational expectations are the `ExpectationSystem` of the Cochrane `KeynesianStickyPrices`
project (`E_t` a linear operator with the tower property), as in the Ch 2–4 projects; `b_{t+1}`
is chosen at date `t` (`E_t b_{t+1} = b_{t+1}`). The forward solution of the quasi-difference
`w_t = b_{t+1} - x b_t` is the Cochrane `ForwardSolution.scalarSol` (Woodford (A.16)).

## Main results

* `eq_5_2` (p. 8): `c_t = ŷ_t + β⁻¹b_t - b_{t+1}` (aggregate consumption from the budgets).
* `dd_euler_subst` (p. 8): the Euler equation with the budgets substituted.
* `eq_5_3`, `dd_theta_alt` (p. 10): the second-order equation (3) with
  `Θ = 1/s + β⁻¹[1 + (1-s)/s((1-s)/λ - 1)]`, including the real-rate term the book drops.
* `dd_forcing` (p. 10): with `dŷ^H = χdŷ`, `dŷ^S = (1-λχ)/(1-λ)dŷ` the forcing of (3) is
  `(1-λχ)/s (δ E_t dŷ_{t+1} - dŷ_t)` with the Ch 4 `δ`.
* `dd_theta_sub`, `dd_disc_nonneg`, `dd_xb_root`, `dd_xb_roots`, `dd_xb_pos` (p. 10): the roots
  `x_b = (Θ - √(Θ² - 4β⁻¹))/2` and `(βx_b)⁻¹` are real and positive.
* `dd_xb_stable_iff` (p. 10, an iff): `0 < x_b < 1` iff condition (1) `(1-s)/λ > 1-β`, and then
  `(βx_b)⁻¹ > 1` (`dd_xbBig_gt_one`, `dd_beta_xb_lt_one`).
* `dd_v_pos`: under (1), `(1-s) - λ(1 - βx_b) > 0` (used for the χ-monotonicity of the iMPCs).
* `dd_unique`, `dd_exists`, `eq_5_4` (p. 10): for bounded adapted forcing, the bounded
  predetermined solutions of (3) from a given `b_0` are exactly `b_{t+1} = x_b b_t + w_t`,
  `w_t = (1-λχ)/s ∑ₖ (βx_b)^{k+1}(E_t dŷ_{t+k} - δE_t dŷ_{t+k+1})`.
* `eq_5_5` (p. 10): the consumption function
  `c_t = ŷ_t + β⁻¹(1-βx_b)b_t + (1-λχ)/s ∑ₖ (βx_b)^{k+1}(δE_t ŷ_{t+k+1} - E_t ŷ_{t+k})`.

## Departures

* (3) as printed has no real-rate term: it is the equation at `r_t = 0` (the partial
  equilibrium of the iMPCs); `eq_5_3` carries `-σ(1-λ)/s r_t`.
* p. 10: "with `0 < x_b < 1` … whenever `β > 1 - (1-s)/λ`" is proved as an iff.
-/

namespace Bilbiie.Liquidity

open Cochrane.KeynesianStickyPrices Cochrane.KeynesianStickyPrices.ForwardSolution
open Bilbiie.THANK

/-- Bilbiie, Ch 5, eq. (3), p. 10: `Θ = 1/s + β⁻¹[1 + (1-s)/s·((1-s)/λ - 1)]`. -/
noncomputable def theta (s lam β : ℝ) : ℝ := 1 / s + β⁻¹ * (1 + (1 - s) / s * ((1 - s) / lam - 1))

/-- Bilbiie, Ch 5, p. 10: the stable root `x_b = (Θ - √(Θ² - 4β⁻¹))/2` of `x² - Θx + β⁻¹`. -/
noncomputable def xb (s lam β : ℝ) : ℝ :=
  (theta s lam β - Real.sqrt (theta s lam β ^ 2 - 4 * β⁻¹)) / 2

/-- Bilbiie, Ch 5, p. 10: the other root `(Θ + √(Θ² - 4β⁻¹))/2`, equal to `(βx_b)⁻¹`. -/
noncomputable def xbBig (s lam β : ℝ) : ℝ :=
  (theta s lam β + Real.sqrt (theta s lam β ^ 2 - 4 * β⁻¹)) / 2

/-- Bilbiie, Ch 5, eq. (2), p. 8: from the log-linear budgets
`c^H = ŷ^H + β⁻¹(1-s)/λ b`, `c^S + b'/(1-λ) = ŷ^S + β⁻¹s/(1-λ) b`, aggregate consumption
`c = λc^H + (1-λ)c^S` is `ŷ + β⁻¹b - b'` with `ŷ = λŷ^H + (1-λ)ŷ^S`. -/
theorem eq_5_2 {s lam β b b' yH yS cH cS : ℝ} (hl : lam ≠ 0) (hl1 : 1 - lam ≠ 0)
    (hH : cH = yH + β⁻¹ * ((1 - s) / lam) * b)
    (hS : cS + 1 / (1 - lam) * b' = yS + β⁻¹ * (s / (1 - lam)) * b) :
    lam * cH + (1 - lam) * cS = (lam * yH + (1 - lam) * yS) + β⁻¹ * b - b' := by
  have hS' : cS = yS + β⁻¹ * (s / (1 - lam)) * b - 1 / (1 - lam) * b' := by linarith
  rw [hH, hS']
  field_simp
  ring

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 5, p. 8: substituting the log-linear budgets into the self-insurance Euler
equation `c^S_t = sE_t c^S_{t+1} + (1-s)E_t c^H_{t+1} - σr_t` gives
`ŷ^S_t + β⁻¹s/(1-λ) b_t - b_{t+1}/(1-λ) = s E_t[ŷ^S_{t+1} + β⁻¹s/(1-λ) b_{t+1} - b_{t+2}/(1-λ)]
+ (1-s) E_t[ŷ^H_{t+1} + β⁻¹(1-s)/λ b_{t+1}] - σr_t` (with `b_{t+1}` known at `t`). -/
theorem dd_euler_subst {s σ lam β : ℝ} {b yH yS cH cS r : ℕ → Ω → ℝ}
    (hpre : ∀ t, 𝔼.E t (b (t + 1)) = b (t + 1))
    (hH : ∀ t, cH t = yH t + (β⁻¹ * ((1 - s) / lam)) • b t)
    (hS : ∀ t, cS t = yS t + (β⁻¹ * (s / (1 - lam))) • b t - (1 / (1 - lam)) • b (t + 1))
    (heu : ∀ t, cS t = s • 𝔼.E t (cS (t + 1)) + (1 - s) • 𝔼.E t (cH (t + 1)) - σ • r t) (t : ℕ) :
    yS t + (β⁻¹ * (s / (1 - lam))) • b t - (1 / (1 - lam)) • b (t + 1) =
      s • (𝔼.E t (yS (t + 1)) + (β⁻¹ * (s / (1 - lam))) • b (t + 1) -
        (1 / (1 - lam)) • 𝔼.E t (b (t + 2))) +
      (1 - s) • (𝔼.E t (yH (t + 1)) + (β⁻¹ * ((1 - s) / lam)) • b (t + 1)) - σ • r t := by
  have e := heu t
  rw [hS t, hS (t + 1), hH (t + 1), map_sub, map_add, map_add, map_smul, map_smul, map_smul,
    hpre t] at e
  exact e

/-- Bilbiie, Ch 5, eq. (3), p. 10: the dynamic liquidity demand. Multiplying the substituted
Euler equation by `(1-λ)/s` gives
`E_t b_{t+2} - Θ b_{t+1} + β⁻¹ b_t = (1-λ)/s [sE_t ŷ^S_{t+1} + (1-s)E_t ŷ^H_{t+1} - ŷ^S_t]
- σ(1-λ)/s r_t` (for `s ≠ 0`, `λ ≠ 0`, `λ ≠ 1`); the book prints it at `r_t = 0`. -/
theorem eq_5_3 {s σ lam β : ℝ} (hs : s ≠ 0) (hl : lam ≠ 0) (hl1 : 1 - lam ≠ 0)
    {b yH yS r : ℕ → Ω → ℝ} {t : ℕ}
    (h : yS t + (β⁻¹ * (s / (1 - lam))) • b t - (1 / (1 - lam)) • b (t + 1) =
      s • (𝔼.E t (yS (t + 1)) + (β⁻¹ * (s / (1 - lam))) • b (t + 1) -
        (1 / (1 - lam)) • 𝔼.E t (b (t + 2))) +
      (1 - s) • (𝔼.E t (yH (t + 1)) + (β⁻¹ * ((1 - s) / lam)) • b (t + 1)) - σ • r t) :
    𝔼.E t (b (t + 2)) - theta s lam β • b (t + 1) + β⁻¹ • b t =
      ((1 - lam) / s) • (s • 𝔼.E t (yS (t + 1)) + (1 - s) • 𝔼.E t (yH (t + 1)) - yS t) -
        (σ * (1 - lam) / s) • r t := by
  funext ω
  have e := congrFun h ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
  unfold theta
  linear_combination (norm := (field_simp; ring)) ((1 - lam) / s) * e

/-- Bilbiie, Ch 5, p. 10: `Θ = 1/s + β⁻¹s + β⁻¹(1-s)²(1-λ)/(λs)`. -/
theorem dd_theta_alt {s lam β : ℝ} (hs : s ≠ 0) (hl : lam ≠ 0) :
    theta s lam β = 1 / s + β⁻¹ * s + β⁻¹ * ((1 - s) ^ 2 * (1 - lam) / (lam * s)) := by
  unfold theta
  field_simp
  ring

/-- Bilbiie, Ch 5, p. 10: `Θ - 1 - β⁻¹ = (1-s)/(sβ)·(β - 1 + (1-s)/λ)`, so the characteristic
polynomial at one, `1 - Θ + β⁻¹`, is negative exactly under condition (1). -/
theorem dd_theta_sub {s lam β : ℝ} (hs : s ≠ 0) (hβ : β ≠ 0) :
    theta s lam β - 1 - β⁻¹ = (1 - s) / (s * β) * (β - 1 + (1 - s) / lam) := by
  unfold theta
  field_simp
  ring

/-- Bilbiie, Ch 5, p. 10: the forcing of (3) under `dŷ^H = χdŷ`, `dŷ^S = (1-λχ)/(1-λ)dŷ` is
`(1-λ)/s[s dŷ^S' + (1-s)dŷ^H' - dŷ^S] = (1-λχ)/s (δ dŷ' - dŷ)`, `δ = 1 + (χ-1)(1-s)/(1-λχ)`. -/
theorem dd_forcing {s lam χ y y' : ℝ} (hs : s ≠ 0) (hl1 : 1 - lam ≠ 0) (hlc : 1 - lam * χ ≠ 0) :
    (1 - lam) / s * (s * ((1 - lam * χ) / (1 - lam) * y') + (1 - s) * (χ * y') -
      (1 - lam * χ) / (1 - lam) * y) = (1 - lam * χ) / s * (delta s lam χ * y' - y) := by
  unfold delta
  field_simp
  ring

/-- Bilbiie, Ch 5, p. 10: `Θ > 0` and `Θ² ≥ 4β⁻¹` (for `0 < s`, `0 < λ ≤ 1`, `β > 0`), so the
roots of `x² - Θx + β⁻¹` are real. -/
theorem dd_disc_nonneg {s lam β : ℝ} (hs : 0 < s) (hl : 0 < lam) (hl1 : lam ≤ 1) (hβ : 0 < β) :
    0 < theta s lam β ∧ 0 ≤ theta s lam β ^ 2 - 4 * β⁻¹ := by
  rw [dd_theta_alt hs.ne' hl.ne']
  have hb : 0 < β⁻¹ := inv_pos.mpr hβ
  have h3 : 0 ≤ β⁻¹ * ((1 - s) ^ 2 * (1 - lam) / (lam * s)) :=
    mul_nonneg hb.le (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity))
  have h1 : 0 < 1 / s := by positivity
  have h2 : 0 < β⁻¹ * s := by positivity
  refine ⟨by linarith, ?_⟩
  have hprod : 1 / s * (β⁻¹ * s) = β⁻¹ := by field_simp
  have hsq : 4 * β⁻¹ ≤ (1 / s + β⁻¹ * s) ^ 2 := by
    nlinarith [sq_nonneg (1 / s - β⁻¹ * s)]
  nlinarith

/-- Bilbiie, Ch 5, p. 10: `x_b + (Θ + √·)/2 = Θ` and `x_b·(Θ + √·)/2 = β⁻¹`. -/
theorem dd_xb_roots {s lam β : ℝ} (hs : 0 < s) (hl : 0 < lam) (hl1 : lam ≤ 1) (hβ : 0 < β) :
    xb s lam β + xbBig s lam β = theta s lam β ∧ xb s lam β * xbBig s lam β = β⁻¹ := by
  have hd := (dd_disc_nonneg hs hl hl1 hβ).2
  have hr := Real.sq_sqrt hd
  unfold xb xbBig
  constructor
  · ring
  · linear_combination (-1 / 4) * hr

/-- Bilbiie, Ch 5, p. 10: `x_b` is a root of the characteristic polynomial `x² - Θx + β⁻¹`. -/
theorem dd_xb_root {s lam β : ℝ} (hs : 0 < s) (hl : 0 < lam) (hl1 : lam ≤ 1) (hβ : 0 < β) :
    xb s lam β ^ 2 - theta s lam β * xb s lam β + β⁻¹ = 0 := by
  obtain ⟨h1, h2⟩ := dd_xb_roots hs hl hl1 hβ
  rw [← h1, ← h2]
  ring

/-- Bilbiie, Ch 5, p. 10: `x_b > 0` (for `0 < s`, `0 < λ ≤ 1`, `β > 0`). -/
theorem dd_xb_pos {s lam β : ℝ} (hs : 0 < s) (hl : 0 < lam) (hl1 : lam ≤ 1) (hβ : 0 < β) :
    0 < xb s lam β := by
  obtain ⟨hΘ, hd⟩ := dd_disc_nonneg hs hl hl1 hβ
  have hb : 0 < β⁻¹ := inv_pos.mpr hβ
  have hr : Real.sqrt (theta s lam β ^ 2 - 4 * β⁻¹) < theta s lam β := by
    rw [Real.sqrt_lt' hΘ]; linarith
  unfold xb
  linarith

/-- Bilbiie, Ch 5, p. 10: the other root is `(βx_b)⁻¹` (for `0 < s`, `0 < λ ≤ 1`, `β > 0`). -/
theorem dd_xbBig_eq {s lam β : ℝ} (hs : 0 < s) (hl : 0 < lam) (hl1 : lam ≤ 1) (hβ : 0 < β) :
    xbBig s lam β = (β * xb s lam β)⁻¹ := by
  have hx := dd_xb_pos hs hl hl1 hβ
  have h2 := (dd_xb_roots hs hl hl1 hβ).2
  apply eq_inv_of_mul_eq_one_left
  rw [show xbBig s lam β * (β * xb s lam β) = β * (xb s lam β * xbBig s lam β) by ring, h2,
    mul_inv_cancel₀ hβ.ne']

/-- Bilbiie, Ch 5, p. 10 (proved as an iff): for `0 < s < 1`, `0 < λ < 1` and `β > 0`, the
stable root satisfies `0 < x_b < 1` iff condition (1) `(1-s)/λ > 1-β` holds. -/
theorem dd_xb_stable_iff {s lam β : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam) (hl1 : lam < 1)
    (hβ : 0 < β) : (0 < xb s lam β ∧ xb s lam β < 1) ↔ 1 - β < (1 - s) / lam := by
  have hx := dd_xb_pos hs0 hl hl1.le hβ
  obtain ⟨hsum, hprod⟩ := dd_xb_roots hs0 hl hl1.le hβ
  have hsub := dd_theta_sub (lam := lam) hs0.ne' hβ.ne'
  have hle : xb s lam β ≤ xbBig s lam β := by
    unfold xb xbBig
    have := Real.sqrt_nonneg (theta s lam β ^ 2 - 4 * β⁻¹)
    linarith
  have hP1 : (1 - xb s lam β) * (1 - xbBig s lam β) = 1 - theta s lam β + β⁻¹ := by
    rw [← hsum, ← hprod]; ring
  have hc : 0 < (1 - s) / (s * β) := div_pos (by linarith) (by positivity)
  constructor
  · rintro ⟨-, hx1⟩
    by_contra hcon
    have hρ : 0 < (1 - s) / lam := div_pos (by linarith) hl
    have hneg : (1 - s) / (s * β) * (β - 1 + (1 - s) / lam) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith)
    have hP : 0 ≤ (1 - xb s lam β) * (1 - xbBig s lam β) := by rw [hP1]; linarith
    have hB1 : xbBig s lam β ≤ 1 := by
      by_contra hB
      have : (1 - xb s lam β) * (1 - xbBig s lam β) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    have hpr : xb s lam β * xbBig s lam β < 1 := by
      calc xb s lam β * xbBig s lam β ≤ xb s lam β * 1 :=
            mul_le_mul_of_nonneg_left hB1 hx.le
        _ < 1 := by linarith
    rw [hprod] at hpr
    have : 1 < β := by
      by_contra hb
      have : 1 ≤ β⁻¹ := one_le_inv_iff₀.mpr ⟨hβ, by linarith⟩
      linarith
    linarith
  · intro h1
    have hpos : 0 < (1 - s) / (s * β) * (β - 1 + (1 - s) / lam) := mul_pos hc (by linarith)
    have hP : (1 - xb s lam β) * (1 - xbBig s lam β) < 0 := by rw [hP1]; linarith
    refine ⟨hx, ?_⟩
    by_contra hx1
    have : 0 ≤ (1 - xb s lam β) * (1 - xbBig s lam β) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith

/-- Bilbiie, Ch 5, p. 10: under condition (1) the unstable root exceeds one,
`(βx_b)⁻¹ = (Θ + √·)/2 > 1`. -/
theorem dd_xbBig_gt_one {s lam β : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hl1 : lam < 1) (hβ : 0 < β) (h1 : 1 - β < (1 - s) / lam) : 1 < xbBig s lam β := by
  obtain ⟨-, hx1⟩ := (dd_xb_stable_iff hs0 hs1 hl hl1 hβ).mpr h1
  obtain ⟨hsum, hprod⟩ := dd_xb_roots hs0 hl hl1.le hβ
  have hsub := dd_theta_sub (lam := lam) hs0.ne' hβ.ne'
  have hc : 0 < (1 - s) / (s * β) := div_pos (by linarith) (by positivity)
  have hpos : 0 < (1 - s) / (s * β) * (β - 1 + (1 - s) / lam) := mul_pos hc (by linarith)
  have hP1 : (1 - xb s lam β) * (1 - xbBig s lam β) = 1 - theta s lam β + β⁻¹ := by
    rw [← hsum, ← hprod]; ring
  by_contra hB
  have : 0 ≤ (1 - xb s lam β) * (1 - xbBig s lam β) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Bilbiie, Ch 5, p. 10: under condition (1), `0 < βx_b < 1`. -/
theorem dd_beta_xb_lt_one {s lam β : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hl1 : lam < 1) (hβ : 0 < β) (h1 : 1 - β < (1 - s) / lam) :
    0 < β * xb s lam β ∧ β * xb s lam β < 1 := by
  have hx := dd_xb_pos hs0 hl hl1.le hβ
  have hB := dd_xbBig_gt_one hs0 hs1 hl hl1 hβ h1
  rw [dd_xbBig_eq hs0 hl hl1.le hβ] at hB
  have hp : 0 < β * xb s lam β := mul_pos hβ hx
  exact ⟨hp, by rwa [one_lt_inv₀ hp] at hB⟩

/-- Bilbiie, Ch 5, p. 11 (needed for part (ii) of the proposition): under condition (1),
`(1-s) - λ(1 - βx_b) > 0`, i.e. `βx_b > 1 - (1-s)/λ`. -/
theorem dd_v_pos {s lam β : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam) (hl1 : lam < 1)
    (hβ : 0 < β) (h1 : 1 - β < (1 - s) / lam) : 0 < (1 - s) - lam * (1 - β * xb s lam β) := by
  have hx := dd_xb_pos hs0 hl hl1.le hβ
  set u := 1 - (1 - s) / lam with hu
  have hlu : lam * u = lam - (1 - s) := by rw [hu]; field_simp
  have key : (1 - s) - lam * (1 - β * xb s lam β) = lam * (β * xb s lam β - u) := by
    linear_combination hlu
  rw [key]
  refine mul_pos hl ?_
  rcases le_or_gt u 0 with hu0 | hu0
  · have := mul_pos hβ hx; linarith
  · have huβ : u < β := by rw [hu]; linarith
    have hus : u < s := by
      rw [hu]
      have : 1 - s < (1 - s) / lam := by
        rw [lt_div_iff₀ hl]; nlinarith
      linarith
    obtain ⟨hΘ, hd⟩ := dd_disc_nonneg hs0 hl hl1.le hβ
    set z := u / β with hz
    have hPz : z ^ 2 - theta s lam β * z + β⁻¹ = (u - β) * (u - s) / (s * β ^ 2) := by
      rw [hz, hu]; unfold theta; field_simp; ring
    have hPz_pos : 0 < z ^ 2 - theta s lam β * z + β⁻¹ := by
      rw [hPz]
      exact div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by positivity)
    have hgap : 2 * z < theta s lam β := by
      have e : theta s lam β - 2 * z = (β + s - u * (1 + s)) / (s * β) := by
        rw [hz, hu]; unfold theta; field_simp; ring
      have : 0 < (β + s - u * (1 + s)) / (s * β) := by
        apply div_pos _ (by positivity)
        nlinarith
      linarith
    have hr : Real.sqrt (theta s lam β ^ 2 - 4 * β⁻¹) < theta s lam β - 2 * z := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    have hzx : z < xb s lam β := by unfold xb; linarith
    have : u = β * z := by rw [hz]; field_simp
    rw [this]
    nlinarith

/-- Bilbiie, Ch 5, p. 10: the backward recursion `b_0` given, `b_{t+1} = x b_t + w_t`. -/
noncomputable def ddPath (x : ℝ) (w : ℕ → Ω → ℝ) (b0 : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => b0
  | t + 1 => x • ddPath x w b0 t + w t

/-- Bilbiie, Ch 5, p. 10: factoring (3) with roots `x`, `μ` (`x + μ = Θ`, `xμ = D`): for a
predetermined solution `b`, the quasi-difference `w_t = b_{t+1} - x b_t` solves the forward
equation `μ w_t = E_t w_{t+1} - f_t`. -/
theorem dd_quasi {Θ D x μ : ℝ} (hsum : x + μ = Θ) (hprod : x * μ = D) {b f : ℕ → Ω → ℝ}
    (hpre : ∀ t, 𝔼.E t (b (t + 1)) = b (t + 1))
    (hb : ∀ t, 𝔼.E t (b (t + 2)) - Θ • b (t + 1) + D • b t = f t) :
    ScalarEq 𝔼 μ 1 (-f) (fun t => b (t + 1) - x • b t) := by
  subst hsum hprod
  intro t
  rw [map_sub, map_smul, hpre t]
  funext ω
  have e := congrFun (hb t) ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at e ⊢
  linear_combination -e

/-- Bilbiie, Ch 5, eq. (4), p. 10 (uniqueness): if `|μ| > 1` and the forcing `f` is bounded and
adapted, every bounded predetermined solution of `E_t b_{t+2} - Θ b_{t+1} + D b_t = f_t`
(`x + μ = Θ`, `xμ = D`) satisfies `b_{t+1} = x b_t + w_t` with `w` the forward solution
`w_t = -∑ₖ μ^{-(k+1)} E_t f_{t+k}` (`scalarSol 𝔼 μ 1 (-f)`). -/
theorem dd_unique {Θ D x μ K : ℝ} (hsum : x + μ = Θ) (hprod : x * μ = D) (hμ : 1 < |μ|)
    {b f : ℕ → Ω → ℝ} (hf : ∀ t ω, |f t ω| ≤ K) (hfa : 𝔼.Adapted f)
    (hpre : ∀ t, 𝔼.E t (b (t + 1)) = b (t + 1))
    (hb : ∀ t, 𝔼.E t (b (t + 2)) - Θ • b (t + 1) + D • b t = f t) (hbb : BoundedProc b) :
    ∀ t, b (t + 1) = x • b t + scalarSol 𝔼 μ 1 (-f) t := by
  have hz := dd_quasi 𝔼 hsum hprod hpre hb
  have hf' : ∀ t ω, |(-f) t ω| ≤ K := fun t ω => by simpa using hf t ω
  have hfa' : 𝔼.Adapted (-f) := fun t => by simp only [Pi.neg_apply, map_neg, hfa t]
  obtain ⟨-, -, -, huniq⟩ := scalar_existsUnique 𝔼 (A := μ) (B := 1) (by rwa [abs_one]) hf' hfa'
  obtain ⟨M, hM⟩ := hbb
  have hzb : BoundedProc (fun t => b (t + 1) - x • b t) := by
    refine ⟨M + |x| * M, fun t ω => ?_⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc |b (t + 1) ω - x * b t ω| ≤ |b (t + 1) ω| + |x * b t ω| := abs_sub _ _
      _ ≤ M + |x| * M := by
          rw [abs_mul]
          gcongr
          · exact hM (t + 1) ω
          · exact hM t ω
  have e := huniq _ hz hzb
  intro t
  have et := congrFun e t
  rw [← et]
  abel

/-- Bilbiie, Ch 5, eq. (4), p. 10 (existence): if `|μ| > 1`, `|x| < 1` and the forcing is bounded
and adapted, then from every bounded `b_0` known at date `0` the recursion
`b_{t+1} = x b_t + w_t` (`w` the forward solution) is a bounded predetermined solution of
`E_t b_{t+2} - Θ b_{t+1} + D b_t = f_t`. -/
theorem dd_exists {Θ D x μ K : ℝ} (hsum : x + μ = Θ) (hprod : x * μ = D) (hμ : 1 < |μ|)
    (hx : |x| < 1) {f : ℕ → Ω → ℝ} (hf : ∀ t ω, |f t ω| ≤ K) (hfa : 𝔼.Adapted f)
    {b0 : Ω → ℝ} (hb0 : 𝔼.E 0 b0 = b0) {M : ℝ} (hM : ∀ ω, |b0 ω| ≤ M) :
    BoundedProc (ddPath x (scalarSol 𝔼 μ 1 (-f)) b0) ∧
      (∀ t, 𝔼.E t (ddPath x (scalarSol 𝔼 μ 1 (-f)) b0 (t + 1)) =
        ddPath x (scalarSol 𝔼 μ 1 (-f)) b0 (t + 1)) ∧
      ddPath x (scalarSol 𝔼 μ 1 (-f)) b0 0 = b0 ∧
      ∀ t, 𝔼.E t (ddPath x (scalarSol 𝔼 μ 1 (-f)) b0 (t + 2)) -
        Θ • ddPath x (scalarSol 𝔼 μ 1 (-f)) b0 (t + 1) +
          D • ddPath x (scalarSol 𝔼 μ 1 (-f)) b0 t = f t := by
  have hf' : ∀ t ω, |(-f) t ω| ≤ K := fun t ω => by simpa using hf t ω
  have hfa' : 𝔼.Adapted (-f) := fun t => by simp only [Pi.neg_apply, map_neg, hfa t]
  obtain ⟨hsol, hwb, hwa, -⟩ :=
    scalar_existsUnique 𝔼 (A := μ) (B := 1) (by rwa [abs_one]) hf' hfa'
  set w := scalarSol 𝔼 μ 1 (-f)
  set P := ddPath x w b0 with hP
  have hP0 : P 0 = b0 := rfl
  have hPs : ∀ t, P (t + 1) = x • P t + w t := fun t => rfl
  have hk : ∀ t, 𝔼.E t (P t) = P t := by
    intro t
    induction t with
    | zero => rw [hP0]; exact hb0
    | succ n ih =>
      have h1 : 𝔼.E (n + 1) (P n) = P n := by
        conv_lhs => rw [← ih]
        rw [𝔼.known (Nat.le_succ n)]
        exact ih
      have h2 : 𝔼.E (n + 1) (w n) = w n := by
        conv_lhs => rw [← hwa n]
        rw [𝔼.known (Nat.le_succ n)]
        exact hwa n
      rw [hPs n, map_add, map_smul, h1, h2]
  have hpre : ∀ t, 𝔼.E t (P (t + 1)) = P (t + 1) := fun t => by
    rw [hPs t, map_add, map_smul, hk t, hwa t]
  refine ⟨?_, hpre, hP0, fun t => ?_⟩
  · obtain ⟨W, hW⟩ := hwb
    have hx1 : 0 < 1 - |x| := by linarith
    set K' := |M| + |W| / (1 - |x|) with hK'
    have hq : (1 - |x|) * (|W| / (1 - |x|)) = |W| := by field_simp
    have hK0 : 0 ≤ |W| / (1 - |x|) := div_nonneg (abs_nonneg _) hx1.le
    refine ⟨K', fun t => ?_⟩
    induction t with
    | zero =>
      intro ω
      rw [hP0]
      linarith [hM ω, le_abs_self M]
    | succ n ih =>
      intro ω
      rw [hPs n]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : |x * P n ω + w n ω| ≤ |x| * K' + |W| := by
        calc |x * P n ω + w n ω| ≤ |x * P n ω| + |w n ω| := abs_add_le _ _
          _ ≤ |x| * K' + |W| := by
              rw [abs_mul]
              exact add_le_add (mul_le_mul_of_nonneg_left (ih ω) (abs_nonneg x))
                ((hW n ω).trans (le_abs_self W))
      nlinarith [abs_nonneg M, abs_nonneg x]
  · have e := hsol t
    have h2 : 𝔼.E t (P (t + 2)) = x • P (t + 1) + 𝔼.E t (w (t + 1)) := by
      rw [hPs (t + 1), map_add, map_smul, hpre t]
    rw [h2]
    subst hsum hprod
    funext ω
    have e1 := congrFun e ω
    have e2 := congrFun (hPs t) ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, one_mul]
      at e1 e2 ⊢
    linear_combination -e1 - μ * e2

/-- Bilbiie, Ch 5, eq. (4), p. 10: in the general THANK with condition (1), every bounded
predetermined solution of (3) with the iMPC forcing `f_t = (1-λχ)/s (δE_t ŷ_{t+1} - ŷ_t)`
(bounded adapted `ŷ`) satisfies
`b_{t+1} = x_b b_t + (1-λχ)/s ∑ₖ (βx_b)^{k+1}(E_t ŷ_{t+k} - δE_t ŷ_{t+k+1})`. -/
theorem eq_5_4 {s lam β χ Y : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam) (hl1 : lam < 1)
    (hβ : 0 < β) (h1 : 1 - β < (1 - s) / lam) {b y : ℕ → Ω → ℝ} (hya : 𝔼.Adapted y)
    (hy : ∀ t ω, |y t ω| ≤ Y) (hpre : ∀ t, 𝔼.E t (b (t + 1)) = b (t + 1))
    (hb : ∀ t, 𝔼.E t (b (t + 2)) - theta s lam β • b (t + 1) + β⁻¹ • b t =
      ((1 - lam * χ) / s) • (delta s lam χ • 𝔼.E t (y (t + 1)) - y t))
    (hbb : BoundedProc b) (t : ℕ) (ω : Ω) :
    b (t + 1) ω = xb s lam β * b t ω + (1 - lam * χ) / s *
      ∑' k : ℕ, (β * xb s lam β) ^ (k + 1) *
        (𝔼.E t (y (t + k)) ω - delta s lam χ * 𝔼.E t (y (t + k + 1)) ω) := by
  set g := (1 - lam * χ) / s
  set δ := delta s lam χ
  set f : ℕ → Ω → ℝ := fun t => g • (δ • 𝔼.E t (y (t + 1)) - y t) with hfdef
  obtain ⟨hsum, hprod⟩ := dd_xb_roots hs0 hl hl1.le hβ
  have hμ : 1 < |xbBig s lam β| := by
    have := dd_xbBig_gt_one hs0 hs1 hl hl1 hβ h1
    rwa [abs_of_pos (by linarith)]
  have hf : ∀ t ω, |f t ω| ≤ |g| * (|δ| * Y + Y) := fun t ω => by
    simp only [hfdef, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul]
    gcongr
    calc |δ * 𝔼.E t (y (t + 1)) ω - y t ω| ≤ |δ * 𝔼.E t (y (t + 1)) ω| + |y t ω| :=
          abs_sub _ _
      _ ≤ |δ| * Y + Y := by
          rw [abs_mul]
          gcongr
          · exact 𝔼.abs_E_le (hy (t + 1)) t ω
          · exact hy t ω
  have hfa : 𝔼.Adapted f := fun t => by
    simp only [hfdef, map_smul, map_sub, ExpectationSystem.E_E_self, hya t]
  have hu := dd_unique 𝔼 hsum hprod hμ hf hfa hpre hb hbb t
  have hu' := congrFun hu ω
  rw [hu']
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [scalarSol_apply, dd_xbBig_eq hs0 hl hl1.le hβ, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k => ?_
  have hEf : 𝔼.E t ((-f) (t + k)) ω =
      -(g * (δ * 𝔼.E t (y (t + k + 1)) ω - 𝔼.E t (y (t + k)) ω)) := by
    simp only [hfdef, Pi.neg_apply, map_neg, map_smul, map_sub,
      𝔼.tower (Nat.le_add_right t k)]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [hEf, one_pow, inv_pow, one_div, inv_inv]
  ring

/-- Bilbiie, Ch 5, eq. (5), p. 10: substituting (4) into (2) gives the consumption function
`c_t = ŷ_t + β⁻¹(1-βx_b)b_t + (1-λχ)/s ∑ₖ (βx_b)^{k+1}(δE_t ŷ_{t+k+1} - E_t ŷ_{t+k})`. -/
theorem eq_5_5 {s lam β χ Y : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam) (hl1 : lam < 1)
    (hβ : 0 < β) (h1 : 1 - β < (1 - s) / lam) {b c y : ℕ → Ω → ℝ} (hya : 𝔼.Adapted y)
    (hy : ∀ t ω, |y t ω| ≤ Y) (hpre : ∀ t, 𝔼.E t (b (t + 1)) = b (t + 1))
    (hb : ∀ t, 𝔼.E t (b (t + 2)) - theta s lam β • b (t + 1) + β⁻¹ • b t =
      ((1 - lam * χ) / s) • (delta s lam χ • 𝔼.E t (y (t + 1)) - y t))
    (hbb : BoundedProc b) (hc : ∀ t, c t = y t + β⁻¹ • b t - b (t + 1)) (t : ℕ) (ω : Ω) :
    c t ω = y t ω + β⁻¹ * (1 - β * xb s lam β) * b t ω + (1 - lam * χ) / s *
      ∑' k : ℕ, (β * xb s lam β) ^ (k + 1) *
        (delta s lam χ * 𝔼.E t (y (t + k + 1)) ω - 𝔼.E t (y (t + k)) ω) := by
  have h4 := eq_5_4 𝔼 hs0 hs1 hl hl1 hβ h1 hya hy hpre hb hbb t ω
  have hneg : ∑' k : ℕ, (β * xb s lam β) ^ (k + 1) *
      (delta s lam χ * 𝔼.E t (y (t + k + 1)) ω - 𝔼.E t (y (t + k)) ω) =
      -∑' k : ℕ, (β * xb s lam β) ^ (k + 1) *
        (𝔼.E t (y (t + k)) ω - delta s lam χ * 𝔼.E t (y (t + k + 1)) ω) := by
    rw [← tsum_neg]
    exact tsum_congr fun k => by ring
  have hct := congrFun (hc t) ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hct
  rw [hct, hneg, h4]
  field_simp
  ring

end Bilbiie.Liquidity

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# iMPCs in the oscillating THANK

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 5, "iMPCs in the Oscillating THANK",
pp. 8–9, and the sum of iMPCs, p. 12. With `s = 0` (and `h = 0`, so `λ = 1/2`, the Ch 4
`Bilbiie.THANK.mk_oscillating`), households alternate between the two states; the substituted
Euler equation pins down liquidity demand `b_{t+1}` directly, and with `ŷ^H = χŷ`,
`ŷ^S = (2-χ)ŷ` aggregate consumption is a three-term function of past, present and future
income.

The consumption function is a perfect-foresight statement about sequences indexed by `ℤ` (the
iMPCs are partial derivatives of a linear map, i.e. responses to a unit impulse).

## Main results

* `os_euler` (p. 8): `ŷ^S_t - 2b_{t+1} = E_t ŷ^H_{t+1} + 2β⁻¹b_{t+1} - σr_t`.
* `os_liquidity_demand` (p. 8, corrected):
  `b_{t+1} = (ŷ^S_t - E_t ŷ^H_{t+1})/(2(1+β⁻¹)) + σr_t/(2(1+β⁻¹))`; `os_printed_false`: the
  printed denominator `1(1+β⁻¹)` is wrong whenever `σr_t ≠ 0`.
* `os_income_split` (p. 8): `λ = 1/2` gives `ŷ^S = (1-λχ)/(1-λ)ŷ = (2-χ)ŷ`.
* `os_consumption_fn` (p. 9): `c_t = (2-χ+βχ)/(2(1+β)) ŷ_t + (2-χ)/(2(1+β)) ŷ_{t-1}
  + βχ/(2(1+β)) ŷ_{t+1}`.
* `os_impc` (p. 9): the iMPC table, including `∂c_{T+j}/∂ŷ_T = 0` for `|j| > 1`.
* `os_chi_mono` (p. 9): with `0 < β < 1`, the impact and lagged iMPCs fall and the news iMPC
  rises with `χ`.
* `os_impact_le`, `os_calib_values`, `os_calib_impossible`, `os_calib_pair_impossible`
  (p. 9): the impact iMPC is at most `1/(1+β)` for `χ ≥ 0`; at `β = 0.95`, `χ = 1.47` the
  printed formulas give `3853/7800 ≈ 0.494` and `53/390 ≈ 0.136`, not `0.55` and `0.15`; no
  `χ ≥ 0` gives an impact iMPC of `0.55` at `β = 0.95`, and no `χ` gives both targets.
* `os_impc_sum`, `os_impc_sum_gt_one_iff` (p. 12): the iMPCs sum to
  `1 + (1-χ)(1-β)/(1+β)`, which exceeds one iff `χ < 1`.

## Departures

* p. 8: the second denominator `1(1+β⁻¹)` should be `2(1+β⁻¹)` (`os_printed_false`).
* p. 9: the calibration "`β = 0.95`, `χ = 1.47` … impact iMPC of 0.55, as well as 0.15" is
  impossible with the printed formulas (`os_calib_values`, `os_calib_impossible`,
  `os_calib_pair_impossible`).
-/

namespace Bilbiie.Liquidity

open Cochrane.KeynesianStickyPrices

/-- Bilbiie, Ch 5, p. 9: the impact iMPC of oscillating THANK, `(2-χ+βχ)/(2(1+β))`. -/
noncomputable def oscImpact (β χ : ℝ) : ℝ := (2 - χ + β * χ) / (2 * (1 + β))

/-- Bilbiie, Ch 5, p. 9: the iMPC one period after the income change, `(2-χ)/(2(1+β))`. -/
noncomputable def oscLag (β χ : ℝ) : ℝ := (2 - χ) / (2 * (1 + β))

/-- Bilbiie, Ch 5, p. 9: the iMPC one period before the income change (news),
`βχ/(2(1+β))`. -/
noncomputable def oscLead (β χ : ℝ) : ℝ := β * χ / (2 * (1 + β))

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 5, p. 8: at `s = 0`, `λ = 1/2` the substituted Euler equation
(`dd_euler_subst`) is `ŷ^S_t - 2b_{t+1} = E_t ŷ^H_{t+1} + 2β⁻¹b_{t+1} - σr_t`. -/
theorem os_euler {s σ lam β : ℝ} (hs : s = 0) (hl : lam = 1 / 2) {b yH yS r : ℕ → Ω → ℝ}
    {t : ℕ}
    (h : yS t + (β⁻¹ * (s / (1 - lam))) • b t - (1 / (1 - lam)) • b (t + 1) =
      s • (𝔼.E t (yS (t + 1)) + (β⁻¹ * (s / (1 - lam))) • b (t + 1) -
        (1 / (1 - lam)) • 𝔼.E t (b (t + 2))) +
      (1 - s) • (𝔼.E t (yH (t + 1)) + (β⁻¹ * ((1 - s) / lam)) • b (t + 1)) - σ • r t) :
    yS t - (2 : ℝ) • b (t + 1) = 𝔼.E t (yH (t + 1)) + (2 * β⁻¹) • b (t + 1) - σ • r t := by
  subst hs hl
  funext ω
  have e := congrFun h ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
  linear_combination e

/-- Bilbiie, Ch 5, p. 8 (corrected): liquidity demand in oscillating THANK,
`b_{t+1} = (ŷ^S_t - E_t ŷ^H_{t+1})/(2(1+β⁻¹)) + σr_t/(2(1+β⁻¹))` (for `β ≠ 0`, `1 + β ≠ 0`). -/
theorem os_liquidity_demand {σ β yS EyH b' r : ℝ} (hβ : β ≠ 0) (hβ1 : 1 + β ≠ 0)
    (h : yS - 2 * b' = EyH + 2 * β⁻¹ * b' - σ * r) :
    b' = (yS - EyH) / (2 * (1 + β⁻¹)) + σ * r / (2 * (1 + β⁻¹)) := by
  have hβ2 : 1 + β⁻¹ ≠ 0 := by
    rw [show 1 + β⁻¹ = (1 + β) / β by field_simp; ring]
    exact div_ne_zero hβ1 hβ
  have h2 : b' * (2 * (1 + β⁻¹)) = yS - EyH + σ * r := by linear_combination -h
  rw [← add_div, eq_div_iff (mul_ne_zero two_ne_zero hβ2)]
  linear_combination h2

/-- Bilbiie, Ch 5, p. 8 (printed error): the printed demand, with `1(1+β⁻¹)` under `σr_t`, differs
from the solution of the Euler equation whenever `σr_t ≠ 0` (and `1 + β⁻¹ ≠ 0`). -/
theorem os_printed_false {σ β yS EyH r : ℝ} (hβ : 1 + β⁻¹ ≠ 0) (hr : σ * r ≠ 0) :
    (yS - EyH) / (2 * (1 + β⁻¹)) + σ * r / (2 * (1 + β⁻¹)) ≠
      (yS - EyH) / (2 * (1 + β⁻¹)) + σ * r / (1 * (1 + β⁻¹)) := by
  intro h
  have e : σ * r / (2 * (1 + β⁻¹)) = σ * r / (1 * (1 + β⁻¹)) := by linarith
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero hβ) (mul_ne_zero one_ne_zero hβ)] at e
  apply hr
  have : σ * r * (1 + β⁻¹) = 0 := by linear_combination -e
  rcases mul_eq_zero.mp this with h0 | h0
  · exact h0
  · exact absurd h0 hβ

/-- Bilbiie, Ch 5, p. 8: with `λ = 1/2`, `ŷ^S = (1-λχ)/(1-λ)ŷ = (2-χ)ŷ`. -/
theorem os_income_split (χ y : ℝ) : (1 - 1 / 2 * χ) / (1 - 1 / 2) * y = (2 - χ) * y := by
  ring

/-- Bilbiie, Ch 5, p. 9: with `r = 0` under perfect foresight, liquidity demand
`b_{t+1} = ((2-χ)ŷ_t - χŷ_{t+1})/(2(1+β⁻¹))` and (2) `c_t = ŷ_t + β⁻¹b_t - b_{t+1}` give the
consumption function `c_t = (2-χ+βχ)/(2(1+β))ŷ_t + (2-χ)/(2(1+β))ŷ_{t-1} + βχ/(2(1+β))ŷ_{t+1}`
(for `β ≠ 0`, `1 + β ≠ 0`). -/
theorem os_consumption_fn {β χ : ℝ} (hβ : β ≠ 0) (hβ1 : 1 + β ≠ 0) {y b c : ℤ → ℝ}
    (hb : ∀ t, b (t + 1) = ((2 - χ) * y t - χ * y (t + 1)) / (2 * (1 + β⁻¹)))
    (hc : ∀ t, c t = y t + β⁻¹ * b t - b (t + 1)) (t : ℤ) :
    c t = oscImpact β χ * y t + oscLag β χ * y (t - 1) + oscLead β χ * y (t + 1) := by
  have hb' : b t = ((2 - χ) * y (t - 1) - χ * y t) / (2 * (1 + β⁻¹)) := by
    have := hb (t - 1)
    rwa [sub_add_cancel] at this
  have hβ2 : 1 + β⁻¹ ≠ 0 := by
    rw [show 1 + β⁻¹ = (1 + β) / β by field_simp; ring]
    exact div_ne_zero hβ1 hβ
  have hβ3 : β + 1 ≠ 0 := by rwa [add_comm]
  rw [hc t, hb', hb t]
  unfold oscImpact oscLag oscLead
  field_simp
  ring

/-- Bilbiie, Ch 5, p. 9: the iMPCs of oscillating THANK. For a unit change of income at `T`
(`ŷ = 1` at `T`, `0` otherwise), `∂c_T/∂ŷ_T = (2-χ+βχ)/(2(1+β))`,
`∂c_{T+1}/∂ŷ_T = (2-χ)/(2(1+β))`, `∂c_{T-1}/∂ŷ_T = βχ/(2(1+β))` and `∂c_{T+j}/∂ŷ_T = 0` for
`|j| > 1`. -/
theorem os_impc {β χ : ℝ} {T : ℤ} {c : ℤ → ℝ}
    (hc : ∀ t, c t = oscImpact β χ * (if t = T then 1 else 0) +
      oscLag β χ * (if t - 1 = T then 1 else 0) + oscLead β χ * (if t + 1 = T then 1 else 0)) :
    c T = oscImpact β χ ∧ c (T + 1) = oscLag β χ ∧ c (T - 1) = oscLead β χ ∧
      ∀ j : ℤ, 1 < |j| → c (T + j) = 0 := by
  refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
  · rw [hc]; simp [show T - 1 ≠ T by omega, show T + 1 ≠ T by omega]
  · rw [hc]; simp [show T + 1 ≠ T by omega, show T + 1 + 1 ≠ T by omega]
  · rw [hc]; simp [show T - 1 ≠ T by omega, show T - 1 - 1 ≠ T by omega]
  · rw [hc]
    have h1 : T + j ≠ T := by intro h; rw [lt_abs] at hj; omega
    have h2 : T + j - 1 ≠ T := by intro h; rw [lt_abs] at hj; omega
    have h3 : T + j + 1 ≠ T := by intro h; rw [lt_abs] at hj; omega
    simp [h1, h2, h3]

/-- Bilbiie, Ch 5, p. 9: with `0 < β < 1`, a higher `χ` lowers the impact and lagged iMPCs and
raises the news iMPC (households become more responsive to future income). -/
theorem os_chi_mono {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictAnti (oscImpact β) ∧ StrictAnti (oscLag β) ∧ StrictMono (oscLead β) := by
  have hd : 0 < 2 * (1 + β) := by linarith
  refine ⟨fun a b hab => ?_, fun a b hab => ?_, fun a b hab => ?_⟩
  · unfold oscImpact
    rw [div_lt_div_iff_of_pos_right hd]
    nlinarith
  · unfold oscLag
    rw [div_lt_div_iff_of_pos_right hd]
    linarith
  · unfold oscLead
    rw [div_lt_div_iff_of_pos_right hd]
    nlinarith

/-- Bilbiie, Ch 5, p. 9: for `0 < β ≤ 1` and `χ ≥ 0` the impact iMPC is at most `1/(1+β)`. -/
theorem os_impact_le {β χ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hχ : 0 ≤ χ) :
    oscImpact β χ ≤ 1 / (1 + β) := by
  unfold oscImpact
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hχ (sub_nonneg.mpr hβ1)]

/-- Bilbiie, Ch 5, p. 9 (printed error): at the printed `β = 0.95`, `χ = 1.47`, the impact iMPC
is `3853/7800 ≈ 0.494` (not `0.55`) and the next-period iMPC is `53/390 ≈ 0.136` (not
`0.15`). -/
theorem os_calib_values :
    oscImpact 0.95 1.47 = 3853 / 7800 ∧ oscLag 0.95 1.47 = 53 / 390 ∧
      oscImpact 0.95 1.47 < 0.55 ∧ oscLag 0.95 1.47 < 0.15 := by
  unfold oscImpact oscLag
  norm_num

/-- Bilbiie, Ch 5, p. 9 (printed error): at `β = 0.95` no `χ ≥ 0` gives an impact iMPC of `0.55`,
since it is at most `1/1.95 ≈ 0.513`. -/
theorem os_calib_impossible {χ : ℝ} (hχ : 0 ≤ χ) : oscImpact 0.95 χ ≠ 0.55 := by
  have h := os_impact_le (β := 0.95) (by norm_num) (by norm_num) hχ
  intro e
  rw [e] at h
  norm_num at h

/-- Bilbiie, Ch 5, p. 9 (printed error): at `β = 0.95` no `χ` at all gives both the impact iMPC
`0.55` and the next-period iMPC `0.15`. -/
theorem os_calib_pair_impossible (χ : ℝ) :
    ¬ (oscImpact 0.95 χ = 0.55 ∧ oscLag 0.95 χ = 0.15) := by
  rintro ⟨h1, h2⟩
  unfold oscImpact at h1
  unfold oscLag at h2
  rw [div_eq_iff (by norm_num)] at h1 h2
  linarith

/-- Bilbiie, Ch 5, p. 12: the iMPCs of oscillating THANK sum to `1 + (1-χ)(1-β)/(1+β)` (for
`1 + β ≠ 0`). -/
theorem os_impc_sum {β χ : ℝ} (hβ : 1 + β ≠ 0) :
    oscLead β χ + oscImpact β χ + oscLag β χ = 1 + (1 - χ) * (1 - β) / (1 + β) := by
  unfold oscLead oscImpact oscLag
  field_simp
  ring

/-- Bilbiie, Ch 5, p. 12: with `0 < β < 1`, the sum of the iMPCs exceeds one iff `χ < 1`
(countercyclical inequality). -/
theorem os_impc_sum_gt_one_iff {β χ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    1 < oscLead β χ + oscImpact β χ + oscLag β χ ↔ χ < 1 := by
  rw [os_impc_sum (by linarith)]
  have h1 : 0 < 1 + β := by linarith
  have h2 : 0 < 1 - β := by linarith
  rw [lt_add_iff_pos_right, div_pos_iff_of_pos_right h1]
  constructor
  · intro h
    by_contra hc
    have : (1 - χ) * (1 - β) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h2.le
    linarith
  · intro h
    exact mul_pos (by linarith) h2

end Bilbiie.Liquidity

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Intertemporal MPCs in the general THANK: the proposition (6)

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 5, "iMPCs in the General THANK: Analytics meets
Quantitative meets the Data", pp. 10–12. The iMPC `dc_t/dŷ_T` is the response of consumption
at `t` to a one-time unit change of disposable income at `T`, all else fixed (`db_0 = 0`, real
rate at its steady state). Under perfect foresight (sequences `ℕ → ℝ`; the iMPCs are the
coefficients of a linear map, so a unit impulse computes them), the debt response is the unique
bounded solution of (3) with `b_0 = 0`, and (2) gives consumption.

We write `a = βx` and `q = βx²` for a root `x` of the characteristic polynomial of (3)
(`Θ = x + (βx)⁻¹`), and `g = (1-λχ)/s`. The proposition (printed "Proposition :", unnumbered)
is `eq_5_6`.

## Main results

* `imW`, `im_w_rec`: the forward term of (4) for a unit impulse at `T`:
  `w_t = g(a-δ)a^{T-t}` (`t < T`), `ga` (`t = T`), `0` (`t > T`).
* `im_unique`: a bounded solution of `u_{t+1} = μu_t + f_t` with `|μ| > 1` is unique.
* `im_exists`: the recursion `b_{t+1} = xb_t + w_t` from `b_0 = 0` is a bounded solution of (3).
* `eq_5_6` (p. 10, part (i)): `dc_t/dŷ_T` equals the printed three-case formula (6) for every
  bounded solution of (3) with `b_0 = 0` (`impc`); `eq_5_6_thank`: the same with `x = x_b`,
  `g = (1-λχ)/s` and the Ch 4 `δ` under condition (1).
* `im_chi_before`, `im_chi_after` (p. 11, part (ii)): with `x = x_b` under (1), the iMPCs are
  strictly increasing in `χ` for `t < T` and strictly decreasing for `t > T` (no compensation
  needed); `im_chi_at_false`: at `t = T > 0` the response can rise with `χ` (the book's
  "keeping fixed `dc_0/dŷ_0`" names no compensating parameter, so that case is not formalised
  beyond this counterexample).
* `im_chi_one`, `im_chi_one_printed_ne`, `im_chi_one_printed_example` (p. 11): with `χ = 1`
  and `T = 0`, `dc_0/dŷ_0 = 1 - (1-λ)/s·βx_b` and `dc_t/dŷ_0 = (1-λ)/s(1-βx_b)x_b^t` for
  `t ≥ 1`; the printed `t = 0` value `1 - (1-λ)/s + (1-λ)/s(1-βx_b)(1-x_b)/(1-βx_b²)` is wrong.
* `im_example_xb`: `x_b = 1/2` at `β = s = 1/2`, `λ = 2/5` (the instance used above).
* `im_tank` (p. 12): TANK iMPCs `dc_T/dŷ_T = λχ + (1-λχ)(1-β)β^T`,
  `dc_t/dŷ_T = (1-λχ)(1-β)β^T` (`t ≠ T`), from permanent-income savers.

## Departures

* p. 11: the `χ = 1`, `t = 0` iMPC is printed `1 - (1-λ)/s + (1-λ)/s(1-βx_b)(1-x_b)/(1-βx_b²)`;
  (6) at `t = T = 0` gives `1 - (1-λ)/s·βx_b`; they differ by `(1-λ)/s·(1-βx_b)²x_b/(1-βx_b²)`.
* p. 11, part (ii): proved for `t < T` and `t > T` without compensation; at `t = T` the claim
  fails without it (`im_chi_at_false`).
* p. 11: "Figure 1 plots the iMPCs" refers to Figure 2.
-/

namespace Bilbiie.Liquidity

open Bilbiie.THANK

/-- Bilbiie, Ch 5, eq. (6), p. 10: the printed iMPC `dc_t/dŷ_T` as a function of
`g = (1-λχ)/s`, `δ`, the stable root `x` and `β` (with `a = βx`, `q = βx²`). -/
noncomputable def impc (g δ x β : ℝ) (T t : ℕ) : ℝ :=
  if t < T then
    g * (δ - β * x) / (1 - β * x ^ 2) * (β * x) ^ (T - t) *
      (1 - x + x * (1 - β * x) * (β * x ^ 2) ^ t)
  else if t = T then
    1 - g * (β * x) - (δ - β * x) * x * g * (1 - β * x) * (1 - (β * x ^ 2) ^ T) /
      (1 - β * x ^ 2)
  else
    g * (1 - β * x) / (1 - β * x ^ 2) * x ^ (t - T) *
      (1 - x * δ + x * (δ - β * x) * (β * x ^ 2) ^ T)

/-- Bilbiie, Ch 5, eq. (4), p. 10: the forward term `g∑ₖ(βx)^{k+1}(dŷ_{t+k} - δdŷ_{t+k+1})` for a
unit impulse at `T`: `g(a-δ)a^{T-t}` before `T`, `ga` at `T`, zero after. -/
noncomputable def imW (g δ x β : ℝ) (T t : ℕ) : ℝ :=
  if t < T then g * (β * x - δ) * (β * x) ^ (T - t) else if t = T then g * (β * x) else 0

/-- Bilbiie, Ch 5, p. 10: the debt path `b_0 = 0`, `b_{t+1} = x b_t + w_t`. -/
noncomputable def imPath (g δ x β : ℝ) (T : ℕ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => x * imPath g δ x β T t + imW g δ x β T t

/-- Bilbiie, Ch 5, p. 10: the impulse forward term solves `w_{t+1} = (βx)⁻¹w_t + g(δy_{t+1} - y_t)`
for the unit impulse `y` at `T` (`β ≠ 0`, `x ≠ 0`). -/
theorem im_w_rec {g δ x β : ℝ} (hβ : β ≠ 0) (hx : x ≠ 0) (T t : ℕ) :
    imW g δ x β T (t + 1) = (β * x)⁻¹ * imW g δ x β T t +
      g * (δ * (if t + 1 = T then 1 else 0) - (if t = T then 1 else 0)) := by
  rcases Nat.lt_or_ge (t + 1) T with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, T = t + 1 + m + 1 := ⟨T - t - 2, by omega⟩
    have e1 : t + 1 + m + 1 - (t + 1) = m + 1 := by omega
    have e2 : t + 1 + m + 1 - t = m + 2 := by omega
    simp only [imW, show t + 1 < t + 1 + m + 1 by omega, show t < t + 1 + m + 1 by omega,
      show t + 1 ≠ t + 1 + m + 1 by omega, show t ≠ t + 1 + m + 1 by omega, ↓reduceIte, e1, e2]
    field_simp
    ring
  · rcases Nat.eq_or_lt_of_le h with h | h
    · subst h
      simp only [imW, lt_irrefl, show t < t + 1 by omega, show t ≠ t + 1 by omega, ↓reduceIte,
        Nat.add_sub_cancel_left, pow_one]
      field_simp
      ring
    · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with h' | h'
      · subst h'
        simp only [imW, show ¬ T + 1 < T by omega, lt_irrefl, show T + 1 ≠ T by omega,
          ↓reduceIte]
        field_simp
        ring
      · simp only [imW, show ¬ t + 1 < T by omega, show ¬ t < T by omega,
          show t + 1 ≠ T by omega, show t ≠ T by omega, ↓reduceIte]
        ring

/-- Bilbiie, Ch 5, p. 10: the impulse forward term is bounded when `0 ≤ βx ≤ 1`. -/
theorem im_w_bounded {g δ x β : ℝ} (ha0 : 0 ≤ β * x) (ha1 : β * x ≤ 1) (T t : ℕ) :
    |imW g δ x β T t| ≤ |g| * |β * x - δ| + |g| * |β * x| := by
  have h0 : 0 ≤ |g| * |β * x - δ| := by positivity
  have h1 : 0 ≤ |g| * |β * x| := by positivity
  unfold imW
  split_ifs
  · rw [abs_mul, abs_mul, abs_pow]
    have : |β * x| ^ (T - t) ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (by rw [abs_of_nonneg ha0]; exact ha1)
    have := mul_le_of_le_one_right h0 this
    linarith
  · rw [abs_mul]; linarith
  · simp only [abs_zero]; linarith

/-- Bilbiie, Ch 5, p. 10: with `|μ| > 1`, two bounded solutions of `u_{t+1} = μu_t + f_t`
coincide. -/
theorem im_unique {μ : ℝ} (hμ : 1 < |μ|) {u v f : ℕ → ℝ} (hu : ∀ t, u (t + 1) = μ * u t + f t)
    (hv : ∀ t, v (t + 1) = μ * v t + f t) (hub : ∃ M, ∀ t, |u t| ≤ M)
    (hvb : ∃ M, ∀ t, |v t| ≤ M) : u = v := by
  obtain ⟨Mu, hMu⟩ := hub
  obtain ⟨Mv, hMv⟩ := hvb
  have he : ∀ t, u t - v t = μ ^ t * (u 0 - v 0) := by
    intro t
    induction t with
    | zero => simp
    | succ n ih => rw [hu n, hv n, pow_succ]; linear_combination μ * ih
  have h0 : u 0 - v 0 = 0 := by
    by_contra hne
    have hpos : 0 < |u 0 - v 0| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((Mu + Mv) / |u 0 - v 0|) hμ
    have hb : |u n - v n| ≤ Mu + Mv := (abs_sub _ _).trans (add_le_add (hMu n) (hMv n))
    rw [he n, abs_mul, abs_pow] at hb
    rw [div_lt_iff₀ hpos] at hn
    linarith
  funext t
  have := he t
  rw [h0, mul_zero, sub_eq_zero] at this
  exact this

/-- Bilbiie, Ch 5, p. 10: the closed form of the debt response before and at the shock date:
for `t ≤ T`, `b_t = g(a-δ)a^{T-t+1}(1-q^t)/(1-q)` (`a = βx`, `q = βx²`). -/
theorem im_b_before {g δ x β : ℝ} (hq : 1 - β * x ^ 2 ≠ 0) {T : ℕ} {b : ℕ → ℝ} (hb0 : b 0 = 0)
    (hrec : ∀ t, b (t + 1) = x * b t + imW g δ x β T t) :
    ∀ t, t ≤ T → b t = g * (β * x - δ) * (β * x) ^ (T - t + 1) *
      (1 - (β * x ^ 2) ^ t) / (1 - β * x ^ 2) := by
  intro t
  induction t with
  | zero => intro _; simp [hb0]
  | succ n ih =>
    intro hn
    obtain ⟨m, rfl⟩ : ∃ m, T = n + 1 + m := ⟨T - n - 1, by omega⟩
    have e1 : n + 1 + m - n + 1 = m + 2 := by omega
    have e2 : n + 1 + m - (n + 1) + 1 = m + 1 := by omega
    have e3 : n + 1 + m - n = m + 1 := by omega
    rw [hrec n, ih (by omega), e1, e2]
    simp only [imW, show n < n + 1 + m by omega, ↓reduceIte, e3]
    have hq' : 1 - x ^ 2 * β ≠ 0 := by rw [mul_comm]; exact hq
    field_simp
    ring

/-- Bilbiie, Ch 5, p. 10: after the shock date the debt response decays at rate `x`:
`b_{T+1+m} = x^m (x b_T + ga)`. -/
theorem im_b_after {g δ x β : ℝ} {T : ℕ} {b : ℕ → ℝ}
    (hrec : ∀ t, b (t + 1) = x * b t + imW g δ x β T t) (m : ℕ) :
    b (T + 1 + m) = x ^ m * (x * b T + g * (β * x)) := by
  induction m with
  | zero =>
    rw [hrec T]
    simp [imW]
  | succ n ih =>
    rw [show T + 1 + (n + 1) = T + 1 + n + 1 by omega, hrec, ih]
    simp only [imW, show ¬ T + 1 + n < T by omega, show T + 1 + n ≠ T by omega, ↓reduceIte]
    ring

/-- Bilbiie, Ch 5, eq. (6), p. 10, part (i) of the proposition: let `x > 0` with `x < 1` and
`βx < 1` (`β > 0`) be the stable root of (3), `Θ = x + (βx)⁻¹`. For every bounded solution of
`b_{t+2} - Θb_{t+1} + β⁻¹b_t = g(δy_{t+1} - y_t)` with `b_0 = 0` and the unit impulse `y` at
`T`, consumption `c_t = y_t + β⁻¹b_t - b_{t+1}` (eq. (2)) equals the printed iMPC (6). -/
theorem eq_5_6 {g δ x β : ℝ} (hβ : 0 < β) (hx0 : 0 < x) (hx1 : x < 1) (ha1 : β * x < 1)
    {T : ℕ} {b : ℕ → ℝ} (hb0 : b 0 = 0) (hbb : ∃ M, ∀ t, |b t| ≤ M)
    (hb : ∀ t, b (t + 2) - (x + (β * x)⁻¹) * b (t + 1) + β⁻¹ * b t =
      g * (δ * (if t + 1 = T then 1 else 0) - (if t = T then 1 else 0))) (t : ℕ) :
    (if t = T then 1 else 0) + β⁻¹ * b t - b (t + 1) = impc g δ x β T t := by
  have ha0 : 0 < β * x := mul_pos hβ hx0
  have hq1 : β * x ^ 2 < 1 := by nlinarith
  have hq : 1 - β * x ^ 2 ≠ 0 := by linarith
  have hμ : 1 < |(β * x)⁻¹| := by
    rw [abs_of_pos (inv_pos.mpr ha0)]; exact one_lt_inv_iff₀.mpr ⟨ha0, ha1⟩
  -- the quasi-difference `b_{t+1} - x b_t` is the forward term
  have hw : (fun t => b (t + 1) - x * b t) = imW g δ x β T := by
    apply im_unique hμ (f := fun t => g * (δ * (if t + 1 = T then 1 else 0) -
      (if t = T then 1 else 0)))
    · intro t
      have e := hb t
      have hxβ : (β * x)⁻¹ * x = β⁻¹ := by field_simp
      linear_combination e + b t * hxβ
    · exact im_w_rec hβ.ne' hx0.ne' T
    · obtain ⟨M, hM⟩ := hbb
      exact ⟨M + |x| * M, fun t => (abs_sub _ _).trans (by
        rw [abs_mul]; exact add_le_add (hM _) (mul_le_mul_of_nonneg_left (hM t) (abs_nonneg x)))⟩
    · exact ⟨_, im_w_bounded ha0.le ha1.le T⟩
  have hrec : ∀ t, b (t + 1) = x * b t + imW g δ x β T t := fun t => by
    rw [← hw]; ring
  have hbefore := im_b_before hq hb0 hrec
  rcases lt_trichotomy t T with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, T = t + 1 + m := ⟨T - t - 1, by omega⟩
    have e1 : t + 1 + m - t + 1 = m + 2 := by omega
    have e3 : t + 1 + m - t = m + 1 := by omega
    rw [hrec t, hbefore t (by omega), e1]
    simp only [impc, imW, h, ↓reduceIte, show t ≠ t + 1 + m by omega, e3]
    field_simp
    ring
  · subst h
    rw [hrec t, hbefore t le_rfl]
    simp only [impc, imW, lt_irrefl, ↓reduceIte, Nat.sub_self, zero_add, pow_one]
    field_simp
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, t = T + 1 + m := ⟨t - T - 1, by omega⟩
    have e3 : T + 1 + m - T = m + 1 := by omega
    rw [im_b_after hrec m, show T + 1 + m + 1 = T + 1 + (m + 1) by omega, im_b_after hrec (m + 1),
      hbefore T le_rfl]
    simp only [impc, show ¬ T + 1 + m < T by omega, show T + 1 + m ≠ T by omega, ↓reduceIte,
      e3, Nat.sub_self, zero_add, pow_one]
    field_simp
    ring

/-- Bilbiie, Ch 5, p. 10: existence for (6): the recursion `b_0 = 0`, `b_{t+1} = xb_t + w_t` is a
bounded solution of `b_{t+2} - Θb_{t+1} + β⁻¹b_t = g(δy_{t+1} - y_t)` (`Θ = x + (βx)⁻¹`). -/
theorem im_exists {g δ x β : ℝ} (hβ : 0 < β) (hx0 : 0 < x) (hx1 : x < 1) (ha1 : β * x < 1)
    (T : ℕ) : imPath g δ x β T 0 = 0 ∧ (∃ M, ∀ t, |imPath g δ x β T t| ≤ M) ∧
      ∀ t, imPath g δ x β T (t + 2) - (x + (β * x)⁻¹) * imPath g δ x β T (t + 1) +
        β⁻¹ * imPath g δ x β T t =
          g * (δ * (if t + 1 = T then 1 else 0) - (if t = T then 1 else 0)) := by
  have ha0 : 0 < β * x := mul_pos hβ hx0
  set W := |g| * |β * x - δ| + |g| * |β * x|
  have hW : 0 ≤ W := by positivity
  refine ⟨rfl, ⟨W / (1 - x), fun t => ?_⟩, fun t => ?_⟩
  · have hx' : 0 < 1 - x := by linarith
    induction t with
    | zero => simp only [imPath, abs_zero]; positivity
    | succ n ih =>
      simp only [imPath]
      have hq : (1 - x) * (W / (1 - x)) = W := by field_simp
      calc |x * imPath g δ x β T n + imW g δ x β T n|
          ≤ |x * imPath g δ x β T n| + |imW g δ x β T n| := abs_add_le _ _
        _ ≤ x * (W / (1 - x)) + W := by
            rw [abs_mul, abs_of_pos hx0]
            exact add_le_add (mul_le_mul_of_nonneg_left ih hx0.le)
              (im_w_bounded ha0.le ha1.le T n)
        _ = W / (1 - x) := by linarith
  · have h2 : imPath g δ x β T (t + 2) = x * imPath g δ x β T (t + 1) + imW g δ x β T (t + 1) :=
      rfl
    have h1 : imPath g δ x β T (t + 1) = x * imPath g δ x β T t + imW g δ x β T t := rfl
    rw [h2, im_w_rec hβ.ne' hx0.ne', h1]
    have hxβ : (β * x)⁻¹ * x = β⁻¹ := by field_simp
    linear_combination (-imPath g δ x β T t) * hxβ

/-- Bilbiie, Ch 5, eq. (6), p. 10, in the THANK parameters: under condition (1) (with
`0 < s < 1`, `0 < λ < 1`, `β > 0`), for every bounded perfect-foresight solution of (3) with
`b_0 = 0` and the iMPC forcing `(1-λχ)/s(δdŷ_{t+1} - dŷ_t)` for a unit impulse at `T`,
`dc_t/dŷ_T` is the printed (6) with `x = x_b`. -/
theorem eq_5_6_thank {s lam β χ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam) (hl1 : lam < 1)
    (hβ : 0 < β) (h1 : 1 - β < (1 - s) / lam) {T : ℕ} {b : ℕ → ℝ} (hb0 : b 0 = 0)
    (hbb : ∃ M, ∀ t, |b t| ≤ M)
    (hb : ∀ t, b (t + 2) - theta s lam β * b (t + 1) + β⁻¹ * b t =
      (1 - lam * χ) / s * (delta s lam χ * (if t + 1 = T then 1 else 0) -
        (if t = T then 1 else 0))) (t : ℕ) :
    (if t = T then 1 else 0) + β⁻¹ * b t - b (t + 1) =
      impc ((1 - lam * χ) / s) (delta s lam χ) (xb s lam β) β T t := by
  obtain ⟨hx0, hx1⟩ := (dd_xb_stable_iff hs0 hs1 hl hl1 hβ).mpr h1
  have ha1 := (dd_beta_xb_lt_one hs0 hs1 hl hl1 hβ h1).2
  have hΘ : theta s lam β = xb s lam β + (β * xb s lam β)⁻¹ := by
    rw [← dd_xbBig_eq hs0 hl hl1.le hβ, (dd_xb_roots hs0 hl hl1.le hβ).1]
  rw [hΘ] at hb
  exact eq_5_6 hβ hx0 hx1 ha1 hb0 hbb hb t

/-- Bilbiie, Ch 5, p. 11, part (ii) of the proposition, `t < T`: under condition (1) the iMPC
`dc_t/dŷ_T` is strictly increasing in the cyclicality of inequality `χ` (on `λχ < 1`). -/
theorem im_chi_before {s lam β : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam) (hl1 : lam < 1)
    (hβ : 0 < β) (h1 : 1 - β < (1 - s) / lam) {T t : ℕ} (htT : t < T) :
    StrictMonoOn (fun χ => impc ((1 - lam * χ) / s) (delta s lam χ) (xb s lam β) β T t)
      {χ | lam * χ < 1} := by
  obtain ⟨hx0, hx1⟩ := (dd_xb_stable_iff hs0 hs1 hl hl1 hβ).mpr h1
  obtain ⟨ha0, ha1⟩ := dd_beta_xb_lt_one hs0 hs1 hl hl1 hβ h1
  have hv := dd_v_pos hs0 hs1 hl hl1 hβ h1
  set x := xb s lam β
  have hq1 : β * x ^ 2 < 1 := by nlinarith
  set K := (β * x) ^ (T - t) * (1 - x + x * (1 - β * x) * (β * x ^ 2) ^ t) / (1 - β * x ^ 2)
  have hK : 0 < K := by
    apply div_pos _ (by linarith)
    apply mul_pos (pow_pos ha0 _)
    have : 0 ≤ x * (1 - β * x) * (β * x ^ 2) ^ t :=
      mul_nonneg (mul_nonneg hx0.le (by linarith)) (pow_nonneg (by positivity) _)
    linarith
  have key : ∀ χ, lam * χ < 1 → impc ((1 - lam * χ) / s) (delta s lam χ) x β T t =
      (1 - lam * χ + (χ - 1) * (1 - s) - β * x * (1 - lam * χ)) / s * K := by
    intro χ hχ
    have hc : 1 - lam * χ ≠ 0 := by linarith
    simp only [impc, htT, ↓reduceIte, K]
    unfold delta
    field_simp
  intro χ1 h1' χ2 h2' h12
  simp only
  rw [key χ1 h1', key χ2 h2']
  apply mul_lt_mul_of_pos_right _ hK
  apply div_lt_div_of_pos_right _ hs0
  nlinarith

/-- Bilbiie, Ch 5, p. 11, part (ii) of the proposition, `t > T`: under condition (1) the iMPC
`dc_t/dŷ_T` is strictly decreasing in `χ` (on `λχ < 1`), with no compensation needed. -/
theorem im_chi_after {s lam β : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam) (hl1 : lam < 1)
    (hβ : 0 < β) (h1 : 1 - β < (1 - s) / lam) {T t : ℕ} (htT : T < t) :
    StrictAntiOn (fun χ => impc ((1 - lam * χ) / s) (delta s lam χ) (xb s lam β) β T t)
      {χ | lam * χ < 1} := by
  obtain ⟨hx0, hx1⟩ := (dd_xb_stable_iff hs0 hs1 hl hl1 hβ).mpr h1
  obtain ⟨ha0, ha1⟩ := dd_beta_xb_lt_one hs0 hs1 hl hl1 hβ h1
  have hv := dd_v_pos hs0 hs1 hl hl1 hβ h1
  set x := xb s lam β
  have hq0 : 0 < β * x ^ 2 := by positivity
  have hq1 : β * x ^ 2 < 1 := by nlinarith
  set Q := (β * x ^ 2) ^ T
  have hQ0 : 0 ≤ Q := pow_nonneg hq0.le _
  have hQ1 : Q ≤ 1 := pow_le_one₀ hq0.le hq1.le
  set K := (1 - β * x) / (1 - β * x ^ 2) * x ^ (t - T)
  have hK : 0 < K := mul_pos (div_pos (by linarith) (by linarith)) (pow_pos hx0 _)
  have key : ∀ χ, lam * χ < 1 → impc ((1 - lam * χ) / s) (delta s lam χ) x β T t =
      K * (((1 - lam * χ) - x * (1 - lam * χ + (χ - 1) * (1 - s)) +
        x * Q * ((1 - lam * χ + (χ - 1) * (1 - s)) - β * x * (1 - lam * χ))) / s) := by
    intro χ hχ
    have hc : 1 - lam * χ ≠ 0 := by linarith
    simp only [impc, show ¬ t < T by omega, show t ≠ T by omega, ↓reduceIte, K, Q]
    unfold delta
    field_simp
  -- the slope in `χ` is at most `-λ(1 - βx²) < 0`
  have hslope : -lam - x * (1 - s - lam) + x * Q * (1 - s - lam + β * x * lam) < 0 := by
    have e : -lam - x * (1 - s - lam) + x * Q * (1 - s - lam + β * x * lam) =
        -lam + x * (1 - Q) * (lam - (1 - s)) + β * x ^ 2 * Q * lam := by ring
    have h2 : x * (1 - Q) * (lam - (1 - s)) ≤ x * (1 - Q) * (lam * (β * x)) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hx0.le (by linarith))
    have h3 : x * (1 - Q) * (lam * (β * x)) = lam * (β * x ^ 2) * (1 - Q) := by ring
    nlinarith
  intro χ1 h1' χ2 h2' h12
  simp only
  rw [key χ1 h1', key χ2 h2']
  apply mul_lt_mul_of_pos_left _ hK
  apply div_lt_div_of_pos_right _ hs0
  nlinarith

/-- Bilbiie, Ch 5, p. 10: at `β = s = 1/2`, `λ = 2/5` (condition (1) holds: `(1-s)/λ = 5/4`),
`Θ = 9/2` and the stable root is `x_b = 1/2`. -/
theorem im_example_xb :
    theta (1 / 2) (2 / 5) (1 / 2) = 9 / 2 ∧ xb (1 / 2) (2 / 5) (1 / 2) = 1 / 2 := by
  have ht : theta (1 / 2) (2 / 5) (1 / 2) = 9 / 2 := by unfold theta; norm_num
  refine ⟨ht, ?_⟩
  unfold xb
  rw [ht, show (9 / 2 : ℝ) ^ 2 - 4 * (1 / 2)⁻¹ = (7 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Bilbiie, Ch 5, p. 11, part (ii) at `t = T > 0` (counterexample): without the unspecified
compensation the claim "decreasing with `χ` when `t ≥ T > 0`" fails at `t = T`. At
`β = s = 1/2`, `λ = 2/5` (`x_b = 1/2`, condition (1) holds) and `T = 1`, `dc_1/dŷ_1` is `29/80`
at `χ = 1` and `31/80` at `χ = 3/2`. -/
theorem im_chi_at_false :
    1 - (1 / 2 : ℝ) < (1 - 1 / 2) / (2 / 5) ∧
      impc ((1 - 2 / 5 * 1) / (1 / 2)) (delta (1 / 2) (2 / 5) 1) (xb (1 / 2) (2 / 5) (1 / 2))
        (1 / 2) 1 1 = 29 / 80 ∧
      impc ((1 - 2 / 5 * (3 / 2)) / (1 / 2)) (delta (1 / 2) (2 / 5) (3 / 2))
        (xb (1 / 2) (2 / 5) (1 / 2)) (1 / 2) 1 1 = 31 / 80 := by
  rw [im_example_xb.2]
  refine ⟨by norm_num, ?_, ?_⟩ <;>
  · simp only [impc, lt_irrefl, ↓reduceIte]
    unfold delta
    norm_num

/-- Bilbiie, Ch 5, p. 11: with acyclical inequality `χ = 1` (so `δ = 1`, `g = (1-λ)/s`) and a
shock at `T = 0`, (6) gives `dc_0/dŷ_0 = 1 - gβx` and `dc_t/dŷ_0 = g(1-βx)x^t` for `t ≥ 1`
(when `1 - βx² ≠ 0`). -/
theorem im_chi_one {s lam x β : ℝ} (hq : 1 - β * x ^ 2 ≠ 0) :
    delta s lam 1 = 1 ∧
      impc ((1 - lam * 1) / s) (delta s lam 1) x β 0 0 = 1 - (1 - lam) / s * (β * x) ∧
      ∀ t, 1 ≤ t → impc ((1 - lam * 1) / s) (delta s lam 1) x β 0 t =
        (1 - lam) / s * (1 - β * x) * x ^ t := by
  have hd : delta s lam 1 = 1 := by simp [delta]
  refine ⟨hd, ?_, fun t ht => ?_⟩
  · simp only [impc, lt_irrefl, ↓reduceIte, hd, pow_zero, sub_self, mul_zero, zero_div,
      sub_zero, mul_one]
  · simp only [impc, Nat.not_lt_zero, show t ≠ 0 by omega, ↓reduceIte, hd, pow_zero,
      Nat.sub_zero, mul_one]
    field_simp
    ring

/-- Bilbiie, Ch 5, p. 11 (printed error): the printed `χ = 1`, `t = 0` iMPC
`1 - g + g(1-βx)(1-x)/(1-βx²)` differs from the value of (6), `1 - gβx`, by
`-g(1-βx)²x/(1-βx²)`, so it is wrong whenever `g ≠ 0`, `x ≠ 0` and `βx ≠ 1`. -/
theorem im_chi_one_printed_ne {g x β : ℝ} (hq : 1 - β * x ^ 2 ≠ 0) (hg : g ≠ 0) (hx : x ≠ 0)
    (ha : β * x ≠ 1) :
    (1 - g + g * (1 - β * x) * (1 - x) / (1 - β * x ^ 2)) - (1 - g * (β * x)) =
        -(g * (1 - β * x) ^ 2 * x / (1 - β * x ^ 2)) ∧
      1 - g + g * (1 - β * x) * (1 - x) / (1 - β * x ^ 2) ≠ 1 - g * (β * x) := by
  have e : (1 - g + g * (1 - β * x) * (1 - x) / (1 - β * x ^ 2)) - (1 - g * (β * x)) =
      -(g * (1 - β * x) ^ 2 * x / (1 - β * x ^ 2)) := by
    field_simp
    ring
  refine ⟨e, fun h => ?_⟩
  rw [h, sub_self, eq_comm, neg_eq_zero] at e
  have ha' : 1 - β * x ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hg (pow_ne_zero 2 ha')) hx) hq e

/-- Bilbiie, Ch 5, p. 11 (printed error, instance): at `β = s = 1/2`, `λ = 2/5` (`x_b = 1/2`),
the printed `χ = 1`, `t = 0` iMPC is `11/35`, while (6) gives `7/10`. -/
theorem im_chi_one_printed_example :
    1 - (1 - 2 / 5) / (1 / 2) + (1 - 2 / 5) / (1 / 2) * (1 - 1 / 2 * xb (1 / 2) (2 / 5) (1 / 2)) *
        (1 - xb (1 / 2) (2 / 5) (1 / 2)) / (1 - 1 / 2 * xb (1 / 2) (2 / 5) (1 / 2) ^ 2) =
        (11 / 35 : ℝ) ∧
      impc ((1 - 2 / 5 * 1) / (1 / 2)) (delta (1 / 2) (2 / 5) 1) (xb (1 / 2) (2 / 5) (1 / 2))
        (1 / 2) 0 0 = 7 / 10 := by
  rw [im_example_xb.2]
  constructor
  · norm_num
  · simp only [impc, lt_irrefl, ↓reduceIte]
    unfold delta
    norm_num

/-- Bilbiie, Ch 5, p. 12: TANK iMPCs. Savers smooth consumption (`c^S_{t+1} = c^S_t` at
`R = β⁻¹`) subject to `∑ βᵗc^S_t = ∑ βᵗŷ^S_t`, with saver income `(1-λχ)/(1-λ)` at `T` only;
hand-to-mouth consume `χŷ_t`. Then `dc_T/dŷ_T = λχ + (1-λχ)(1-β)β^T` and
`dc_t/dŷ_T = (1-λχ)(1-β)β^T` for `t ≠ T` (for `0 ≤ β < 1`, `λ ≠ 1`). -/
theorem im_tank {β lam χ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hl1 : lam ≠ 1) {T : ℕ} {cS : ℕ → ℝ}
    (heu : ∀ t, cS (t + 1) = cS t)
    (hbud : ∑' t : ℕ, β ^ t * cS t =
      ∑' t : ℕ, β ^ t * (if t = T then (1 - lam * χ) / (1 - lam) else 0)) (t : ℕ) :
    cS t = (1 - β) * β ^ T * ((1 - lam * χ) / (1 - lam)) ∧
      lam * (χ * (if t = T then 1 else 0)) + (1 - lam) * cS t =
        if t = T then lam * χ + (1 - lam * χ) * (1 - β) * β ^ T
        else (1 - lam * χ) * (1 - β) * β ^ T := by
  have hc : ∀ t, cS t = cS 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih => rw [heu n, ih]
  have hL : ∑' t : ℕ, β ^ t * cS t = cS 0 / (1 - β) := by
    simp only [hc]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, div_eq_inv_mul]
  have hR : ∑' t : ℕ, β ^ t * (if t = T then (1 - lam * χ) / (1 - lam) else 0) =
      β ^ T * ((1 - lam * χ) / (1 - lam)) := by
    rw [tsum_eq_single T (fun b hb => by simp [hb])]
    simp
  rw [hL, hR, div_eq_iff (by linarith)] at hbud
  have hC : cS t = (1 - β) * β ^ T * ((1 - lam * χ) / (1 - lam)) := by
    rw [hc t, hbud]; ring
  refine ⟨hC, ?_⟩
  have hl : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hl1)
  rw [hC]
  split_ifs
  · field_simp
  · field_simp
    ring

end Bilbiie.Liquidity

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Virtuous policies in HANK: the debt quantity rule

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 5, "Virtuous Policies in HANK: Debt Quantity
Rule", pp. 13–14. Taxes are lump sum, paid equally by both types and set residually from the
government budget `τ_t = β⁻¹b_t - b_{t+1}` (Ricardian fiscal policy); the nominal interest rate
is pegged and the government fixes the nominal quantity of debt, so that the real debt falls
when the price level rises.

The book states the aggregate Euler equation with debt and the determinacy claim without
derivation. Here both are derived. With the H income `χc_t` (and S income `(1-λχ)/(1-λ)c_t`),
the uniform tax and the log-linear bond flows of p. 7, the self-insurance Euler equation
aggregates to
`c_t = δE_tc_{t+1} - σ(1-λ)/(1-λχ) r_t + β⁻¹(1-λ-s)/(1-λχ) b_t
+ [λ + β⁻¹(1-λ-s)²/λ]/(1-λχ) b_{t+1} + (1-λ-s)/(1-λχ) E_t b_{t+2}`;
the printed equation is this one for gross-of-interest debt `b̂_t = β⁻¹b_t`.

For the price level we read the rule as `b_{t+1} = -νp_t`, `ν > 0` (real debt is the fixed
nominal debt deflated by the price level; `ν` is the debt-to-output ratio at which the rule is
linearised, a modelling choice the book leaves implicit), with the peg `i_t = 0`, so
`r_t = -(E_tp_{t+1} - p_t)`, and the static Phillips curve `p_t - p_{t-1} = κc_t`. Indexing is
that of the Ch 4 `PriceLevel` module: `p 0` is the given `p_{-1}`, the date-`t` price level is
`p (t+1)`, and `b t = -ν p t`.

## Main results

* `dr_agg_euler` (p. 13, derived): the aggregate Euler equation with debt.
* `dr_printed_rescaled`, `dr_printed_ne` (p. 13): the printed equation holds for `b̂ = β⁻¹b`;
  in the p. 7 notation its `b_t` coefficient lacks `β⁻¹` (whenever `λ + s ≠ 1`, `β ≠ 1`).
* `dr_price_eq` (p. 13): the second-order equation
  `A₂E_tp_{t+1} - A₁p_t + A₀p_{t-1} = 0`, `A₂ = v₀ - κνk₃`, `A₁ = 1 + v₀ + κνk₂`,
  `A₀ = 1 - κνk₁`, `v₀ = δ + κσ(1-λ)/(1-λχ)` (the Ch 4 `v0`).
* `dr_coef_sum`, `dr_char_one` (p. 14): `k₁ + k₂ + k₃ = (1-s)/((1-λχ)β)·(β - 1 + (1-s)/λ)`, so
  the characteristic polynomial at one is `-κν` times this over `A₂`: negative exactly under
  condition (1).
* `dr_saddle_iff` (p. 14, derived): with `A₂ > 0`, `A₀ > 0`, the roots are `0 < μ₁ < 1 < μ₂`
  iff condition (1); `dr_determinate`: then the price level has exactly one bounded solution
  from every initial price level (the Ch 4 `pl_determinate`).
* `dr_indeterminate`: two distinct roots in `(-1, 1)` give two bounded solutions (what a
  failure of the saddle configuration can lead to).
* `dr_nu_zero`: without the debt rule (`ν = 0`) one is a characteristic root.
* `dr_instance` (p. 14, "even in the case with countercyclical inequality"): at `χ = 3/2 > 1`
  (with `δ = 3/2`, `v₀ = 17/10 > 1`, so a peg alone is indeterminate) the hypotheses hold.

## Departures

* p. 13: the aggregate Euler equation is printed for `b̂ = β⁻¹b`, not the `b` of p. 7.
* p. 14: "the condition for determinacy can be shown to be the same as (1)" is derived under
  the explicit reading `b_{t+1} = -νp_t` and the sign conditions `A₂ > 0`, `A₀ > 0` (which hold
  for small `ν` whenever `v₀ > 0`); without them the root count can change.
-/

namespace Bilbiie.Liquidity

open Cochrane.KeynesianStickyPrices Bilbiie.THANK Bilbiie.TANK

/-- Bilbiie, Ch 5, p. 13: the coefficient on `b_t` in the aggregate Euler equation with debt,
`β⁻¹(1-λ-s)/(1-λχ)`. -/
noncomputable def drK1 (s lam β χ : ℝ) : ℝ := β⁻¹ * (1 - lam - s) / (1 - lam * χ)

/-- Bilbiie, Ch 5, p. 13: the coefficient on `b_{t+1}`, `[λ + β⁻¹(1-λ-s)²/λ]/(1-λχ)`. -/
noncomputable def drK2 (s lam β χ : ℝ) : ℝ :=
  (lam + β⁻¹ * ((1 - lam - s) ^ 2 / lam)) / (1 - lam * χ)

/-- Bilbiie, Ch 5, p. 13: the coefficient on `E_t b_{t+2}`, `(1-λ-s)/(1-λχ)`. -/
noncomputable def drK3 (s lam χ : ℝ) : ℝ := (1 - lam - s) / (1 - lam * χ)

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 5, p. 13 (derived): with uniform lump-sum taxes `τ_t = β⁻¹b_t - b_{t+1}`, the
budgets `c^H_t = χc_t - τ_t + β⁻¹(1-s)/λ b_t`,
`c^S_t = (1-λχ)/(1-λ)c_t - τ_t + β⁻¹s/(1-λ) b_t - b_{t+1}/(1-λ)` and the self-insurance Euler
equation give the aggregate Euler equation
`c_t = δE_tc_{t+1} - σ(1-λ)/(1-λχ)r_t + k₁b_t + k₂b_{t+1} + k₃E_tb_{t+2}`
(`λ ∉ {0, 1}`, `λχ ≠ 1`). -/
theorem dr_agg_euler {s σ lam β χ : ℝ} (hl : lam ≠ 0) (hl1 : 1 - lam ≠ 0)
    (hlc : 1 - lam * χ ≠ 0) {c cH cS b τ r : ℕ → Ω → ℝ}
    (hpre : ∀ t, 𝔼.E t (b (t + 1)) = b (t + 1)) (hτ : ∀ t, τ t = β⁻¹ • b t - b (t + 1))
    (hH : ∀ t, cH t = χ • c t - τ t + (β⁻¹ * ((1 - s) / lam)) • b t)
    (hS : ∀ t, cS t = ((1 - lam * χ) / (1 - lam)) • c t - τ t + (β⁻¹ * (s / (1 - lam))) • b t -
      (1 / (1 - lam)) • b (t + 1))
    (heu : ∀ t, cS t = s • 𝔼.E t (cS (t + 1)) + (1 - s) • 𝔼.E t (cH (t + 1)) - σ • r t)
    (t : ℕ) :
    c t = delta s lam χ • 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t + drK1 s lam β χ • b t +
      drK2 s lam β χ • b (t + 1) + drK3 s lam χ • 𝔼.E t (b (t + 2)) := by
  have e := heu t
  rw [hS t, hS (t + 1), hH (t + 1), hτ t, hτ (t + 1)] at e
  simp only [map_sub, map_add, map_smul, hpre t] at e
  funext ω
  have e1 := congrFun e ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 ⊢
  unfold delta eulerCoef drK1 drK2 drK3
  linear_combination (norm := (field_simp; ring)) ((1 - lam) / (1 - lam * χ)) * e1

/-- Bilbiie, Ch 5, p. 13: the printed aggregate Euler equation is the derived one written for
gross-of-interest debt `b̂_t = β⁻¹b_t`: the debt terms `k₁b_t + k₂b_{t+1} + k₃E_tb_{t+2}` equal
`(1-λ-s)/(1-λχ) b̂_t + [λβ/(1-λχ) + (1-λ-s)/(1-λχ)((1-s)/λ - 1)] b̂_{t+1}
+ (1-λ-s)/(1-λχ) β E_t b̂_{t+2}` (for `β ≠ 0`, `λ ≠ 0`). -/
theorem dr_printed_rescaled {s lam β χ b0 b1 b2 : ℝ} (hβ : β ≠ 0) (hl : lam ≠ 0) :
    drK1 s lam β χ * b0 + drK2 s lam β χ * b1 + drK3 s lam χ * b2 =
      (1 - lam - s) / (1 - lam * χ) * (β⁻¹ * b0) +
        (lam / (1 - lam * χ) * β + (1 - lam - s) / (1 - lam * χ) * ((1 - s) / lam - 1)) *
          (β⁻¹ * b1) + (1 - lam - s) / (1 - lam * χ) * β * (β⁻¹ * b2) := by
  unfold drK1 drK2 drK3
  field_simp
  ring

/-- Bilbiie, Ch 5, p. 13 (printed error): in the notation of p. 7 (`b` net of interest) the
printed coefficient on `b_t`, `(1-λ-s)/(1-λχ)`, differs from the derived `β⁻¹(1-λ-s)/(1-λχ)`
whenever `λ + s ≠ 1`, `β ≠ 1` and `λχ ≠ 1`. -/
theorem dr_printed_ne {s lam β χ : ℝ} (hls : 1 - lam - s ≠ 0) (hβ : β ≠ 1)
    (hlc : 1 - lam * χ ≠ 0) : (1 - lam - s) / (1 - lam * χ) ≠ drK1 s lam β χ := by
  unfold drK1
  intro h
  rw [div_eq_div_iff hlc hlc] at h
  have h2 : (1 - lam - s) * (1 - lam * χ) * (1 - β⁻¹) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact (mul_ne_zero hls hlc) h3
  · apply hβ
    have : β⁻¹ = 1 := by linarith
    rw [inv_eq_one] at this
    exact this

/-- Bilbiie, Ch 5, p. 13: with the static Phillips curve `p_t - p_{t-1} = κc_t`, the peg
(`r_t = -(E_tp_{t+1} - p_t)`) and the debt rule `b_t = -νp_{t-1}`, the aggregate Euler equation
`c_t = δE_tc_{t+1} - a r_t + k₁b_t + k₂b_{t+1} + k₃E_tb_{t+2}` becomes the second-order equation
`(v₀ - κνk₃)E_tp_{t+1} - (1 + v₀ + κνk₂)p_t + (1 - κνk₁)p_{t-1} = 0`, `v₀ = δ + κa`
(indices shifted: `p (t+1)` is the date-`t` price level). -/
theorem dr_price_eq {δ a κ ν k1 k2 k3 : ℝ} {c p b r : ℕ → Ω → ℝ}
    (hadp : ∀ t, 𝔼.E t (p (t + 1)) = p (t + 1))
    (heu : ∀ t, c t = δ • 𝔼.E t (c (t + 1)) - a • r t + k1 • b t + k2 • b (t + 1) +
      k3 • 𝔼.E t (b (t + 2)))
    (hpc : ∀ t, p (t + 1) - p t = κ • c t) (hpeg : ∀ t, r t = -(𝔼.E t (p (t + 2)) - p (t + 1)))
    (hrule : ∀ t, b t = -ν • p t) (t : ℕ) :
    (δ + κ * a - κ * ν * k3) • 𝔼.E t (p (t + 2)) - (1 + (δ + κ * a) + κ * ν * k2) • p (t + 1) +
      (1 - κ * ν * k1) • p t = 0 := by
  have hEc : 𝔼.E t (p (t + 2)) - p (t + 1) = κ • 𝔼.E t (c (t + 1)) := by
    have h := hpc (t + 1)
    rw [← map_smul, ← h, map_sub, hadp t]
  have e := heu t
  rw [hpeg t, hrule t, hrule (t + 1), hrule (t + 2), map_smul] at e
  funext ω
  have e1 := congrFun e ω
  have e2 := congrFun (hpc t) ω
  have e3 := congrFun hEc ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
    Pi.zero_apply] at e1 e2 e3 ⊢
  linear_combination (-κ) * e1 - e2 + δ * e3

/-- Bilbiie, Ch 5, p. 14: `k₁ + k₂ + k₃ = (1-s)/((1-λχ)β)·(β - 1 + (1-s)/λ)` (for `β ≠ 0`,
`λ ≠ 0`, `λχ ≠ 1`): condition (1) appears as the sign of the sum of the debt coefficients. -/
theorem dr_coef_sum {s lam β χ : ℝ} (hβ : β ≠ 0) (hl : lam ≠ 0) (hlc : 1 - lam * χ ≠ 0) :
    drK1 s lam β χ + drK2 s lam β χ + drK3 s lam χ =
      (1 - s) / ((1 - lam * χ) * β) * (β - 1 + (1 - s) / lam) := by
  unfold drK1 drK2 drK3
  field_simp
  ring

/-- Bilbiie, Ch 5, p. 14: the characteristic polynomial `x² - Tx + D` of the normalised price
equation (`T = A₁/A₂`, `D = A₀/A₂`, `A₂ = v₀ - κνk₃`, `A₁ = 1 + v₀ + κνk₂`, `A₀ = 1 - κνk₁`)
satisfies `1 - T + D = -κν(k₁ + k₂ + k₃)/A₂`. -/
theorem dr_char_one {v κ ν k1 k2 k3 : ℝ} (hA2 : v - κ * ν * k3 ≠ 0) :
    1 - (1 + v + κ * ν * k2) / (v - κ * ν * k3) + (1 - κ * ν * k1) / (v - κ * ν * k3) =
      -(κ * ν * (k1 + k2 + k3)) / (v - κ * ν * k3) := by
  field_simp
  ring

/-- Bilbiie, Ch 5, p. 14 (derived): with `A₂ > 0`, `A₀ > 0`, `κν > 0`, `0 < s < 1`, `λ > 0`,
`λχ < 1` and `β > 0`, the price equation has a saddle root configuration `0 < μ₁ < 1 < μ₂` iff
condition (1) `(1-s)/λ > 1-β`, the condition for positive liquidity demand. -/
theorem dr_saddle_iff {s σ lam β χ κ ν : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hlc : lam * χ < 1) (hβ : 0 < β) (hκν : 0 < κ * ν)
    (hA2 : 0 < v0 s σ lam χ κ - κ * ν * drK3 s lam χ) (hA0 : 0 < 1 - κ * ν * drK1 s lam β χ) :
    (∃ μ1 μ2 : ℝ, 0 < μ1 ∧ μ1 < 1 ∧ 1 < μ2 ∧
      μ1 + μ2 = (1 + v0 s σ lam χ κ + κ * ν * drK2 s lam β χ) /
        (v0 s σ lam χ κ - κ * ν * drK3 s lam χ) ∧
      μ1 * μ2 = (1 - κ * ν * drK1 s lam β χ) / (v0 s σ lam χ κ - κ * ν * drK3 s lam χ)) ↔
      1 - β < (1 - s) / lam := by
  have hm : 0 < 1 - lam * χ := by linarith
  have hsum := dr_coef_sum (s := s) hβ.ne' hl.ne' hm.ne'
  have h1 := dr_char_one (v := v0 s σ lam χ κ) (κ := κ) (ν := ν) (k1 := drK1 s lam β χ)
    (k2 := drK2 s lam β χ) (k3 := drK3 s lam χ) hA2.ne'
  have hc : 0 < (1 - s) / ((1 - lam * χ) * β) := div_pos (by linarith) (by positivity)
  constructor
  · rintro ⟨μ1, μ2, h0, h1', h2, hs, hp⟩
    have hP : 1 - (μ1 + μ2) + μ1 * μ2 < 0 := by nlinarith
    rw [hs, hp, h1, hsum] at hP
    rw [div_neg_iff] at hP
    rcases hP with ⟨-, hneg⟩ | ⟨hpos, -⟩
    · linarith
    · have : 0 < (1 - s) / ((1 - lam * χ) * β) * (β - 1 + (1 - s) / lam) := by
        have := neg_pos.mp (by linarith [hpos] : 0 < -(-(κ * ν *
          ((1 - s) / ((1 - lam * χ) * β) * (β - 1 + (1 - s) / lam)))))
        nlinarith
      have := (mul_pos_iff_of_pos_left hc).mp this
      linarith
  · intro hcond
    have hD : 0 < (1 - κ * ν * drK1 s lam β χ) / (v0 s σ lam χ κ - κ * ν * drK3 s lam χ) :=
      div_pos hA0 hA2
    have hneg : 1 - (1 + v0 s σ lam χ κ + κ * ν * drK2 s lam β χ) /
        (v0 s σ lam χ κ - κ * ν * drK3 s lam χ) +
        (1 - κ * ν * drK1 s lam β χ) / (v0 s σ lam χ κ - κ * ν * drK3 s lam χ) < 0 := by
      rw [h1, hsum]
      apply div_neg_of_neg_of_pos _ hA2
      have := mul_pos hc (by linarith : 0 < β - 1 + (1 - s) / lam)
      nlinarith
    exact pl_roots hD hneg

/-- Bilbiie, Ch 5, p. 14 (derived): under the debt quantity rule and a peg, with condition (1)
and `A₂ > 0`, `A₀ > 0`, the price level is determinate: from every bounded initial price level
known at date `0` there is exactly one bounded adapted solution of the normalised price
equation. -/
theorem dr_determinate {s σ lam β χ κ ν : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hlc : lam * χ < 1) (hβ : 0 < β) (hκν : 0 < κ * ν)
    (hA2 : 0 < v0 s σ lam χ κ - κ * ν * drK3 s lam χ) (hA0 : 0 < 1 - κ * ν * drK1 s lam β χ)
    (hcond : 1 - β < (1 - s) / lam) {p0 : Ω → ℝ} (hp0 : 𝔼.E 0 p0 = p0) {M : ℝ}
    (hM : ∀ ω, |p0 ω| ≤ M) :
    ∃! p : ℕ → Ω → ℝ, BoundedProc p ∧ (∀ t, 𝔼.E t (p (t + 1)) = p (t + 1)) ∧ p 0 = p0 ∧
      ∀ t, 𝔼.E t (p (t + 2)) - ((1 + v0 s σ lam χ κ + κ * ν * drK2 s lam β χ) /
        (v0 s σ lam χ κ - κ * ν * drK3 s lam χ)) • p (t + 1) +
        ((1 - κ * ν * drK1 s lam β χ) / (v0 s σ lam χ κ - κ * ν * drK3 s lam χ)) • p t = 0 := by
  obtain ⟨μ1, μ2, h0, h1, h2, hs, hp⟩ :=
    (dr_saddle_iff hs0 hs1 hl hlc hβ hκν hA2 hA0).mpr hcond
  have hD : 0 < (1 - κ * ν * drK1 s lam β χ) / (v0 s σ lam χ κ - κ * ν * drK3 s lam χ) :=
    div_pos hA0 hA2
  have hneg : 1 - (1 + v0 s σ lam χ κ + κ * ν * drK2 s lam β χ) /
      (v0 s σ lam χ κ - κ * ν * drK3 s lam χ) +
      (1 - κ * ν * drK1 s lam β χ) / (v0 s σ lam χ κ - κ * ν * drK3 s lam χ) < 0 := by
    rw [← hs, ← hp]; nlinarith
  exact pl_determinate 𝔼 hD hneg hp0 hM

/-- Bilbiie, Ch 5, p. 14: dividing the price equation by `A₂ ≠ 0` gives the normalised form
`E_tp_{t+1} - (A₁/A₂)p_t + (A₀/A₂)p_{t-1} = 0` used in `dr_determinate`. -/
theorem dr_price_eq_div {A2 A1 A0 : ℝ} (hA2 : A2 ≠ 0) {p : ℕ → Ω → ℝ} {t : ℕ}
    (h : A2 • 𝔼.E t (p (t + 2)) - A1 • p (t + 1) + A0 • p t = 0) :
    𝔼.E t (p (t + 2)) - (A1 / A2) • p (t + 1) + (A0 / A2) • p t = 0 := by
  funext ω
  have e := congrFun h ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e ⊢
  field_simp
  linear_combination e

/-- Bilbiie, Ch 5, p. 14: if the characteristic polynomial `x² - Tx + D` has two distinct real
roots in `(-1, 1)`, the price equation is indeterminate: `p ≡ 0` and `p_t = μ₂ᵗ - μ₁ᵗ` are two
bounded adapted solutions from the same initial price level. -/
theorem dr_indeterminate [Nonempty Ω] {T D μ1 μ2 : ℝ} (hs : μ1 + μ2 = T) (hp : μ1 * μ2 = D)
    (hne : μ1 ≠ μ2) (h1 : |μ1| < 1) (h2 : |μ2| < 1) :
    ∃ p q : ℕ → Ω → ℝ, p ≠ q ∧ p 0 = q 0 ∧ BoundedProc p ∧ BoundedProc q ∧
      (∀ t, 𝔼.E t (q (t + 1)) = q (t + 1)) ∧
      (∀ t, 𝔼.E t (p (t + 2)) - T • p (t + 1) + D • p t = 0) ∧
      ∀ t, 𝔼.E t (q (t + 2)) - T • q (t + 1) + D • q t = 0 := by
  refine ⟨0, fun t _ => μ2 ^ t - μ1 ^ t, ?_, by funext ω; simp, ⟨0, fun _ _ => by simp⟩,
    ⟨2, fun t _ => ?_⟩, fun t => by rw [𝔼.const], fun t => by simp, fun t => ?_⟩
  · intro h
    obtain ⟨ω⟩ := ‹Nonempty Ω›
    have := congrFun (congrFun h 1) ω
    simp only [Pi.zero_apply, pow_one] at this
    exact hne (by linarith)
  · have a1 : |μ2 ^ t| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h2.le
    have a2 : |μ1 ^ t| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h1.le
    calc |μ2 ^ t - μ1 ^ t| ≤ |μ2 ^ t| + |μ1 ^ t| := abs_sub _ _
      _ ≤ 2 := by linarith
  · rw [𝔼.const]
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hs, ← hp]
    ring

/-- Bilbiie, Ch 5, p. 14: without the debt rule (`ν = 0`) the pegged economy has a unit root,
`1 - T + D = 0`: the debt rule is what removes it. -/
theorem dr_nu_zero {v k1 k2 k3 κ : ℝ} (hv : v ≠ 0) :
    1 - (1 + v + κ * 0 * k2) / (v - κ * 0 * k3) + (1 - κ * 0 * k1) / (v - κ * 0 * k3) = 0 := by
  simp only [mul_zero, zero_mul, add_zero, sub_zero]
  field_simp
  ring

/-- Bilbiie, Ch 5, p. 14 ("even in the case with countercyclical inequality"): at `s = 3/4`,
`λ = 1/2`, `χ = 3/2`, `σ = 1`, `β = 99/100`, `κ = ν = 1/10`, inequality is countercyclical
(`δ = 3/2 > 1`, `v₀ = 17/10 > 1`, so a peg alone is indeterminate by the Ch 4 `dt_peg_iff`),
condition (1) holds, and `A₂ > 0`, `A₀ > 0`: the debt rule delivers determinacy
(`dr_determinate`). -/
theorem dr_instance :
    delta (3 / 4) (1 / 2) (3 / 2) = 3 / 2 ∧ v0 (3 / 4) 1 (1 / 2) (3 / 2) (1 / 10) = 17 / 10 ∧
      (1 : ℝ) / 2 * (3 / 2) < 1 ∧ 1 - (99 / 100 : ℝ) < (1 - 3 / 4) / (1 / 2) ∧
      0 < v0 (3 / 4) 1 (1 / 2) (3 / 2) (1 / 10) - 1 / 10 * (1 / 10) * drK3 (3 / 4) (1 / 2) (3 / 2) ∧
      0 < 1 - 1 / 10 * (1 / 10) * drK1 (3 / 4) (1 / 2) (99 / 100) (3 / 2) := by
  unfold v0 delta eulerCoef drK1 drK3
  norm_num

end Bilbiie.Liquidity

set_option linter.style.longLine false
#print axioms Bilbiie.Liquidity.bdCoef
#print axioms Bilbiie.Liquidity.yHShare
#print axioms Bilbiie.Liquidity.bdInvCH
#print axioms Bilbiie.Liquidity.bondDemand
#print axioms Bilbiie.Liquidity.bondBar
#print axioms Bilbiie.Liquidity.bd_bond_flows
#print axioms Bilbiie.Liquidity.bd_budgets
#print axioms Bilbiie.Liquidity.bd_ss_budgets
#print axioms Bilbiie.Liquidity.bd_resource
#print axioms Bilbiie.Liquidity.bd_euler_log
#print axioms Bilbiie.Liquidity.bd_euler_subst
#print axioms Bilbiie.Liquidity.bd_euler_middle
#print axioms Bilbiie.Liquidity.bd_euler_middle_printed_ne
#print axioms Bilbiie.Liquidity.bd_euler_rearranged
#print axioms Bilbiie.Liquidity.bd_yH_share
#print axioms Bilbiie.Liquidity.bd_closed_form
#print axioms Bilbiie.Liquidity.bd_bar_eq
#print axioms Bilbiie.Liquidity.bd_tendsto
#print axioms Bilbiie.Liquidity.bd_denom_pos_iff
#print axioms Bilbiie.Liquidity.eq_5_1
#print axioms Bilbiie.Liquidity.bd_bar_zero
#print axioms Bilbiie.Liquidity.bd_bar_pos_iff_gamma
#print axioms Bilbiie.Liquidity.bd_series
#print axioms Bilbiie.Liquidity.bd_cond1_iff_series
#print axioms Bilbiie.Liquidity.bd_inv_eq
#print axioms Bilbiie.Liquidity.bd_convexOn_inv_affine
#print axioms Bilbiie.Liquidity.bd_invCH_strictMonoOn
#print axioms Bilbiie.Liquidity.bd_strictMonoOn
#print axioms Bilbiie.Liquidity.bd_convexOn
#print axioms Bilbiie.Liquidity.bd_fig1_instance
#print axioms Bilbiie.Liquidity.theta
#print axioms Bilbiie.Liquidity.xb
#print axioms Bilbiie.Liquidity.xbBig
#print axioms Bilbiie.Liquidity.eq_5_2
#print axioms Bilbiie.Liquidity.dd_euler_subst
#print axioms Bilbiie.Liquidity.eq_5_3
#print axioms Bilbiie.Liquidity.dd_theta_alt
#print axioms Bilbiie.Liquidity.dd_theta_sub
#print axioms Bilbiie.Liquidity.dd_forcing
#print axioms Bilbiie.Liquidity.dd_disc_nonneg
#print axioms Bilbiie.Liquidity.dd_xb_roots
#print axioms Bilbiie.Liquidity.dd_xb_root
#print axioms Bilbiie.Liquidity.dd_xb_pos
#print axioms Bilbiie.Liquidity.dd_xbBig_eq
#print axioms Bilbiie.Liquidity.dd_xb_stable_iff
#print axioms Bilbiie.Liquidity.dd_xbBig_gt_one
#print axioms Bilbiie.Liquidity.dd_beta_xb_lt_one
#print axioms Bilbiie.Liquidity.dd_v_pos
#print axioms Bilbiie.Liquidity.ddPath
#print axioms Bilbiie.Liquidity.dd_quasi
#print axioms Bilbiie.Liquidity.dd_unique
#print axioms Bilbiie.Liquidity.dd_exists
#print axioms Bilbiie.Liquidity.eq_5_4
#print axioms Bilbiie.Liquidity.eq_5_5
#print axioms Bilbiie.Liquidity.oscImpact
#print axioms Bilbiie.Liquidity.oscLag
#print axioms Bilbiie.Liquidity.oscLead
#print axioms Bilbiie.Liquidity.os_euler
#print axioms Bilbiie.Liquidity.os_liquidity_demand
#print axioms Bilbiie.Liquidity.os_printed_false
#print axioms Bilbiie.Liquidity.os_income_split
#print axioms Bilbiie.Liquidity.os_consumption_fn
#print axioms Bilbiie.Liquidity.os_impc
#print axioms Bilbiie.Liquidity.os_chi_mono
#print axioms Bilbiie.Liquidity.os_impact_le
#print axioms Bilbiie.Liquidity.os_calib_values
#print axioms Bilbiie.Liquidity.os_calib_impossible
#print axioms Bilbiie.Liquidity.os_calib_pair_impossible
#print axioms Bilbiie.Liquidity.os_impc_sum
#print axioms Bilbiie.Liquidity.os_impc_sum_gt_one_iff
#print axioms Bilbiie.Liquidity.impc
#print axioms Bilbiie.Liquidity.imW
#print axioms Bilbiie.Liquidity.imPath
#print axioms Bilbiie.Liquidity.im_w_rec
#print axioms Bilbiie.Liquidity.im_w_bounded
#print axioms Bilbiie.Liquidity.im_unique
#print axioms Bilbiie.Liquidity.im_b_before
#print axioms Bilbiie.Liquidity.im_b_after
#print axioms Bilbiie.Liquidity.eq_5_6
#print axioms Bilbiie.Liquidity.im_exists
#print axioms Bilbiie.Liquidity.eq_5_6_thank
#print axioms Bilbiie.Liquidity.im_chi_before
#print axioms Bilbiie.Liquidity.im_chi_after
#print axioms Bilbiie.Liquidity.im_example_xb
#print axioms Bilbiie.Liquidity.im_chi_at_false
#print axioms Bilbiie.Liquidity.im_chi_one
#print axioms Bilbiie.Liquidity.im_chi_one_printed_ne
#print axioms Bilbiie.Liquidity.im_chi_one_printed_example
#print axioms Bilbiie.Liquidity.im_tank
#print axioms Bilbiie.Liquidity.drK1
#print axioms Bilbiie.Liquidity.drK2
#print axioms Bilbiie.Liquidity.drK3
#print axioms Bilbiie.Liquidity.dr_agg_euler
#print axioms Bilbiie.Liquidity.dr_printed_rescaled
#print axioms Bilbiie.Liquidity.dr_printed_ne
#print axioms Bilbiie.Liquidity.dr_price_eq
#print axioms Bilbiie.Liquidity.dr_coef_sum
#print axioms Bilbiie.Liquidity.dr_char_one
#print axioms Bilbiie.Liquidity.dr_saddle_iff
#print axioms Bilbiie.Liquidity.dr_determinate
#print axioms Bilbiie.Liquidity.dr_price_eq_div
#print axioms Bilbiie.Liquidity.dr_indeterminate
#print axioms Bilbiie.Liquidity.dr_nu_zero
#print axioms Bilbiie.Liquidity.dr_instance
