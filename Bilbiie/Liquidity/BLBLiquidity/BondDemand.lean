/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBTHANK.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Mul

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
