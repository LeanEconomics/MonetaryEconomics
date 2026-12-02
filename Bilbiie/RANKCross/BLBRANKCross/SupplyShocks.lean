/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Supply shocks and the output gap

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 2, "Supply Shocks", pp. 12–13. Output is
`Y_t = A_t L_t`; with logarithmic utility the flexible-price labour supply is a constant `L̄`
(footnote 6), so natural output is `Y*_t = A_t L̄`; with fixed prices and a money rule
`Y_t = M/P`, output does not respond to TFP, hours `L_t = Y_t/A_t` are countercyclical, and the
output gap `Y_t - Y*_t` moves inversely with TFP.

## Main results

* `ss_flex_labour`, `ss_flex_labour_indep`, `ss_flex_labour_exists` (p. 12, footnote 6): with
  `U = ln C - χ N^{1+φ}/(1+φ)`, the flexible-price real wage `A/μ` and `C = A N`, the
  labour-supply condition gives `χ N^{1+φ} = 1/μ`: hours are the same for every TFP level.
* `ss_fixed_price_eqm` (p. 13): under fixed prices and the money rule, `Y = M/P` and
  `L = (M/P)/A`.
* `ss_hours_strictAntiOn` (p. 13): hours rise when TFP falls (countercyclical hours).
* `ss_gap_strictAnti`, `ss_gap_rises_of_negative_shock` (p. 13): the output gap
  `M/P - A L̄` is strictly decreasing in TFP: a negative supply shock opens a positive gap.
* `ss_log_gap`, `ss_log_gap_hasDerivAt` (p. 13): in logs the gap is `ln(M/P) - ln L̄ - ln A`,
  with elasticity `-1` to TFP.
-/

namespace Bilbiie.RANKCross

/-- Bilbiie, Ch 2, p. 12, footnote 6: with log utility in consumption, the flexible-price real
wage `w = A/μ`, `C = A N` and the labour-supply condition `χ N^φ = w/C`, hours satisfy
`χ N^{1+φ} = 1/μ`, independent of TFP `A`. -/
theorem ss_flex_labour {χ μ A N φ w C : ℝ} (hμ : 0 < μ) (hA : 0 < A) (hN : 0 < N)
    (hw : w = A / μ) (hC : C = A * N) (hmrs : χ * N ^ φ = w / C) :
    χ * N ^ (φ + 1) = 1 / μ := by
  rw [Real.rpow_add_one hN.ne', ← mul_assoc, hmrs, hw, hC]
  field_simp

/-- Bilbiie, Ch 2, p. 12, footnote 6: flexible-price hours are the same at any two TFP levels
(`φ > -1`, `χ > 0`): "income and substitution effects cancel out". -/
theorem ss_flex_labour_indep {χ μ φ A₁ A₂ N₁ N₂ : ℝ} (hχ : 0 < χ) (hμ : 0 < μ) (hφ : -1 < φ)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (h₁ : χ * N₁ ^ φ = (A₁ / μ) / (A₁ * N₁)) (h₂ : χ * N₂ ^ φ = (A₂ / μ) / (A₂ * N₂)) :
    N₁ = N₂ := by
  have e₁ := ss_flex_labour hμ hA₁ hN₁ rfl rfl h₁
  have e₂ := ss_flex_labour hμ hA₂ hN₂ rfl rfl h₂
  have hpow : N₁ ^ (φ + 1) = N₂ ^ (φ + 1) := by
    have := e₁.trans e₂.symm
    exact mul_left_cancel₀ hχ.ne' this
  have hz : φ + 1 ≠ 0 := by linarith
  have := congrArg (fun x : ℝ => x ^ (φ + 1)⁻¹) hpow
  rwa [Real.rpow_rpow_inv hN₁.le hz, Real.rpow_rpow_inv hN₂.le hz] at this

/-- Bilbiie, Ch 2, p. 12, footnote 6: the fixed flexible-price labour supply
`L̄ = (1/(χμ))^{1/(1+φ)}` satisfies the labour-supply condition at every TFP level `A > 0`, so
natural output is `Y* = A L̄`. -/
theorem ss_flex_labour_exists {χ μ φ : ℝ} (hχ : 0 < χ) (hμ : 0 < μ) (hφ : -1 < φ) {A : ℝ}
    (hA : 0 < A) :
    χ * ((1 / (χ * μ)) ^ (φ + 1)⁻¹) ^ φ =
      (A / μ) / (A * (1 / (χ * μ)) ^ (φ + 1)⁻¹) := by
  set L := (1 / (χ * μ)) ^ (φ + 1)⁻¹ with hL
  have hpos : 0 < 1 / (χ * μ) := by positivity
  have hLpos : 0 < L := Real.rpow_pos_of_pos hpos _
  have hz : φ + 1 ≠ 0 := by linarith
  have hLp : L ^ (φ + 1) = 1 / (χ * μ) := Real.rpow_inv_rpow hpos.le hz
  rw [Real.rpow_add_one hLpos.ne'] at hLp
  field_simp
  field_simp at hLp
  linear_combination hLp

/-- Bilbiie, Ch 2, p. 13: with fixed prices and the money rule `Y = M/P`, output is `M/P`
whatever TFP, and hours are `L = (M/P)/A`. -/
theorem ss_fixed_price_eqm {A L Y M P : ℝ} (hA : A ≠ 0) (hY : Y = A * L) (hM : Y = M / P) :
    Y = M / P ∧ L = M / P / A := by
  refine ⟨hM, ?_⟩
  rw [← hM, hY]
  field_simp

/-- Bilbiie, Ch 2, p. 13: hours `L = (M/P)/A` are strictly decreasing in TFP: a negative supply
shock makes households work more (countercyclical hours). -/
theorem ss_hours_strictAntiOn {M P : ℝ} (hMP : 0 < M / P) :
    StrictAntiOn (fun A : ℝ => M / P / A) (Set.Ioi 0) := by
  intro a ha b _ hab
  exact div_lt_div_of_pos_left hMP ha hab

/-- Bilbiie, Ch 2, p. 13: the output gap `Y - Y* = M/P - A L̄` is strictly decreasing in TFP
when `L̄ > 0`. -/
theorem ss_gap_strictAnti {M P Lbar : ℝ} (hL : 0 < Lbar) :
    StrictAnti (fun A : ℝ => M / P - A * Lbar) := by
  intro a b hab
  simp only
  nlinarith

/-- Bilbiie, Ch 2, p. 13: a negative supply shock (`A' < A`) leaves output at `M/P`, lowers
natural output and raises the output gap. -/
theorem ss_gap_rises_of_negative_shock {M P Lbar A A' : ℝ} (hL : 0 < Lbar) (hA : A' < A) :
    A' * Lbar < A * Lbar ∧ M / P - A * Lbar < M / P - A' * Lbar :=
  ⟨by nlinarith, ss_gap_strictAnti hL hA⟩

/-- Bilbiie, Ch 2, p. 13: in logs the output gap is `ln Y - ln Y* = ln(M/P) - ln L̄ - ln A`. -/
theorem ss_log_gap {M P Lbar A : ℝ} (hL : 0 < Lbar) (hA : 0 < A) :
    Real.log (M / P) - Real.log (A * Lbar) = Real.log (M / P) - Real.log Lbar - Real.log A := by
  rw [Real.log_mul hA.ne' hL.ne']
  ring

/-- Bilbiie, Ch 2, p. 13: the log output gap has elasticity `-1` with respect to TFP: as a
function of `a = ln A` it is `ln(M/P) - ln L̄ - a`. -/
theorem ss_log_gap_hasDerivAt (M P Lbar a : ℝ) :
    HasDerivAt (fun a => Real.log (M / P) - Real.log Lbar - a) (-1) a := by
  simpa using (hasDerivAt_id a).const_sub (Real.log (M / P) - Real.log Lbar)

end Bilbiie.RANKCross
