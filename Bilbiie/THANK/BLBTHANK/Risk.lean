/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Pow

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
