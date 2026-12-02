/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Optimal monetary policy with a liquidity motive (Bilbiie–Ragot)

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 8, "Optimal Monetary Policy with a Liquidity
Motive", pp. 6–9. Money is the only liquid asset; the steady state has positive inequality
`Γ`, and the second-order loss acquires a linear term `-2λc^H(Γ^{1/σ} - 1)/ψ · c^H_t`. The loss
and the Ramsey solution are those of Bilbiie and Ragot (2021), not derived in the manuscript:
the loss is recorded as a definition, and the numerical optimum (`π* = -0.79%`) is not
formalisable; only its units are checked.

## Main results

* `lq_gamma_eq`, `lq_gamma_ge_one_iff`, `lq_gamma_eq_one_iff`: `Γ = ((1+π)/β - s)/(1-s)
  = 1 + i/(1-s)` with `1 + i = (1+π)/β`, and `Γ ≥ 1` iff `i ≥ 0`, `Γ = 1` iff `i = 0` (p. 8).
* `lq_friedman_rule`: the Friedman rule `π = β - 1` is `i = 0` and gives `Γ = 1` (pp. 7–8).
* `lq_linear_coef_eq_zero_iff`, `lq_linear_coef_neg`, `lq_linear_coef_strictAnti`: the
  liquidity-insurance coefficient vanishes iff `Γ = 1` (at the Friedman rule), is negative (a
  reward for hand-to-mouth consumption) when `Γ > 1`, and grows in magnitude with `Γ` (p. 8).
* `lq_consumption_inequality`: `γ^c = -(s-(1-λ))/λ · x` falls with liquidity iff `s > 1-λ`
  (p. 7).
* `lq_htm_budget`: helicopter drops raise `c^H` one for one, inflation erodes the real value of
  money balances (p. 7).
* `lq_units_inconsistent`: the printed `π* = -0.79%`, its annual value `-3.2%` and the Friedman
  rule `-2%` are not in consistent units (pp. 8–9).
-/

namespace Bilbiie.OptimalPolicy

/-- Bilbiie, Ch 8, p. 8: steady-state inequality `Γ = ((1+π)/β - s)/(1-s)`. -/
noncomputable def liqGamma (β s π : ℝ) : ℝ := ((1 + π) / β - s) / (1 - s)

/-- Bilbiie, Ch 8, p. 8: with the Fisher relation `1 + i = (1+π)/β`,
`Γ = 1 + i/(1-s)` (`s ≠ 1`). -/
theorem lq_gamma_eq {β s infl i : ℝ} (hs : s ≠ 1) (hF : 1 + i = (1 + infl) / β) :
    liqGamma β s infl = 1 + i / (1 - s) := by
  have h1 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  unfold liqGamma
  rw [← hF]
  field_simp
  ring

/-- Bilbiie, Ch 8, p. 8: `Γ ≥ 1` iff the nominal rate is nonnegative (`s < 1`). -/
theorem lq_gamma_ge_one_iff {β s infl i : ℝ} (hs : s < 1) (hF : 1 + i = (1 + infl) / β) :
    1 ≤ liqGamma β s infl ↔ 0 ≤ i := by
  have h1 : 0 < 1 - s := by linarith
  rw [lq_gamma_eq hs.ne hF, le_add_iff_nonneg_right]
  exact div_nonneg_iff.trans ⟨fun h => h.elim (fun h => h.1) (fun h => absurd h.2 (by linarith)),
    fun h => Or.inl ⟨h, h1.le⟩⟩

/-- Bilbiie, Ch 8, p. 8: `Γ = 1` (no steady-state inequality) iff `i = 0` (`s < 1`). -/
theorem lq_gamma_eq_one_iff {β s infl i : ℝ} (hs : s < 1) (hF : 1 + i = (1 + infl) / β) :
    liqGamma β s infl = 1 ↔ i = 0 := by
  have h1 : 1 - s ≠ 0 := by linarith
  rw [lq_gamma_eq hs.ne hF]
  constructor
  · intro h
    have : i / (1 - s) = 0 := by linarith
    rcases div_eq_zero_iff.mp this with h2 | h2
    · exact h2
    · exact absurd h2 h1
  · intro h; rw [h]; simp

/-- Bilbiie, Ch 8, pp. 7–8 (**the Friedman rule**): `π = β - 1` iff `i = 0` under
`1 + i = (1+π)/β` (`β ≠ 0`), and then `Γ = 1`: the liquidity-insurance motive vanishes. -/
theorem lq_friedman_rule {β s infl i : ℝ} (hβ : β ≠ 0) (hs : s < 1)
    (hF : 1 + i = (1 + infl) / β) :
    (infl = β - 1 ↔ i = 0) ∧ (infl = β - 1 → liqGamma β s infl = 1) := by
  have key : infl = β - 1 ↔ i = 0 := by
    constructor
    · intro h
      rw [h] at hF
      field_simp at hF
      have h2 : i * β = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_right hβ
    · intro h
      rw [h, add_zero, eq_div_iff hβ] at hF
      linarith
  exact ⟨key, fun h => (lq_gamma_eq_one_iff hs hF).mpr (key.mp h)⟩

/-- Bilbiie, Ch 8, p. 8: the coefficient of the novel linear term of the loss,
`-2λc^H(Γ^{1/σ} - 1)/ψ`. -/
noncomputable def liqCoef (lam cH σ ψ Γ : ℝ) : ℝ := -2 * lam * cH * (Γ ^ (1 / σ) - 1) / ψ

/-- Bilbiie, Ch 8, p. 8 ("the motive vanishes in the Friedman rule"): for `λ, c^H, ψ, σ > 0`
and `Γ > 0`, the linear coefficient is zero iff `Γ = 1`. -/
theorem lq_linear_coef_eq_zero_iff {lam cH σ ψ Γ : ℝ} (hl : 0 < lam) (hc : 0 < cH)
    (hσ : 0 < σ) (hψ : 0 < ψ) (hΓ : 0 < Γ) : liqCoef lam cH σ ψ Γ = 0 ↔ Γ = 1 := by
  have hs : 0 < 1 / σ := by positivity
  unfold liqCoef
  constructor
  · intro h
    have h2 : Γ ^ (1 / σ) - 1 = 0 := by
      rw [div_eq_zero_iff] at h
      rcases h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exfalso; have : 0 < 2 * lam * cH := by positivity
          nlinarith
        · exact h
      · exact absurd h hψ.ne'
    have h3 : Γ ^ (1 / σ) = 1 := by linarith
    rcases lt_trichotomy Γ 1 with h4 | h4 | h4
    · have := Real.rpow_lt_one hΓ.le h4 hs; linarith
    · exact h4
    · have := Real.one_lt_rpow h4 hs; linarith
  · intro h; rw [h, Real.one_rpow]; simp

/-- Bilbiie, Ch 8, p. 8: with positive steady-state inequality `Γ > 1` the linear term rewards
hand-to-mouth consumption: its coefficient is negative. -/
theorem lq_linear_coef_neg {lam cH σ ψ Γ : ℝ} (hl : 0 < lam) (hc : 0 < cH) (hσ : 0 < σ)
    (hψ : 0 < ψ) (hΓ : 1 < Γ) : liqCoef lam cH σ ψ Γ < 0 := by
  have hs : 0 < 1 / σ := by positivity
  have := Real.one_lt_rpow hΓ hs
  unfold liqCoef
  apply div_neg_of_neg_of_pos _ hψ
  have : 0 < 2 * lam * cH * (Γ ^ (1 / σ) - 1) := by
    have : 0 < Γ ^ (1 / σ) - 1 := by linarith
    positivity
  linarith

/-- Bilbiie, Ch 8, p. 8 ("the liquidity-insurance motive is stronger when steady-state
inequality is higher"): the coefficient is strictly decreasing (more negative) in `Γ > 0`. -/
theorem lq_linear_coef_strictAnti {lam cH σ ψ : ℝ} (hl : 0 < lam) (hc : 0 < cH) (hσ : 0 < σ)
    (hψ : 0 < ψ) : StrictAntiOn (liqCoef lam cH σ ψ) (Set.Ioi 0) := by
  intro Γ₁ h1 Γ₂ _ h12
  have hs : 0 < 1 / σ := by positivity
  have hr := Real.rpow_lt_rpow (le_of_lt h1) h12 hs
  unfold liqCoef
  rw [div_lt_div_iff_of_pos_right hψ]
  have : 0 < 2 * lam * cH := by positivity
  nlinarith

/-- Bilbiie, Ch 8, p. 7: consumption inequality `γ^c = -(s-(1-λ))/λ · x` is decreasing in
liquidity `x` iff `s > 1 - λ` (for `λ > 0`). -/
theorem lq_consumption_inequality {s lam : ℝ} (hl : 0 < lam) :
    StrictAnti (fun x : ℝ => -(s - (1 - lam)) / lam * x) ↔ 1 - lam < s := by
  constructor
  · intro h
    have := h (show (0 : ℝ) < 1 by norm_num)
    simp only [mul_zero, mul_one] at this
    have h2 : 0 < (s - (1 - lam)) / lam := by linarith [neg_div lam (s - (1 - lam))]
    have := (div_pos_iff.mp h2)
    rcases this with h3 | h3
    · linarith [h3.1]
    · linarith [h3.2]
  · intro h x y hxy
    have : 0 < (s - (1 - lam)) / lam := div_pos (by linarith) hl
    simp only [neg_div]
    nlinarith

/-- Bilbiie, Ch 8, p. 7: the hand-to-mouth budget `c^H = Y^H + X + (1-s)/λ · M/(1+π)`.
Helicopter drops `X` raise `c^H` one for one, and with positive money balances `M > 0`
(`s < 1`, `λ > 0`) inflation strictly lowers `c^H` on `π > -1`. -/
theorem lq_htm_budget {s lam YH M : ℝ} (hs : s < 1) (hl : 0 < lam) (hM : 0 < M) :
    (∀ X X' infl, (YH + X' + (1 - s) / lam * (M / (1 + infl))) -
        (YH + X + (1 - s) / lam * (M / (1 + infl))) = X' - X) ∧
      StrictAntiOn (fun infl => YH + 0 + (1 - s) / lam * (M / (1 + infl))) (Set.Ioi (-1)) := by
  refine ⟨fun X X' infl => by ring, fun a ha b hb hab => ?_⟩
  simp only [Set.mem_Ioi] at ha hb
  have hc : 0 < (1 - s) / lam := div_pos (by linarith) hl
  have ha' : 0 < 1 + a := by linarith
  have hb' : 0 < 1 + b := by linarith
  have : M / (1 + b) < M / (1 + a) := div_lt_div_of_pos_left hM ha' (by linarith)
  simp only
  nlinarith

/-- Bilbiie, Ch 8, pp. 8–9 (**units**): the printed optimal inflation `-0.79%`, "the long-run
annual inflation implied by `π*` (`-3.2%`)" and the Friedman rule `-2%` are inconsistent: read as
quarterly, `-0.79%` annualises to `-3.16%` (≈ `-3.2%`, also when compounded) — below the Friedman
rule `-2%`, contradicting "Friedman Rule ≤ π*"; read as annual, it is not `-3.2%`. -/
theorem lq_units_inconsistent :
    (4 : ℝ) * (-0.79) < -2 ∧ |(4 : ℝ) * (-0.79) - (-3.2)| < 0.05 ∧
      ((1 : ℝ) - 0.0079) ^ 4 - 1 < -0.02 ∧ (-0.79 : ℝ) ≠ -3.2 := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  rw [abs_lt]; constructor <;> norm_num

end Bilbiie.OptimalPolicy
