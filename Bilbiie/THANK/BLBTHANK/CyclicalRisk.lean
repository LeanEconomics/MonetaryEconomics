/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBTHANK.AggregateEuler
import Mathlib.Analysis.SpecialFunctions.Pow.Real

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
