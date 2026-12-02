/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBTANK.AggregateDemand
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The aggregate Euler equation: the primitive "master equation" of TANK

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 3, "The Aggregate(d) Euler Equation", pp. 8–10.
Substituting `c^S = (1-λχ)/(1-λ) c` into the saver Euler equation gives the TANK aggregate Euler
equation `c_t = E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t`; written with consumption inequality
`γ = c^S - c^H` it is eq. (2), `c_t = E_t c_{t+1} - σ r_t - λ(γ_t - E_t γ_{t+1})`, which holds
whatever model determines inequality. Expectations are the `ExpectationSystem` of the Cochrane
`KeynesianStickyPrices` project.

## Main results

* `ae_aggregate_euler` (p. 8): given `c^H = χ c`, the saver Euler equation holds iff the
  aggregate Euler equation does.
* `eq_3_2` (p. 9): for any `c^H`, `c^S` with `c = λc^H + (1-λ)c^S` and `γ = c^S - c^H`, the saver
  Euler equation is equivalent to eq. (2) — no condition on `λ`, `χ` or on what determines `γ`.
* `ae_eq2_iff_euler` (p. 9): with the TANK inequality `γ = (1-χ)/(1-λ) c`, eq. (2) is the same
  equation as the aggregate Euler equation (`λ ≠ 1`, `λχ ≠ 1`).
* `ae_amplification_iff` (pp. 9–10): for `0 < λ < 1` and `λχ < 1`, the aggregate elasticity
  exceeds `σ` iff inequality is countercyclical (iff `χ > 1`).
* `ae_hasSum_keynesian` (p. 9): `σ(1-λ)/(1-λχ) = ∑ₙ σ(1-λ)(λχ)ⁿ` for `|λχ| < 1`: the Keynesian
  multiplier with "MPC" `λχ`.

## Departures

* p. 9 writes the distributional wedge of eq. (2) as `λ̃(γ_t - E_t γ_{t+1})` in the text after
  printing `λ(γ_t - E_t γ_{t+1})` in the equation; the coefficient is `λ` (`eq_3_2`; `λ̃` is a
  Ch 4 object).
-/

namespace Bilbiie.TANK

open Cochrane.KeynesianStickyPrices

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 3, p. 8: with `c = λc^H + (1-λ)c^S` and `c^H = χ c`, the saver Euler equation
`c^S_t = E_t c^S_{t+1} - σ r_t` holds at every date iff the TANK aggregate Euler equation
`c_t = E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t` does (for `λ ≠ 1`, `λχ ≠ 1`). -/
theorem ae_aggregate_euler {σ lam χ : ℝ} (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0)
    {c cH cS r : ℕ → Ω → ℝ} (hagg : ∀ t, c t = lam • cH t + (1 - lam) • cS t)
    (hH : ∀ t, cH t = χ • c t) :
    (∀ t, cS t = 𝔼.E t (cS (t + 1)) - σ • r t) ↔
      ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t := by
  have h := core_agg_euler_iff 𝔼 (σ := σ) (r := r) hlam hlc hagg (s := 0)
    (fun t => by rw [hH t, Pi.zero_apply, add_zero])
  simp only [Pi.zero_apply, map_zero, sub_zero, smul_zero, add_zero] at h
  exact h

/-- Bilbiie, Ch 3, eq. (2), p. 9: with `c = λc^H + (1-λ)c^S` and consumption inequality
`γ = c^S - c^H`, the saver Euler equation holds at every date iff
`c_t = E_t c_{t+1} - σ r_t - λ(γ_t - E_t γ_{t+1})`. No restriction on `λ`, `χ`, or on the model
that determines `γ` is needed: the wedge has coefficient exactly `λ`. -/
theorem eq_3_2 {σ lam : ℝ} {c cH cS γ r : ℕ → Ω → ℝ}
    (hagg : ∀ t, c t = lam • cH t + (1 - lam) • cS t) (hγ : ∀ t, γ t = cS t - cH t) :
    (∀ t, cS t = 𝔼.E t (cS (t + 1)) - σ • r t) ↔
      ∀ t, c t = 𝔼.E t (c (t + 1)) - σ • r t - lam • (γ t - 𝔼.E t (γ (t + 1))) := by
  have hS : ∀ u, cS u = c u + lam • γ u := by
    intro u
    rw [hagg u, hγ u]
    module
  refine forall_congr' fun t => ?_
  have hE : 𝔼.E t (cS (t + 1)) = 𝔼.E t (c (t + 1)) + lam • 𝔼.E t (γ (t + 1)) := by
    rw [hS (t + 1), map_add, map_smul]
  rw [hS t, hE, funext_iff, funext_iff]
  refine forall_congr' fun ω => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- Bilbiie, Ch 3, p. 9: with the TANK inequality `γ_t = (1-χ)/(1-λ) c_t` (eq. (1)), eq. (2)
holds at every date iff the aggregate Euler equation `c_t = E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t`
does (`λ ≠ 1`, `λχ ≠ 1`): "the exact same amplification mechanism". -/
theorem ae_eq2_iff_euler {σ lam χ : ℝ} (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0)
    {c γ r : ℕ → Ω → ℝ} (hγ : ∀ t, γ t = ineqCoef lam χ • c t) :
    (∀ t, c t = 𝔼.E t (c (t + 1)) - σ • r t - lam • (γ t - 𝔼.E t (γ (t + 1)))) ↔
      ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have hg : (1 - lam) * ineqCoef lam χ = 1 - χ := by unfold ineqCoef; field_simp
  have ha : eulerCoef σ lam χ * (1 - lam * χ) = σ * (1 - lam) := by unfold eulerCoef; field_simp
  refine forall_congr' fun t => ?_
  have hE : 𝔼.E t (γ (t + 1)) = ineqCoef lam χ • 𝔼.E t (c (t + 1)) := by
    rw [hγ (t + 1), map_smul]
  rw [hγ t, hE, funext_iff, funext_iff]
  refine forall_congr' fun ω => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  set C := c t ω
  set EC := 𝔼.E t (c (t + 1)) ω
  set R := r t ω
  set g := ineqCoef lam χ
  set a := eulerCoef σ lam χ
  constructor
  · intro h
    have h2 : (1 - lam * χ) * (C - (EC - a * R)) = 0 := by
      linear_combination (1 - lam) * h - lam * (C - EC) * hg + R * ha
    rcases mul_eq_zero.mp h2 with h0 | h0
    · exact absurd h0 hlc
    · linarith
  · intro h
    have h3 : (1 - lam) * (C - (EC - σ * R - lam * (g * C - g * EC))) = 0 := by
      linear_combination (1 - lam * χ) * h - R * ha + lam * (C - EC) * hg
    rcases mul_eq_zero.mp h3 with h0 | h0
    · exact absurd h0 h1
    · linarith

/-- Bilbiie, Ch 3, pp. 9–10: for `0 < λ < 1`, `λχ < 1` and `σ > 0`, the aggregate Euler
elasticity `σ(1-λ)/(1-λχ)` exceeds the RANK `σ` (amplification) iff income inequality is
countercyclical (`ad_countercyclical_iff`: iff `χ > 1`). -/
theorem ae_amplification_iff {σ lam χ : ℝ} (hσ : 0 < σ) (h0 : 0 < lam) (h1 : lam < 1)
    (hlc : lam * χ < 1) :
    σ < eulerCoef σ lam χ ↔ ineqCoef lam χ < 0 := by
  rw [ad_countercyclical_iff h1]
  unfold eulerCoef
  rw [lt_div_iff₀ (by linarith)]
  constructor
  · intro h
    have : lam * (χ - 1) > 0 := by nlinarith
    nlinarith
  · intro h
    have : 0 < lam * (χ - 1) := mul_pos h0 (by linarith)
    nlinarith [mul_pos hσ this]

/-- Bilbiie, Ch 3, p. 9: the factor `1/(1-λχ)` on the real rate is a Keynesian multiplier with
"MPC" `λχ`: for `|λχ| < 1`, `σ(1-λ)/(1-λχ) = ∑ₙ σ(1-λ)(λχ)ⁿ`. -/
theorem ae_hasSum_keynesian {σ lam χ : ℝ} (h : |lam * χ| < 1) :
    HasSum (fun n : ℕ => σ * (1 - lam) * (lam * χ) ^ n) (eulerCoef σ lam χ) := by
  have := (hasSum_geometric_of_abs_lt_one h).mul_left (σ * (1 - lam))
  rw [eulerCoef, div_eq_mul_inv]
  exact this

end Bilbiie.TANK
