/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBTHANK.AggregateEuler
import KeynesianStickyPrices.ForwardSolution

/-!
# The three-equation THANK model: determinacy and the HANK Taylor principle

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 4, "The Three-Equation THANK Model",
pp. 19–21. With `c_t = δ E_t c_{t+1} - a(i_t - E_t π_{t+1})`, `a = σ(1-λ)/(1-λχ)`, the static
Phillips curve `π_t = κ c_t` and the rule `i_t = φ π_t`, consumption obeys the one-equation THANK
model `(1 + φκa) c_t = (δ + κa) E_t c_{t+1}`. By the scalar determinacy theorem of the Cochrane
`KeynesianStickyPrices` project (`scalar_determinate_iff`), the equilibrium is determinate iff
`|δ + κa| < |1 + φκa|`; in the region `κ, a > 0`, `φ ≥ 0`, `δ + κa ≥ 0` this is the HANK Taylor
principle `φ > 1 + (δ-1)/(κa)`, and under a peg `δ + κa < 1`.

The book writes `θ` for `σ` in this section (pp. 20–23; `θ` is never defined); we use `σ`.

## Main results

* `dt_one_equation` (p. 20): the three equations give the scalar equation
  `(1 + φκa) c_t = (δ + κa) E_t c_{t+1}`.
* `dt_determinate_iff` (p. 20): determinacy iff `|δ + κa| < |1 + φκa|`.
* `dt_hank_taylor_iff` (p. 20): for `κ, a > 0`, `φ ≥ 0`, `δ + κa ≥ 0`, determinacy iff
  `φ > 1 + (δ-1)/(κa)`.
* `dt_tank` (p. 20): with `δ = 1` (TANK) the threshold is the Taylor principle `φ > 1`.
* `dt_taylor_sufficient_iff` (p. 20): the Taylor principle `φ > 1` suffices iff `δ ≤ 1`;
  `dt_threshold_gt_one_iff` (pp. 20–21): the threshold exceeds one iff `δ > 1`, iff `χ > 1` with
  risk (`s < 1`, `λχ < 1`).
* `dt_peg_iff`, `dt_peg_discounting`, `dt_peg_rank` (p. 21): under a peg determinacy iff
  `δ + κa < 1`, which needs discounting `δ < 1` (procyclical inequality `χ < 1`) when `κa > 0`;
  in RANK/TANK (`δ = 1`) the peg is indeterminate (Sargent–Wallace).

## Departures

* p. 20: "determinacy requires that the coefficient on expected future consumption is less than
  one" — in absolute value; the HANK Taylor principle is the exact condition only in the region
  `δ + κa ≥ 0` (`dt_hank_taylor_iff`), the general one is `dt_determinate_iff`.
-/

namespace Bilbiie.THANK

open Cochrane.KeynesianStickyPrices

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 4, p. 20: substituting `π_t = κ c_t` and `i_t = φ π_t` into
`c_t = δ E_t c_{t+1} - a(i_t - E_t π_{t+1})` gives the one-equation THANK model
`(1 + φκa) c_t = (δ + κa) E_t c_{t+1}`. -/
theorem dt_one_equation {δ a κ φ : ℝ} {c π i : ℕ → Ω → ℝ}
    (heu : ∀ t, c t = δ • 𝔼.E t (c (t + 1)) - a • (i t - 𝔼.E t (π (t + 1))))
    (hpc : ∀ t, π t = κ • c t) (hrule : ∀ t, i t = φ • π t) :
    ForwardSolution.ScalarEq 𝔼 (1 + φ * κ * a) (δ + κ * a) 0 c := by
  intro t
  have h := heu t
  rw [hrule t, hpc t, hpc (t + 1), map_smul] at h
  rw [Pi.zero_apply, add_zero]
  funext ω
  have e := congrFun h ω
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
  linear_combination e

/-- Bilbiie, Ch 4, p. 20: the one-equation THANK model has exactly one bounded solution for every
bounded adapted forcing iff `|δ + κa| < |1 + φκa|` (Cochrane project, `scalar_determinate_iff`).
-/
theorem dt_determinate_iff [Nonempty Ω] {δ a κ φ : ℝ}
    (hAB : 1 + φ * κ * a ≠ 0 ∨ δ + κ * a ≠ 0) :
    (∀ f : ℕ → Ω → ℝ, BoundedProc f → 𝔼.Adapted f →
      ∃! z, BoundedProc z ∧ ForwardSolution.ScalarEq 𝔼 (1 + φ * κ * a) (δ + κ * a) f z) ↔
      |δ + κ * a| < |1 + φ * κ * a| :=
  ForwardSolution.scalar_determinate_iff 𝔼 hAB

/-- Bilbiie, Ch 4, p. 20: the HANK Taylor principle. For `κ, a > 0`, `φ ≥ 0` and `δ + κa ≥ 0`,
`|δ + κa| < |1 + φκa|` iff `φ > 1 + (δ-1)/(κa)`. -/
theorem dt_hank_taylor_iff {δ a κ φ : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hφ : 0 ≤ φ)
    (hv : 0 ≤ δ + κ * a) :
    |δ + κ * a| < |1 + φ * κ * a| ↔ 1 + (δ - 1) / (κ * a) < φ := by
  have hka : 0 < κ * a := mul_pos hκ ha
  have hA : 0 ≤ 1 + φ * κ * a := by
    have : 0 ≤ φ * κ * a := by rw [mul_assoc]; exact mul_nonneg hφ hka.le
    linarith
  rw [abs_of_nonneg hv, abs_of_nonneg hA]
  have e : 1 + (δ - 1) / (κ * a) < φ ↔ δ - 1 < (φ - 1) * (κ * a) := by
    rw [← div_lt_iff₀ hka]
    constructor <;> intro h <;> linarith
  rw [e]
  constructor <;> intro h <;> linarith

/-- Bilbiie, Ch 4, p. 20: in TANK (`δ = 1`) the threshold is the Taylor principle: `φ > 1`. -/
theorem dt_tank (κ a : ℝ) : 1 + (1 - 1) / (κ * a) = 1 := by
  simp

/-- Bilbiie, Ch 4, p. 20: for `κ, a > 0` the Taylor principle `φ > 1` is sufficient for the HANK
threshold iff `δ ≤ 1`. -/
theorem dt_taylor_sufficient_iff {δ a κ : ℝ} (hκ : 0 < κ) (ha : 0 < a) :
    (∀ φ : ℝ, 1 < φ → 1 + (δ - 1) / (κ * a) < φ) ↔ δ ≤ 1 := by
  have hka : 0 < κ * a := mul_pos hκ ha
  constructor
  · intro h
    by_contra hc
    have hpos : 0 < (δ - 1) / (κ * a) := div_pos (by linarith) hka
    have := h (1 + (δ - 1) / (κ * a)) (by linarith)
    linarith
  · intro h φ hφ
    have : (δ - 1) / (κ * a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hka.le
    linarith

/-- Bilbiie, Ch 4, pp. 20–21: for `κ, a > 0` the determinacy threshold exceeds the Taylor
principle iff THANK compounds (`δ > 1`); with risk (`s < 1`) and `λχ < 1` iff inequality is
countercyclical (`χ > 1`). -/
theorem dt_threshold_gt_one_iff {s lam χ a κ : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hs : s < 1)
    (hlc : lam * χ < 1) :
    (1 < 1 + (delta s lam χ - 1) / (κ * a) ↔ 1 < delta s lam χ) ∧
      (1 < delta s lam χ ↔ 1 < χ) := by
  refine ⟨?_, ae_one_lt_delta_iff hs hlc⟩
  rw [lt_add_iff_pos_right, div_pos_iff_of_pos_right (mul_pos hκ ha), sub_pos]

/-- Bilbiie, Ch 4, p. 21: under an interest-rate peg (`φ = 0`) with `δ + κa ≥ 0`, determinacy
`|δ + κa| < |1 + 0·κa|` holds iff `δ + κa < 1`. -/
theorem dt_peg_iff {δ a κ : ℝ} (hv : 0 ≤ δ + κ * a) :
    |δ + κ * a| < |1 + 0 * κ * a| ↔ δ + κ * a < 1 := by
  rw [abs_of_nonneg hv]
  simp

/-- Bilbiie, Ch 4, p. 21: determinacy under a peg with `κa > 0` requires discounting `δ < 1`,
i.e. (with risk, `λχ < 1`) procyclical inequality `χ < 1`. -/
theorem dt_peg_discounting {s lam χ a κ : ℝ} (hka : 0 < κ * a) (hs : s < 1) (hlc : lam * χ < 1)
    (hpeg : delta s lam χ + κ * a < 1) : delta s lam χ < 1 ∧ χ < 1 := by
  have h : delta s lam χ < 1 := by linarith
  exact ⟨h, (ae_delta_lt_one_iff hs hlc).mp h⟩

/-- Bilbiie, Ch 4, p. 21 (Sargent–Wallace): with `δ = 1` (RANK, TANK) and `κa > 0`, the peg is
indeterminate: `|1 + κa| ≥ |1 + 0·κa|`. -/
theorem dt_peg_rank {a κ : ℝ} (hka : 0 < κ * a) : ¬ |1 + κ * a| < |1 + 0 * κ * a| := by
  rw [abs_of_pos (by linarith)]
  simp only [zero_mul, add_zero, abs_one, not_lt]
  linarith

end Bilbiie.THANK
