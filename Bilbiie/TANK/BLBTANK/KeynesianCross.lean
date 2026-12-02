/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBTANK.AggregateEuler
import BLBRANKCross.ConsumptionFunction
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Basic.Sign.Basic

/-!
# The TANK New Keynesian cross: amplification, dampening, and the PE/GE decomposition

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 3, "(New) Keynesian Cross Representation",
pp. 10–13. Aggregating the saver consumption function gives the TANK planned-expenditure (PE)
curve `c_t = [1-β(1-λχ)] ŷ_t - (1-λ)βσ r_t + β(1-λχ) E_t c_{t+1}`; with persistence `p` its slope
is `ω` (the indirect, general-equilibrium share), its shift `Ω_D` (the direct effect), and the
total effect of a rate cut is `Ω = σ/(1-p) · (1-λ)/(1-λχ)`.

## Main results

* `nkc_pe_curve` (p. 11): the PE curve from the saver consumption function.
* `nkc_pe_guess`, `nkc_pe_ar1` (pp. 11–12): with the guess `E_t c_{t+1} = p c_t`, or derived
  for AR(1) income and rates (via Ch 2 `cf_pe_curve_ar1`), `c = ω ŷ - Ω_D r`.
* `nkc_equilibrium`, `nkc_hasSum_rounds` (p. 11): with `c = ŷ`, `c = Ω(-r)`; the rounds
  `ωⁿ Ω_D` sum to `Ω`.
* `nkc_amplification_iff`, `nkc_dampening_iff` (p. 11): `Ω > σ/(1-p)` (RANK) iff `χ > 1`,
  `Ω < σ/(1-p)` iff `χ < 1` (`0 < λ < 1`, `λχ < 1`).
* `nkc_totalEffect_lt_iff_fixed_chi`, `nkc_totalEffect_hasDerivAt_fixed_chi` (p. 11): at fixed
  `χ`, `Ω` rises with `λ` iff `χ > 1`; `∂Ω/∂λ = σ(χ-1)/((1-p)(1-λχ)²)`.
* `nkc_fixed_tau_hasDerivAt`, `nkc_fixed_tau_sign`, `nkc_fixed_tau_lt_iff`,
  `nkc_fixed_tau_example` (p. 11, which primitive is fixed): holding the profit tax `τ^D` fixed
  instead, `∂Ω/∂λ = σϕ(1-τ^D)/((1-p)(1+ϕτ^D-λ(1+ϕ))²)`, so `sign(∂Ω/∂λ) = sign(1-τ^D)`, and `Ω`
  can rise with `λ` while `χ < 1`.
* `nkc_peSlope_lt_iff`, `nkc_indirect_share_fixed_chi`, `nkc_indirect_share_counterexample`,
  `nkc_indirect_share_fixed_tau`, `nkc_more_ge_than_rank` (p. 12, corrected): `ω` depends on
  `λχ` only and increases with it; at fixed `χ` it increases with `λ` iff `χ > 0` (the book says
  "regardless of the value of `χ`"); at fixed `τ^D` it always increases with `λ`.
* `nkc_shares` (p. 12): `ω = Ω_I/Ω` (indirect share) and `Ω_D/Ω = 1 - ω` (direct share).
* `nkc_omega_iid`, `nkc_omega_iid_eq_iff`, `nkc_omega_iid_tendsto` (p. 12, corrected): for
  `p = 0`, `ω = λχ + (1-β)(1-λχ)`, which equals `λχ` only if `β = 1` or `λχ = 1` (the book:
  "literally identical"); `ω → λχ` as `β → 1`.
* `nkc_direct_lt_rank_iff` (pp. 12–13): the direct effect is weaker than in RANK iff
  `1 - βp(1-χ) > 0` (e.g. whenever `χ ≥ 0`).

## Departures

* p. 12: "literally identical" is an approximation: `ω|_{p=0} - λχ = (1-β)(1-λχ) > 0`.
* p. 12: "increasing in `λ` regardless of the value of `χ`" holds at fixed `χ` only for `χ > 0`;
  it holds unconditionally at fixed `τ^D` (`ϕ ≥ 0`).
* p. 11: "increasing in `λ` when `χ > 1`" is the fixed-`χ` statement; at fixed `τ^D` the sign of
  `∂Ω/∂λ` is that of `1 - τ^D`.
-/

namespace Bilbiie.TANK

open Cochrane.KeynesianStickyPrices Filter Topology

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 3, p. 11: the saver consumption function `c^S_t = (1-β)y^S_t - σβ r_t +
β E_t c^S_{t+1}`, aggregation, `c^H_t = y^H_t = χ ŷ_t` and `E_t c^H_{t+1} = χ E_t c_{t+1}` give
the TANK PE curve `c_t = [1-β(1-λχ)] ŷ_t - (1-λ)βσ r_t + β(1-λχ) E_t c_{t+1}`. -/
theorem nkc_pe_curve {σ β lam χ : ℝ} {c cH cS yhat yH yS r : ℕ → Ω → ℝ} {t : ℕ}
    (hS : cS t = (1 - β) • yS t - (σ * β) • r t + β • 𝔼.E t (cS (t + 1)))
    (hagg : ∀ u, c u = lam • cH u + (1 - lam) • cS u)
    (hy : yhat t = lam • yH t + (1 - lam) • yS t) (hHy : cH t = yH t)
    (hH : cH t = χ • yhat t) (hH1 : 𝔼.E t (cH (t + 1)) = χ • 𝔼.E t (c (t + 1))) :
    c t = (1 - β * (1 - lam * χ)) • yhat t - ((1 - lam) * β * σ) • r t +
      (β * (1 - lam * χ)) • 𝔼.E t (c (t + 1)) := by
  have h := core_pe_curve 𝔼 (s := 0) hS hagg hy hHy (by rw [hH, Pi.zero_apply, add_zero])
    (by rw [hH1, Pi.zero_apply, map_zero, add_zero])
  simpa only [Pi.zero_apply, map_zero, sub_zero, smul_zero, add_zero] using h

/-- Bilbiie, Ch 3, pp. 11–12: with the persistence guess `E_t c_{t+1} = p c_t`, the PE curve is
`c = ω ŷ - Ω_D r` (for `1 - βp(1-λχ) ≠ 0`). -/
theorem nkc_pe_guess {σ β p lam χ c c' y r : ℝ} (hD : 1 - β * p * (1 - lam * χ) ≠ 0)
    (hpe : c = (1 - β * (1 - lam * χ)) * y - (1 - lam) * β * σ * r + β * (1 - lam * χ) * c')
    (hguess : c' = p * c) : c = peSlope β p lam χ * y - peShift σ β p lam χ * r := by
  rw [hguess] at hpe
  unfold peSlope peShift
  set D := 1 - β * p * (1 - lam * χ) with hDdef
  field_simp
  rw [hDdef]
  linear_combination hpe

/-- Bilbiie, Ch 3, pp. 11–12: with income and the real rate bounded AR(1) processes of
persistence `p ≤ 1` and `0 ≤ β(1-λχ) < 1`, every bounded solution of the TANK PE curve is
`c_t = ω ŷ_t - Ω_D r_t`, and it satisfies `E_t c_{t+1} = p c_t` (the TANK PE curve is the Ch 2
consumption function at `β' = β(1-λχ)`, `σ' = σ(1-λ)/(1-λχ)`). -/
theorem nkc_pe_ar1 {σ β p lam χ M : ℝ} (hb0 : 0 ≤ β * (1 - lam * χ))
    (hb1 : β * (1 - lam * χ) < 1) (hp : p ≤ 1) (hlc : 1 - lam * χ ≠ 0) {c yhat r : ℕ → Ω → ℝ}
    (hyb : ∀ t ω, |yhat t ω| ≤ M) (hrb : ∀ t ω, |r t ω| ≤ M) (hy : 𝔼.IsAR1 p yhat)
    (hr : 𝔼.IsAR1 p r) (hcb : BoundedProc c)
    (hpe : ∀ t, c t = (1 - β * (1 - lam * χ)) • yhat t - ((1 - lam) * β * σ) • r t +
      (β * (1 - lam * χ)) • 𝔼.E t (c (t + 1))) :
    (∀ t, c t = peSlope β p lam χ • yhat t - peShift σ β p lam χ • r t) ∧
      ∀ t, 𝔼.E t (c (t + 1)) = p • c t := by
  have hcoef : (1 - lam) * β * σ = eulerCoef σ lam χ * (β * (1 - lam * χ)) := by
    unfold eulerCoef; field_simp
  have hrec : ∀ t, c t = (1 - β * (1 - lam * χ)) • yhat t -
      (eulerCoef σ lam χ * (β * (1 - lam * χ))) • r t +
      (β * (1 - lam * χ)) • 𝔼.E t (c (t + 1)) := fun t => by rw [← hcoef]; exact hpe t
  have heq := RANKCross.cf_recursive_unique 𝔼 hb0 hb1 hyb hrb hy.1 hr.1 hrec hcb
  obtain ⟨h1, h2⟩ := RANKCross.cf_pe_curve_ar1 𝔼 (σ := eulerCoef σ lam χ) hb0 hb1 hp hyb hrb
    hy hr
  refine ⟨fun t => ?_, fun t => by rw [heq]; exact h2 t⟩
  rw [heq, h1 t, core_peSlope_eq_kc, core_peShift_eq_kc hlc]
  rfl

/-- Bilbiie, Ch 3, p. 11: in the TANK NK cross, the PE curve `c = ω y - Ω_D r` and the
equilibrium condition `c = y` give `c = Ω (-r)` with `Ω = σ/(1-p) · (1-λ)/(1-λχ)`. -/
theorem nkc_equilibrium {σ β p lam χ c y r : ℝ} (hβ : β ≠ 0) (hlc : 1 - lam * χ ≠ 0)
    (hp : p ≠ 1) (hβp : 1 - β * p * (1 - lam * χ) ≠ 0) (hω : peSlope β p lam χ ≠ 1)
    (hpe : c = peSlope β p lam χ * y - peShift σ β p lam χ * r) (herc : c = y) :
    c = totalEffect σ p lam χ * (-r) := by
  rw [core_peSlope_eq_kc] at hω hpe
  rw [core_peShift_eq_kc hlc] at hpe
  rw [core_totalEffect_eq_kc hβ hlc hp hβp]
  exact RANKCross.kc_equilibrium hω hpe herc

/-- Bilbiie, Ch 3, p. 11: the TANK multiplier as rounds of spending: for `0 < β(1-λχ) < 1` and
`p < 1`, `∑ₙ ωⁿ Ω_D = Ω`. -/
theorem nkc_hasSum_rounds {σ β p lam χ : ℝ} (hb0 : 0 < β * (1 - lam * χ))
    (hb1 : β * (1 - lam * χ) < 1) (hp : p < 1) :
    HasSum (fun n : ℕ => peSlope β p lam χ ^ n * peShift σ β p lam χ) (totalEffect σ p lam χ) := by
  have hβ : β ≠ 0 := fun h => by simp [h] at hb0
  have hlc : 1 - lam * χ ≠ 0 := fun h => by simp [h] at hb0
  have hβp : 1 - β * p * (1 - lam * χ) ≠ 0 := by nlinarith
  have := RANKCross.kc_hasSum_rounds (σ := eulerCoef σ lam χ) hb0 hb1 hp
  rw [← core_peSlope_eq_kc, ← core_peShift_eq_kc hlc, ← core_totalEffect_eq_kc hβ hlc hp.ne hβp]
    at this
  exact this

/-- Bilbiie, Ch 3, p. 11: for `σ > 0`, `p < 1`, `0 < λ < 1` and `λχ < 1`, TANK amplifies the
response to a rate cut relative to RANK (`Ω > σ/(1-p)`) iff `χ > 1` (countercyclical income
inequality); `λ < 1` is not needed. -/
theorem nkc_amplification_iff {σ p lam χ : ℝ} (hσ : 0 < σ) (hp : p < 1) (h0 : 0 < lam)
    (hlc : lam * χ < 1) : σ / (1 - p) < totalEffect σ p lam χ ↔ 1 < χ := by
  have hK : 0 < σ / (1 - p) := div_pos hσ (by linarith)
  unfold totalEffect
  rw [lt_mul_iff_one_lt_right hK, one_lt_div (by linarith)]
  constructor
  · intro h; by_contra hc; nlinarith [not_lt.mp hc]
  · intro h; nlinarith

/-- Bilbiie, Ch 3, p. 11: under the same conditions TANK dampens the response relative to RANK
(`Ω < σ/(1-p)`) iff `χ < 1` (procyclical income inequality). -/
theorem nkc_dampening_iff {σ p lam χ : ℝ} (hσ : 0 < σ) (hp : p < 1) (h0 : 0 < lam)
    (hlc : lam * χ < 1) : totalEffect σ p lam χ < σ / (1 - p) ↔ χ < 1 := by
  have hK : 0 < σ / (1 - p) := div_pos hσ (by linarith)
  unfold totalEffect
  rw [mul_lt_iff_lt_one_right hK, div_lt_one (by linarith)]
  constructor
  · intro h; by_contra hc; nlinarith [not_lt.mp hc]
  · intro h; nlinarith

/-- Bilbiie, Ch 3, p. 11 (at fixed `χ`): `Ω(λ₂) - Ω(λ₁) = σ/(1-p) · (χ-1)(λ₂-λ₁)/((1-λ₁χ)(1-λ₂χ))`.
-/
theorem nkc_totalEffect_sub_fixed_chi {σ p l1 l2 χ : ℝ} (h1 : 1 - l1 * χ ≠ 0)
    (h2 : 1 - l2 * χ ≠ 0) :
    totalEffect σ p l2 χ - totalEffect σ p l1 χ =
      σ / (1 - p) * ((χ - 1) * (l2 - l1) / ((1 - l1 * χ) * (1 - l2 * χ))) := by
  unfold totalEffect
  rw [← mul_sub]
  congr 1
  set D1 := 1 - l1 * χ with hD1
  set D2 := 1 - l2 * χ with hD2
  field_simp
  rw [hD1, hD2]
  ring

/-- Bilbiie, Ch 3, p. 11: holding `χ` fixed (`σ > 0`, `p < 1`, `λ₁ < λ₂`, `λᵢχ < 1`), the total
effect `Ω` is larger at the larger hand-to-mouth share iff `χ > 1`. -/
theorem nkc_totalEffect_lt_iff_fixed_chi {σ p l1 l2 χ : ℝ} (hσ : 0 < σ) (hp : p < 1)
    (hl : l1 < l2) (h1 : l1 * χ < 1) (h2 : l2 * χ < 1) :
    totalEffect σ p l1 χ < totalEffect σ p l2 χ ↔ 1 < χ := by
  have hK : 0 < σ / (1 - p) := div_pos hσ (by linarith)
  have hD : 0 < (1 - l1 * χ) * (1 - l2 * χ) := mul_pos (by linarith) (by linarith)
  rw [← sub_pos, nkc_totalEffect_sub_fixed_chi (by linarith) (by linarith),
    mul_pos_iff_of_pos_left hK, div_pos_iff_of_pos_right hD,
    mul_pos_iff_of_pos_right (by linarith), sub_pos]

/-- Bilbiie, Ch 3, p. 11 (at fixed `χ`): `∂Ω/∂λ = σ/(1-p) · (χ-1)/(1-λχ)²`, positive iff
`χ > 1` (for `σ/(1-p) > 0`). -/
theorem nkc_totalEffect_hasDerivAt_fixed_chi {σ p χ l : ℝ} (hl : 1 - l * χ ≠ 0) :
    HasDerivAt (fun l => totalEffect σ p l χ) (σ / (1 - p) * ((χ - 1) / (1 - l * χ) ^ 2)) l := by
  have hf : HasDerivAt (fun l : ℝ => 1 - l) (-1) l := by
    simpa using (hasDerivAt_id l).const_sub 1
  have hg : HasDerivAt (fun l : ℝ => 1 - l * χ) (-χ) l := by
    simpa using ((hasDerivAt_id l).mul_const χ).const_sub 1
  have := (hf.div hg hl).const_mul (σ / (1 - p))
  convert this using 1
  · funext y
    simp only [totalEffect, Pi.div_apply]
  · ring

/-- Bilbiie, Ch 3, pp. 7, 11 (fixed `τ^D`): with `χ = 1 + ϕ(1 - τ^D/λ)` and `λ ≠ 0`,
`Ω = σ/(1-p) · (1-λ)/(1 + ϕτ^D - λ(1+ϕ))`. -/
theorem nkc_totalEffect_fixed_tau {σ p ϕ τD l : ℝ} (hl : l ≠ 0) :
    totalEffect σ p l (chi ϕ τD l) = σ / (1 - p) * ((1 - l) / (1 + ϕ * τD - l * (1 + ϕ))) := by
  unfold totalEffect
  rw [show 1 - l * chi ϕ τD l = 1 + ϕ * τD - l * (1 + ϕ) by rw [core_lam_mul_chi hl]; ring]

/-- Bilbiie, Ch 3, p. 11 (fixed `τ^D`; survey item, checked numerically there, proved here):
holding the profit tax fixed, `∂Ω/∂λ = σ/(1-p) · ϕ(1-τ^D)/(1 + ϕτ^D - λ(1+ϕ))²` (`λ ≠ 0`,
`1 - λχ ≠ 0`). -/
theorem nkc_fixed_tau_hasDerivAt {σ p ϕ τD l : ℝ} (hl : l ≠ 0)
    (hD : 1 + ϕ * τD - l * (1 + ϕ) ≠ 0) :
    HasDerivAt (fun l => totalEffect σ p l (chi ϕ τD l))
      (σ / (1 - p) * (ϕ * (1 - τD) / (1 + ϕ * τD - l * (1 + ϕ)) ^ 2)) l := by
  have hf : HasDerivAt (fun l : ℝ => 1 - l) (-1) l := by
    simpa using (hasDerivAt_id l).const_sub 1
  have hg : HasDerivAt (fun l : ℝ => 1 + ϕ * τD - l * (1 + ϕ)) (-(1 + ϕ)) l := by
    simpa using ((hasDerivAt_id l).mul_const (1 + ϕ)).const_sub (1 + ϕ * τD)
  have h := (hf.div hg hD).const_mul (σ / (1 - p))
  have h' : HasDerivAt (fun l => σ / (1 - p) * ((1 - l) / (1 + ϕ * τD - l * (1 + ϕ))))
      (σ / (1 - p) * (ϕ * (1 - τD) / (1 + ϕ * τD - l * (1 + ϕ)) ^ 2)) l := by
    convert h using 1
    ring
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hl] with y hy
  exact nkc_totalEffect_fixed_tau hy

/-- Bilbiie, Ch 3, p. 11 (fixed `τ^D`): for `ϕ > 0`, `σ > 0`, `p < 1` and `1 - λχ ≠ 0`,
`sign(∂Ω/∂λ) = sign(1 - τ^D)`: the hand-to-mouth share raises the total effect iff `τ^D < 1`,
whatever the sign of `χ - 1`. -/
theorem nkc_fixed_tau_sign {σ p ϕ τD l : ℝ} (hσ : 0 < σ) (hp : p < 1) (hϕ : 0 < ϕ)
    (hD : 1 + ϕ * τD - l * (1 + ϕ) ≠ 0) :
    SignType.sign (σ / (1 - p) * (ϕ * (1 - τD) / (1 + ϕ * τD - l * (1 + ϕ)) ^ 2)) =
      SignType.sign (1 - τD) := by
  have hK : 0 < σ / (1 - p) * ϕ / (1 + ϕ * τD - l * (1 + ϕ)) ^ 2 :=
    div_pos (mul_pos (div_pos hσ (by linarith)) hϕ) (by positivity)
  rw [show σ / (1 - p) * (ϕ * (1 - τD) / (1 + ϕ * τD - l * (1 + ϕ)) ^ 2) =
      σ / (1 - p) * ϕ / (1 + ϕ * τD - l * (1 + ϕ)) ^ 2 * (1 - τD) by ring,
    sign_mul, sign_pos hK, one_mul]

/-- Bilbiie, Ch 3, p. 11 (fixed `τ^D`): for `0 < λ₁ < λ₂`, `ϕ > 0`, `σ > 0`, `p < 1` and
`1 - λᵢχ(λᵢ) > 0`, the total effect is larger at `λ₂` iff `τ^D < 1`. -/
theorem nkc_fixed_tau_lt_iff {σ p ϕ τD l1 l2 : ℝ} (hσ : 0 < σ) (hp : p < 1) (hϕ : 0 < ϕ)
    (h0 : 0 < l1) (hl : l1 < l2) (h1 : 0 < 1 + ϕ * τD - l1 * (1 + ϕ))
    (h2 : 0 < 1 + ϕ * τD - l2 * (1 + ϕ)) :
    totalEffect σ p l1 (chi ϕ τD l1) < totalEffect σ p l2 (chi ϕ τD l2) ↔ τD < 1 := by
  have hK : 0 < σ / (1 - p) := div_pos hσ (by linarith)
  rw [nkc_totalEffect_fixed_tau h0.ne', nkc_totalEffect_fixed_tau (by linarith : l2 ≠ 0),
    ← sub_pos, ← mul_sub, mul_pos_iff_of_pos_left hK]
  rw [show (1 - l2) / (1 + ϕ * τD - l2 * (1 + ϕ)) - (1 - l1) / (1 + ϕ * τD - l1 * (1 + ϕ)) =
      ϕ * (l2 - l1) * (1 - τD) /
        ((1 + ϕ * τD - l1 * (1 + ϕ)) * (1 + ϕ * τD - l2 * (1 + ϕ))) by
    set D1 := 1 + ϕ * τD - l1 * (1 + ϕ) with hD1
    set D2 := 1 + ϕ * τD - l2 * (1 + ϕ) with hD2
    field_simp
    rw [hD1, hD2]
    ring]
  rw [div_pos_iff_of_pos_right (mul_pos h1 h2),
    mul_pos_iff_of_pos_left (mul_pos hϕ (by linarith)), sub_pos]

/-- Bilbiie, Ch 3, p. 11 (fixed `τ^D`, an instance): with `ϕ = 1`, `τ^D = 9/10`, the
hand-to-mouth income elasticity is below one at `λ = 3/5` and at `λ = 7/10` (dampening relative to
RANK), yet `Ω` is larger at `λ = 7/10`: at fixed `τ^D`, "increasing in `λ`" does not need
`χ > 1`. -/
theorem nkc_fixed_tau_example {σ p : ℝ} (hσ : 0 < σ) (hp : p < 1) :
    chi 1 (9 / 10) (3 / 5) < 1 ∧ chi 1 (9 / 10) (7 / 10) < 1 ∧
      totalEffect σ p (3 / 5) (chi 1 (9 / 10) (3 / 5)) <
        totalEffect σ p (7 / 10) (chi 1 (9 / 10) (7 / 10)) := by
  refine ⟨by unfold chi; norm_num, by unfold chi; norm_num, ?_⟩
  exact (nkc_fixed_tau_lt_iff hσ hp one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mpr (by norm_num)

/-- Bilbiie, Ch 3, p. 12: `ω` depends on `(λ, χ)` only through `λχ`:
`ω(λ₂,χ₂) - ω(λ₁,χ₁) = β(1-p)(λ₂χ₂ - λ₁χ₁)/(D₁D₂)` with `Dᵢ = 1 - βp(1-λᵢχᵢ)`. -/
theorem nkc_peSlope_sub {β p l1 l2 χ1 χ2 : ℝ} (h1 : 1 - β * p * (1 - l1 * χ1) ≠ 0)
    (h2 : 1 - β * p * (1 - l2 * χ2) ≠ 0) :
    peSlope β p l2 χ2 - peSlope β p l1 χ1 = β * (1 - p) * (l2 * χ2 - l1 * χ1) /
      ((1 - β * p * (1 - l1 * χ1)) * (1 - β * p * (1 - l2 * χ2))) := by
  unfold peSlope
  set D1 := 1 - β * p * (1 - l1 * χ1) with hD1
  set D2 := 1 - β * p * (1 - l2 * χ2) with hD2
  field_simp
  rw [hD1, hD2]
  ring

/-- Bilbiie, Ch 3, p. 12: for `β(1-p) > 0` and positive denominators, `ω` is strictly increasing
in `λχ`: `ω(λ₁,χ₁) < ω(λ₂,χ₂) ↔ λ₁χ₁ < λ₂χ₂`. -/
theorem nkc_peSlope_lt_iff {β p l1 l2 χ1 χ2 : ℝ} (hβp : 0 < β * (1 - p))
    (h1 : 0 < 1 - β * p * (1 - l1 * χ1)) (h2 : 0 < 1 - β * p * (1 - l2 * χ2)) :
    peSlope β p l1 χ1 < peSlope β p l2 χ2 ↔ l1 * χ1 < l2 * χ2 := by
  rw [← sub_pos, nkc_peSlope_sub h1.ne' h2.ne', div_pos_iff_of_pos_right (mul_pos h1 h2),
    mul_pos_iff_of_pos_left hβp, sub_pos]

/-- Bilbiie, Ch 3, p. 12 (corrected): holding `χ` fixed (`λ₁ < λ₂`), the indirect share `ω`
rises with the hand-to-mouth share iff `χ > 0` — not "regardless of the value of `χ`". -/
theorem nkc_indirect_share_fixed_chi {β p l1 l2 χ : ℝ} (hβp : 0 < β * (1 - p)) (hl : l1 < l2)
    (h1 : 0 < 1 - β * p * (1 - l1 * χ)) (h2 : 0 < 1 - β * p * (1 - l2 * χ)) :
    peSlope β p l1 χ < peSlope β p l2 χ ↔ 0 < χ := by
  rw [nkc_peSlope_lt_iff hβp h1 h2, ← sub_pos, ← sub_mul, mul_pos_iff_of_pos_left (by linarith)]

/-- Bilbiie, Ch 3, p. 12 (counterexample): at `β = 1/2`, `p = 0` and fixed `χ = -1` (attained by
`ϕ = 2`, `τ^D = 1`, `λ = 1/2`), the indirect share falls from `1/2` at `λ = 0` to `1/4` at
`λ = 1/2`. -/
theorem nkc_indirect_share_counterexample :
    chi 2 1 (1 / 2) = -1 ∧ peSlope (1 / 2) 0 0 (-1) = 1 / 2 ∧
      peSlope (1 / 2) 0 (1 / 2) (-1) = 1 / 4 := by
  refine ⟨by unfold chi; norm_num, by unfold peSlope; norm_num, by unfold peSlope; norm_num⟩

/-- Bilbiie, Ch 3, p. 12 (true version): holding the profit tax `τ^D` fixed, with `ϕ ≥ 0`,
`β(1-p) > 0` and `0 < λ₁ < λ₂`, the indirect share always rises with `λ`, whatever `χ`. -/
theorem nkc_indirect_share_fixed_tau {β p ϕ τD l1 l2 : ℝ} (hβp : 0 < β * (1 - p)) (hϕ : 0 ≤ ϕ)
    (h0 : 0 < l1) (hl : l1 < l2) (h1 : 0 < 1 - β * p * (1 - l1 * chi ϕ τD l1))
    (h2 : 0 < 1 - β * p * (1 - l2 * chi ϕ τD l2)) :
    peSlope β p l1 (chi ϕ τD l1) < peSlope β p l2 (chi ϕ τD l2) := by
  rw [nkc_peSlope_lt_iff hβp h1 h2, core_lam_mul_chi h0.ne',
    core_lam_mul_chi (by linarith : l2 ≠ 0)]
  nlinarith

/-- Bilbiie, Ch 3, p. 12: TANK is "more general equilibrium" than RANK (`ω_TANK > ω_RANK`) iff
`χ > 0` (for `λ > 0`, `β(1-p) > 0`, positive denominators). -/
theorem nkc_more_ge_than_rank {β p lam χ : ℝ} (hβp : 0 < β * (1 - p)) (h0 : 0 < lam)
    (h1 : 0 < 1 - β * p) (h2 : 0 < 1 - β * p * (1 - lam * χ)) :
    peSlope β p 0 χ < peSlope β p lam χ ↔ 0 < χ := by
  exact nkc_indirect_share_fixed_chi hβp h0 (by simpa using h1) h2

/-- Bilbiie, Ch 3, p. 12: `ω = Ω_I/Ω` is the indirect share (`Ω_I = Ω - Ω_D`) and
`Ω_D/Ω = 1 - ω` the direct share (`Ω ≠ 0`, `ω ≠ 1`). -/
theorem nkc_shares {σ β p lam χ : ℝ} (hβ : β ≠ 0) (hlc : 1 - lam * χ ≠ 0) (hp : p ≠ 1)
    (hβp : 1 - β * p * (1 - lam * χ) ≠ 0) (hω : peSlope β p lam χ ≠ 1)
    (hΩ : totalEffect σ p lam χ ≠ 0) :
    peSlope β p lam χ = (totalEffect σ p lam χ - peShift σ β p lam χ) / totalEffect σ p lam χ ∧
      peShift σ β p lam χ / totalEffect σ p lam χ = 1 - peSlope β p lam χ := by
  have h1 : 1 - peSlope β p lam χ ≠ 0 := sub_ne_zero.mpr (Ne.symm hω)
  have hdiv := core_totalEffect_eq_div (σ := σ) hβ hlc hp hβp
  have hD : peShift σ β p lam χ = (1 - peSlope β p lam χ) * totalEffect σ p lam χ := by
    rw [hdiv]; field_simp
  constructor
  · rw [hD]; field_simp; ring
  · rw [hD]; field_simp

/-- Bilbiie, Ch 3, p. 12: for purely transitory shocks (`p = 0`),
`ω = 1 - β(1-λχ) = λχ + (1-β)(1-λχ)`. -/
theorem nkc_omega_iid (β lam χ : ℝ) :
    peSlope β 0 lam χ = lam * χ + (1 - β) * (1 - lam * χ) := by
  unfold peSlope
  simp only [mul_zero, zero_mul, sub_zero, div_one]
  ring

/-- Bilbiie, Ch 3, p. 12 (corrected): for `p = 0`, `ω` equals the "aggregate MPC" `λχ` iff
`β = 1` or `λχ = 1`; so for `β < 1` and `λχ < 1` it is never "literally identical" to `λχ`
(it exceeds it by `(1-β)(1-λχ) > 0`). -/
theorem nkc_omega_iid_eq_iff (β lam χ : ℝ) :
    peSlope β 0 lam χ = lam * χ ↔ β = 1 ∨ lam * χ = 1 := by
  rw [nkc_omega_iid, add_eq_left, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)),
    eq_comm (a := (1 : ℝ))]

/-- Bilbiie, Ch 3, p. 12: what is true of "literally identical": for `p = 0`, `ω → λχ` as
`β → 1`. -/
theorem nkc_omega_iid_tendsto (lam χ : ℝ) :
    Tendsto (fun β => peSlope β 0 lam χ) (𝓝 1) (𝓝 (lam * χ)) := by
  have h : (fun β => peSlope β 0 lam χ) = fun β => lam * χ + (1 - β) * (1 - lam * χ) := by
    funext β; exact nkc_omega_iid β lam χ
  rw [h]
  have : Tendsto (fun β : ℝ => lam * χ + (1 - β) * (1 - lam * χ)) (𝓝 1)
      (𝓝 (lam * χ + (1 - 1) * (1 - lam * χ))) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.sub tendsto_id).mul tendsto_const_nhds)
  simpa using this

/-- Bilbiie, Ch 3, pp. 12–13: the direct (intertemporal-substitution) effect is weaker in TANK
than in RANK, `Ω_D(λ) < Ω_D(0)`, iff `1 - βp(1-χ) > 0` (for `λ > 0`, `σβ > 0` and positive
denominators); this holds e.g. whenever `χ ≥ 0`, `0 ≤ βp < 1`. -/
theorem nkc_direct_lt_rank_iff {σ β p lam χ : ℝ} (hσβ : 0 < σ * β) (h0 : 0 < lam)
    (hD0 : 0 < 1 - β * p) (hD : 0 < 1 - β * p * (1 - lam * χ)) :
    peShift σ β p lam χ < peShift σ β p 0 χ ↔ 0 < 1 - β * p * (1 - χ) := by
  have e : peShift σ β p 0 χ - peShift σ β p lam χ =
      σ * β * lam * (1 - β * p * (1 - χ)) / ((1 - β * p) * (1 - β * p * (1 - lam * χ))) := by
    unfold peShift
    simp only [zero_mul, sub_zero, mul_one]
    field_simp
    ring
  rw [← sub_pos, e, div_pos_iff_of_pos_right (mul_pos hD0 hD),
    mul_pos_iff_of_pos_left (mul_pos hσβ h0)]

end Bilbiie.TANK
