/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBTHANK.AggregateEuler
import KeynesianStickyPrices.ForwardSolution
import Mathlib.Analysis.Real.Sqrt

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
