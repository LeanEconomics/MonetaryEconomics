/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBLiquidity.DebtDynamics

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
