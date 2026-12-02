/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBTANK.Core

/-!
# Deriving aggregate demand in TANK

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 3, "Two-Agent New Keynesian Model" and
"Deriving Aggregate Demand in TANK", pp. 2–8, Table 1. From the log-linear equilibrium conditions
(the hand-to-mouth budget `c^H = w + n^H + (τ^D/λ) d`, labour supply `ϕ n^j = w - σ⁻¹ c^j`,
profits `d = -w`, goods and labour market clearing and `y = n`) the hand-to-mouth consume
`c^H = χ y` with `χ = 1 + ϕ(1 - τ^D/λ)`, the savers `c^S = (1-λχ)/(1-λ) y`, and income
inequality is `γ^y = (1-χ)/(1-λ) y` (eq. (1)).

## Main results

* `ad_agg_labour`, `ad_wage` (p. 4): the aggregate labour supply `ϕ n = w - σ⁻¹ c` and
  `w = (ϕ + σ⁻¹) c`.
* `ad_profits_countercyclical` (p. 3, correction): `d = -(ϕ+σ⁻¹) c`, so profits are
  countercyclical (the book prints "procyclical").
* `ad_hand_to_mouth_budget`, `ad_cH_eq_chi` (p. 5): `(1+(ϕσ)⁻¹) c^H = (1 - τ^D/λ + ϕ⁻¹) w` and
  `c^H = y^H = χ y`; the second needs only `ϕ + σ⁻¹ ≠ 0`, so it also covers `ϕ = 0`.
* `ad_cS_eq`, `eq_3_1` (p. 6): `c^S = (1-λχ)/(1-λ) y` and `γ^y = (1-χ)/(1-λ) y`.
* `ad_saverCoef_lt_one_iff`, `ad_countercyclical_iff`, `ad_procyclical_iff` (p. 6): the saver
  elasticity is below one iff `χ > 1`; inequality is countercyclical iff `χ > 1`, procyclical iff
  `χ < 1`.
* `ad_chi_strictAnti` (p. 7): `χ` falls strictly with the profit tax `τ^D` when `ϕ > 0`.
* `ad_campbell_mankiw` (pp. 7–8): at `χ = 1` both types move one-for-one and `γ^y = 0`.
* `ad_chi_neg_example` (p. 6): `χ` need not be positive (`ϕ = 2`, `τ^D = 1`, `λ = 1/2` give
  `χ = -1`).

## Departures

* p. 3: "profits will be procyclical" should be countercyclical (`ad_profits_countercyclical`).
* p. 5: the book divides by `ϕ`; `ad_cH_eq_chi` holds whenever `ϕ + σ⁻¹ ≠ 0`, including the
  Campbell–Mankiw case `ϕ = 0` discussed on p. 8.
-/

namespace Bilbiie.TANK

/-- Bilbiie, Ch 3, p. 4: aggregating the labour supplies `ϕ n^j = w - σ⁻¹ c^j` with weights
`λ`, `1-λ` gives the aggregate labour supply `ϕ n = w - σ⁻¹ c`. -/
theorem ad_agg_labour {ϕ σ lam w c cH cS n nH nS : ℝ} (hH : ϕ * nH = w - σ⁻¹ * cH)
    (hS : ϕ * nS = w - σ⁻¹ * cS) (hc : c = lam * cH + (1 - lam) * cS)
    (hn : n = lam * nH + (1 - lam) * nS) : ϕ * n = w - σ⁻¹ * c := by
  rw [hn, hc]
  linear_combination lam * hH + (1 - lam) * hS

/-- Bilbiie, Ch 3, p. 4: with the aggregate labour supply and `y = c = n`, the real wage is
`w = (ϕ + σ⁻¹) c`. -/
theorem ad_wage {ϕ σ w c n y : ℝ} (hn : ϕ * n = w - σ⁻¹ * c) (hyc : y = c) (hyn : y = n) :
    w = (ϕ + σ⁻¹) * c := by
  rw [← hyn, hyc] at hn
  linear_combination -hn

/-- Bilbiie, Ch 3, p. 3 (corrected): profits `d = -w` with `w = (ϕ+σ⁻¹) c` are
`d = -(ϕ+σ⁻¹) c`; for `ϕ ≥ 0`, `σ > 0` the coefficient is negative, so profits are
countercyclical (the book says "procyclical"): they fall whenever consumption rises. -/
theorem ad_profits_countercyclical {ϕ σ w c d : ℝ} (hϕ : 0 ≤ ϕ) (hσ : 0 < σ) (hd : d = -w)
    (hw : w = (ϕ + σ⁻¹) * c) : d = -(ϕ + σ⁻¹) * c ∧ -(ϕ + σ⁻¹) < 0 ∧ (0 < c → d < 0) := by
  have hpos : 0 < ϕ + σ⁻¹ := add_pos_of_nonneg_of_pos hϕ (inv_pos.mpr hσ)
  refine ⟨by rw [hd, hw]; ring, by linarith, fun hc => ?_⟩
  rw [hd, hw]
  nlinarith

/-- Bilbiie, Ch 3, p. 5: substituting the labour supply `ϕ n^H = w - σ⁻¹ c^H` and profits
`d = -w` into the hand-to-mouth budget `c^H = w + n^H + (τ^D/λ) d` gives
`(1 + (ϕσ)⁻¹) c^H = (1 - τ^D/λ + ϕ⁻¹) w` (for `ϕ ≠ 0`). -/
theorem ad_hand_to_mouth_budget {ϕ σ τD lam w cH nH d : ℝ} (hϕ : ϕ ≠ 0)
    (hb : cH = w + nH + τD / lam * d) (hls : ϕ * nH = w - σ⁻¹ * cH) (hd : d = -w) :
    (1 + (ϕ * σ)⁻¹) * cH = (1 - τD / lam + ϕ⁻¹) * w := by
  have hinv : ϕ⁻¹ * ϕ = 1 := inv_mul_cancel₀ hϕ
  linear_combination hb + ϕ⁻¹ * hls + τD / lam * hd - nH * hinv

/-- Bilbiie, Ch 3, p. 5: the hand-to-mouth budget, their labour supply, `d = -w`, the
aggregate labour supply and `y = c = n` give `c^H = χ y` with `χ = 1 + ϕ(1 - τ^D/λ)`, whenever
`ϕ + σ⁻¹ ≠ 0` (in particular also for `ϕ = 0`, where the book's division by `ϕ` fails). -/
theorem ad_cH_eq_chi {ϕ σ τD lam w c cH nH n d y : ℝ} (hden : ϕ + σ⁻¹ ≠ 0)
    (hb : cH = w + nH + τD / lam * d) (hls : ϕ * nH = w - σ⁻¹ * cH) (hd : d = -w)
    (hn : ϕ * n = w - σ⁻¹ * c) (hyc : y = c) (hyn : y = n) : cH = chi ϕ τD lam * y := by
  have hw := ad_wage hn hyc hyn
  have key : (ϕ + σ⁻¹) * (cH - chi ϕ τD lam * y) = 0 := by
    rw [hyc]
    unfold chi
    rw [hd] at hb
    linear_combination ϕ * hb + hls + (1 + ϕ * (1 - τD / lam)) * hw
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hden
  · linarith

/-- Bilbiie, Ch 3, p. 6: with `c^H = χ y`, `c = y` and `c = λc^H + (1-λ)c^S`, savers consume
`c^S = (1-λχ)/(1-λ) y` (for `λ ≠ 1`). -/
theorem ad_cS_eq {lam χ c y cH cS : ℝ} (hlam : lam ≠ 1) (hc : c = lam * cH + (1 - lam) * cS)
    (hH : cH = χ * y) (hyc : y = c) : cS = saverCoef lam χ * y := by
  rw [hyc] at hH ⊢
  exact core_saver_split hlam hc hH

/-- Bilbiie, Ch 3, eq. (1), p. 6: since each type consumes its income (`y^j = c^j`),
income inequality is `γ^y = y^S - y^H = (1-χ)/(1-λ) y` (for `λ ≠ 1`). -/
theorem eq_3_1 {lam χ y yH yS : ℝ} (hlam : lam ≠ 1) (hH : yH = χ * y)
    (hS : yS = saverCoef lam χ * y) : yS - yH = ineqCoef lam χ * y := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  rw [hH, hS]
  unfold saverCoef ineqCoef
  field_simp
  ring

/-- Bilbiie, Ch 3, p. 6: for `0 < λ < 1`, the elasticity of saver consumption to aggregate
income is below one iff `χ > 1`. -/
theorem ad_saverCoef_lt_one_iff {lam χ : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    saverCoef lam χ < 1 ↔ 1 < χ := by
  unfold saverCoef
  rw [div_lt_one (by linarith)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Bilbiie, Ch 3, p. 6: for `λ < 1`, income inequality is countercyclical (`γ^y` falls with
`y`) iff `χ > 1`. -/
theorem ad_countercyclical_iff {lam χ : ℝ} (hlam : lam < 1) : ineqCoef lam χ < 0 ↔ 1 < χ := by
  unfold ineqCoef
  rw [div_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inr ⟨by linarith, by linarith⟩

/-- Bilbiie, Ch 3, p. 6: for `λ < 1`, income inequality is procyclical iff `χ < 1`. -/
theorem ad_procyclical_iff {lam χ : ℝ} (hlam : lam < 1) : 0 < ineqCoef lam χ ↔ χ < 1 := by
  unfold ineqCoef
  rw [div_pos_iff_of_pos_right (by linarith)]
  constructor <;> intro h <;> linarith

/-- Bilbiie, Ch 3, p. 7: with `ϕ > 0` and `λ > 0`, `χ` is strictly decreasing in the profit
tax `τ^D`: more redistribution of profits makes the hand-to-mouth internalise the fall in
profits. -/
theorem ad_chi_strictAnti {ϕ lam : ℝ} (hϕ : 0 < ϕ) (hlam : 0 < lam) :
    StrictAnti fun τD => chi ϕ τD lam := by
  intro a b hab
  unfold chi
  have : a / lam < b / lam := div_lt_div_of_pos_right hab hlam
  nlinarith

/-- Bilbiie, Ch 3, pp. 7–8: in the Campbell–Mankiw benchmark `χ = 1` both types' consumption
moves one-for-one with aggregate income and income inequality is acyclical (`λ ≠ 1`). -/
theorem ad_campbell_mankiw {lam : ℝ} (hlam : lam ≠ 1) :
    saverCoef lam 1 = 1 ∧ ineqCoef lam 1 = 0 := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  refine ⟨?_, by simp [ineqCoef]⟩
  unfold saverCoef
  rw [mul_one, div_self h1]

/-- Bilbiie, Ch 3, p. 6 (side condition): `χ` can be negative: `ϕ = 2`, `τ^D = 1`, `λ = 1/2`
give `χ = -1` (then `λχ = -1/2 < 1`). -/
theorem ad_chi_neg_example : chi 2 1 (1 / 2) = -1 ∧ (1 / 2 : ℝ) * chi 2 1 (1 / 2) < 1 := by
  unfold chi
  norm_num

end Bilbiie.TANK
