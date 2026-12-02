/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBLiquidity.DebtDynamics
import BLBTHANK.PriceLevel
import BLBTANK.Core

/-!
# Virtuous policies in HANK: the debt quantity rule

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 5, "Virtuous Policies in HANK: Debt Quantity
Rule", pp. 13–14. Taxes are lump sum, paid equally by both types and set residually from the
government budget `τ_t = β⁻¹b_t - b_{t+1}` (Ricardian fiscal policy); the nominal interest rate
is pegged and the government fixes the nominal quantity of debt, so that the real debt falls
when the price level rises.

The book states the aggregate Euler equation with debt and the determinacy claim without
derivation. Here both are derived. With the H income `χc_t` (and S income `(1-λχ)/(1-λ)c_t`),
the uniform tax and the log-linear bond flows of p. 7, the self-insurance Euler equation
aggregates to
`c_t = δE_tc_{t+1} - σ(1-λ)/(1-λχ) r_t + β⁻¹(1-λ-s)/(1-λχ) b_t
+ [λ + β⁻¹(1-λ-s)²/λ]/(1-λχ) b_{t+1} + (1-λ-s)/(1-λχ) E_t b_{t+2}`;
the printed equation is this one for gross-of-interest debt `b̂_t = β⁻¹b_t`.

For the price level we read the rule as `b_{t+1} = -νp_t`, `ν > 0` (real debt is the fixed
nominal debt deflated by the price level; `ν` is the debt-to-output ratio at which the rule is
linearised, a modelling choice the book leaves implicit), with the peg `i_t = 0`, so
`r_t = -(E_tp_{t+1} - p_t)`, and the static Phillips curve `p_t - p_{t-1} = κc_t`. Indexing is
that of the Ch 4 `PriceLevel` module: `p 0` is the given `p_{-1}`, the date-`t` price level is
`p (t+1)`, and `b t = -ν p t`.

## Main results

* `dr_agg_euler` (p. 13, derived): the aggregate Euler equation with debt.
* `dr_printed_rescaled`, `dr_printed_ne` (p. 13): the printed equation holds for `b̂ = β⁻¹b`;
  in the p. 7 notation its `b_t` coefficient lacks `β⁻¹` (whenever `λ + s ≠ 1`, `β ≠ 1`).
* `dr_price_eq` (p. 13): the second-order equation
  `A₂E_tp_{t+1} - A₁p_t + A₀p_{t-1} = 0`, `A₂ = v₀ - κνk₃`, `A₁ = 1 + v₀ + κνk₂`,
  `A₀ = 1 - κνk₁`, `v₀ = δ + κσ(1-λ)/(1-λχ)` (the Ch 4 `v0`).
* `dr_coef_sum`, `dr_char_one` (p. 14): `k₁ + k₂ + k₃ = (1-s)/((1-λχ)β)·(β - 1 + (1-s)/λ)`, so
  the characteristic polynomial at one is `-κν` times this over `A₂`: negative exactly under
  condition (1).
* `dr_saddle_iff` (p. 14, derived): with `A₂ > 0`, `A₀ > 0`, the roots are `0 < μ₁ < 1 < μ₂`
  iff condition (1); `dr_determinate`: then the price level has exactly one bounded solution
  from every initial price level (the Ch 4 `pl_determinate`).
* `dr_indeterminate`: two distinct roots in `(-1, 1)` give two bounded solutions (what a
  failure of the saddle configuration can lead to).
* `dr_nu_zero`: without the debt rule (`ν = 0`) one is a characteristic root.
* `dr_instance` (p. 14, "even in the case with countercyclical inequality"): at `χ = 3/2 > 1`
  (with `δ = 3/2`, `v₀ = 17/10 > 1`, so a peg alone is indeterminate) the hypotheses hold.

## Departures

* p. 13: the aggregate Euler equation is printed for `b̂ = β⁻¹b`, not the `b` of p. 7.
* p. 14: "the condition for determinacy can be shown to be the same as (1)" is derived under
  the explicit reading `b_{t+1} = -νp_t` and the sign conditions `A₂ > 0`, `A₀ > 0` (which hold
  for small `ν` whenever `v₀ > 0`); without them the root count can change.
-/

namespace Bilbiie.Liquidity

open Cochrane.KeynesianStickyPrices Bilbiie.THANK Bilbiie.TANK

/-- Bilbiie, Ch 5, p. 13: the coefficient on `b_t` in the aggregate Euler equation with debt,
`β⁻¹(1-λ-s)/(1-λχ)`. -/
noncomputable def drK1 (s lam β χ : ℝ) : ℝ := β⁻¹ * (1 - lam - s) / (1 - lam * χ)

/-- Bilbiie, Ch 5, p. 13: the coefficient on `b_{t+1}`, `[λ + β⁻¹(1-λ-s)²/λ]/(1-λχ)`. -/
noncomputable def drK2 (s lam β χ : ℝ) : ℝ :=
  (lam + β⁻¹ * ((1 - lam - s) ^ 2 / lam)) / (1 - lam * χ)

/-- Bilbiie, Ch 5, p. 13: the coefficient on `E_t b_{t+2}`, `(1-λ-s)/(1-λχ)`. -/
noncomputable def drK3 (s lam χ : ℝ) : ℝ := (1 - lam - s) / (1 - lam * χ)

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 5, p. 13 (derived): with uniform lump-sum taxes `τ_t = β⁻¹b_t - b_{t+1}`, the
budgets `c^H_t = χc_t - τ_t + β⁻¹(1-s)/λ b_t`,
`c^S_t = (1-λχ)/(1-λ)c_t - τ_t + β⁻¹s/(1-λ) b_t - b_{t+1}/(1-λ)` and the self-insurance Euler
equation give the aggregate Euler equation
`c_t = δE_tc_{t+1} - σ(1-λ)/(1-λχ)r_t + k₁b_t + k₂b_{t+1} + k₃E_tb_{t+2}`
(`λ ∉ {0, 1}`, `λχ ≠ 1`). -/
theorem dr_agg_euler {s σ lam β χ : ℝ} (hl : lam ≠ 0) (hl1 : 1 - lam ≠ 0)
    (hlc : 1 - lam * χ ≠ 0) {c cH cS b τ r : ℕ → Ω → ℝ}
    (hpre : ∀ t, 𝔼.E t (b (t + 1)) = b (t + 1)) (hτ : ∀ t, τ t = β⁻¹ • b t - b (t + 1))
    (hH : ∀ t, cH t = χ • c t - τ t + (β⁻¹ * ((1 - s) / lam)) • b t)
    (hS : ∀ t, cS t = ((1 - lam * χ) / (1 - lam)) • c t - τ t + (β⁻¹ * (s / (1 - lam))) • b t -
      (1 / (1 - lam)) • b (t + 1))
    (heu : ∀ t, cS t = s • 𝔼.E t (cS (t + 1)) + (1 - s) • 𝔼.E t (cH (t + 1)) - σ • r t)
    (t : ℕ) :
    c t = delta s lam χ • 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t + drK1 s lam β χ • b t +
      drK2 s lam β χ • b (t + 1) + drK3 s lam χ • 𝔼.E t (b (t + 2)) := by
  have e := heu t
  rw [hS t, hS (t + 1), hH (t + 1), hτ t, hτ (t + 1)] at e
  simp only [map_sub, map_add, map_smul, hpre t] at e
  funext ω
  have e1 := congrFun e ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 ⊢
  unfold delta eulerCoef drK1 drK2 drK3
  linear_combination (norm := (field_simp; ring)) ((1 - lam) / (1 - lam * χ)) * e1

/-- Bilbiie, Ch 5, p. 13: the printed aggregate Euler equation is the derived one written for
gross-of-interest debt `b̂_t = β⁻¹b_t`: the debt terms `k₁b_t + k₂b_{t+1} + k₃E_tb_{t+2}` equal
`(1-λ-s)/(1-λχ) b̂_t + [λβ/(1-λχ) + (1-λ-s)/(1-λχ)((1-s)/λ - 1)] b̂_{t+1}
+ (1-λ-s)/(1-λχ) β E_t b̂_{t+2}` (for `β ≠ 0`, `λ ≠ 0`). -/
theorem dr_printed_rescaled {s lam β χ b0 b1 b2 : ℝ} (hβ : β ≠ 0) (hl : lam ≠ 0) :
    drK1 s lam β χ * b0 + drK2 s lam β χ * b1 + drK3 s lam χ * b2 =
      (1 - lam - s) / (1 - lam * χ) * (β⁻¹ * b0) +
        (lam / (1 - lam * χ) * β + (1 - lam - s) / (1 - lam * χ) * ((1 - s) / lam - 1)) *
          (β⁻¹ * b1) + (1 - lam - s) / (1 - lam * χ) * β * (β⁻¹ * b2) := by
  unfold drK1 drK2 drK3
  field_simp
  ring

/-- Bilbiie, Ch 5, p. 13 (printed error): in the notation of p. 7 (`b` net of interest) the
printed coefficient on `b_t`, `(1-λ-s)/(1-λχ)`, differs from the derived `β⁻¹(1-λ-s)/(1-λχ)`
whenever `λ + s ≠ 1`, `β ≠ 1` and `λχ ≠ 1`. -/
theorem dr_printed_ne {s lam β χ : ℝ} (hls : 1 - lam - s ≠ 0) (hβ : β ≠ 1)
    (hlc : 1 - lam * χ ≠ 0) : (1 - lam - s) / (1 - lam * χ) ≠ drK1 s lam β χ := by
  unfold drK1
  intro h
  rw [div_eq_div_iff hlc hlc] at h
  have h2 : (1 - lam - s) * (1 - lam * χ) * (1 - β⁻¹) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact (mul_ne_zero hls hlc) h3
  · apply hβ
    have : β⁻¹ = 1 := by linarith
    rw [inv_eq_one] at this
    exact this

/-- Bilbiie, Ch 5, p. 13: with the static Phillips curve `p_t - p_{t-1} = κc_t`, the peg
(`r_t = -(E_tp_{t+1} - p_t)`) and the debt rule `b_t = -νp_{t-1}`, the aggregate Euler equation
`c_t = δE_tc_{t+1} - a r_t + k₁b_t + k₂b_{t+1} + k₃E_tb_{t+2}` becomes the second-order equation
`(v₀ - κνk₃)E_tp_{t+1} - (1 + v₀ + κνk₂)p_t + (1 - κνk₁)p_{t-1} = 0`, `v₀ = δ + κa`
(indices shifted: `p (t+1)` is the date-`t` price level). -/
theorem dr_price_eq {δ a κ ν k1 k2 k3 : ℝ} {c p b r : ℕ → Ω → ℝ}
    (hadp : ∀ t, 𝔼.E t (p (t + 1)) = p (t + 1))
    (heu : ∀ t, c t = δ • 𝔼.E t (c (t + 1)) - a • r t + k1 • b t + k2 • b (t + 1) +
      k3 • 𝔼.E t (b (t + 2)))
    (hpc : ∀ t, p (t + 1) - p t = κ • c t) (hpeg : ∀ t, r t = -(𝔼.E t (p (t + 2)) - p (t + 1)))
    (hrule : ∀ t, b t = -ν • p t) (t : ℕ) :
    (δ + κ * a - κ * ν * k3) • 𝔼.E t (p (t + 2)) - (1 + (δ + κ * a) + κ * ν * k2) • p (t + 1) +
      (1 - κ * ν * k1) • p t = 0 := by
  have hEc : 𝔼.E t (p (t + 2)) - p (t + 1) = κ • 𝔼.E t (c (t + 1)) := by
    have h := hpc (t + 1)
    rw [← map_smul, ← h, map_sub, hadp t]
  have e := heu t
  rw [hpeg t, hrule t, hrule (t + 1), hrule (t + 2), map_smul] at e
  funext ω
  have e1 := congrFun e ω
  have e2 := congrFun (hpc t) ω
  have e3 := congrFun hEc ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
    Pi.zero_apply] at e1 e2 e3 ⊢
  linear_combination (-κ) * e1 - e2 + δ * e3

/-- Bilbiie, Ch 5, p. 14: `k₁ + k₂ + k₃ = (1-s)/((1-λχ)β)·(β - 1 + (1-s)/λ)` (for `β ≠ 0`,
`λ ≠ 0`, `λχ ≠ 1`): condition (1) appears as the sign of the sum of the debt coefficients. -/
theorem dr_coef_sum {s lam β χ : ℝ} (hβ : β ≠ 0) (hl : lam ≠ 0) (hlc : 1 - lam * χ ≠ 0) :
    drK1 s lam β χ + drK2 s lam β χ + drK3 s lam χ =
      (1 - s) / ((1 - lam * χ) * β) * (β - 1 + (1 - s) / lam) := by
  unfold drK1 drK2 drK3
  field_simp
  ring

/-- Bilbiie, Ch 5, p. 14: the characteristic polynomial `x² - Tx + D` of the normalised price
equation (`T = A₁/A₂`, `D = A₀/A₂`, `A₂ = v₀ - κνk₃`, `A₁ = 1 + v₀ + κνk₂`, `A₀ = 1 - κνk₁`)
satisfies `1 - T + D = -κν(k₁ + k₂ + k₃)/A₂`. -/
theorem dr_char_one {v κ ν k1 k2 k3 : ℝ} (hA2 : v - κ * ν * k3 ≠ 0) :
    1 - (1 + v + κ * ν * k2) / (v - κ * ν * k3) + (1 - κ * ν * k1) / (v - κ * ν * k3) =
      -(κ * ν * (k1 + k2 + k3)) / (v - κ * ν * k3) := by
  field_simp
  ring

/-- Bilbiie, Ch 5, p. 14 (derived): with `A₂ > 0`, `A₀ > 0`, `κν > 0`, `0 < s < 1`, `λ > 0`,
`λχ < 1` and `β > 0`, the price equation has a saddle root configuration `0 < μ₁ < 1 < μ₂` iff
condition (1) `(1-s)/λ > 1-β`, the condition for positive liquidity demand. -/
theorem dr_saddle_iff {s σ lam β χ κ ν : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hlc : lam * χ < 1) (hβ : 0 < β) (hκν : 0 < κ * ν)
    (hA2 : 0 < v0 s σ lam χ κ - κ * ν * drK3 s lam χ) (hA0 : 0 < 1 - κ * ν * drK1 s lam β χ) :
    (∃ μ1 μ2 : ℝ, 0 < μ1 ∧ μ1 < 1 ∧ 1 < μ2 ∧
      μ1 + μ2 = (1 + v0 s σ lam χ κ + κ * ν * drK2 s lam β χ) /
        (v0 s σ lam χ κ - κ * ν * drK3 s lam χ) ∧
      μ1 * μ2 = (1 - κ * ν * drK1 s lam β χ) / (v0 s σ lam χ κ - κ * ν * drK3 s lam χ)) ↔
      1 - β < (1 - s) / lam := by
  have hm : 0 < 1 - lam * χ := by linarith
  have hsum := dr_coef_sum (s := s) hβ.ne' hl.ne' hm.ne'
  have h1 := dr_char_one (v := v0 s σ lam χ κ) (κ := κ) (ν := ν) (k1 := drK1 s lam β χ)
    (k2 := drK2 s lam β χ) (k3 := drK3 s lam χ) hA2.ne'
  have hc : 0 < (1 - s) / ((1 - lam * χ) * β) := div_pos (by linarith) (by positivity)
  constructor
  · rintro ⟨μ1, μ2, h0, h1', h2, hs, hp⟩
    have hP : 1 - (μ1 + μ2) + μ1 * μ2 < 0 := by nlinarith
    rw [hs, hp, h1, hsum] at hP
    rw [div_neg_iff] at hP
    rcases hP with ⟨-, hneg⟩ | ⟨hpos, -⟩
    · linarith
    · have : 0 < (1 - s) / ((1 - lam * χ) * β) * (β - 1 + (1 - s) / lam) := by
        have := neg_pos.mp (by linarith [hpos] : 0 < -(-(κ * ν *
          ((1 - s) / ((1 - lam * χ) * β) * (β - 1 + (1 - s) / lam)))))
        nlinarith
      have := (mul_pos_iff_of_pos_left hc).mp this
      linarith
  · intro hcond
    have hD : 0 < (1 - κ * ν * drK1 s lam β χ) / (v0 s σ lam χ κ - κ * ν * drK3 s lam χ) :=
      div_pos hA0 hA2
    have hneg : 1 - (1 + v0 s σ lam χ κ + κ * ν * drK2 s lam β χ) /
        (v0 s σ lam χ κ - κ * ν * drK3 s lam χ) +
        (1 - κ * ν * drK1 s lam β χ) / (v0 s σ lam χ κ - κ * ν * drK3 s lam χ) < 0 := by
      rw [h1, hsum]
      apply div_neg_of_neg_of_pos _ hA2
      have := mul_pos hc (by linarith : 0 < β - 1 + (1 - s) / lam)
      nlinarith
    exact pl_roots hD hneg

/-- Bilbiie, Ch 5, p. 14 (derived): under the debt quantity rule and a peg, with condition (1)
and `A₂ > 0`, `A₀ > 0`, the price level is determinate: from every bounded initial price level
known at date `0` there is exactly one bounded adapted solution of the normalised price
equation. -/
theorem dr_determinate {s σ lam β χ κ ν : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hlc : lam * χ < 1) (hβ : 0 < β) (hκν : 0 < κ * ν)
    (hA2 : 0 < v0 s σ lam χ κ - κ * ν * drK3 s lam χ) (hA0 : 0 < 1 - κ * ν * drK1 s lam β χ)
    (hcond : 1 - β < (1 - s) / lam) {p0 : Ω → ℝ} (hp0 : 𝔼.E 0 p0 = p0) {M : ℝ}
    (hM : ∀ ω, |p0 ω| ≤ M) :
    ∃! p : ℕ → Ω → ℝ, BoundedProc p ∧ (∀ t, 𝔼.E t (p (t + 1)) = p (t + 1)) ∧ p 0 = p0 ∧
      ∀ t, 𝔼.E t (p (t + 2)) - ((1 + v0 s σ lam χ κ + κ * ν * drK2 s lam β χ) /
        (v0 s σ lam χ κ - κ * ν * drK3 s lam χ)) • p (t + 1) +
        ((1 - κ * ν * drK1 s lam β χ) / (v0 s σ lam χ κ - κ * ν * drK3 s lam χ)) • p t = 0 := by
  obtain ⟨μ1, μ2, h0, h1, h2, hs, hp⟩ :=
    (dr_saddle_iff hs0 hs1 hl hlc hβ hκν hA2 hA0).mpr hcond
  have hD : 0 < (1 - κ * ν * drK1 s lam β χ) / (v0 s σ lam χ κ - κ * ν * drK3 s lam χ) :=
    div_pos hA0 hA2
  have hneg : 1 - (1 + v0 s σ lam χ κ + κ * ν * drK2 s lam β χ) /
      (v0 s σ lam χ κ - κ * ν * drK3 s lam χ) +
      (1 - κ * ν * drK1 s lam β χ) / (v0 s σ lam χ κ - κ * ν * drK3 s lam χ) < 0 := by
    rw [← hs, ← hp]; nlinarith
  exact pl_determinate 𝔼 hD hneg hp0 hM

/-- Bilbiie, Ch 5, p. 14: dividing the price equation by `A₂ ≠ 0` gives the normalised form
`E_tp_{t+1} - (A₁/A₂)p_t + (A₀/A₂)p_{t-1} = 0` used in `dr_determinate`. -/
theorem dr_price_eq_div {A2 A1 A0 : ℝ} (hA2 : A2 ≠ 0) {p : ℕ → Ω → ℝ} {t : ℕ}
    (h : A2 • 𝔼.E t (p (t + 2)) - A1 • p (t + 1) + A0 • p t = 0) :
    𝔼.E t (p (t + 2)) - (A1 / A2) • p (t + 1) + (A0 / A2) • p t = 0 := by
  funext ω
  have e := congrFun h ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e ⊢
  field_simp
  linear_combination e

/-- Bilbiie, Ch 5, p. 14: if the characteristic polynomial `x² - Tx + D` has two distinct real
roots in `(-1, 1)`, the price equation is indeterminate: `p ≡ 0` and `p_t = μ₂ᵗ - μ₁ᵗ` are two
bounded adapted solutions from the same initial price level. -/
theorem dr_indeterminate [Nonempty Ω] {T D μ1 μ2 : ℝ} (hs : μ1 + μ2 = T) (hp : μ1 * μ2 = D)
    (hne : μ1 ≠ μ2) (h1 : |μ1| < 1) (h2 : |μ2| < 1) :
    ∃ p q : ℕ → Ω → ℝ, p ≠ q ∧ p 0 = q 0 ∧ BoundedProc p ∧ BoundedProc q ∧
      (∀ t, 𝔼.E t (q (t + 1)) = q (t + 1)) ∧
      (∀ t, 𝔼.E t (p (t + 2)) - T • p (t + 1) + D • p t = 0) ∧
      ∀ t, 𝔼.E t (q (t + 2)) - T • q (t + 1) + D • q t = 0 := by
  refine ⟨0, fun t _ => μ2 ^ t - μ1 ^ t, ?_, by funext ω; simp, ⟨0, fun _ _ => by simp⟩,
    ⟨2, fun t _ => ?_⟩, fun t => by rw [𝔼.const], fun t => by simp, fun t => ?_⟩
  · intro h
    obtain ⟨ω⟩ := ‹Nonempty Ω›
    have := congrFun (congrFun h 1) ω
    simp only [Pi.zero_apply, pow_one] at this
    exact hne (by linarith)
  · have a1 : |μ2 ^ t| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h2.le
    have a2 : |μ1 ^ t| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h1.le
    calc |μ2 ^ t - μ1 ^ t| ≤ |μ2 ^ t| + |μ1 ^ t| := abs_sub _ _
      _ ≤ 2 := by linarith
  · rw [𝔼.const]
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hs, ← hp]
    ring

/-- Bilbiie, Ch 5, p. 14: without the debt rule (`ν = 0`) the pegged economy has a unit root,
`1 - T + D = 0`: the debt rule is what removes it. -/
theorem dr_nu_zero {v k1 k2 k3 κ : ℝ} (hv : v ≠ 0) :
    1 - (1 + v + κ * 0 * k2) / (v - κ * 0 * k3) + (1 - κ * 0 * k1) / (v - κ * 0 * k3) = 0 := by
  simp only [mul_zero, zero_mul, add_zero, sub_zero]
  field_simp
  ring

/-- Bilbiie, Ch 5, p. 14 ("even in the case with countercyclical inequality"): at `s = 3/4`,
`λ = 1/2`, `χ = 3/2`, `σ = 1`, `β = 99/100`, `κ = ν = 1/10`, inequality is countercyclical
(`δ = 3/2 > 1`, `v₀ = 17/10 > 1`, so a peg alone is indeterminate by the Ch 4 `dt_peg_iff`),
condition (1) holds, and `A₂ > 0`, `A₀ > 0`: the debt rule delivers determinacy
(`dr_determinate`). -/
theorem dr_instance :
    delta (3 / 4) (1 / 2) (3 / 2) = 3 / 2 ∧ v0 (3 / 4) 1 (1 / 2) (3 / 2) (1 / 10) = 17 / 10 ∧
      (1 : ℝ) / 2 * (3 / 2) < 1 ∧ 1 - (99 / 100 : ℝ) < (1 - 3 / 4) / (1 / 2) ∧
      0 < v0 (3 / 4) 1 (1 / 2) (3 / 2) (1 / 10) - 1 / 10 * (1 / 10) * drK3 (3 / 4) (1 / 2) (3 / 2) ∧
      0 < 1 - 1 / 10 * (1 / 10) * drK1 (3 / 4) (1 / 2) (99 / 100) (3 / 2) := by
  unfold v0 delta eulerCoef drK1 drK3
  norm_num

end Bilbiie.Liquidity
