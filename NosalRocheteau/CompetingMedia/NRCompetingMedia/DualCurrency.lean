/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRCompetingMedia.LinearStorage
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dual currency payment systems

Nosal and Rocheteau (2011), Chapter 10 "Competing Media of Exchange", Section 10.2 "Dual Currency
Payment Systems", pp. 262–270, eqs. (10.18)–(10.30), Fig. 10.4.

**Indeterminacy (§10.2.1).** With buyer take-it-or-leave-it offers the portfolio problem (10.20)
(`cm_objective_1020`, `obj1020_eq_objective`) is the core portfolio problem with two fully liquid
assets of equal cost `r`. Every optimum carries total real balances `c(q)` with `q` the root of
(10.21) (`q_unique_1021`); for every exchange rate `ε ≥ 0`, `φ₂ = c(q)/(εM₁ + M₂)`, `φ₁ = εφ₂` is an
equilibrium with the same `q` (`indeterminate`, core `exchangeRate_indeterminate`), both monies
valued when `ε > 0` (`indeterminate_both_valued`), and so is `φ₂ = 0` (`indeterminate_phi2_zero`).

**The two-stage mechanism (§10.2.2).** Stage 1 (10.23) gives the buyer the take-it-or-leave-it
surplus he would obtain with domestic money only, `U₁ᵇ = u(q₁) − c(q₁)`, `q₁ = min(q*, c⁻¹(φ₁m₁))`
(`stage1_le`, `stage1_attained`); it does not involve `m₂`. Stage 2 (10.24)–(10.26) maximises the
seller's payoff subject to the buyer getting `U₁ᵇ`, with any payment `φ₁d₁ + φ₂d₂` up to the whole
portfolio (`stage2_payment_iff`). It has a solution (`exists_stage2_isMaxOn`: `q = q*` if
`u(q*) − U₁ᵇ ≤ φ₁m₁ + φ₂m₂`, otherwise the whole portfolio is paid for `q` with
`u(q) = φ₁m₁ + φ₂m₂ + U₁ᵇ`), every solution gives the buyer exactly `U₁ᵇ` (`stage2_binding`,
`buyer_payoff_eq_U1b`: the buyer's payoff does not depend on `m₂`, so the marginal value of
foreign money is zero; `foreign_marginal_lt_domestic`), gives the seller a nonnegative payoff
(`stage2_seller_nonneg`), and is pairwise Pareto efficient (`stage2_pareto`); it always exists
(`exists_mechanism`). In the portfolio problem foreign money is illiquid,
so it is not held whenever it is costly, even if it has the higher return
(`foreign_not_held`, `domestic_1027`, `isOptimal_domestic`): the cash-in-advance constraint is
endogenous.

**The exchange rate.** (10.29) `ε = c₁(q₁)M₂/(c₂(q₂)M₁)` (`exchangeRate_1029`,
`twoCountry_equilibrium`). With `u = q^(1−a)/(1−a)`, `c_j = A_j q`: `q_j = (A_j(1 + r/σ_j))^(−1/a)`
(`crra_ratio`, `crra_foc_iff`, `qCRRA`) and (10.30)
`ε = (A₂/A₁)^((1−a)/a)((1 + r/σ₂)/(1 + r/σ₁))^(1/a) M₂/M₁` (`exchangeRate_1030`, `eps1030`,
`exchangeRate_1030_prefs`), strictly decreasing in `A₁` and `M₁` and strictly increasing in
`σ₁` (`eps1030_strictAntiOn_A1`, `eps1030_strictAntiOn_M1`, `eps1030_strictMonoOn_sigma1`).
With money growth, `1 + i_j = (1 + r)γ_j`, `i_j > 0` iff `γ_j > β` (`nominalRate_pos_iff`), and
`ε_{t+1}/ε_t = γ₂/γ₁` (`exchangeRate_growth`, `eps1030_growth`). Instances:
`powerPrefs a 0` (`A = 1`) gives `q = (1 + r/σ)^(−1/a)` (`powerPrefs_qss`); `a = 1/2` gives
`ε = (A₂/A₁)((1 + r/σ₂)/(1 + r/σ₁))² M₂/M₁` (`eps1030_half`).
-/

namespace NosalRocheteau.CompetingMedia.DualCurrency

open Filter Topology NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.SteadyState
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioLemma
open NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries
open NosalRocheteau.MoneyInEquilibrium.PortfolioExamples
open NosalRocheteau.MoneyInEquilibrium.PortfolioLink
open NosalRocheteau.CompetingMedia.LinearStorage

variable {P : DMPrefs}

/-! ### Indeterminacy of the exchange rate, (10.18)–(10.22) -/

/-- Nosal and Rocheteau (2011), (10.18)–(10.20) pp. 263–264: with `W^b` linear and the buyer
extracting the whole surplus, the CM objective `−φ₁m₁ − φ₂m₂ + βV^b(m₁, m₂)` is `β` times the
objective of (10.20), `−r(φ₁m₁ + φ₂m₂) + σ[u(q) − c(q)]` with `r = (1 − β)/β`, plus `βW₀`. -/
theorem cm_objective_1020 {β σ φ₁ φ₂ m₁ m₂ W₀ : ℝ} (hβ : 0 < β) :
    -(φ₁ * m₁) - φ₂ * m₂ +
        β * (σ * P.surplus (tq P (φ₁ * m₁ + φ₂ * m₂)) + φ₁ * m₁ + φ₂ * m₂ + W₀) =
      β * (-((1 - β) / β * (φ₁ * m₁ + φ₂ * m₂)) + σ * P.surplus (tq P (φ₁ * m₁ + φ₂ * m₂))) +
        β * W₀ := by
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (10.20) p. 264: in real balances `x = (φ₁m₁, φ₂m₂)` the objective
of (10.20) is the core portfolio objective with two fully liquid assets of cost `r`. -/
theorem obj1020_eq_objective {r σ x₀ x₁ : ℝ} (hz : 0 ≤ x₀ + x₁) :
    -(r * (x₀ + x₁)) + σ * P.surplus (tq P (x₀ + x₁)) =
      objective (fun _ : Fin 2 => r) (fun _ => 1) σ (tioliSurplus P) ![x₀, x₁] := by
  simp only [objective, aggregate, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul]
  rw [← tS_eq_tioliSurplus hz, tS_eq_surplus]
  ring

/-- Nosal and Rocheteau (2011), (10.21)–(10.22) p. 264 ("Equation (10.21) uniquely determines the
value of `q`"): under `DMPrefs.Smooth`, `σ, r > 0`, every solution of (10.20) has total real
balances `c(q)` and trades `q`, the root of `u'(q)/c'(q) = 1 + r/σ`. -/
theorem q_unique_1021 (hS : P.Smooth) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) {x : Fin 2 → ℝ}
    (hx : IsOptimal (fun _ : Fin 2 => r) (fun _ => 1) σ (tioliSurplus P) x) :
    x 0 + x 1 = P.c (qss P σ r) ∧ tq P (x 0 + x 1) = qss P σ r ∧
      ratio P (qss P σ r) = 1 + r / σ := by
  have hρ : IsBestRatio (fun _ : Fin 2 => r) (fun _ => 1) r :=
    ⟨fun _ => by simp, ⟨0, one_pos, by simp⟩⟩
  have hmax := hx.isMaxOn_aggregate hρ fun _ => zero_le_one
  have hagg : aggregate (fun _ : Fin 2 => (1 : ℝ)) x = x 0 + x 1 := by
    simp [aggregate, Fin.sum_univ_two]
  rw [hagg] at hmax
  have he := (isMaxOn_reduced_tioli_iff hS hσ hr (by linarith [hx.1 0, hx.1 1])).mp hmax
  exact ⟨he, by rw [he]; exact tq_c_qD hS hσ hr, ratio_qss hS hσ hr⟩

/-- Nosal and Rocheteau (2011), (10.22) p. 264 ("For any exchange rate `ε = φ₁/φ₂` ... there exists
a price for money 2 that solves (10.22), i.e., `φ₂ = c(q)/[εM₁ + M₂]`"): under `DMPrefs.Smooth`,
`σ, r > 0`, `M₁ ≥ 0`, `M₂ > 0`, for every `ε ≥ 0` the prices `φ₂ = c(q)/(εM₁ + M₂)`, `φ₁ = εφ₂`
clear both money markets with an optimal portfolio, satisfy (10.22), and give the same `q`. -/
theorem indeterminate (hS : P.Smooth) {σ r ε M₁ M₂ : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hε : 0 ≤ ε)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 < M₂) :
    IsOptimal (fun _ : Fin 2 => r) (fun _ => 1) σ (tioliSurplus P)
        ![ε * (P.c (qss P σ r) / (ε * M₁ + M₂)) * M₁, P.c (qss P σ r) / (ε * M₁ + M₂) * M₂] ∧
      ε * (P.c (qss P σ r) / (ε * M₁ + M₂)) * M₁ + P.c (qss P σ r) / (ε * M₁ + M₂) * M₂ =
        P.c (qss P σ r) ∧
      tq P (ε * (P.c (qss P σ r) / (ε * M₁ + M₂)) * M₁ +
        P.c (qss P σ r) / (ε * M₁ + M₂) * M₂) = qss P σ r := by
  have hc0 : 0 ≤ P.c (qss P σ r) := P.c_nonneg (qss_mem hS hσ hr).1.le
  have hmax := (isMaxOn_reduced_tioli_iff hS hσ hr hc0).mpr rfl
  have hpos : 0 < ε * M₁ + M₂ := by positivity
  have hsum := (exchangeRate_price_iff (Ω := P.c (qss P σ r)) (ε := ε) (M₁ := M₁) (M₂ := M₂)
    (φ₂ := P.c (qss P σ r) / (ε * M₁ + M₂)) hpos).mpr rfl
  refine ⟨exchangeRate_indeterminate hc0 hmax hε hM₁ hM₂, hsum, ?_⟩
  rw [hsum]
  exact tq_c_qD hS hσ hr

/-- Nosal and Rocheteau (2011), p. 264 ("there are equilibria where both currencies are
valued"): with `ε > 0` (and `M₁ ≥ 0`, `M₂ > 0`) both prices in `indeterminate` are positive. -/
theorem indeterminate_both_valued (hS : P.Smooth) {σ r ε M₁ M₂ : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hε : 0 < ε) (hM₁ : 0 ≤ M₁) (hM₂ : 0 < M₂) :
    0 < P.c (qss P σ r) / (ε * M₁ + M₂) ∧ 0 < ε * (P.c (qss P σ r) / (ε * M₁ + M₂)) := by
  have hc := P.c_pos (qss_mem hS hσ hr).1
  have hpos : 0 < ε * M₁ + M₂ := by positivity
  exact ⟨div_pos hc hpos, mul_pos hε (div_pos hc hpos)⟩

/-- Nosal and Rocheteau (2011), p. 264 ("There are stationary equilibria where only one currency
is valued, either `φ₁ = 0` or `φ₂ = 0`"): the case `φ₂ = 0`, `φ₁ = c(q)/M₁` (`M₁ > 0`); the case
`φ₁ = 0` is `indeterminate` at `ε = 0`. -/
theorem indeterminate_phi2_zero (hS : P.Smooth) {σ r M₁ M₂ : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hM₁ : 0 < M₁) :
    IsOptimal (fun _ : Fin 2 => r) (fun _ => 1) σ (tioliSurplus P)
        ![P.c (qss P σ r) / M₁ * M₁, 0 * M₂] ∧
      P.c (qss P σ r) / M₁ * M₁ + 0 * M₂ = P.c (qss P σ r) := by
  have hc0 : 0 ≤ P.c (qss P σ r) := P.c_nonneg (qss_mem hS hσ hr).1.le
  have he : P.c (qss P σ r) / M₁ * M₁ + 0 * M₂ = P.c (qss P σ r) := by
    rw [div_mul_cancel₀ _ hM₁.ne', zero_mul, add_zero]
  have hρ : IsBestRatio (fun _ : Fin 2 => r) (fun _ => 1) r :=
    ⟨fun _ => by simp, ⟨0, one_pos, by simp⟩⟩
  refine ⟨(isOptimal_iff hρ fun _ => zero_le_one).mpr ⟨fun j => ?_, fun _ _ => by simp, ?_⟩, he⟩
  · fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [div_mul_cancel₀ _ hM₁.ne']; exact hc0
    · simp
  · have : aggregate (fun _ : Fin 2 => (1 : ℝ)) ![P.c (qss P σ r) / M₁ * M₁, 0 * M₂] =
        P.c (qss P σ r) := by
      simp only [aggregate, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul]
      simpa using he
    rw [this]
    exact (isMaxOn_reduced_tioli_iff hS hσ hr hc0).mpr rfl

/-! ### The two-stage pricing mechanism, (10.23)–(10.26) -/

/-- Nosal and Rocheteau (2011), (10.23) p. 266: an offer `o = (q, d₁)` of the first stage is
feasible if `q ≥ 0`, `0 ≤ d₁ ≤ m₁` and `c(q) ≤ φ₁d₁` (domestic money only). -/
def Stage1Feasible (P : DMPrefs) (φ₁ m₁ : ℝ) (o : ℝ × ℝ) : Prop :=
  0 ≤ o.1 ∧ 0 ≤ o.2 ∧ o.2 ≤ m₁ ∧ P.c o.1 ≤ φ₁ * o.2

/-- Nosal and Rocheteau (2011), (10.23) p. 266: the buyer's first-stage surplus
`U₁ᵇ = u(q₁) − c(q₁)`, `q₁ = min(q*, c⁻¹(φ₁m₁))`; it involves the domestic money `m₁` only. -/
noncomputable def U1b (P : DMPrefs) (φ₁ m₁ : ℝ) : ℝ := P.surplus (tq P (φ₁ * m₁))

/-- Nosal and Rocheteau (2011), (10.23) p. 266: no feasible first-stage offer gives the buyer more
than `U₁ᵇ` (core `TakeItOrLeaveIt.tioli_isMaxOn`). -/
theorem stage1_le {φ₁ m₁ : ℝ} (hφ₁ : 0 ≤ φ₁) {o : ℝ × ℝ} (ho : Stage1Feasible P φ₁ m₁ o) :
    P.u o.1 - φ₁ * o.2 ≤ U1b P φ₁ m₁ := by
  obtain ⟨hq, hd0, hd, hc⟩ := ho
  have hz : 0 ≤ φ₁ * m₁ := mul_nonneg hφ₁ (hd0.trans hd)
  have hf : Feasible (P := P) (φ₁ * m₁) (o.1, φ₁ * o.2) :=
    ⟨hq, hc, mul_le_mul_of_nonneg_left hd hφ₁⟩
  have h := (isMaxOn_iff.mp (tioli_isMaxOn (P := P) hz).2) _ hf
  simp only at h
  unfold U1b DMPrefs.surplus
  linarith

/-- Nosal and Rocheteau (2011), (10.23) p. 266: `U₁ᵇ` is attained by `q₁ = min(q*, c⁻¹(φ₁m₁))`
and `φ₁d₁ = c(q₁)`. -/
theorem stage1_attained {φ₁ m₁ : ℝ} (hφ₁ : 0 < φ₁) (hm₁ : 0 ≤ m₁) :
    Stage1Feasible P φ₁ m₁ (tq P (φ₁ * m₁), P.c (tq P (φ₁ * m₁)) / φ₁) ∧
      P.u (tq P (φ₁ * m₁)) - φ₁ * (P.c (tq P (φ₁ * m₁)) / φ₁) = U1b P φ₁ m₁ := by
  have hz : 0 ≤ φ₁ * m₁ := mul_nonneg hφ₁.le hm₁
  have hle := c_tq_le (P := P) hz
  have hc0 := P.c_nonneg (tq_nonneg (P := P) (φ₁ * m₁))
  refine ⟨⟨tq_nonneg _, div_nonneg hc0 hφ₁.le, ?_, ?_⟩, ?_⟩
  · rw [div_le_iff₀ hφ₁]; linarith
  · rw [mul_div_cancel₀ _ hφ₁.ne']
  · rw [mul_div_cancel₀ _ hφ₁.ne', U1b, DMPrefs.surplus]

/-- Nosal and Rocheteau (2011), (10.23) p. 266: the first-stage surplus is nonnegative. -/
theorem U1b_nonneg {φ₁ m₁ : ℝ} (hz : 0 ≤ φ₁ * m₁) : 0 ≤ U1b P φ₁ m₁ := by
  have hq := tq_le_qstar (P := P) hz
  have h0 := tq_nonneg (P := P) (φ₁ * m₁)
  unfold U1b
  rw [← P.surplus_zero]
  exact P.surplus_strictMonoOn.monotoneOn ⟨le_rfl, P.qstar_pos.le⟩ ⟨h0, hq⟩ h0

/-- Nosal and Rocheteau (2011), (10.24)–(10.26) pp. 266–267: a second-stage allocation in real
terms, `o = (q, p)` with `p = φ₁d₁ + φ₂d₂`, is feasible if `q ≥ 0`, `0 ≤ p ≤ z` (`z` the real
value of the portfolio) and the buyer gets at least `U`, (10.25). -/
def Stage2Feasible (P : DMPrefs) (U z : ℝ) (o : ℝ × ℝ) : Prop :=
  0 ≤ o.1 ∧ 0 ≤ o.2 ∧ o.2 ≤ z ∧ U ≤ P.u o.1 - o.2

/-- Nosal and Rocheteau (2011), (10.26) p. 267 ("agents are not restricted to use the domestic
money as the only means of payment"): for `φ₁, φ₂ > 0` and `m₁, m₂ ≥ 0`, a real payment `p` is
`φ₁d₁ + φ₂d₂` for some `0 ≤ d₁ ≤ m₁`, `0 ≤ d₂ ≤ m₂` iff `0 ≤ p ≤ φ₁m₁ + φ₂m₂`. -/
theorem stage2_payment_iff {φ₁ φ₂ m₁ m₂ p : ℝ} (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hm₁ : 0 ≤ m₁)
    (hm₂ : 0 ≤ m₂) :
    (∃ d₁ d₂, 0 ≤ d₁ ∧ d₁ ≤ m₁ ∧ 0 ≤ d₂ ∧ d₂ ≤ m₂ ∧ φ₁ * d₁ + φ₂ * d₂ = p) ↔
      0 ≤ p ∧ p ≤ φ₁ * m₁ + φ₂ * m₂ := by
  constructor
  · rintro ⟨d₁, d₂, h1, h2, h3, h4, rfl⟩
    exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left h2 hφ₁.le,
      mul_le_mul_of_nonneg_left h4 hφ₂.le]⟩
  · rintro ⟨hp0, hp⟩
    refine ⟨min m₁ (p / φ₁), (p - φ₁ * min m₁ (p / φ₁)) / φ₂, le_min hm₁ (div_nonneg hp0 hφ₁.le),
      min_le_left _ _, ?_, ?_, ?_⟩
    · have : φ₁ * min m₁ (p / φ₁) ≤ p := by
        calc φ₁ * min m₁ (p / φ₁) ≤ φ₁ * (p / φ₁) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hφ₁.le
          _ = p := mul_div_cancel₀ _ hφ₁.ne'
      exact div_nonneg (by linarith) hφ₂.le
    · rw [div_le_iff₀ hφ₂]
      rcases le_total m₁ (p / φ₁) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h, mul_div_cancel₀ _ hφ₁.ne']; nlinarith [mul_nonneg hφ₂.le hm₂]
    · rw [mul_div_cancel₀ _ hφ₂.ne']; ring

/-- Nosal and Rocheteau (2011), (10.24)–(10.26) pp. 266–268, Fig. 10.4: if `U = u(q₁) − c(q₁)` with
`0 ≤ q₁ ≤ q*` and `c(q₁) ≤ z`, the second stage has a solution; it gives the buyer exactly `U`,
trades `q ∈ [q₁, q*]`, and `q = q*` iff `u(q*) − U ≤ z` (otherwise the whole portfolio is paid). -/
theorem exists_stage2_isMaxOn {U z q₁ : ℝ} (hq₁ : 0 ≤ q₁) (hq₁s : q₁ ≤ P.qstar)
    (hcz : P.c q₁ ≤ z) (hU : U = P.surplus q₁) :
    ∃ o : ℝ × ℝ, Stage2Feasible P U z o ∧
      IsMaxOn (fun o : ℝ × ℝ => o.2 - P.c o.1) {o | Stage2Feasible P U z o} o ∧
      P.u o.1 - o.2 = U ∧ q₁ ≤ o.1 ∧ o.1 ≤ P.qstar ∧ (o.1 = P.qstar ↔ P.u P.qstar - U ≤ z) := by
  have hsm := P.surplus_strictMonoOn
  have hUs : U ≤ P.surplus P.qstar := by
    rw [hU]; exact hsm.monotoneOn ⟨hq₁, hq₁s⟩ ⟨P.qstar_pos.le, le_rfl⟩ hq₁s
  rcases le_or_gt (P.u P.qstar - U) z with hA | hB
  · refine ⟨(P.qstar, P.u P.qstar - U), ⟨P.qstar_pos.le, ?_, hA, by simp⟩, ?_, by simp, hq₁s,
      le_rfl, ⟨fun _ => hA, fun _ => rfl⟩⟩
    · have := P.c_nonneg P.qstar_pos.le
      unfold DMPrefs.surplus at hUs
      linarith
    · refine isMaxOn_iff.mpr fun o ho => ?_
      obtain ⟨h1, -, -, h4⟩ := ho
      have := (isMaxOn_iff.mp P.qstar_isMaxOn) o.1 (Set.mem_Ici.mpr h1)
      simp only [DMPrefs.surplus] at this
      simp only
      linarith
  · have hcont : ContinuousOn P.u (Set.Icc q₁ P.qstar) :=
      P.u_continuousOn.mono fun x hx => Set.mem_Ici.mpr (hq₁.trans hx.1)
    have hmem : z + U ∈ Set.Icc (P.u q₁) (P.u P.qstar) := by
      constructor
      · rw [hU]; unfold DMPrefs.surplus; linarith
      · linarith
    obtain ⟨qt, hqt, hu⟩ := intermediate_value_Icc hq₁s hcont hmem
    have hqt_lt : qt < P.qstar := by
      rcases hqt.2.lt_or_eq with h | h
      · exact h
      · rw [h] at hu; linarith
    have hqt0 : 0 ≤ qt := hq₁.trans hqt.1
    have hz0 : 0 ≤ z := (P.c_nonneg hq₁).trans hcz
    refine ⟨(qt, z), ⟨hqt0, hz0, le_rfl, by simp only; linarith⟩, ?_, by simp only; linarith,
      hqt.1, hqt.2, ⟨fun h => absurd h hqt_lt.ne, fun h => absurd h (not_le.mpr hB)⟩⟩
    refine isMaxOn_iff.mpr fun o ho => ?_
    obtain ⟨h1, -, h3, h4⟩ := ho
    simp only
    rcases le_or_gt qt o.1 with hle | hlt
    · have := P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hqt0) (Set.mem_Ici.mpr h1) hle
      linarith
    · have := hsm ⟨h1, (hlt.trans hqt_lt).le⟩ ⟨hqt0, hqt_lt.le⟩ hlt
      unfold DMPrefs.surplus at this
      linarith

/-- Nosal and Rocheteau (2011), (10.25) p. 266: with `U ≥ 0`, every solution of the second stage
gives the buyer exactly `U` (the constraint (10.25) binds). -/
theorem stage2_binding {U z : ℝ} (hU : 0 ≤ U) {o : ℝ × ℝ} (ho : Stage2Feasible P U z o)
    (hmax : IsMaxOn (fun o : ℝ × ℝ => o.2 - P.c o.1) {o | Stage2Feasible P U z o} o) :
    P.u o.1 - o.2 = U := by
  obtain ⟨h1, h2, h3, h4⟩ := ho
  by_contra hne
  have hs : 0 < P.u o.1 - o.2 - U := by
    rcases h4.lt_or_eq with h | h
    · linarith
    · exact absurd h.symm hne
  have hm := isMaxOn_iff.mp hmax
  rcases h3.lt_or_eq with hz | hz
  · set t := min (z - o.2) (P.u o.1 - o.2 - U) with ht
    have ht0 : 0 < t := lt_min (by linarith) hs
    have hm1 : t ≤ z - o.2 := min_le_left _ _
    have hm2 : t ≤ P.u o.1 - o.2 - U := min_le_right _ _
    have hf : Stage2Feasible P U z (o.1, o.2 + t) :=
      ⟨h1, by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
    have : o.2 + t - P.c o.1 ≤ o.2 - P.c o.1 := hm _ hf
    linarith
  · have hpos : 0 < o.1 := by
      rcases h1.lt_or_eq with h | h
      · exact h
      · rw [← h, P.u_zero] at hs; linarith
    have hca : ContinuousAt P.u o.1 :=
      P.u_continuousOn.continuousAt (Ici_mem_nhds hpos)
    have hev : ∀ᶠ y in 𝓝[<] o.1, z + U < P.u y ∧ y ∈ Set.Ioo 0 o.1 :=
      ((hca.tendsto.eventually (lt_mem_nhds (by linarith : z + U < P.u o.1))).filter_mono
        nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hpos)
    obtain ⟨y, hy1, hy2⟩ := hev.exists
    have hf : Stage2Feasible P U z (y, z) := ⟨hy2.1.le, by simp only; linarith, le_rfl,
      by simp only; linarith⟩
    have : z - P.c y ≤ o.2 - P.c o.1 := hm _ hf
    have hc := P.c_strictMonoOn (Set.mem_Ici.mpr hy2.1.le) (Set.mem_Ici.mpr h1) hy2.2
    linarith

/-- Nosal and Rocheteau (2011), p. 267 ("This two-stage pricing procedure guarantees that the
allocation is pairwise Pareto efficient"): with `U ≥ 0`, no allocation `(q', p')` with `q' ≥ 0` and
`0 ≤ p' ≤ z` makes both the buyer and the seller at least as well off and one strictly better. -/
theorem stage2_pareto {U z : ℝ} (hU : 0 ≤ U) {o : ℝ × ℝ} (ho : Stage2Feasible P U z o)
    (hmax : IsMaxOn (fun o : ℝ × ℝ => o.2 - P.c o.1) {o | Stage2Feasible P U z o} o) :
    ¬ ∃ o' : ℝ × ℝ, (0 ≤ o'.1 ∧ 0 ≤ o'.2 ∧ o'.2 ≤ z) ∧
      P.u o.1 - o.2 ≤ P.u o'.1 - o'.2 ∧ o.2 - P.c o.1 ≤ o'.2 - P.c o'.1 ∧
      (P.u o.1 - o.2 < P.u o'.1 - o'.2 ∨ o.2 - P.c o.1 < o'.2 - P.c o'.1) := by
  rintro ⟨o', ⟨h1, h2, h3⟩, hb, hs, hstrict⟩
  have hbind := stage2_binding hU ho hmax
  have hf' : Stage2Feasible P U z o' := ⟨h1, h2, h3, by linarith⟩
  have hle : o'.2 - P.c o'.1 ≤ o.2 - P.c o.1 := (isMaxOn_iff.mp hmax) o' hf'
  have hmax' : IsMaxOn (fun o : ℝ × ℝ => o.2 - P.c o.1) {o | Stage2Feasible P U z o} o' :=
    isMaxOn_iff.mpr fun o'' ho'' => ((isMaxOn_iff.mp hmax) o'' ho'').trans (by linarith)
  have hbind' := stage2_binding hU hf' hmax'
  rcases hstrict with h | h <;> linarith

/-- Nosal and Rocheteau (2011), p. 268: if `U = u(q₁) − c(q₁)` with `0 ≤ q₁ ≤ q*` and `c(q₁) ≤ z`,
every second-stage solution gives the seller a nonnegative payoff (the first-stage allocation is
feasible and gives him zero). -/
theorem stage2_seller_nonneg {U z q₁ : ℝ} (hq₁ : 0 ≤ q₁) (hcz : P.c q₁ ≤ z)
    (hU : U = P.surplus q₁) {o : ℝ × ℝ}
    (hmax : IsMaxOn (fun o : ℝ × ℝ => o.2 - P.c o.1) {o | Stage2Feasible P U z o} o) :
    0 ≤ o.2 - P.c o.1 := by
  have h : P.c q₁ - P.c q₁ ≤ o.2 - P.c o.1 := (isMaxOn_iff.mp hmax) (q₁, P.c q₁)
    ⟨hq₁, P.c_nonneg hq₁, hcz, by simp only; rw [hU, DMPrefs.surplus]⟩
  linarith

/-- Nosal and Rocheteau (2011), pp. 266–269 ("the buyer gets no extra surplus from using the
foreign money"): for `φ₁, φ₂ ≥ 0` and `m₁, m₂ ≥ 0`, at every solution of the second stage with
`U = U₁ᵇ(m₁)` and `z = φ₁m₁ + φ₂m₂` the buyer's payoff is `U₁ᵇ(m₁)`, whatever `m₂`: the marginal
value of foreign money is zero. -/
theorem buyer_payoff_eq_U1b {φ₁ φ₂ m₁ m₂ : ℝ} (hφ₁ : 0 ≤ φ₁) (hm₁ : 0 ≤ m₁) {o : ℝ × ℝ}
    (ho : Stage2Feasible P (U1b P φ₁ m₁) (φ₁ * m₁ + φ₂ * m₂) o)
    (hmax : IsMaxOn (fun o : ℝ × ℝ => o.2 - P.c o.1)
      {o | Stage2Feasible P (U1b P φ₁ m₁) (φ₁ * m₁ + φ₂ * m₂) o} o) :
    P.u o.1 - o.2 = U1b P φ₁ m₁ :=
  stage2_binding (U1b_nonneg (mul_nonneg hφ₁ hm₁)) ho hmax

/-- Nosal and Rocheteau (2011), pp. 266–268: for `φ₁, φ₂ ≥ 0`, `m₁, m₂ ≥ 0`, the mechanism is well
defined: the second stage with `U = U₁ᵇ(m₁)` and `z = φ₁m₁ + φ₂m₂` has a solution. -/
theorem exists_mechanism {φ₁ φ₂ m₁ m₂ : ℝ} (hφ₁ : 0 ≤ φ₁) (hφ₂ : 0 ≤ φ₂) (hm₁ : 0 ≤ m₁)
    (hm₂ : 0 ≤ m₂) :
    ∃ o : ℝ × ℝ, Stage2Feasible P (U1b P φ₁ m₁) (φ₁ * m₁ + φ₂ * m₂) o ∧
      IsMaxOn (fun o : ℝ × ℝ => o.2 - P.c o.1)
        {o | Stage2Feasible P (U1b P φ₁ m₁) (φ₁ * m₁ + φ₂ * m₂) o} o := by
  have hz : 0 ≤ φ₁ * m₁ := mul_nonneg hφ₁ hm₁
  obtain ⟨o, h1, h2, -⟩ := exists_stage2_isMaxOn (P := P) (z := φ₁ * m₁ + φ₂ * m₂)
    (tq_nonneg (φ₁ * m₁)) (tq_le_qstar hz)
    (by have := c_tq_le (P := P) hz; nlinarith [mul_nonneg hφ₂ hm₂]) rfl
  exact ⟨o, h1, h2⟩

/-- Nosal and Rocheteau (2011), p. 269 ("with an additional unit of real domestic currency ... the
buyer ... can obtain `1/c'(q₁)` units of output ... with an additional unit of real foreign
currency ... `1/u'(q₁) < 1/c'(q₁)` units"; "the marginal surplus from using the foreign currency,
`u'(q₁)[∂q₁/∂(φ₂m₂)] − 1`, is zero, while it is strictly positive from using the domestic
currency"): under `DMPrefs.Smooth`, for `0 < q < q*`, `1/u'(q) < 1/c'(q)`,
`u'(q)(1/u'(q)) − 1 = 0` and `u'(q)(1/c'(q)) − 1 > 0`. -/
theorem foreign_marginal_lt_domestic (hS : P.Smooth) {q : ℝ} (hq0 : 0 < q) (hq : q < P.qstar) :
    1 / deriv P.u q < 1 / deriv P.c q ∧ deriv P.u q * (1 / deriv P.u q) - 1 = 0 ∧
      0 < deriv P.u q * (1 / deriv P.c q) - 1 := by
  have hr := one_lt_ratio hS hq0 hq
  have hu := hS.deriv_u_pos hq0
  have hc := hS.deriv_c_pos hq0
  rw [ratio, one_lt_div hc] at hr
  refine ⟨one_div_lt_one_div_of_lt hc hr, by field_simp; ring, ?_⟩
  rw [mul_one_div, sub_pos, one_lt_div hc]
  exact hr

/-! ### The portfolio choice, (10.27)–(10.28) -/

/-- Nosal and Rocheteau (2011), p. 268: under the mechanism, with `W^b` linear, the CM objective of
a country-1 buyer is `β(−r(φ₁m₁ + φ₂m₂) + σ₁U₁ᵇ(m₁)) + βW₀`. -/
theorem cm_objective_twoCountry {β σ φ₁ φ₂ m₁ m₂ W₀ : ℝ} (hβ : 0 < β) :
    -(φ₁ * m₁) - φ₂ * m₂ + β * (σ * U1b P φ₁ m₁ + φ₁ * m₁ + φ₂ * m₂ + W₀) =
      β * (-((1 - β) / β * (φ₁ * m₁ + φ₂ * m₂)) + σ * U1b P φ₁ m₁) + β * W₀ := by
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 268: in real balances `(φ₁m₁, φ₂m₂)` the portfolio objective
`−r(φ₁m₁ + φ₂m₂) + σ₁U₁ᵇ(m₁)` is the core portfolio objective in which foreign money has
liquidity weight `0`. -/
theorem objective_twoCountry_eq {r σ φ₁ φ₂ m₁ m₂ : ℝ} (hz : 0 ≤ φ₁ * m₁) :
    objective ![r, r] ![1, 0] σ (tioliSurplus P) ![φ₁ * m₁, φ₂ * m₂] =
      -(r * (φ₁ * m₁ + φ₂ * m₂)) + σ * U1b P φ₁ m₁ := by
  simp only [objective, aggregate, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, zero_mul, add_zero]
  rw [← tS_eq_tioliSurplus hz, tS_eq_surplus, U1b]
  ring

/-- Nosal and Rocheteau (2011), p. 268 ("it is immediate that the buyer will choose `m₂ = 0`") and
p. 270 ("he will only accumulate the domestic money, even if its inflation rate is higher"): if
holding foreign money has a positive cost `c₁` (whatever the cost `c₀` of domestic money), no
foreign money is held in an optimum. -/
theorem foreign_not_held {c₀ c₁ σ : ℝ} {S : ℝ → ℝ} {x : Fin 2 → ℝ} (hc₁ : 0 < c₁)
    (hx : IsOptimal ![c₀, c₁] ![1, 0] σ S x) : x 1 = 0 := by
  have h := hx.cost_illiquid (k := 1) (by simp)
  rcases (hx.1 1).lt_or_eq with hlt | heq
  · have := h.2 hlt
    simp at this
    linarith
  · exact heq.symm

/-- Nosal and Rocheteau (2011), (10.27) p. 268: under `DMPrefs.Smooth`, `σ, r > 0`, every optimal
portfolio of a country-1 buyer holds no foreign money and domestic real balances `c(q₁)`, where
`u'(q₁)/c'(q₁) = 1 + r/σ₁`. -/
theorem domestic_1027 (hS : P.Smooth) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) {x : Fin 2 → ℝ}
    (hx : IsOptimal ![r, r] ![1, 0] σ (tioliSurplus P) x) :
    x 1 = 0 ∧ x 0 = P.c (qss P σ r) ∧ ratio P (qss P σ r) = 1 + r / σ := by
  have h1 := foreign_not_held hr hx
  have hρ : IsBestRatio ![r, r] ![1, 0] r := by
    refine ⟨fun k => ?_, ⟨0, by simp, by simp⟩⟩
    fin_cases k
    · simp
    · simp [hr.le]
  have hg : ∀ k, 0 ≤ (![1, 0] : Fin 2 → ℝ) k := by
    intro k; fin_cases k <;> simp
  have hmax := hx.isMaxOn_aggregate hρ hg
  have hagg : aggregate ![1, 0] x = x 0 := by simp [aggregate, Fin.sum_univ_two]
  rw [hagg] at hmax
  exact ⟨h1, (isMaxOn_reduced_tioli_iff hS hσ hr (hx.1 0)).mp hmax, ratio_qss hS hσ hr⟩

/-- Nosal and Rocheteau (2011), (10.27) p. 268, existence: holding domestic real balances `c(q₁)`
and no foreign money is optimal. -/
theorem isOptimal_domestic (hS : P.Smooth) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    IsOptimal ![r, r] ![1, 0] σ (tioliSurplus P) ![P.c (qss P σ r), 0] := by
  have hρ : IsBestRatio ![r, r] ![1, 0] r := by
    refine ⟨fun k => ?_, ⟨0, by simp, by simp⟩⟩
    fin_cases k
    · simp
    · simp [hr.le]
  have hg : ∀ k, 0 ≤ (![1, 0] : Fin 2 → ℝ) k := by
    intro k; fin_cases k <;> simp
  have hc0 : 0 ≤ P.c (qss P σ r) := P.c_nonneg (qss_mem hS hσ hr).1.le
  refine (isOptimal_iff hρ hg).mpr ⟨fun k => ?_, fun k hk => ?_, ?_⟩
  · fin_cases k
    · change 0 ≤ P.c (qss P σ r); exact hc0
    · simp
  · fin_cases k
    · simp
    · simp at hk
  · have : aggregate ![1, 0] ![P.c (qss P σ r), 0] = P.c (qss P σ r) := by
      simp [aggregate, Fin.sum_univ_two]
    rw [this]
    exact (isMaxOn_reduced_tioli_iff hS hσ hr hc0).mpr rfl

/-! ### The exchange rate, (10.29)–(10.30) -/

/-- Nosal and Rocheteau (2011), (10.29) p. 269: if `c₁(q₁) = φ₁M₁` and `c₂(q₂) = φ₂M₂` with
positive prices and supplies, `ε = φ₁/φ₂ = c₁(q₁)M₂/(c₂(q₂)M₁)`. -/
theorem exchangeRate_1029 {φ₁ φ₂ M₁ M₂ C₁ C₂ : ℝ} (hφ₂ : 0 < φ₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (h₁ : φ₁ * M₁ = C₁) (h₂ : φ₂ * M₂ = C₂) : φ₁ / φ₂ = C₁ * M₂ / (C₂ * M₁) := by
  rw [← h₁, ← h₂]
  field_simp

/-- Nosal and Rocheteau (2011), (10.27)–(10.29) pp. 268–269 (the two-country equilibrium): with
preferences `P₁`, `P₂` satisfying `DMPrefs.Smooth`, `σ₁, σ₂, r > 0`, `M₁, M₂ > 0`, the prices
`φ_j = c_j(q_j)/M_j` (`q_j` from (10.27)–(10.28)) make domestic-money-only portfolios optimal in
both countries, and `ε = φ₁/φ₂ = c₁(q₁)M₂/(c₂(q₂)M₁)`. -/
theorem twoCountry_equilibrium {P₁ P₂ : DMPrefs} (hS₁ : P₁.Smooth) (hS₂ : P₂.Smooth)
    {σ₁ σ₂ r M₁ M₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hr : 0 < r) (hM₁ : 0 < M₁)
    (hM₂ : 0 < M₂) :
    IsOptimal ![r, r] ![1, 0] σ₁ (tioliSurplus P₁)
        ![P₁.c (qss P₁ σ₁ r) / M₁ * M₁, 0] ∧
      IsOptimal ![r, r] ![1, 0] σ₂ (tioliSurplus P₂)
        ![P₂.c (qss P₂ σ₂ r) / M₂ * M₂, 0] ∧
      (P₁.c (qss P₁ σ₁ r) / M₁) / (P₂.c (qss P₂ σ₂ r) / M₂) =
        P₁.c (qss P₁ σ₁ r) * M₂ / (P₂.c (qss P₂ σ₂ r) * M₁) := by
  have hc₂ := P₂.c_pos (qss_mem hS₂ hσ₂ hr).1
  refine ⟨?_, ?_, exchangeRate_1029 (div_pos hc₂ hM₂) hM₁ hM₂ (div_mul_cancel₀ _ hM₁.ne')
    (div_mul_cancel₀ _ hM₂.ne')⟩
  · rw [div_mul_cancel₀ _ hM₁.ne']; exact isOptimal_domestic hS₁ hσ₁ hr
  · rw [div_mul_cancel₀ _ hM₂.ne']; exact isOptimal_domestic hS₂ hσ₂ hr

/-- Nosal and Rocheteau (2011), p. 269: with `u(q) = q^(1−a)/(1−a)`, `a ≠ 1`, `u'(q) = q^(−a)` for
`q > 0`. -/
theorem hasDerivAt_crra_u {a q : ℝ} (ha1 : a ≠ 1) (hq : 0 < q) :
    HasDerivAt (fun q => q ^ (1 - a) / (1 - a)) (q ^ (-a)) q := by
  have h := (Real.hasDerivAt_rpow_const (p := 1 - a) (Or.inl hq.ne')).div_const (1 - a)
  have h1 : (1 : ℝ) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
  convert h using 1
  rw [show (1 - a) - 1 = -a by ring]
  field_simp

/-- Nosal and Rocheteau (2011), p. 269: with `u(q) = q^(1−a)/(1−a)` and `c(q) = Aq`,
`u'(q)/c'(q) = q^(−a)/A` for `q > 0`. -/
theorem crra_ratio {a A q : ℝ} (ha1 : a ≠ 1) (hq : 0 < q) :
    deriv (fun q => q ^ (1 - a) / (1 - a)) q / deriv (fun q => A * q) q = q ^ (-a) / A := by
  rw [(hasDerivAt_crra_u ha1 hq).deriv]
  have : deriv (fun q => A * q) q = A := by
    simp
  rw [this]

/-- Nosal and Rocheteau (2011), p. 269: `q_j = A_j^(−1/a)(1 + r/σ_j)^(−1/a)`, written
`(A x)^(−1/a)` with `x = 1 + r/σ_j`. -/
noncomputable def qCRRA (a A x : ℝ) : ℝ := (A * x) ^ (-(1 / a))

/-- Nosal and Rocheteau (2011), p. 269 ("From (10.27) and (10.28), `q_j = A_j^(−1/a)[1 +
(r/σ_j)]^(−1/a)`"): for `a, A, x, q > 0`, `q^(−a)/A = x` iff `q = (Ax)^(−1/a)`. -/
theorem crra_foc_iff {a A x q : ℝ} (ha : 0 < a) (hA : 0 < A) (hx : 0 < x) (hq : 0 < q) :
    q ^ (-a) / A = x ↔ q = qCRRA a A x := by
  have ha0 : a ≠ 0 := ha.ne'
  rw [div_eq_iff hA.ne', qCRRA]
  constructor
  · intro h
    rw [show A * x = q ^ (-a) by rw [h]; ring, ← Real.rpow_mul hq.le,
      show -a * -(1 / a) = 1 by field_simp, Real.rpow_one]
  · intro h
    rw [h, ← Real.rpow_mul (by positivity), show -(1 / a) * -a = 1 by field_simp,
      Real.rpow_one]
    ring

/-- Nosal and Rocheteau (2011), p. 269: `q_j > 0`. -/
theorem qCRRA_pos {a A x : ℝ} (hA : 0 < A) (hx : 0 < x) : 0 < qCRRA a A x :=
  Real.rpow_pos_of_pos (mul_pos hA hx) _

/-- Nosal and Rocheteau (2011), (10.30) p. 269: the exchange rate
`ε = (A₂/A₁)^((1−a)/a)(x₂/x₁)^(1/a) M₂/M₁`, with `x_j = 1 + r/σ_j` (or `1 + i_j/σ_j`, p. 270). -/
noncomputable def eps1030 (a A₁ A₂ x₁ x₂ M₁ M₂ : ℝ) : ℝ :=
  (A₂ / A₁) ^ ((1 - a) / a) * (x₂ / x₁) ^ (1 / a) * (M₂ / M₁)

/-- Nosal and Rocheteau (2011), (10.29)–(10.30) p. 269: if `q_j = (A_j x_j)^(−1/a)` and
`φ_j M_j = c_j(q_j) = A_j q_j`, then `ε = φ₁/φ₂` is given by (10.30). -/
theorem exchangeRate_1030 {a A₁ A₂ x₁ x₂ M₁ M₂ φ₁ φ₂ : ℝ} (ha : 0 < a) (hA₁ : 0 < A₁)
    (hA₂ : 0 < A₂) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (h₁ : φ₁ * M₁ = A₁ * qCRRA a A₁ x₁) (h₂ : φ₂ * M₂ = A₂ * qCRRA a A₂ x₂) :
    φ₁ / φ₂ = eps1030 a A₁ A₂ x₁ x₂ M₁ M₂ := by
  have ha0 : a ≠ 0 := ha.ne'
  have e₁ : qCRRA a A₁ x₁ = (A₁ ^ (1 / a) * x₁ ^ (1 / a))⁻¹ := by
    rw [qCRRA, Real.rpow_neg (by positivity), Real.mul_rpow hA₁.le hx₁.le]
  have e₂ : qCRRA a A₂ x₂ = (A₂ ^ (1 / a) * x₂ ^ (1 / a))⁻¹ := by
    rw [qCRRA, Real.rpow_neg (by positivity), Real.mul_rpow hA₂.le hx₂.le]
  have e₃ : (A₂ / A₁) ^ ((1 - a) / a) = A₂ ^ (1 / a) / A₁ ^ (1 / a) / (A₂ / A₁) := by
    rw [show (1 - a) / a = 1 / a - 1 by field_simp, Real.rpow_sub_one (by positivity),
      Real.div_rpow hA₂.le hA₁.le]
  have e₄ : (x₂ / x₁) ^ (1 / a) = x₂ ^ (1 / a) / x₁ ^ (1 / a) := Real.div_rpow hx₂.le hx₁.le _
  have p₁ : 0 < A₁ ^ (1 / a) := Real.rpow_pos_of_pos hA₁ _
  have p₂ : 0 < A₂ ^ (1 / a) := Real.rpow_pos_of_pos hA₂ _
  have p₃ : 0 < x₁ ^ (1 / a) := Real.rpow_pos_of_pos hx₁ _
  have p₄ : 0 < x₂ ^ (1 / a) := Real.rpow_pos_of_pos hx₂ _
  have f₁ : φ₁ = A₁ * qCRRA a A₁ x₁ / M₁ := by rw [← h₁]; field_simp
  have f₂ : φ₂ = A₂ * qCRRA a A₂ x₂ / M₂ := by rw [← h₂]; field_simp
  rw [eps1030, e₃, e₄, f₁, f₂, e₁, e₂]
  field_simp

/-- Nosal and Rocheteau (2011), (10.27)–(10.30) pp. 268–269, from preferences: if both countries'
`u'/c'` is `q^(−a)/A_j` on `(0, ∞)`, `c_j(q) = A_j q`, and `φ_j = c_j(q_j)/M_j` with `q_j` from
(10.27)–(10.28) (`r, σ_j > 0`), then `φ₁/φ₂` is (10.30). -/
theorem exchangeRate_1030_prefs {P₁ P₂ : DMPrefs} (hS₁ : P₁.Smooth) (hS₂ : P₂.Smooth)
    {a A₁ A₂ σ₁ σ₂ r M₁ M₂ : ℝ} (ha : 0 < a) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) (hr : 0 < r) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hrat₁ : ∀ q, 0 < q → ratio P₁ q = q ^ (-a) / A₁)
    (hrat₂ : ∀ q, 0 < q → ratio P₂ q = q ^ (-a) / A₂)
    (hc₁ : ∀ q, P₁.c q = A₁ * q) (hc₂ : ∀ q, P₂.c q = A₂ * q) :
    (P₁.c (qss P₁ σ₁ r) / M₁) / (P₂.c (qss P₂ σ₂ r) / M₂) =
      eps1030 a A₁ A₂ (1 + r / σ₁) (1 + r / σ₂) M₁ M₂ := by
  have hq₁ := (qss_mem hS₁ hσ₁ hr).1
  have hq₂ := (qss_mem hS₂ hσ₂ hr).1
  have e₁ : qss P₁ σ₁ r = qCRRA a A₁ (1 + r / σ₁) :=
    (crra_foc_iff ha hA₁ (by positivity) hq₁).mp (by rw [← hrat₁ _ hq₁, ratio_qss hS₁ hσ₁ hr])
  have e₂ : qss P₂ σ₂ r = qCRRA a A₂ (1 + r / σ₂) :=
    (crra_foc_iff ha hA₂ (by positivity) hq₂).mp (by rw [← hrat₂ _ hq₂, ratio_qss hS₂ hσ₂ hr])
  refine exchangeRate_1030 ha hA₁ hA₂ (by positivity) (by positivity) hM₁ hM₂ ?_ ?_
  · rw [div_mul_cancel₀ _ hM₁.ne', hc₁, e₁]
  · rw [div_mul_cancel₀ _ hM₂.ne', hc₂, e₂]

/-- Nosal and Rocheteau (2011), p. 269 ("If country 1 becomes more productive ... its currency
appreciates"): for `0 < a < 1` and positive data, `ε` is strictly decreasing in `A₁`. -/
theorem eps1030_strictAntiOn_A1 {a A₂ x₁ x₂ M₁ M₂ : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hA₂ : 0 < A₂) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    StrictAntiOn (fun A₁ => eps1030 a A₁ A₂ x₁ x₂ M₁ M₂) (Set.Ioi 0) := by
  intro A (hA : 0 < A) A' (hA' : 0 < A') hlt
  have hp : 0 < (1 - a) / a := div_pos (by linarith) ha
  have h1 : A₂ / A' < A₂ / A := div_lt_div_of_pos_left hA₂ hA hlt
  have h2 := Real.rpow_lt_rpow (div_pos hA₂ hA').le h1 hp
  have hY : 0 < (x₂ / x₁) ^ (1 / a) := Real.rpow_pos_of_pos (div_pos hx₂ hx₁) _
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h2 hY) (div_pos hM₂ hM₁)

/-- Nosal and Rocheteau (2011), p. 269 ("If it becomes easier to find trading partners in country
1, then the exchange rate increases"): for `a, r > 0` and positive data, `ε` is strictly
increasing in `σ₁` (`x₁ = 1 + r/σ₁`). -/
theorem eps1030_strictMonoOn_sigma1 {a A₁ A₂ x₂ M₁ M₂ r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hx₂ : 0 < x₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    StrictMonoOn (fun σ₁ => eps1030 a A₁ A₂ (1 + r / σ₁) x₂ M₁ M₂) (Set.Ioi 0) := by
  intro s (hs : 0 < s) s' (hs' : 0 < s') hlt
  have hx : 1 + r / s' < 1 + r / s := by
    have := div_lt_div_of_pos_left hr hs hlt
    linarith
  have hx0 : 0 < 1 + r / s' := by positivity
  have h1 : x₂ / (1 + r / s) < x₂ / (1 + r / s') := div_lt_div_of_pos_left hx₂ hx0 hx
  have h2 := Real.rpow_lt_rpow (div_pos hx₂ (by positivity)).le h1 (one_div_pos.mpr ha)
  have hX : 0 < (A₂ / A₁) ^ ((1 - a) / a) := Real.rpow_pos_of_pos (div_pos hA₂ hA₁) _
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h2 hX) (div_pos hM₂ hM₁)

/-- Nosal and Rocheteau (2011), p. 269 ("if its supply of money shrinks, then its currency
appreciates"): `ε` is strictly decreasing in `M₁`. -/
theorem eps1030_strictAntiOn_M1 {a A₁ A₂ x₁ x₂ M₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hM₂ : 0 < M₂) :
    StrictAntiOn (fun M₁ => eps1030 a A₁ A₂ x₁ x₂ M₁ M₂) (Set.Ioi 0) := by
  intro M (hM : 0 < M) M' (_ : 0 < M') hlt
  have hK : 0 < (A₂ / A₁) ^ ((1 - a) / a) * (x₂ / x₁) ^ (1 / a) :=
    mul_pos (Real.rpow_pos_of_pos (div_pos hA₂ hA₁) _) (Real.rpow_pos_of_pos (div_pos hx₂ hx₁) _)
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hM₂ hM hlt) hK

/-- Nosal and Rocheteau (2011), p. 270 ("The cost of holding real balances in country `j` is
`i_j`, where `1 + i_j = (1 + r)γ_j`"; "the money growth rate ... must be greater than the
discount factor"): with `r = (1 − β)/β`, `i_j > 0` iff `γ_j > β`. -/
theorem nominalRate_pos_iff {β γ : ℝ} (hβ : 0 < β) :
    0 < (1 + (1 - β) / β) * γ - 1 ↔ β < γ := by
  rw [show (1 + (1 - β) / β) * γ - 1 = (γ - β) / β by field_simp; ring, div_pos_iff_of_pos_right hβ,
    sub_pos]

/-- Nosal and Rocheteau (2011), p. 270 ("the (gross) growth rate of the exchange rate,
`ε_{t+1}/ε_t`, is equal to `γ₂/γ₁`"): if `ε_t = K M_{2,t}/M_{1,t}` with `K ≠ 0` and
`M_{j,t+1} = γ_j M_{j,t}`, then `ε_{t+1}/ε_t = γ₂/γ₁`. -/
theorem exchangeRate_growth {K γ₁ γ₂ M₁ M₂ : ℝ} (hK : K ≠ 0) (hγ₁ : 0 < γ₁) (hM₁ : 0 < M₁)
    (hM₂ : 0 < M₂) : (K * (γ₂ * M₂) / (γ₁ * M₁)) / (K * M₂ / M₁) = γ₂ / γ₁ := by
  field_simp

/-- Nosal and Rocheteau (2011), p. 270: the period-`t` exchange rate `ε_t`, (10.30) with
`x_j = 1 + i_j/σ_j`, grows at `γ₂/γ₁` when `M_{j,t+1} = γ_j M_{j,t}`. -/
theorem eps1030_growth {a A₁ A₂ x₁ x₂ γ₁ γ₂ M₁ M₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hγ₁ : 0 < γ₁) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    eps1030 a A₁ A₂ x₁ x₂ (γ₁ * M₁) (γ₂ * M₂) / eps1030 a A₁ A₂ x₁ x₂ M₁ M₂ = γ₂ / γ₁ := by
  have hK : 0 < (A₂ / A₁) ^ ((1 - a) / a) * (x₂ / x₁) ^ (1 / a) :=
    mul_pos (Real.rpow_pos_of_pos (div_pos hA₂ hA₁) _) (Real.rpow_pos_of_pos (div_pos hx₂ hx₁) _)
  unfold eps1030
  field_simp

/-! ### Instances -/

/-- Nosal and Rocheteau (2011), p. 269 with `A = 1`: for the power preferences
`u = q^(1−a)/(1−a)`, `c = q` (`powerPrefs a 0`), `u'(q)/c'(q) = q^(−a)` and
`q = (1 + r/σ)^(−1/a)` solves (10.27). -/
theorem powerPrefs_qss {a σ r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hσ : 0 < σ) (hr : 0 < r) :
    qss (powerPrefs a 0 ha0 ha1 le_rfl) σ r = qCRRA a 1 (1 + r / σ) := by
  have hS := powerPrefs_smooth a 0 ha0 ha1 le_rfl
  have hq := (qss_mem hS hσ hr).1
  have hrat : ratio (powerPrefs a 0 ha0 ha1 le_rfl) (qss (powerPrefs a 0 ha0 ha1 le_rfl) σ r) =
      qss (powerPrefs a 0 ha0 ha1 le_rfl) σ r ^ (-a) / 1 := by
    rw [ratio, (powerPrefs_hasDerivAt_u ha0 ha1 le_rfl hq).deriv,
      (powerPrefs_hasDerivAt_c ha0 ha1 le_rfl hq).deriv, Real.rpow_zero]
  exact (crra_foc_iff ha0 one_pos (by positivity) hq).mp (by rw [← hrat, ratio_qss hS hσ hr])

/-- Nosal and Rocheteau (2011), (10.30) p. 269 with `a = 1/2` (`u = 2√q`):
`ε = (A₂/A₁)(x₂/x₁)²(M₂/M₁)`. -/
theorem eps1030_half {A₁ A₂ x₁ x₂ M₁ M₂ : ℝ} :
    eps1030 (1 / 2) A₁ A₂ x₁ x₂ M₁ M₂ = A₂ / A₁ * (x₂ / x₁) ^ 2 * (M₂ / M₁) := by
  rw [eps1030, show ((1 : ℝ) - 1 / 2) / (1 / 2) = 1 by norm_num,
    show (1 : ℝ) / (1 / 2) = (2 : ℕ) by norm_num, Real.rpow_one, Real.rpow_natCast]

end NosalRocheteau.CompetingMedia.DualCurrency
