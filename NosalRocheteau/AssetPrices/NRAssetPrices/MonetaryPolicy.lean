/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRAssetPrices.LucasTree

/-!
# Monetary policy and asset prices

Nosal and Rocheteau (2011), Chapter 11 "Liquidity, Monetary Policy, and Asset Prices",
Section 11.2 "Monetary Policy and Asset Prices", pp. 291–295, eqs. (11.9)–(11.16), Fig. 11.4.

Fiat money growing at gross rate `γ` is added to the Lucas-tree economy of Section 11.1. With
linear CM values (`cm_choice_eq`, `Vb_eq`) the buyer's portfolio problem is (11.11),
`max_{a, z ≥ 0} −iz − ar(p − p*) + σ[u(q) − c(q)]`, `i = (γ − β)/β`, `c(q) = min(c(q*), Ω)`
with liquid wealth `Ω = z + a(p + κ)` (`portfolioObj`), equivalently (11.12)–(11.13)
(`portfolioObj_eq_1112`). It is the core portfolio problem with money (cost `i`, liquidity `1`)
and the asset (cost `rp − κ`, liquidity `p + κ`) (`portfolioObj_eq_objective`).

Main results (T11.4–T11.6 of the chapter survey):
* **The three cases** of the relative cost `r(p − p*) − i(κ + p)` (`relCost`): money more costly,
  `z = 0` and the asset solves (11.5) (`isOptimal_iff_of_relCost_neg`); the asset more costly,
  `a = 0` (`isOptimal_iff_of_relCost_pos`); equal costs, only `Ω` is determined and solves
  (11.14), and `p = (1 + i)κ/(r − i)` (11.15) (`isOptimal_iff_of_relCost_eq`,
  `relCost_eq_zero_iff`).
* **`ℓ(i)`** (11.14) is well defined, `0 < ℓ(i) < c(q*)`, strictly decreasing, and `ℓ(0⁺) = c(q*)`
  (`eq_ell_iff`, `ell_mem`, `ell_strictAntiOn`, `tendsto_ell`).
* **The demand correspondence of Fig. 11.4** for `0 < i < r` (`assetDemand_of_lt_pstar`,
  `assetDemand_pstar`, `assetDemand_of_lt_pm`, `assetDemand_pm`, `assetDemand_of_gt_pm`) and the
  unique market-clearing asset price (`existsUnique_marketClears`).
* **Monetary equilibrium** exists iff `i < r` and `A < (r − i)ℓ(i)/(κ(1 + r))`
  (`exists_monetaryEq_iff`); then `p = (1 + i)κ/(r − i)` and real balances are unique
  (`IsMonetaryEq.price_eq`, `IsMonetaryEq.z_eq`); `i < r` iff `γ < 1` (`nominalRate_lt_iff`,
  `IsMonetaryEq.gamma_lt_one`). The condition `A < c(q*)/(p* + κ)` is necessary
  (`monThreshold_lt_satThreshold`) but not sufficient (`sqrt_not_sufficient`).
* **Comparative statics and returns.** `∂p/∂i = κ(1 + r)/(r − i)² > 0` (`hasDerivAt_pm`,
  `pm_strictMonoOn`); (11.16) `R_a = (1 + r)/(1 + i) = γ⁻¹ > 1` (`IsMonetaryEq.assetReturn_eq`,
  `assetReturn_eq_gamma_inv`); as `i → 0⁺`, `ℓ → c(q*)`, `q → q*`, `p → p*`, `R_a → 1 + r`
  (`tendsto_ell`, `tendsto_q`, `tendsto_pm`, `tendsto_assetReturn`).
* **Instances** with `u = 2√q`, `c = q`, `σ = r = κ = 1`, `i = 1/2`: a monetary equilibrium for
  `A = 1/18` at `p = 3`, `z = 2/9` (`sqrt_monetaryEq`), and none for `A = 1/4 < 1/2`
  (`sqrt_not_sufficient`).
-/

namespace NosalRocheteau.AssetPrices.MonetaryPolicy

open Filter Topology MeasureTheory
open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioLemma
open NosalRocheteau.MoneyInEquilibrium.PortfolioExamples
open NosalRocheteau.AssetPrices.LucasTree

variable {P : DMPrefs}

/-! ### The portfolio problem (11.9)–(11.13) -/

/-- Nosal and Rocheteau (2011), p. 292: the cost of holding real balances,
`i = (γ − β)/β`. -/
noncomputable def nominalRate (β γ : ℝ) : ℝ := (γ - β) / β

/-- Nosal and Rocheteau (2011), p. 294 ("`r − i > 0`, which implies ... `γ < 1`"): with
`β = 1/(1 + r)`, `r > −1`, `i < r` iff `γ < 1`. -/
theorem nominalRate_lt_iff {r γ : ℝ} (hr : -1 < r) : nominalRate (1 / (1 + r)) γ < r ↔ γ < 1 := by
  have h : 0 < 1 + r := by linarith
  have he : nominalRate (1 / (1 + r)) γ = γ * (1 + r) - 1 := by
    unfold nominalRate; field_simp
  rw [he]
  constructor
  · intro h'; nlinarith
  · intro h'; nlinarith

/-- Nosal and Rocheteau (2011), (11.11) p. 292: the buyer's portfolio objective
`−iz − ar(p − p*) + σ[u(q) − c(q)]` with `c(q) = min(c(q*), z + a(p + κ))`. -/
noncomputable def portfolioObj (P : DMPrefs) (σ r κ i p a z : ℝ) : ℝ :=
  -(i * z) - a * r * (p - pstar κ r) + σ * tioliSurplus P (z + a * (p + κ))

/-- Nosal and Rocheteau (2011), (11.9) p. 291: substituting the budget constraint
`pa' + γz' + x = y + a(p + κ) + z + T` into the CM objective gives
`x − y + βV = a(p + κ) + z + T + (−pa' − γz' + βV)`. -/
theorem cm_objective_eq {p κ γ β a z T a' z' x y V : ℝ}
    (hb : p * a' + γ * z' + x = y + a * (p + κ) + z + T) :
    x - y + β * V = a * (p + κ) + z + T + (-(p * a') - γ * z' + β * V) := by
  linarith

/-- Nosal and Rocheteau (2011), (11.10) p. 292: with `W(a, z) = a(p + κ) + z + W(0, 0)` and
payments `(p + κ)d_a + d_z = c(q)`, the DM value is
`σ[u(q) − c(q)] + a(p + κ) + z + W(0, 0)`. -/
theorem Vb_eq {σ p κ a z da dz q W0 : ℝ} {W : ℝ → ℝ → ℝ}
    (hW : ∀ x y, W x y = x * (p + κ) + y + W0) (hd : (p + κ) * da + dz = P.c q) :
    σ * (P.u q + W (a - da) (z - dz)) + (1 - σ) * W a z =
      σ * (P.u q - P.c q) + a * (p + κ) + z + W0 := by
  rw [hW, hW]
  linear_combination (-σ) * hd

/-- Nosal and Rocheteau (2011), (11.9)–(11.11) p. 292: with `β = 1/(1 + r)` and
`γ = β(1 + i)`, the CM portfolio choice objective `−pa − γz + βV(a, z)` equals `β` times
(11.11) plus a constant. -/
theorem cm_choice_eq {σ r κ i p a z W0 : ℝ} (hr : 0 < r) :
    -(p * a) - 1 / (1 + r) * (1 + i) * z +
        1 / (1 + r) * (σ * tioliSurplus P (z + a * (p + κ)) + a * (p + κ) + z + W0) =
      1 / (1 + r) * (portfolioObj P σ r κ i p a z + W0) := by
  unfold portfolioObj pstar
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 292: the cost of the asset relative to money,
`r(p − p*) − i(κ + p)` (the bracket of (11.12), up to sign). -/
noncomputable def relCost (r κ i p : ℝ) : ℝ := r * (p - pstar κ r) - i * (κ + p)

/-- Nosal and Rocheteau (2011), p. 292: `(r − i)p − (1 + i)κ = r(p − p*) − i(κ + p)`. -/
theorem relCost_eq {r κ i p : ℝ} (hr : r ≠ 0) : relCost r κ i p = (r - i) * p - (1 + i) * κ := by
  unfold relCost pstar; field_simp; ring

/-- Nosal and Rocheteau (2011), (11.12)–(11.13) p. 292: with `Ω = z + a(p + κ)`, the objective
(11.11) is `−iΩ − [(r − i)p − (1 + i)κ]a + σ[u(q) − c(q)]`. -/
theorem portfolioObj_eq_1112 {σ r κ i p a z : ℝ} (hr : r ≠ 0) :
    portfolioObj P σ r κ i p a z = -(i * (z + a * (p + κ))) - ((r - i) * p - (1 + i) * κ) * a +
      σ * tioliSurplus P (z + a * (p + κ)) := by
  unfold portfolioObj pstar; field_simp; ring

/-- Nosal and Rocheteau (2011), p. 292: the costs of money and of the asset per unit,
`(i, rp − κ)` (`rp − κ = r(p − p*)`). -/
noncomputable def costs (r κ i p : ℝ) : Fin 2 → ℝ := ![i, r * p - κ]

/-- Nosal and Rocheteau (2011), p. 292: the liquid value of a unit of money and of the asset,
`(1, p + κ)`. -/
noncomputable def liquidity (κ p : ℝ) : Fin 2 → ℝ := ![1, p + κ]

/-- Nosal and Rocheteau (2011), p. 292: the liquid wealth of the portfolio `(z, a)` is
`Ω = z + a(p + κ)`. -/
theorem aggregate_liquidity (κ p z a : ℝ) :
    aggregate (liquidity κ p) ![z, a] = z + a * (p + κ) := by
  simp only [aggregate, liquidity, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Nosal and Rocheteau (2011), (11.11) p. 292: the objective (11.11) is the core portfolio
objective with costs `(i, rp − κ)` and liquidity `(1, p + κ)`. -/
theorem portfolioObj_eq_objective {σ r κ i p a z : ℝ} (hr : r ≠ 0) :
    portfolioObj P σ r κ i p a z =
      objective (costs r κ i p) (liquidity κ p) σ (tioliSurplus P) ![z, a] := by
  rw [objective, aggregate_liquidity]
  simp only [costs, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold portfolioObj pstar
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 292: the liquidity weights are nonnegative when
`p + κ ≥ 0`. -/
theorem liquidity_nonneg {κ p : ℝ} (hpk : 0 ≤ p + κ) : ∀ k, 0 ≤ liquidity κ p k := by
  intro k; fin_cases k
  · simp [liquidity]
  · simpa [liquidity] using hpk

/-- Nosal and Rocheteau (2011), p. 292: the relative cost is `(p + κ)` times the difference of the
costs of liquidity, `(p + κ)(r(p − p*)/(p + κ) − i)`. -/
theorem relCost_eq_mul {r κ i p : ℝ} (hr : r ≠ 0) (hpk : p + κ ≠ 0) :
    relCost r κ i p = (p + κ) * (liqCost r κ p - i) := by
  unfold relCost liqCost pstar; field_simp; ring

/-- Nosal and Rocheteau (2011), p. 293, case 1: when the asset is the cheaper source of liquidity
it is the best ratio, with value `r(p − p*)/(p + κ)`. -/
theorem isBestRatio_asset {r κ i p : ℝ} (hpk : 0 < p + κ) (h : liqCost r κ p ≤ i) :
    IsBestRatio (costs r κ i p) (liquidity κ p) (liqCost r κ p) := by
  have he : liqCost r κ p * (p + κ) = r * p - κ := by unfold liqCost; field_simp
  refine ⟨fun k => ?_, ⟨1, by simpa [liquidity] using hpk, by simp [costs, liquidity, he]⟩⟩
  fin_cases k
  · simpa [costs, liquidity] using h
  · simp [costs, liquidity, he]

/-- Nosal and Rocheteau (2011), p. 293, cases 2–3: when money is the (weakly) cheaper source of
liquidity it is the best ratio, with value `i`. -/
theorem isBestRatio_money {r κ i p : ℝ} (hpk : 0 < p + κ) (h : i ≤ liqCost r κ p) :
    IsBestRatio (costs r κ i p) (liquidity κ p) i := by
  have h' : i * (p + κ) ≤ r * p - κ := by
    unfold liqCost at h; rwa [le_div_iff₀ hpk] at h
  refine ⟨fun k => ?_, ⟨0, by simp [liquidity], by simp [costs, liquidity]⟩⟩
  fin_cases k
  · simp [costs, liquidity]
  · simpa [costs, liquidity] using h'

/-- Nosal and Rocheteau (2011), p. 293, case 1 ("money is more costly to hold than the real
asset ... `z = 0` ... exactly the same as problem (11.5)"): if `r(p − p*) < i(κ + p)`, a
portfolio `(z, a)` solves (11.11) iff `z = 0` and `a` solves (11.5). -/
theorem isOptimal_iff_of_relCost_neg {σ r κ i p z a : ℝ} (hr : 0 < r) (hpk : 0 < p + κ)
    (h : relCost r κ i p < 0) :
    IsOptimal (costs r κ i p) (liquidity κ p) σ (tioliSurplus P) ![z, a] ↔
      z = 0 ∧ 0 ≤ a ∧ IsMaxOn (buyerObj P σ r κ p) (Set.Ici 0) a := by
  have hlt : liqCost r κ p < i := by
    rw [relCost_eq_mul hr.ne' hpk.ne'] at h
    by_contra hc; push Not at hc
    nlinarith
  have he : liqCost r κ p * (p + κ) = r * p - κ := by unfold liqCost; field_simp
  rw [isOptimal_iff (isBestRatio_asset hpk hlt.le) (liquidity_nonneg hpk.le),
    aggregate_liquidity, isMaxOn_buyerObj_iff hr.ne' hpk]
  constructor
  · rintro ⟨hx, hb, hmax⟩
    have hz : z = 0 := by
      have h0 : 0 ≤ z := by simpa using hx 0
      rcases h0.lt_or_eq with h0 | h0
      · have := hb 0 (by simpa using h0)
        simp [costs, liquidity] at this
        linarith
      · exact h0.symm
    have ha : 0 ≤ a := by simpa using hx 1
    rw [hz, zero_add] at hmax
    exact ⟨hz, ha, hmax⟩
  · rintro ⟨rfl, ha, hmax⟩
    refine ⟨fun k => ?_, fun k hk => ?_, by rwa [zero_add]⟩
    · fin_cases k
      · simp
      · simpa using ha
    · fin_cases k
      · simp at hk
      · simp [costs, liquidity, he]

/-- Nosal and Rocheteau (2011), p. 293, case 2 ("the real asset more costly to hold than money.
Buyers will demand only real balances and `a = 0`"): if `r(p − p*) > i(κ + p)`, a portfolio
solves (11.11) iff `a = 0` and `z` solves `max −iz + σS(z)`. -/
theorem isOptimal_iff_of_relCost_pos {σ r κ i p z a : ℝ} (hr : 0 < r) (hpk : 0 < p + κ)
    (h : 0 < relCost r κ i p) :
    IsOptimal (costs r κ i p) (liquidity κ p) σ (tioliSurplus P) ![z, a] ↔
      a = 0 ∧ 0 ≤ z ∧ IsMaxOn (reduced i σ (tioliSurplus P)) (Set.Ici 0) z := by
  have hlt : i < liqCost r κ p := by
    rw [relCost_eq_mul hr.ne' hpk.ne'] at h
    by_contra hc; push Not at hc
    nlinarith
  have he : liqCost r κ p * (p + κ) = r * p - κ := by unfold liqCost; field_simp
  rw [isOptimal_iff (isBestRatio_money hpk hlt.le) (liquidity_nonneg hpk.le), aggregate_liquidity]
  constructor
  · rintro ⟨hx, hb, hmax⟩
    have ha : a = 0 := by
      have h1 : 0 ≤ a := by simpa using hx 1
      rcases h1.lt_or_eq with h1 | h1
      · have := hb 1 (by simpa using h1)
        simp [costs, liquidity] at this
        nlinarith
      · exact h1.symm
    have hz : 0 ≤ z := by simpa using hx 0
    rw [ha, zero_mul, add_zero] at hmax
    exact ⟨ha, hz, hmax⟩
  · rintro ⟨rfl, hz, hmax⟩
    refine ⟨fun k => ?_, fun k hk => ?_, by rwa [zero_mul, add_zero]⟩
    · fin_cases k
      · simpa using hz
      · simp
    · fin_cases k
      · simp [costs, liquidity]
      · simp at hk

/-- Nosal and Rocheteau (2011), p. 293, case 3 ("money and the real asset are equally costly ...
the buyer is indifferent"): if `r(p − p*) = i(κ + p)`, a portfolio solves (11.11) iff it is
nonnegative and its liquid wealth `Ω = z + a(p + κ)` solves `max −iΩ + σS(Ω)`. -/
theorem isOptimal_iff_of_relCost_eq {σ r κ i p z a : ℝ} (hr : 0 < r) (hpk : 0 < p + κ)
    (h : relCost r κ i p = 0) :
    IsOptimal (costs r κ i p) (liquidity κ p) σ (tioliSurplus P) ![z, a] ↔
      0 ≤ z ∧ 0 ≤ a ∧ IsMaxOn (reduced i σ (tioliSurplus P)) (Set.Ici 0) (z + a * (p + κ)) := by
  have heq : liqCost r κ p = i := by
    rw [relCost_eq_mul hr.ne' hpk.ne'] at h
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · linarith
  have he : i * (p + κ) = r * p - κ := by rw [← heq]; unfold liqCost; field_simp
  rw [isOptimal_iff (isBestRatio_money hpk heq.ge) (liquidity_nonneg hpk.le), aggregate_liquidity]
  constructor
  · rintro ⟨hx, _, hmax⟩
    have hz : 0 ≤ z := by simpa using hx 0
    have ha : 0 ≤ a := by simpa using hx 1
    exact ⟨hz, ha, hmax⟩
  · rintro ⟨hz, ha, hmax⟩
    refine ⟨fun k => ?_, fun k _ => ?_, hmax⟩
    · fin_cases k
      · simpa using hz
      · simpa using ha
    · fin_cases k
      · simp [costs, liquidity]
      · simp [costs, liquidity, he]

/-! ### The demand for liquid assets `ℓ(i)` (11.14) -/

/-- Nosal and Rocheteau (2011), (11.14) p. 293: the demand for liquid assets `ℓ(i) = c(q(i))`,
with `u'(q(i))/c'(q(i)) = 1 + i/σ`. -/
noncomputable def ell (P : DMPrefs) (σ i : ℝ) : ℝ := liq P σ i

/-- Nosal and Rocheteau (2011), (11.14) p. 293 ("we denote `ℓ(i)` as the solution to (11.14)"):
for `σ, i > 0`, a positive `Ω` solves `i = σ[u'(c⁻¹(Ω))/c'(c⁻¹(Ω)) − 1]` iff `Ω = ℓ(i)`. -/
theorem eq_ell_iff (hS : P.Smooth) {σ i Ω : ℝ} (hσ : 0 < σ) (hi : 0 < i) (hΩ : 0 < Ω) :
    i = σ * (ratio P (P.cinv Ω) - 1) ↔ Ω = ell P σ i := by
  have hiff := eq_qD_iff hS hσ hi (P.cinv_pos hΩ)
  constructor
  · intro h
    have hr : ratio P (P.cinv Ω) = 1 + i / σ := by rw [h]; field_simp; ring
    rw [ell, liq, ← hiff.mp hr, P.c_cinv hΩ.le]
  · intro h
    rw [h, ell, liq, P.cinv_c (qD_mem hS hσ hi).1.1.le, ratio_qD hS hσ hi]
    field_simp
    ring

/-- Nosal and Rocheteau (2011), (11.14) p. 293: `0 < ℓ(i) < c(q*)` for `σ, i > 0`. -/
theorem ell_mem (hS : P.Smooth) {σ i : ℝ} (hσ : 0 < σ) (hi : 0 < i) :
    ell P σ i ∈ Set.Ioo 0 (P.c P.qstar) :=
  liq_mem hS hσ hi

/-- Nosal and Rocheteau (2011), (11.14) p. 293: `ℓ(i)` is the unique solution of the reduced
problem `max_{Ω ≥ 0} −iΩ + σ[u(q) − c(q)]`. -/
theorem isMaxOn_reduced_iff_ell (hS : P.Smooth) {σ i Ω : ℝ} (hσ : 0 < σ) (hi : 0 < i)
    (hΩ : 0 ≤ Ω) : IsMaxOn (reduced i σ (tioliSurplus P)) (Set.Ici 0) Ω ↔ Ω = ell P σ i :=
  reduced_tioli_iff hS hσ hi hΩ

/-- Nosal and Rocheteau (2011), p. 293 and Fig. 11.4: `ℓ(i)` is strictly decreasing in
`i > 0`. -/
theorem ell_strictAntiOn (hS : P.Smooth) {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (ell P σ) (Set.Ioi 0) :=
  liq_strictAntiOn hS hσ

/-- Nosal and Rocheteau (2011), p. 295 ("as `i` tends to zero, the buyer's liquid wealth, `ℓ`,
tends to `c(q*)`"): `ℓ(0⁺) = c(q*)`. -/
theorem tendsto_ell (hS : P.Smooth) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (ell P σ) (𝓝[>] 0) (𝓝 (P.c P.qstar)) :=
  tendsto_liq hS hσ

/-- Nosal and Rocheteau (2011), p. 295 ("the output traded in bilateral matches approaches its
efficient level"): `q(i) = c⁻¹(ℓ(i)) → q*` as `i → 0⁺`. -/
theorem tendsto_q (hS : P.Smooth) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun i => P.cinv (ell P σ i)) (𝓝[>] 0) (𝓝 P.qstar) := by
  refine (tendsto_qD hS hσ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with i (hi : 0 < i)
  rw [ell, liq, P.cinv_c (qD_mem hS hσ hi).1.1.le]

/-! ### The asset price with money (11.15) -/

/-- Nosal and Rocheteau (2011), (11.15) p. 293: the asset price at which money and the asset are
equally costly, `p = (1 + i)κ/(r − i)`. -/
noncomputable def pm (r κ i : ℝ) : ℝ := (1 + i) * κ / (r - i)

/-- Nosal and Rocheteau (2011), (11.15) p. 293: for `i < r`, `r(p − p*) − i(κ + p)` is
`(r − i)(p − (1 + i)κ/(r − i))`. -/
theorem relCost_eq_mul_pm {r κ i p : ℝ} (hr : r ≠ 0) (hir : i < r) :
    relCost r κ i p = (r - i) * (p - pm r κ i) := by
  have : r - i ≠ 0 := by linarith
  rw [relCost_eq hr, pm]; field_simp

/-- Nosal and Rocheteau (2011), (11.15) p. 293: for `0 < r`, `i < r`, money and the asset are
equally costly iff `p = (1 + i)κ/(r − i)`. -/
theorem relCost_eq_zero_iff {r κ i p : ℝ} (hr : 0 < r) (hir : i < r) :
    relCost r κ i p = 0 ↔ p = pm r κ i := by
  rw [relCost_eq_mul_pm hr.ne' hir, mul_eq_zero]
  constructor
  · rintro (h | h)
    · linarith
    · linarith
  · intro h; right; rw [h, sub_self]

/-- Nosal and Rocheteau (2011), p. 293 (Fig. 11.4): money is the more costly asset iff
`p < (1 + i)κ/(r − i)`. -/
theorem relCost_neg_iff {r κ i p : ℝ} (hr : 0 < r) (hir : i < r) :
    relCost r κ i p < 0 ↔ p < pm r κ i := by
  rw [relCost_eq_mul_pm hr.ne' hir]
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

/-- Nosal and Rocheteau (2011), p. 293 (Fig. 11.4): the asset is the more costly asset iff
`p > (1 + i)κ/(r − i)`. -/
theorem relCost_pos_iff {r κ i p : ℝ} (hr : 0 < r) (hir : i < r) :
    0 < relCost r κ i p ↔ pm r κ i < p := by
  rw [relCost_eq_mul_pm hr.ne' hir]
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

/-- Nosal and Rocheteau (2011), Fig. 11.4: for `0 < i < r` and `κ > 0`,
`p* < (1 + i)κ/(r − i)`. -/
theorem pstar_lt_pm {r κ i : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hi : 0 < i) (hir : i < r) :
    pstar κ r < pm r κ i := by
  unfold pstar pm
  rw [div_lt_div_iff₀ hr (by linarith)]
  nlinarith [mul_pos hκ hi, mul_pos (mul_pos hκ hi) hr]

/-- Nosal and Rocheteau (2011), (11.15) p. 293: `p + κ = κ(1 + r)/(r − i)` at
`p = (1 + i)κ/(r − i)`. -/
theorem pm_add {r κ i : ℝ} (hir : i < r) : pm r κ i + κ = κ * (1 + r) / (r - i) := by
  have : r - i ≠ 0 := by linarith
  unfold pm; field_simp; ring

/-- Nosal and Rocheteau (2011), (11.15) p. 293: at `p = (1 + i)κ/(r − i)` the cost of liquidity
of the asset is `i`. -/
theorem liqCost_pm {r κ i : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hir : i < r) :
    liqCost r κ (pm r κ i) = i := by
  have h1 : r - i ≠ 0 := by linarith
  have h2 : 0 < κ * (1 + r) := mul_pos hκ (by linarith)
  rw [liqCost, pm_add hir]
  unfold pm
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 294 (Fig. 11.4): the threshold
`(r − i)ℓ(i)/(κ(1 + r))` of the asset supply below which money is valued. -/
noncomputable def monThreshold (P : DMPrefs) (σ r κ i : ℝ) : ℝ :=
  (r - i) * ell P σ i / (κ * (1 + r))

/-- Nosal and Rocheteau (2011), Fig. 11.4: the threshold equals `ℓ(i)/(p + κ)` at
`p = (1 + i)κ/(r − i)`, the asset demand `a(p)` of (11.6) there. -/
theorem demand_pm {σ r κ i : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hir : i < r) :
    demand P σ r κ (pm r κ i) = monThreshold P σ r κ i := by
  have h1 : r - i ≠ 0 := by linarith
  have h2 : 0 < κ * (1 + r) := mul_pos hκ (by linarith)
  rw [demand, liqCost_pm hκ hr hir, pm_add hir, monThreshold, ell]
  field_simp

/-- Nosal and Rocheteau (2011), p. 294 ("a necessary ... condition for money to be valued is that
the stock of real assets is less than `c(q*)/(p* + κ)`"): for `0 < i < r`,
`(r − i)ℓ(i)/(κ(1 + r)) < c(q*)/(p* + κ)`. -/
theorem monThreshold_lt_satThreshold (hS : P.Smooth) {σ r κ i : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hr : 0 < r) (hi : 0 < i) (hir : i < r) : monThreshold P σ r κ i < satThreshold P r κ := by
  rw [← demand_pm hκ hr hir]
  exact demand_lt hS hσ hr hκ (pstar_lt_pm hr hκ hi hir)

/-- Nosal and Rocheteau (2011), Fig. 11.4: the threshold is positive for `0 < i < r`. -/
theorem monThreshold_pos (hS : P.Smooth) {σ r κ i : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hr : 0 < r)
    (hi : 0 < i) (hir : i < r) : 0 < monThreshold P σ r κ i := by
  have := (ell_mem hS hσ hi).1
  unfold monThreshold
  have : 0 < r - i := by linarith
  positivity

/-! ### The asset demand correspondence (Fig. 11.4) -/

/-- Nosal and Rocheteau (2011), p. 293 (Fig. 11.4): a buyer's demand for the asset at price `p`
when money is available, the asset holdings of the solutions of (11.11). -/
def assetDemand (P : DMPrefs) (σ r κ i p : ℝ) : Set ℝ :=
  {a | ∃ z, IsOptimal (costs r κ i p) (liquidity κ p) σ (tioliSurplus P) ![z, a]}

/-- Nosal and Rocheteau (2011), p. 293: for `i > 0`, `r > 0` and `−κ < p < p*` no portfolio is
optimal. -/
theorem assetDemand_of_lt_pstar {σ r κ i p : ℝ} (hσ : 0 ≤ σ) (hr : 0 < r) (hi : 0 < i)
    (hpk : -κ < p) (hp : p < pstar κ r) : assetDemand P σ r κ i p = ∅ := by
  have hpk' : 0 < p + κ := by linarith
  have hneg : relCost r κ i p < 0 := by
    unfold relCost
    have : r * (p - pstar κ r) < 0 := mul_neg_of_pos_of_neg hr (by linarith)
    nlinarith
  ext a
  simp only [assetDemand, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
  intro z hz
  obtain ⟨_, ha, hmax⟩ := (isOptimal_iff_of_relCost_neg hr hpk' hneg).mp hz
  exact not_isMaxOn_of_lt_pstar hσ hr hpk hp ha hmax

/-- Nosal and Rocheteau (2011), p. 293 ("if `p = p*`, then necessarily `z = 0` ... any
`a ≥ c(q*)/(p* + κ)` is a solution"): for `i > 0` the portfolios optimal at `p*` are exactly
`z = 0`, `a ≥ c(q*)/(p* + κ)`. -/
theorem isOptimal_pstar_iff {σ r κ i z a : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hi : 0 < i) :
    IsOptimal (costs r κ i (pstar κ r)) (liquidity κ (pstar κ r)) σ (tioliSurplus P) ![z, a] ↔
      z = 0 ∧ satThreshold P r κ ≤ a := by
  have hpk := add_pos_of_pstar_le hκ hr le_rfl
  have hneg : relCost r κ i (pstar κ r) < 0 := by
    unfold relCost; rw [sub_self, mul_zero]
    have := pstar_pos hκ hr
    nlinarith
  rw [isOptimal_iff_of_relCost_neg hr hpk hneg]
  constructor
  · rintro ⟨hz, ha, hmax⟩
    exact ⟨hz, (isMaxOn_pstar_iff hσ hr hκ ha).mp hmax⟩
  · rintro ⟨hz, hL⟩
    have ha : 0 ≤ a := (satThreshold_pos hr hκ).le.trans hL
    exact ⟨hz, ha, (isMaxOn_pstar_iff hσ hr hκ ha).mpr hL⟩

/-- Nosal and Rocheteau (2011), p. 293 (Fig. 11.4): for `i > 0`, the demand at `p*` is
`[c(q*)/(p* + κ), ∞)`. -/
theorem assetDemand_pstar {σ r κ i : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ) (hi : 0 < i) :
    assetDemand P σ r κ i (pstar κ r) = Set.Ici (satThreshold P r κ) := by
  ext a
  simp only [assetDemand, Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · rintro ⟨z, hz⟩; exact ((isOptimal_pstar_iff hσ hr hκ hi).mp hz).2
  · intro h; exact ⟨0, (isOptimal_pstar_iff hσ hr hκ hi).mpr ⟨rfl, h⟩⟩

/-- Nosal and Rocheteau (2011), p. 293 ("if `p ∈ (p*, (1 + i)κ/(r − i))`, then `z = 0`, and `a` is
the unique solution to (11.6)"): the demand is `{a(p)}`. -/
theorem assetDemand_of_lt_pm (hS : P.Smooth) {σ r κ i p : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hκ : 0 < κ) (hir : i < r) (hp : pstar κ r < p) (hpm : p < pm r κ i) :
    assetDemand P σ r κ i p = {demand P σ r κ p} := by
  have hpk := add_pos_of_pstar_le hκ hr hp.le
  have hneg := (relCost_neg_iff hr hir).mpr hpm
  ext a
  simp only [assetDemand, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨_, ha, hmax⟩ := (isOptimal_iff_of_relCost_neg hr hpk hneg).mp hz
    exact (isMaxOn_iff_eq_demand hS hσ hr hκ hp ha).mp hmax
  · rintro rfl
    have hd := (demand_pos hS hσ hr hκ hp).le
    exact ⟨0, (isOptimal_iff_of_relCost_neg hr hpk hneg).mpr
      ⟨rfl, hd, (isMaxOn_iff_eq_demand hS hσ hr hκ hp hd).mpr rfl⟩⟩

/-- Nosal and Rocheteau (2011), p. 293 ("if `p = (1 + i)κ/(r − i)`, then any
`a ∈ [0, ℓ(i)/(p + κ)]` is a solution"): for `0 < i < r` the demand at the indifference price is
`[0, (r − i)ℓ(i)/(κ(1 + r))]`, and the optimal real balances are `z = ℓ(i) − a(p + κ)`. -/
theorem isOptimal_pm_iff (hS : P.Smooth) {σ r κ i z a : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hκ : 0 < κ) (hi : 0 < i) (hir : i < r) :
    IsOptimal (costs r κ i (pm r κ i)) (liquidity κ (pm r κ i)) σ (tioliSurplus P) ![z, a] ↔
      0 ≤ a ∧ a ≤ monThreshold P σ r κ i ∧ z = ell P σ i - a * (pm r κ i + κ) := by
  have hpk := add_pos_of_pstar_le hκ hr (pstar_lt_pm hr hκ hi hir).le
  have hT : monThreshold P σ r κ i = ell P σ i / (pm r κ i + κ) := by
    rw [← demand_pm hκ hr hir, demand, liqCost_pm hκ hr hir]; rfl
  rw [isOptimal_iff_of_relCost_eq hr hpk ((relCost_eq_zero_iff hr hir).mpr rfl), hT,
    le_div_iff₀ hpk]
  constructor
  · rintro ⟨hz, ha, hmax⟩
    have he := (isMaxOn_reduced_iff_ell hS hσ hi (by positivity)).mp hmax
    exact ⟨ha, by linarith, by linarith⟩
  · rintro ⟨ha, hle, hz⟩
    have hl := (ell_mem hS hσ hi).1
    refine ⟨by linarith, ha, (isMaxOn_reduced_iff_ell hS hσ hi ?_).mpr (by linarith)⟩
    rw [hz]; linarith

/-- Nosal and Rocheteau (2011), p. 293 (Fig. 11.4, the vertical segment): for `0 < i < r`,
the demand at `p = (1 + i)κ/(r − i)` is `[0, (r − i)ℓ(i)/(κ(1 + r))]`. -/
theorem assetDemand_pm (hS : P.Smooth) {σ r κ i : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hi : 0 < i) (hir : i < r) :
    assetDemand P σ r κ i (pm r κ i) = Set.Icc 0 (monThreshold P σ r κ i) := by
  ext a
  simp only [assetDemand, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨h1, h2, _⟩ := (isOptimal_pm_iff hS hσ hr hκ hi hir).mp hz
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, (isOptimal_pm_iff hS hσ hr hκ hi hir).mpr ⟨h1, h2, rfl⟩⟩

/-- Nosal and Rocheteau (2011), p. 293 ("if `p > (1 + i)κ/(r − i)` ... `a = 0`"): for
`0 < i < r` the demand above the indifference price is `{0}`, with `z = ℓ(i)`. -/
theorem assetDemand_of_gt_pm (hS : P.Smooth) {σ r κ i p : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hκ : 0 < κ) (hi : 0 < i) (hir : i < r) (hp : pm r κ i < p) :
    assetDemand P σ r κ i p = {0} := by
  have hpk := add_pos_of_pstar_le hκ hr ((pstar_lt_pm hr hκ hi hir).trans hp).le
  have hpos := (relCost_pos_iff hr hir).mpr hp
  ext a
  simp only [assetDemand, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact ((isOptimal_iff_of_relCost_pos hr hpk hpos).mp hz).1
  · rintro rfl
    have hl := (ell_mem hS hσ hi).1
    exact ⟨ell P σ i, (isOptimal_iff_of_relCost_pos hr hpk hpos).mpr
      ⟨rfl, hl.le, (isMaxOn_reduced_iff_ell hS hσ hi hl.le).mpr rfl⟩⟩

/-- Nosal and Rocheteau (2011), p. 294: the aggregate of the choice set `[l, b]` over the unit
interval of buyers is `[l, b]`. -/
theorem aggOf_Icc (l b : ℝ) : aggOf (Set.Icc l b) = Set.Icc l b := by
  ext x
  simp only [aggOf, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨a, hint, ha, rfl⟩
    have h1 := setIntegral_mono_on (continuous_const (y := l)).integrableOn_Icc hint
      measurableSet_Icc fun j hj => (ha j hj).1
    have h2 := setIntegral_mono_on hint (continuous_const (y := b)).integrableOn_Icc
      measurableSet_Icc fun j hj => (ha j hj).2
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul] at h1 h2
    exact ⟨h1, h2⟩
  · intro hx
    refine ⟨fun _ => x, (continuous_const).integrableOn_Icc, fun _ _ => hx, ?_⟩
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]
    simp

/-- Nosal and Rocheteau (2011), p. 294: the aggregate asset demand correspondence `A^d(p)` with
fiat money. -/
def aggAssetDemand (P : DMPrefs) (σ r κ i p : ℝ) : Set ℝ := aggOf (assetDemand P σ r κ i p)

/-- Nosal and Rocheteau (2011), p. 294 (Fig. 11.4): for `0 < i < r`, `A > 0` and `p > −κ`,
`A ∈ A^d(p)` iff `p = p*` and `A ≥ c(q*)/(p* + κ)`, or `p* < p < (1 + i)κ/(r − i)` and
`A = a(p)`, or `p = (1 + i)κ/(r − i)` and `A ≤ (r − i)ℓ(i)/(κ(1 + r))`. -/
theorem mem_aggAssetDemand_iff (hS : P.Smooth) {σ r κ i A p : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hκ : 0 < κ) (hi : 0 < i) (hir : i < r) (hA : 0 < A) (hpk : -κ < p) :
    A ∈ aggAssetDemand P σ r κ i p ↔
      (p = pstar κ r ∧ satThreshold P r κ ≤ A) ∨
        (pstar κ r < p ∧ p < pm r κ i ∧ A = demand P σ r κ p) ∨
          (p = pm r κ i ∧ A ≤ monThreshold P σ r κ i) := by
  have hpm := pstar_lt_pm hr hκ hi hir
  unfold aggAssetDemand
  rcases lt_trichotomy p (pstar κ r) with h | rfl | h
  · rw [assetDemand_of_lt_pstar hσ.le hr hi hpk h, aggOf_empty]
    simp only [Set.mem_empty_iff_false, false_iff, not_or, not_and]
    refine ⟨fun e => absurd e h.ne, fun e => absurd e (not_lt.mpr h.le), fun e => ?_⟩
    rw [e] at h; exact absurd (h.trans hpm) (lt_irrefl _)
  · rw [assetDemand_pstar hσ hr hκ hi, aggOf_Ici, Set.mem_Ici]
    simp [hpm.ne]
  · rcases lt_trichotomy p (pm r κ i) with h' | rfl | h'
    · rw [assetDemand_of_lt_pm hS hσ hr hκ hir h h', aggOf_singleton, Set.mem_singleton_iff]
      simp [h, h', h.ne', h'.ne]
    · rw [assetDemand_pm hS hσ hr hκ hi hir, aggOf_Icc, Set.mem_Icc]
      simp [hA.le, h.ne']
    · rw [assetDemand_of_gt_pm hS hσ hr hκ hi hir h', aggOf_singleton, Set.mem_singleton_iff]
      simp only [hA.ne', false_iff, not_or, not_and]
      exact ⟨fun e => absurd e h.ne', fun _ e => absurd e (not_lt.mpr h'.le),
        fun e => absurd e h'.ne'⟩

/-- Nosal and Rocheteau (2011), p. 294 ("the asset price is uniquely determined by the
intersection of the aggregate demand correspondence ... and the horizontal supply"): for
`0 < i < r` and `A > 0` there is exactly one `p > −κ` with `A ∈ A^d(p)`. -/
theorem existsUnique_marketClears (hS : P.Smooth) {σ r κ i A : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hκ : 0 < κ) (hi : 0 < i) (hir : i < r) (hA : 0 < A) :
    ∃! p, -κ < p ∧ A ∈ aggAssetDemand P σ r κ i p := by
  have hpm := pstar_lt_pm hr hκ hi hir
  have hp0 := pstar_pos hκ hr
  have hTL := monThreshold_lt_satThreshold hS hσ hκ hr hi hir
  have hdpm := demand_pm (P := P) (σ := σ) hκ hr hir
  have hex : ∃ p, -κ < p ∧ A ∈ aggAssetDemand P σ r κ i p := by
    rcases le_or_gt A (monThreshold P σ r κ i) with h | h
    · exact ⟨pm r κ i, by linarith, (mem_aggAssetDemand_iff hS hσ hr hκ hi hir hA
        (by linarith)).mpr (Or.inr (Or.inr ⟨rfl, h⟩))⟩
    · rcases pe_cases hS hσ hr hκ hA with ⟨e, l⟩ | ⟨g, d⟩
      · exact ⟨pstar κ r, by linarith, (mem_aggAssetDemand_iff hS hσ hr hκ hi hir hA
          (by linarith)).mpr (Or.inl ⟨rfl, l⟩)⟩
      · have hlt : pe P σ r κ A < pm r κ i := by
          by_contra hc; push Not at hc
          have := (demand_strictAntiOn hS hσ hr hκ).antitoneOn (hpm : pstar κ r < pm r κ i) g hc
          linarith
        exact ⟨pe P σ r κ A, by linarith, (mem_aggAssetDemand_iff hS hσ hr hκ hi hir hA
          (by linarith)).mpr (Or.inr (Or.inl ⟨g, hlt, d⟩))⟩
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, hp, fun p' hp' => ?_⟩
  have h1 := (mem_aggAssetDemand_iff hS hσ hr hκ hi hir hA hp.1).mp hp.2
  have h2 := (mem_aggAssetDemand_iff hS hσ hr hκ hi hir hA hp'.1).mp hp'.2
  rcases h1 with ⟨e1, l1⟩ | ⟨g1, m1, d1⟩ | ⟨e1, l1⟩ <;>
    rcases h2 with ⟨e2, l2⟩ | ⟨g2, m2, d2⟩ | ⟨e2, l2⟩
  · rw [e1, e2]
  · have := demand_lt hS hσ hr hκ g2; rw [← d2] at this; exact absurd l1 (not_le.mpr this)
  · linarith
  · have := demand_lt hS hσ hr hκ g1; rw [← d1] at this; exact absurd l2 (not_le.mpr this)
  · exact (demand_strictAntiOn hS hσ hr hκ).injOn g2 g1 (d2.symm.trans d1)
  · have := (demand_strictAntiOn hS hσ hr hκ) g1 hpm m1
    rw [hdpm, ← d1] at this; linarith
  · linarith
  · have := (demand_strictAntiOn hS hσ hr hκ) g2 hpm m2
    rw [hdpm, ← d2] at this; linarith
  · rw [e1, e2]

/-! ### Monetary equilibrium (11.15)–(11.16) -/

/-- Nosal and Rocheteau (2011), p. 294: a stationary monetary equilibrium at asset price `p`
with real balances `z`: money is valued, `z > 0`, and the buyers' portfolio of real balances `z`
and the whole asset supply `A` solves (11.11). -/
def IsMonetaryEq (P : DMPrefs) (σ r κ i A p z : ℝ) : Prop :=
  0 < z ∧ IsOptimal (costs r κ i p) (liquidity κ p) σ (tioliSurplus P) ![z, A]

/-- Nosal and Rocheteau (2011), p. 294 and p. 302 (`r(p − p*) = iκ + ip` when both are held): in
a monetary equilibrium with `A > 0`, the asset and money are equally costly. -/
theorem IsMonetaryEq.tie {σ r κ i A p z : ℝ} (h : IsMonetaryEq P σ r κ i A p z) (hA : 0 < A)
    (hpk : -κ < p) : r * p - κ = i * (1 * (p + κ)) :=
  NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries.assetPricing_tie h.2 (m := 0) (k := 1)
    (by simp [costs]) (by simp [liquidity]) (by simp [costs]) (by simp [liquidity])
    (by linarith) (by simpa using h.1) (by simpa using hA)

/-- Nosal and Rocheteau (2011), p. 294 ("in a monetary equilibrium, `r − i > 0`"): for `r > 0`
and `p > −κ`, a monetary equilibrium has `i < r`. -/
theorem IsMonetaryEq.lt_r {σ r κ i A p z : ℝ} (h : IsMonetaryEq P σ r κ i A p z) (hA : 0 < A)
    (hpk : -κ < p) (hκ : 0 < κ) (hr : 0 < r) : i < r := by
  have ht := h.tie hA hpk
  by_contra hc; push Not at hc
  rcases le_or_gt 0 p with hp | hp
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right (by linarith : -p ≤ κ) (by linarith : 0 ≤ i - r),
      mul_pos hκ hr]

/-- Nosal and Rocheteau (2011), p. 294 ("the inflation rate must be negative ... `γ < 1`"): with
`β = 1/(1 + r)` and `i = (γ − β)/β`, a monetary equilibrium has `γ < 1`. -/
theorem IsMonetaryEq.gamma_lt_one {σ r κ γ A p z : ℝ}
    (h : IsMonetaryEq P σ r κ (nominalRate (1 / (1 + r)) γ) A p z) (hA : 0 < A) (hpk : -κ < p)
    (hκ : 0 < κ) (hr : 0 < r) : γ < 1 :=
  (nominalRate_lt_iff (by linarith)).mp (h.lt_r hA hpk hκ hr)

/-- Nosal and Rocheteau (2011), (11.15) p. 293: in a monetary equilibrium the asset price is
`p = (1 + i)κ/(r − i)`. -/
theorem IsMonetaryEq.price_eq {σ r κ i A p z : ℝ} (h : IsMonetaryEq P σ r κ i A p z)
    (hA : 0 < A) (hpk : -κ < p) (hκ : 0 < κ) (hr : 0 < r) : p = pm r κ i := by
  have hir := h.lt_r hA hpk hκ hr
  have ht := h.tie hA hpk
  have : r - i ≠ 0 := by linarith
  rw [pm, eq_div_iff this]
  linarith

/-- Nosal and Rocheteau (2011), (11.14) p. 293: in a monetary equilibrium (`σ, i, r > 0`) the
liquid wealth is `z + A(p + κ) = ℓ(i)`, so real balances are
`z = ℓ(i) − Aκ(1 + r)/(r − i)`. -/
theorem IsMonetaryEq.z_eq (hS : P.Smooth) {σ r κ i A p z : ℝ} (h : IsMonetaryEq P σ r κ i A p z)
    (hσ : 0 < σ) (hr : 0 < r) (hA : 0 < A) (hpk : -κ < p) (hκ : 0 < κ) (hi : 0 < i) :
    z = ell P σ i - A * (κ * (1 + r) / (r - i)) := by
  have hir := h.lt_r hA hpk hκ hr
  have hp := h.price_eq hA hpk hκ hr
  subst hp
  obtain ⟨_, _, hz⟩ := (isOptimal_pm_iff hS hσ hr hκ hi hir).mp h.2
  rw [hz, pm_add hir]

/-- Nosal and Rocheteau (2011), p. 294 ("a monetary equilibrium exists if
`A < [(r − i)/κ(1 + r)]ℓ(i)`", here necessary and sufficient): for `σ, r, κ, A, i > 0`, there is
a monetary equilibrium iff `i < r` and `A < (r − i)ℓ(i)/(κ(1 + r))`. -/
theorem exists_monetaryEq_iff (hS : P.Smooth) {σ r κ i A : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hκ : 0 < κ) (hi : 0 < i) (hA : 0 < A) :
    (∃ p z, -κ < p ∧ IsMonetaryEq P σ r κ i A p z) ↔ i < r ∧ A < monThreshold P σ r κ i := by
  constructor
  · rintro ⟨p, z, hpk, h⟩
    have hir := h.lt_r hA hpk hκ hr
    have hz := h.z_eq hS hσ hr hA hpk hκ hi
    refine ⟨hir, ?_⟩
    have hpos := h.1
    have h1 : 0 < r - i := by linarith
    have h2 : 0 < κ * (1 + r) := mul_pos hκ (by linarith)
    rw [monThreshold, lt_div_iff₀ h2]
    rw [hz] at hpos
    have : A * (κ * (1 + r) / (r - i)) < ell P σ i := by linarith
    rw [mul_div_assoc', div_lt_iff₀ h1] at this
    linarith
  · rintro ⟨hir, hT⟩
    have hpk := add_pos_of_pstar_le hκ hr (pstar_lt_pm hr hκ hi hir).le
    have h1 : 0 < r - i := by linarith
    have h2 : 0 < κ * (1 + r) := mul_pos hκ (by linarith)
    refine ⟨pm r κ i, ell P σ i - A * (pm r κ i + κ), by linarith, ?_,
      (isOptimal_pm_iff hS hσ hr hκ hi hir).mpr ⟨hA.le, hT.le, rfl⟩⟩
    rw [monThreshold, lt_div_iff₀ h2] at hT
    rw [pm_add hir, sub_pos, mul_div_assoc', div_lt_iff₀ h1]
    linarith

/-- Nosal and Rocheteau (2011), (11.16) p. 295: in a monetary equilibrium (`i ≥ 0`) the gross
return of the asset is `R_a = (p + κ)/p = (1 + r)/(1 + i)`, the return of money. -/
theorem IsMonetaryEq.assetReturn_eq {σ r κ i A p z : ℝ} (h : IsMonetaryEq P σ r κ i A p z)
    (hA : 0 < A) (hpk : -κ < p) (hκ : 0 < κ) (hr : 0 < r) (hi : 0 ≤ i) :
    (p + κ) / p = (1 + r) / (1 + i) := by
  have hir := h.lt_r hA hpk hκ hr
  have ht := h.tie hA hpk
  have hp0 : 0 < p := by
    rw [h.price_eq hA hpk hκ hr, pm]
    exact div_pos (mul_pos (by linarith) hκ) (by linarith)
  rw [div_eq_div_iff hp0.ne' (by linarith)]
  linarith

/-- Nosal and Rocheteau (2011), (11.16) p. 295: `(1 + r)/(1 + i) = γ⁻¹` for `β = 1/(1 + r)` and
`γ = β(1 + i)`. -/
theorem assetReturn_eq_gamma_inv {r i : ℝ} (hr : -1 < r) (hi : -1 < i) :
    (1 + r) / (1 + i) = (1 / (1 + r) * (1 + i))⁻¹ := by
  have : 1 + r ≠ 0 := by linarith
  have : 1 + i ≠ 0 := by linarith
  field_simp

/-- Nosal and Rocheteau (2011), p. 295 ("since `R_a = (p + κ)/p > 1`, the gross growth rate of
money must be less than one"): for `p, κ > 0`, `R_a > 1`, hence `γ = R_a⁻¹ < 1`. -/
theorem assetReturn_gt_one {p κ : ℝ} (hp : 0 < p) (hκ : 0 < κ) : 1 < (p + κ) / p := by
  rw [one_lt_div hp]; linarith

/-- Nosal and Rocheteau (2011), (11.15) p. 294 ("`∂p/∂i > 0`"): for `i ≠ r`,
`∂p/∂i = κ(1 + r)/(r − i)²`. -/
theorem hasDerivAt_pm {r κ i : ℝ} (hir : r - i ≠ 0) :
    HasDerivAt (pm r κ) (κ * (1 + r) / (r - i) ^ 2) i := by
  have h1 : HasDerivAt (fun x => (1 + x) * κ) κ i := by
    simpa using ((hasDerivAt_id' i).const_add 1).mul_const κ
  have h2 : HasDerivAt (fun x => r - x) (-1) i := by
    simpa using (hasDerivAt_id' i).const_sub r
  have he : pm r κ = fun x => (1 + x) * κ / (r - x) := rfl
  rw [he]
  convert h1.div h2 hir using 1
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 294 ("the price of the real asset is increasing with the rate
of inflation"): for `κ > 0`, `r > −1`, `p = (1 + i)κ/(r − i)` is strictly increasing on
`(−∞, r)`. -/
theorem pm_strictMonoOn {r κ : ℝ} (hκ : 0 < κ) (hr : -1 < r) :
    StrictMonoOn (pm r κ) (Set.Iio r) := by
  intro x (hx : x < r) y (hy : y < r) hxy
  have hx' : 0 < r - x := by linarith
  have hy' : 0 < r - y := by linarith
  have ex : pm r κ x = κ * (1 + r) / (r - x) - κ := by unfold pm; field_simp; ring
  have ey : pm r κ y = κ * (1 + r) / (r - y) - κ := by unfold pm; field_simp; ring
  rw [ex, ey]
  have : κ * (1 + r) / (r - x) < κ * (1 + r) / (r - y) :=
    div_lt_div_of_pos_left (mul_pos hκ (by linarith)) hy' (by linarith)
  linarith

/-- Nosal and Rocheteau (2011), p. 295 ("the asset price converges to its fundamental value"):
`(1 + i)κ/(r − i) → κ/r = p*` as `i → 0⁺`. -/
theorem tendsto_pm {r κ : ℝ} (hr : 0 < r) :
    Tendsto (pm r κ) (𝓝[>] 0) (𝓝 (pstar κ r)) := by
  have h : ContinuousAt (pm r κ) 0 :=
    (hasDerivAt_pm (by simpa using hr.ne')).continuousAt
  have : pm r κ 0 = pstar κ r := by simp [pm, pstar]
  rw [← this]
  exact h.tendsto.mono_left nhdsWithin_le_nhds

/-- Nosal and Rocheteau (2011), p. 295 ("the gross rate of return on all assets will converge to
one plus the rate of time preference"): `(1 + r)/(1 + i) → 1 + r` as `i → 0⁺`. -/
theorem tendsto_assetReturn {r : ℝ} :
    Tendsto (fun i : ℝ => (1 + r) / (1 + i)) (𝓝[>] 0) (𝓝 (1 + r)) := by
  have : Tendsto (fun i : ℝ => (1 + r) / (1 + i)) (𝓝 0) (𝓝 ((1 + r) / (1 + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by norm_num)
  rw [add_zero, div_one] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- Nosal and Rocheteau (2011), p. 295: as `i → 0⁺` the real balances of a monetary equilibrium,
`ℓ(i) − Aκ(1 + r)/(r − i)`, tend to `c(q*) − A(p* + κ)`. -/
theorem tendsto_realBalances (hS : P.Smooth) {σ r κ A : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hκ : 0 < κ) :
    Tendsto (fun i => ell P σ i - A * (κ * (1 + r) / (r - i))) (𝓝[>] 0)
      (𝓝 (P.c P.qstar - A * (pstar κ r + κ))) := by
  have h : Tendsto (fun i : ℝ => κ * (1 + r) / (r - i)) (𝓝 0) (𝓝 (κ * (1 + r) / (r - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_id) (by rw [sub_zero]; exact hr.ne')
  have he : κ * (1 + r) / (r - 0) = pstar κ r + κ := by
    rw [sub_zero]; unfold pstar; field_simp
  rw [he] at h
  exact (tendsto_ell hS hσ).sub ((h.mono_left nhdsWithin_le_nhds).const_mul A)

/-! ### Instances `u = 2√q`, `c = q` -/

/-- Nosal and Rocheteau (2011), (11.14) with `u = 2√q`, `c = q`, `σ = 1`, `i = 1/2`:
`ℓ(1/2) = 4/9`. -/
theorem sqrt_ell : ell sqrtLinear 1 (1 / 2) = 4 / 9 := by
  rw [ell, liq, sqrtLinear_qD one_pos (by norm_num)]
  change ((1 : ℝ) / (1 + 1 / 2)) ^ 2 = 4 / 9
  norm_num

/-- Nosal and Rocheteau (2011), p. 294, instance: with `u = 2√q`, `c = q`, `σ = r = κ = 1`,
`i = 1/2`, the threshold is `(r − i)ℓ(i)/(κ(1 + r)) = 1/9`. -/
theorem sqrt_monThreshold : monThreshold sqrtLinear 1 1 1 (1 / 2) = 1 / 9 := by
  rw [monThreshold, sqrt_ell]; norm_num

/-- Nosal and Rocheteau (2011), pp. 293–294, non-vacuity of `IsMonetaryEq`: with `u = 2√q`,
`c = q`, `σ = r = κ = 1`, `i = 1/2` and `A = 1/18`, the asset price is `p = 3` and real balances
`z = 2/9` form a monetary equilibrium. -/
theorem sqrt_monetaryEq : IsMonetaryEq sqrtLinear 1 1 1 (1 / 2) (1 / 18) 3 (2 / 9) := by
  have hpm : pm 1 1 (1 / 2) = 3 := by norm_num [pm]
  refine ⟨by norm_num, ?_⟩
  rw [← hpm]
  refine (isOptimal_pm_iff sqrtLinear_smooth one_pos one_pos one_pos (by norm_num)
    (by norm_num)).mpr ⟨by norm_num, by rw [sqrt_monThreshold]; norm_num, ?_⟩
  rw [sqrt_ell, hpm]; norm_num

/-- Nosal and Rocheteau (2011), p. 294 ("a necessary, but not sufficient, condition"): with
`u = 2√q`, `c = q`, `σ = r = κ = 1`, `i = 1/2` and `A = 1/4`, the supply is below
`c(q*)/(p* + κ) = 1/2` but there is no monetary equilibrium (`A > 1/9`). -/
theorem sqrt_not_sufficient :
    (1 : ℝ) / 4 < satThreshold sqrtLinear 1 1 ∧
      ¬ ∃ p z, -1 < p ∧ IsMonetaryEq sqrtLinear 1 1 1 (1 / 2) (1 / 4) p z := by
  refine ⟨by rw [sqrt_satThreshold]; norm_num, fun h => ?_⟩
  have := ((exists_monetaryEq_iff sqrtLinear_smooth one_pos one_pos one_pos (by norm_num)
    (by norm_num)).mp h).2
  rw [sqrt_monThreshold] at this
  norm_num at this

end NosalRocheteau.AssetPrices.MonetaryPolicy
