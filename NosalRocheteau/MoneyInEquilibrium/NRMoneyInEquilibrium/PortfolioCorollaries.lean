/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.PortfolioLemma
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Corollaries of the portfolio lemma

Nosal and Rocheteau (2011), stated abstractly so that the chapter projects instantiate them:

* §10.1, pp. 252–257, (10.4)–(10.7): an asset with gross real return `R` costs
  `1/(βR) − 1` per unit of next-period liquidity (`returnCost`; `r` for money at constant prices,
  `(1 − βR)/(βR)` for capital, `i` for money with inflation). Two assets are held together only
  at equal returns (`coexist_returns_eq`); a held asset has the highest return
  (`return_le_of_held`); a solution exists iff `βR_k ≤ 1` for all `k`
  (`exists_isOptimal_returns_iff`). Money and capital: coexistence only at `R = 1`, and money is
  not valued if `R > 1` (`moneyCapital_coexist`, `moneyCapital_money_zero`).
* §10.2.1, pp. 263–264, (10.20)–(10.22): with two currencies of equal cost the exchange rate is
  indeterminate: every `ε ≥ 0` with `φ₂ = c(q)/(εM₁ + M₂)` is an equilibrium
  (`exchangeRate_indeterminate`).
* §10.3, pp. 270–274, (10.33)–(10.41): rate-of-return dominance (`bond_rate_nonpos`,
  `money_zero_of_bond_rate_pos`), the rate on partially liquid bonds (10.41)
  (`illiquidBond_rate`), and the value of money (10.37) with open-market irrelevance
  (`bonds_isOptimal_iff`).
* §11.4, pp. 300–303, (11.30)–(11.36): the multi-asset pricing condition
  `iν_k(p_k + κ_k) = r(p_k − p_k*)` and (11.33) `p_k = (1 + iν_k)κ_k/(r − iν_k)`
  (`assetPrice_eq`), `r > iν_k` (`rate_gt_of_held`), the gross returns (11.35)
  (`assetReturn_eq`) and their ordering (11.36) (`assetReturn_ratio_gt_one`); market clearing at
  exogenous supplies (`isOptimal_of_supplies`).
* §6.2, pp. 133–135, (6.9)–(6.18): interest on currency: a solution exists iff
  `γ ≥ β(1 + i_m)` and satiation is optimal iff `γ = β(1 + i_m)`
  (`interestOnCurrency_exists_iff`, `interestOnCurrency_sat_iff`).

Correction: (11.36) p. 303 prints `R_{k'}/R_k = (1 + iν_k)/(1 + iν_{k'}) > 0` for
`ν_k > ν_{k'}`; the ordering claimed needs `> 1`, which holds for `i > 0`
(`assetReturn_ratio_gt_one`). The printed `> 0` is true but does not give the ordering.
-/

namespace NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries

open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioLemma

/-- Nosal and Rocheteau (2011), (10.4) p. 255: the cost of carrying one unit of next-period DM
liquidity in an asset with gross real return `R`, `1/(βR) − 1` (`r = (1 − β)/β` for money at
constant prices, `(1 − βR)/(βR)` for capital, `i` for money with inflation `γ = 1/R`). -/
noncomputable def returnCost (β R : ℝ) : ℝ := 1 / (β * R) - 1

/-- Nosal and Rocheteau (2011), (10.4) p. 255: the cost of capital is `(1 − βR)/(βR)`. -/
theorem returnCost_eq {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    returnCost β R = (1 - β * R) / (β * R) := by
  have := mul_pos hβ hR
  rw [returnCost]; field_simp

/-- Nosal and Rocheteau (2011), p. 255 and p. 130: the cost of money at constant prices
(`R = 1`) is `r = (1 − β)/β`. -/
theorem returnCost_one {β : ℝ} (hβ : 0 < β) : returnCost β 1 = (1 - β) / β := by
  rw [returnCost_eq hβ one_pos, mul_one]

/-- Nosal and Rocheteau (2011), p. 255 and p. 261: a higher return means a lower cost of
liquidity. -/
theorem returnCost_lt_iff {β R₁ R₂ : ℝ} (hβ : 0 < β) (h₁ : 0 < R₁) (h₂ : 0 < R₂) :
    returnCost β R₂ < returnCost β R₁ ↔ R₁ < R₂ := by
  rw [returnCost, returnCost, sub_lt_sub_iff_right,
    one_div_lt_one_div (mul_pos hβ h₂) (mul_pos hβ h₁)]
  exact mul_lt_mul_iff_right₀ hβ

/-- Nosal and Rocheteau (2011), p. 255: equal costs of liquidity iff equal returns. -/
theorem returnCost_eq_iff {β R₁ R₂ : ℝ} (hβ : 0 < β) (h₁ : 0 < R₁) (h₂ : 0 < R₂) :
    returnCost β R₁ = returnCost β R₂ ↔ R₁ = R₂ := by
  constructor
  · intro h
    rcases lt_trichotomy R₁ R₂ with hlt | heq | hgt
    · exact absurd h ((returnCost_lt_iff hβ h₁ h₂).mpr hlt).ne'
    · exact heq
    · exact absurd h ((returnCost_lt_iff hβ h₂ h₁).mpr hgt).ne
  · rintro rfl; rfl

/-- Nosal and Rocheteau (2011), p. 256 ("we assume `βR ≤ 1`"): the cost of liquidity is
nonnegative iff `βR ≤ 1`. -/
theorem returnCost_nonneg_iff {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    0 ≤ returnCost β R ↔ β * R ≤ 1 := by
  have h := mul_pos hβ hR
  rw [returnCost_eq hβ hR]
  constructor
  · intro h'
    by_contra hc
    push Not at hc
    have : (1 - β * R) / (β * R) < 0 := div_neg_of_neg_of_pos (by linarith) h
    linarith
  · intro h'; exact div_nonneg (by linarith) h.le

/-- Nosal and Rocheteau (2011), §10.1, p. 255 ("a buyer equalizes the cost of having an
additional unit of the asset in the DM with its expected liquidity return"): if two fully
liquid assets with returns `R_j`, `R_k` are both held in an optimum, `R_j = R_k`. -/
theorem coexist_returns_eq {ι : Type*} [Fintype ι] {β σ : ℝ} {S : ℝ → ℝ} {R x : ι → ℝ}
    (hβ : 0 < β) (hR : ∀ k, 0 < R k)
    (hx : IsOptimal (fun k => returnCost β (R k)) (fun _ => 1) σ S x) {j k : ι}
    (hxj : 0 < x j) (hxk : 0 < x k) : R j = R k := by
  have := hx.ratio_tie hxj hxk one_pos one_pos
  simp only [mul_one] at this
  exact (returnCost_eq_iff hβ (hR j) (hR k)).mp this

/-- Nosal and Rocheteau (2011), §10.1, p. 255 and §10.3, p. 272 (rate-of-return dominance, in
general form): an asset held in an optimum has the highest return among fully liquid assets. -/
theorem return_le_of_held {ι : Type*} [Fintype ι] {β σ : ℝ} {S : ℝ → ℝ} {R x : ι → ℝ}
    (hβ : 0 < β) (hR : ∀ k, 0 < R k)
    (hx : IsOptimal (fun k => returnCost β (R k)) (fun _ => 1) σ S x) {j : ι} (hxj : 0 < x j)
    (k : ι) : R k ≤ R j := by
  have := hx.cost_mul_le hxj one_pos one_pos (k := k)
  simp only [mul_one] at this
  by_contra hlt
  push Not at hlt
  exact absurd this (not_le.mpr ((returnCost_lt_iff hβ (hR j) (hR k)).mpr hlt))

/-- Nosal and Rocheteau (2011), p. 256 ("If `βR > 1` ... the buyer's problem has no solution"):
for a `SurplusShape` and `σ > 0`, the portfolio problem over fully liquid assets with returns
`R_k` has a solution iff `βR_k ≤ 1` for every `k`. -/
theorem exists_isOptimal_returns_iff {ι : Type*} [Fintype ι] {β σ Ωs : ℝ} {S : ℝ → ℝ}
    {R : ι → ℝ} (hS : SurplusShape S Ωs) (hσ : 0 < σ) (hβ : 0 < β) (hR : ∀ k, 0 < R k) :
    (∃ x, IsOptimal (fun k => returnCost β (R k)) (fun _ => 1) σ S x) ↔
      ∀ k, β * R k ≤ 1 := by
  rw [exists_isOptimal_iff hS hσ (fun _ => zero_le_one)]
  exact forall_congr' fun k => returnCost_nonneg_iff hβ (hR k)

/-- Nosal and Rocheteau (2011), §10.1.1, p. 256 ("fiat money and capital can coexist only if
`R = 1`"): with money at constant prices (return `1`) and capital of return `R > 0`, if both are
held in an optimum then `R = 1`. -/
theorem moneyCapital_coexist {β σ R : ℝ} {S : ℝ → ℝ} {x : Fin 2 → ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hx : IsOptimal (fun k => returnCost β (![1, R] k)) (fun _ => 1) σ S x) (h₀ : 0 < x 0)
    (h₁ : 0 < x 1) : R = 1 := by
  have hR' : ∀ k, 0 < (![1, R] : Fin 2 → ℝ) k := by
    intro k; fin_cases k
    · simp
    · simpa using hR
  have := coexist_returns_eq hβ hR' hx h₀ h₁
  simpa using this.symm

/-- Nosal and Rocheteau (2011), §10.1.1, p. 256 ("If `R > 1` ... `φ = 0`"): if capital has a
higher return than money, money is not held in any optimum. -/
theorem moneyCapital_money_zero {β σ R : ℝ} {S : ℝ → ℝ} {x : Fin 2 → ℝ} (hβ : 0 < β)
    (hR : 1 < R) (hx : IsOptimal (fun k => returnCost β (![1, R] k)) (fun _ => 1) σ S x) :
    x 0 = 0 := by
  have hR' : ∀ k, 0 < (![1, R] : Fin 2 → ℝ) k := by
    intro k; fin_cases k
    · simp
    · simpa using (zero_lt_one.trans hR)
  rcases (hx.1 0).lt_or_eq with h | h
  · have := return_le_of_held hβ hR' hx h 1
    simp at this
    linarith
  · exact h.symm

/-- Nosal and Rocheteau (2011), (10.22) p. 264: with `φ₁ = εφ₂`, `c(q) = φ₁M₁ + φ₂M₂` iff
`φ₂ = c(q)/(εM₁ + M₂)` (for `εM₁ + M₂ > 0`). -/
theorem exchangeRate_price_iff {Ω ε M₁ M₂ φ₂ : ℝ} (hpos : 0 < ε * M₁ + M₂) :
    ε * φ₂ * M₁ + φ₂ * M₂ = Ω ↔ φ₂ = Ω / (ε * M₁ + M₂) := by
  rw [eq_div_iff hpos.ne']
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), §10.2.1, pp. 263–264, (10.20)–(10.22) (Kareken–Wallace
indeterminacy): two currencies with the same cost `r` and full liquidity. If `Ω ≥ 0` is an
optimal aggregate, then for every exchange rate `ε ≥ 0`, with `φ₂ = Ω/(εM₁ + M₂)` and
`φ₁ = εφ₂`, the market-clearing portfolio `(φ₁M₁, φ₂M₂)` is optimal: `q` is pinned down, the
exchange rate is not. -/
theorem exchangeRate_indeterminate {r σ Ω ε M₁ M₂ : ℝ} {S : ℝ → ℝ} (hΩ : 0 ≤ Ω)
    (hmax : IsMaxOn (reduced r σ S) (Set.Ici 0) Ω) (hε : 0 ≤ ε) (hM₁ : 0 ≤ M₁) (hM₂ : 0 < M₂) :
    IsOptimal (fun _ : Fin 2 => r) (fun _ => 1) σ S
      ![ε * (Ω / (ε * M₁ + M₂)) * M₁, Ω / (ε * M₁ + M₂) * M₂] := by
  have hpos : 0 < ε * M₁ + M₂ := by positivity
  have hρ : IsBestRatio (fun _ : Fin 2 => r) (fun _ => 1) r :=
    ⟨fun _ => by simp, ⟨0, one_pos, by simp⟩⟩
  refine (isOptimal_iff hρ fun _ => zero_le_one).mpr ⟨fun k => ?_, fun k _ => by simp, ?_⟩
  · have : 0 ≤ Ω / (ε * M₁ + M₂) := div_nonneg hΩ hpos.le
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact mul_nonneg (mul_nonneg hε this) hM₁
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
      exact mul_nonneg this hM₂.le
  · have : aggregate (fun _ : Fin 2 => (1 : ℝ))
        ![ε * (Ω / (ε * M₁ + M₂)) * M₁, Ω / (ε * M₁ + M₂) * M₂] = Ω := by
      simp only [aggregate, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul]
      field_simp
    rw [this]; exact hmax

/-- Nosal and Rocheteau (2011), (10.21)–(10.22) p. 264: in the two-currency economy, for a
`SurplusShape`, `σ > 0` and `r > 0`, every optimal portfolio has the same total real balances
(so `q` is unique while the composition is not). -/
theorem twoCurrency_total_eq {r σ Ωs : ℝ} {S : ℝ → ℝ} {x y : Fin 2 → ℝ}
    (hS : SurplusShape S Ωs) (hσ : 0 < σ) (hr : 0 < r)
    (hx : IsOptimal (fun _ : Fin 2 => r) (fun _ => 1) σ S x)
    (hy : IsOptimal (fun _ : Fin 2 => r) (fun _ => 1) σ S y) : x 0 + x 1 = y 0 + y 1 := by
  have hρ : IsBestRatio (fun _ : Fin 2 => r) (fun _ => 1) r :=
    ⟨fun _ => by simp, ⟨0, one_pos, by simp⟩⟩
  have := hx.aggregate_eq hS hσ hρ hr (fun _ => zero_le_one) hy
  simpa [aggregate, Fin.sum_univ_two] using this

/-- Nosal and Rocheteau (2011), (10.33)–(10.35) p. 272 (rate-of-return dominance puzzle): money
(cost `r`, fully liquid) and bonds with real rate `r_b > −1` (cost `(r − r_b)/(1 + r_b)`,
liquidity `g_b > 0`). If money is held in an optimum, `r g_b ≤ (r − r_b)/(1 + r_b)`; for fully
liquid bonds (`g_b = 1`) and `r ≥ 0` this is `r_b ≤ 0`. -/
theorem bond_rate_nonpos {r rb σ : ℝ} {S : ℝ → ℝ} {x : Fin 2 → ℝ} (hr : 0 ≤ r) (hrb : -1 < rb)
    (hx : IsOptimal ![r, (r - rb) / (1 + rb)] ![1, 1] σ S x) (h₀ : 0 < x 0) : rb ≤ 0 := by
  have := hx.cost_mul_le (j := 0) (k := 1) h₀ (by simp) (by simp)
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at this
  have hpos : 0 < 1 + rb := by linarith
  rw [le_div_iff₀ hpos] at this
  nlinarith

/-- Nosal and Rocheteau (2011), p. 272 ("interest-bearing government bonds cannot coexist with
fiat money"): with fully liquid bonds paying `r_b > 0`, money is not held in any optimum. -/
theorem money_zero_of_bond_rate_pos {r rb σ : ℝ} {S : ℝ → ℝ} {x : Fin 2 → ℝ} (hr : 0 ≤ r)
    (hrb : 0 < rb) (hx : IsOptimal ![r, (r - rb) / (1 + rb)] ![1, 1] σ S x) : x 0 = 0 := by
  rcases (hx.1 0).lt_or_eq with h | h
  · exact absurd (bond_rate_nonpos hr (by linarith) hx h) (not_le.mpr hrb)
  · exact h.symm

/-- Nosal and Rocheteau (2011), (10.38)–(10.41) p. 273: with bonds of liquidity `g ≥ 0`, if money
and bonds are both held in an optimum then `r_b = r(1 − g)/(1 + gr)` (for `r ≥ 0`, `r_b > −1`);
in particular `r_b = 0` for `g = 1` and `r_b = r` for `g = 0` (illiquid bonds). -/
theorem illiquidBond_rate {r rb gb σ : ℝ} {S : ℝ → ℝ} {x : Fin 2 → ℝ} (hr : 0 ≤ r)
    (hrb : -1 < rb) (hgb : 0 ≤ gb) (hx : IsOptimal ![r, (r - rb) / (1 + rb)] ![1, gb] σ S x)
    (h₀ : 0 < x 0) (h₁ : 0 < x 1) : rb = r * (1 - gb) / (1 + gb * r) := by
  have hpos : 0 < 1 + rb := by linarith
  have key : r * gb * (1 + rb) = r - rb := by
    rcases hgb.lt_or_eq with hg | hg
    · have := hx.ratio_tie (j := 0) (k := 1) h₀ h₁ (by simp) (by simpa using hg)
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at this
      rw [this]; field_simp
    · have := (hx.cost_illiquid (k := 1) (by simpa using hg.symm)).2 h₁
      simp only [Fin.isValue, Matrix.cons_val_one] at this
      rw [← hg]
      have := (div_eq_zero_iff.mp this).resolve_right hpos.ne'
      linarith
  have hd : 0 < 1 + gb * r := by positivity
  rw [eq_div_iff hd.ne']
  linarith

/-- Nosal and Rocheteau (2011), (10.37) p. 272 and p. 274 (`φ = c(q)/(M + gB)`; open-market
operations are irrelevant): if money and bonds tie (`(r − r_b)/(1 + r_b) = r g`), `Ω ≥ 0` is
optimal, and `M, B ≥ 0` with `M + gB > 0`, then the market-clearing portfolio `(φM, φB)` is
optimal for `φ = Ω/(M + gB)`; output depends on `M + gB` only through `Ω`. -/
theorem bonds_isOptimal {r rb gb σ Ω M B : ℝ} {S : ℝ → ℝ} (hgb : 0 ≤ gb)
    (htie : (r - rb) / (1 + rb) = r * gb) (hΩ : 0 ≤ Ω)
    (hmax : IsMaxOn (reduced r σ S) (Set.Ici 0) Ω) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hpos : 0 < M + gb * B) :
    IsOptimal ![r, (r - rb) / (1 + rb)] ![1, gb] σ S
      ![Ω / (M + gb * B) * M, Ω / (M + gb * B) * B] := by
  have hρ : IsBestRatio ![r, (r - rb) / (1 + rb)] ![1, gb] r := by
    refine ⟨fun k => ?_, ⟨0, by simp, by simp⟩⟩
    fin_cases k
    · simp
    · simp [htie]
  have hg : ∀ k, 0 ≤ (![1, gb] : Fin 2 → ℝ) k := by
    intro k; fin_cases k
    · simp
    · simpa using hgb
  refine (isOptimal_iff hρ hg).mpr ⟨fun k => ?_, fun k _ => ?_, ?_⟩
  · have : 0 ≤ Ω / (M + gb * B) := div_nonneg hΩ hpos.le
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact mul_nonneg this hM
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
      exact mul_nonneg this hB
  · fin_cases k
    · simp
    · simp [htie]
  · have : aggregate ![1, gb] ![Ω / (M + gb * B) * M, Ω / (M + gb * B) * B] = Ω := by
      simp only [aggregate, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul]
      field_simp
    rw [this]; exact hmax

/-- Nosal and Rocheteau (2011), (10.37) p. 272: with money and bonds both in positive supply, for
a `SurplusShape`, `σ > 0` and `r > 0`, the market-clearing portfolio `(φM, φB)` is optimal iff
`φ = Ω/(M + gB)`, where `Ω` is the unique optimal aggregate. -/
theorem bonds_isOptimal_iff {r rb gb σ Ωs Ω M B φ : ℝ} {S : ℝ → ℝ} (hS : SurplusShape S Ωs)
    (hσ : 0 < σ) (hr : 0 < r) (hgb : 0 ≤ gb) (htie : (r - rb) / (1 + rb) = r * gb)
    (hΩ : 0 ≤ Ω) (hmax : IsMaxOn (reduced r σ S) (Set.Ici 0) Ω) (hM : 0 < M) (hB : 0 ≤ B) :
    IsOptimal ![r, (r - rb) / (1 + rb)] ![1, gb] σ S ![φ * M, φ * B] ↔
      φ = Ω / (M + gb * B) := by
  have hpos : 0 < M + gb * B := by positivity
  have hρ : IsBestRatio ![r, (r - rb) / (1 + rb)] ![1, gb] r := by
    refine ⟨fun k => ?_, ⟨0, by simp, by simp⟩⟩
    fin_cases k
    · simp
    · simp [htie]
  have hg : ∀ k, 0 ≤ (![1, gb] : Fin 2 → ℝ) k := by
    intro k; fin_cases k
    · simp
    · simpa using hgb
  have hopt := bonds_isOptimal hgb htie hΩ hmax hM.le hB hpos
  constructor
  · intro hx
    have he := hx.aggregate_eq hS hσ hρ hr hg hopt
    simp only [aggregate, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul] at he
    rw [eq_div_iff hpos.ne']
    have : Ω / (M + gb * B) * M + gb * (Ω / (M + gb * B) * B) = Ω := by field_simp
    linarith
  · rintro rfl; exact hopt

/-- Nosal and Rocheteau (2011), (11.30)–(11.33) p. 302 (`iν_k(p_k + κ_k) − r(p_k − p_k*) = 0`):
money (index `m`, cost `i`, liquidity `1`) and an asset `k` with price `p`, dividend `κ`,
liquidity `ν ≥ 0` (cost `rp − κ = r(p − p*)`, liquidity `ν(p + κ)`). If both are held in an
optimum, then `rp − κ = iν(p + κ)`. -/
theorem assetPricing_tie {ι : Type*} [Fintype ι] {c g x : ι → ℝ} {σ i r p κ ν : ℝ}
    {S : ℝ → ℝ} (hx : IsOptimal c g σ S x) {m k : ι} (hcm : c m = i) (hgm : g m = 1)
    (hck : c k = r * p - κ) (hgk : g k = ν * (p + κ)) (hgk0 : 0 ≤ ν * (p + κ))
    (hxm : 0 < x m) (hxk : 0 < x k) : r * p - κ = i * (ν * (p + κ)) := by
  rcases hgk0.lt_or_eq with hg | hg
  · have := hx.ratio_tie hxm hxk (by rw [hgm]; exact one_pos) (by rw [hgk]; exact hg)
    rw [hcm, hgm, hck, hgk, mul_one] at this
    linarith
  · have := (hx.cost_illiquid (k := k) (by rw [hgk, ← hg])).2 hxk
    rw [hck] at this
    rw [this, ← hg, mul_zero]

/-- Nosal and Rocheteau (2011), (11.33) p. 302: from the pricing tie
`rp − κ = iν(p + κ)`, `p = (1 + iν)κ/(r − iν)` whenever `r ≠ iν`. -/
theorem assetPrice_eq {i r p κ ν : ℝ} (h : r * p - κ = i * (ν * (p + κ))) (hne : r - i * ν ≠ 0) :
    p = (1 + i * ν) * κ / (r - i * ν) := by
  rw [eq_div_iff hne]
  linarith

/-- Nosal and Rocheteau (2011), p. 302 ("it is obvious that `r > iν_k` for the asset price to be
nonnegative"): if the asset price is positive, `κ > 0`, `i ≥ 0` and `ν ≥ 0`, the tie forces
`r > iν`. -/
theorem rate_gt_of_held {i r p κ ν : ℝ} (h : r * p - κ = i * (ν * (p + κ))) (hp : 0 < p)
    (hκ : 0 < κ) (hi : 0 ≤ i) (hν : 0 ≤ ν) : i * ν < r := by
  have h1 : p * (r - i * ν) = κ * (1 + i * ν) := by linarith
  have h2 : 0 < κ * (1 + i * ν) := by positivity
  by_contra hc
  push Not at hc
  have : p * (r - i * ν) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)
  linarith

/-- Nosal and Rocheteau (2011), (11.35) p. 303: under the pricing tie with `p > 0` and
`1 + iν ≠ 0`, the gross return of the asset is `(κ + p)/p = (1 + r)/(1 + iν)`. -/
theorem assetReturn_eq {i r p κ ν : ℝ} (h : r * p - κ = i * (ν * (p + κ))) (hp : 0 < p)
    (hd : 1 + i * ν ≠ 0) : (κ + p) / p = (1 + r) / (1 + i * ν) := by
  rw [div_eq_div_iff hp.ne' hd]
  linarith

/-- Nosal and Rocheteau (2011), (11.36) p. 303, corrected: for `i > 0`, `ν_k > ν_{k'} ≥ 0` the
return ratio `R_{k'}/R_k = (1 + iν_k)/(1 + iν_{k'})` exceeds `1` (the book prints `> 0`, which is
true but does not deliver the stated ordering `R_{k'} > R_k`). -/
theorem assetReturn_ratio_gt_one {i r ν ν' : ℝ} (hi : 0 < i) (hν' : 0 ≤ ν') (hνν : ν' < ν)
    (hr : -1 < r) :
    1 < ((1 + r) / (1 + i * ν')) / ((1 + r) / (1 + i * ν)) ∧
      ((1 + r) / (1 + i * ν')) / ((1 + r) / (1 + i * ν)) = (1 + i * ν) / (1 + i * ν') := by
  have h1 : 0 < 1 + i * ν' := by positivity
  have h2 : 0 < 1 + i * ν := by nlinarith
  have h3 : 0 < 1 + r := by linarith
  have heq : ((1 + r) / (1 + i * ν')) / ((1 + r) / (1 + i * ν)) =
      (1 + i * ν) / (1 + i * ν') := by
    field_simp
  refine ⟨?_, heq⟩
  rw [heq, one_lt_div h1]
  nlinarith

/-- Nosal and Rocheteau (2011), (11.31)–(11.34) p. 302–303 (market clearing at exogenous asset
supplies): if every asset ties with money (`c_k = i g_k`, money `m` with `g_m = 1`), `Ω` is
an optimal aggregate, and the other assets are held at their supplies `A_k ≥ 0` with liquid value
`L = Σ_{k ≠ m} g_k A_k ≤ Ω`, then holding `Ω − L` in real balances is optimal; money is valued
(`Ω − L > 0`) iff `L < Ω`, the form of (11.34). -/
theorem isOptimal_of_supplies {ι : Type*} [Fintype ι] [DecidableEq ι] {c g A : ι → ℝ}
    {σ i Ω : ℝ} {S : ℝ → ℝ} {m : ι} (hg : ∀ k, 0 ≤ g k) (hgm : g m = 1)
    (htie : ∀ k, c k = i * g k) (hA : ∀ k, 0 ≤ A k)
    (hmax : IsMaxOn (reduced i σ S) (Set.Ici 0) Ω)
    (hL : ∑ k ∈ Finset.univ.erase m, g k * A k ≤ Ω) :
    IsOptimal c g σ S (Function.update A m (Ω - ∑ k ∈ Finset.univ.erase m, g k * A k)) := by
  have hρ : IsBestRatio c g i := ⟨fun k => (htie k).ge, ⟨m, by rw [hgm]; exact one_pos,
    htie m⟩⟩
  refine (isOptimal_iff hρ hg).mpr ⟨fun k => ?_, fun k _ => htie k, ?_⟩
  · by_cases hk : k = m
    · subst hk; simp only [Function.update_self]; linarith
    · rw [Function.update_of_ne hk]; exact hA k
  · have : aggregate g (Function.update A m (Ω - ∑ k ∈ Finset.univ.erase m, g k * A k)) = Ω := by
      rw [aggregate, ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      have hs : ∑ k ∈ Finset.univ.erase m,
          g k * Function.update A m (Ω - ∑ k ∈ Finset.univ.erase m, g k * A k) k =
          ∑ k ∈ Finset.univ.erase m, g k * A k :=
        Finset.sum_congr rfl fun k hk => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hs, Function.update_self, hgm]
      ring
    rw [this]; exact hmax

/-- Nosal and Rocheteau (2011), (6.13)–(6.16) pp. 133–134: the cost of holding real balances when
money grows at gross rate `γ` and pays nominal interest `i_m`,
`(γ − β(1 + i_m))/(β(1 + i_m))`. -/
noncomputable def currencyCost (β γ im : ℝ) : ℝ := (γ - β * (1 + im)) / (β * (1 + im))

/-- Nosal and Rocheteau (2011), p. 133 ("we need `γ ≥ β(1 + i_m)`"): for a `SurplusShape`,
`σ > 0`, `β > 0` and `1 + i_m > 0`, the money-demand problem with interest on currency has a
solution iff `γ ≥ β(1 + i_m)`. -/
theorem interestOnCurrency_exists_iff {β γ im σ Ωs : ℝ} {S : ℝ → ℝ} (hS : SurplusShape S Ωs)
    (hσ : 0 < σ) (hβ : 0 < β) (him : 0 < 1 + im) :
    (∃ z : Fin 1 → ℝ, IsOptimal (fun _ => currencyCost β γ im) (fun _ => 1) σ S z) ↔
      β * (1 + im) ≤ γ := by
  rw [exists_isOptimal_iff hS hσ (fun _ => zero_le_one)]
  have hd : 0 < β * (1 + im) := mul_pos hβ him
  constructor
  · intro h
    have := h 0
    rw [currencyCost, div_nonneg_iff] at this
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  · intro h _
    exact div_nonneg (by linarith) hd.le

/-- Nosal and Rocheteau (2011), (6.18) p. 135 ("`q = q*` iff `γ = β(1 + i_m)`"): if `S` has zero
left derivative at the satiation point (TIOLI, `u'(q*) = c'(q*)`), `σ > 0` and
`γ ≥ β(1 + i_m)`, holding satiation real balances `Ω*` is optimal iff `γ = β(1 + i_m)`. -/
theorem interestOnCurrency_sat_iff {β γ im σ Ωs : ℝ} {S : ℝ → ℝ} (hS : SurplusShape S Ωs)
    (hL : HasDerivWithinAt S 0 (Set.Iio Ωs) Ωs) (hσ : 0 < σ) (hβ : 0 < β) (him : 0 < 1 + im)
    (hγ : β * (1 + im) ≤ γ) :
    IsOptimal (fun _ : Fin 1 => currencyCost β γ im) (fun _ => 1) σ S (fun _ => Ωs) ↔
      γ = β * (1 + im) := by
  have hd : 0 < β * (1 + im) := mul_pos hβ him
  have h0 : 0 ≤ currencyCost β γ im := div_nonneg (by linarith) hd.le
  have hρ : IsBestRatio (fun _ : Fin 1 => currencyCost β γ im) (fun _ => 1)
      (currencyCost β γ im) := ⟨fun _ => by simp, ⟨0, one_pos, by simp⟩⟩
  have hagg : aggregate (fun _ : Fin 1 => (1 : ℝ)) (fun _ => Ωs) = Ωs := by simp [aggregate]
  rw [isOptimal_iff hρ fun _ => zero_le_one, hagg, isMaxOn_reduced_sat_iff hS hL h0 hσ]
  constructor
  · rintro ⟨_, _, h⟩
    rw [currencyCost, div_eq_zero_iff] at h
    rcases h with h | h
    · linarith
    · linarith
  · intro h
    refine ⟨fun _ => hS.sat_pos.le, fun _ _ => by simp, ?_⟩
    rw [currencyCost, h, sub_self, zero_div]

end NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries
