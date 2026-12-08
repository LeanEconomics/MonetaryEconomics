/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRAssetPrices.RiskLiquidity
import NRMoneyInEquilibrium.PortfolioLink
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The liquidity structure of assets' yields

Nosal and Rocheteau (2011), Chapter 11 "Liquidity, Monetary Policy, and Asset Prices",
Section 11.4 "The Liquidity Structure of Assets' Yields", pp. 300–305, eqs. (11.26)–(11.36).

`K` real assets (an index type `ι`) with supplies `A_k`, expected dividends `κ_k`, prices `p_k`
and liquidity coefficients `ν_k ∈ [0, 1]`: a buyer can transfer at most `ν_k a_k` of asset `k`.
Buyers make take-it-or-leave-it offers.

* (11.26)–(11.29): the buyer's DM surplus is `U^b(Ω) = S(Ω)`, the core take-it-or-leave-it
  surplus of the liquid portfolio `Ω = z + Σ ν_k a_k (p_k + κ_k)` (`liquidPortfolio`): no
  feasible offer does better (`offer_le`) and the bound is attained (`offer_attained`); the
  closed form (11.29) (`Ub_eq`).
* p. 301: `∂U^b/∂z = M(q) − 1` and `∂U^b/∂a_k = ν_k(p_k + κ_k)(M(q) − 1)`, `M = u'/c'`
  (`hasDerivAt_Ub_z`, `hasDerivAt_Ub_a`), so `(p_k + κ_k)⁻¹ ∂U^b/∂a_k = ν_k ∂U^b/∂z`
  (`marginal_ratio`).
* (11.30)–(11.31): the CM problem is the core portfolio problem with money (cost `i`, weight
  `1`) and the assets (cost `r(p_k − p_k*)`, weight `ν_k(p_k + κ_k)`) (`objective_eq_1130`), and
  its rewriting in `Ω` (`eq_1131`).
* (11.33): in a monetary equilibrium `p_k = (1 + iν_k)κ_k/(r − iν_k)` and `r > iν_k`
  (`price_1133`); a positive inflation rate (`i > r`) is compatible with a monetary equilibrium
  (instance `instance_positive_inflation`).
* (11.34): with prices (11.33), money is valued iff `Σ ν_k A_k κ_k(1 + r)/(r − iν_k) < ℓ(i)`
  (`money_valued_iff`, `isOptimal_of_1134`).
* p. 303: `∂ln p_k/∂i = ν_k(1 + r)/((1 + iν_k)(r − iν_k))` (`hasDerivAt_log_price`), `≥ 0`,
  `= 0` and `p_k = κ_k/r` when `ν_k = 0` (`price_illiquid`), strictly increasing in `ν_k`
  (`dlogPrice_strictMonoOn`).
* (11.35)–(11.36): `R_k = (1 + r)/(1 + iν_k)` (core `assetReturn_eq`), the ordering
  `R_K ≥ … ≥ R_1 ≥ γ⁻¹` (`returns_ordered`, strict for `i > 0`: `return_lt_of_lt`); the printed
  `R_{k'}/R_k > 0` is trivially true (`printed_1136_trivial`) and does not give the ordering
  (`printed_1136_insufficient`); the corrected `> 1` (core `assetReturn_ratio_gt_one`) holds iff
  `i > 0` (`ratio_gt_one_iff`).
* p. 304: `∂ln R_k/∂i = −ν_k/(1 + iν_k)` (`hasDerivAt_log_return`), `|∂ln R_k/∂i|` increasing in
  `ν_k` (`dlogReturn_strictMonoOn`), yields fall with `i` (`return_strictAntiOn`),
  `ln R_{k'} − ln R_k ≈ i(ν_k − ν_{k'})` as a derivative at `i = 0` (`log_return_diff_approx`);
  the premium `R_{k'} − R_k = (1 + r)i(ν_k − ν_{k'})/((1 + iν_k)(1 + iν_{k'})) > 0`
  (`premium_eq`, `premium_pos`), `∂ln(R_{k'} − R_k)/∂i = (1 − i²ν_kν_{k'})/(i(1 + iν_k)(1 +
  iν_{k'}))` (`hasDerivAt_log_premium`), positive iff `1 − i²ν_kν_{k'} > 0`
  (`dlogPremium_pos_iff`), always if `ν_{k'} = 0` (`dlogPremium_pos_of_illiquid`); the premium
  rises with `i` while `i²ν_kν_{k'} < 1` and falls beyond (`premium_strictMonoOn`,
  `premium_strictAntiOn`).

Correction (p. 303, (11.36)): the printed `R_{k'}/R_k = (1 + iν_k)/(1 + iν_{k'}) > 0` should read
`> 1`; it is reused from the core (`assetReturn_ratio_gt_one`), with the note that `> 0` holds
even at `i = 0` where the returns coincide. The "first-order stochastic dominance" of p. 304 is
stated as pointwise dominance of every return.
-/

namespace NosalRocheteau.AssetPrices.YieldStructure

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioLemma
open NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries
open NosalRocheteau.MoneyInEquilibrium.PortfolioLink
open NosalRocheteau.MoneyInEquilibrium.PortfolioExamples
open NosalRocheteau.AssetPrices.RiskLiquidity

variable {ι : Type*} [Fintype ι]

/-! ### The DM offer, (11.26)–(11.29) -/

/-- Nosal and Rocheteau (2011), p. 301: the buyer's liquid portfolio
`Ω = z + Σ_k ν_k a_k (p_k + κ_k)`. -/
def liquidPortfolio (ν p κ a : ι → ℝ) (z : ℝ) : ℝ := z + ∑ k, ν k * a k * (p k + κ k)

/-- Nosal and Rocheteau (2011), (11.27)–(11.28) p. 301: an offer `(q, d_z, {d_k})` is feasible if
`q ≥ 0`, the seller participates, `c(q) ≤ d_z + Σ d_k (p_k + κ_k)`, and the transfers are
feasible, `0 ≤ d_z ≤ z`, `0 ≤ d_k ≤ ν_k a_k` (nonnegativity of transfers is implicit in the
book). -/
def OfferFeasible (P : DMPrefs) (ν p κ a : ι → ℝ) (z q dz : ℝ) (d : ι → ℝ) : Prop :=
  0 ≤ q ∧ P.c q ≤ dz + ∑ k, d k * (p k + κ k) ∧ 0 ≤ dz ∧ dz ≤ z ∧ ∀ k, 0 ≤ d k ∧ d k ≤ ν k * a k

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), (11.26)–(11.29) p. 301: every feasible offer gives the buyer at
most `U^b(Ω) = S(Ω)` (the core take-it-or-leave-it surplus `tS`) when `p_k + κ_k ≥ 0`. -/
theorem offer_le {ν p κ a d : ι → ℝ} {z q dz : ℝ} (hpk : ∀ k, 0 ≤ p k + κ k)
    (h : OfferFeasible P ν p κ a z q dz d) :
    P.u q - (dz + ∑ k, d k * (p k + κ k)) ≤ tS P (liquidPortfolio ν p κ a z) := by
  obtain ⟨hq, hc, -, hdz, hd⟩ := h
  have hle : dz + ∑ k, d k * (p k + κ k) ≤ liquidPortfolio ν p κ a z := by
    unfold liquidPortfolio
    have : ∑ k, d k * (p k + κ k) ≤ ∑ k, ν k * a k * (p k + κ k) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hd k).2 (hpk k)
    linarith
  have hΩ : 0 ≤ liquidPortfolio ν p κ a z := (P.c_nonneg hq).trans (hc.trans hle)
  have hmax := (tioli_isMaxOn (P := P) hΩ).2
  have hf : Feasible (P := P) (liquidPortfolio ν p κ a z)
      (q, dz + ∑ k, d k * (p k + κ k)) := ⟨hq, hc, hle⟩
  have := hmax hf
  rw [tS_eq_surplus, DMPrefs.surplus]
  exact this

/-- Nosal and Rocheteau (2011), (11.29) p. 301 ("he will transfer all his liquid wealth"): with
`z ≥ 0` and `ν_k a_k ≥ 0`, the offer `q = q(Ω)` with all holdings transferred in the proportion
`c(q(Ω))/Ω` is feasible and attains `U^b(Ω) = S(Ω)`. -/
theorem offer_attained {ν p κ a : ι → ℝ} {z : ℝ} (hz : 0 ≤ z) (hνa : ∀ k, 0 ≤ ν k * a k)
    (hpk : ∀ k, 0 ≤ p k + κ k) :
    ∃ dz : ℝ, ∃ d : ι → ℝ, OfferFeasible P ν p κ a z (tq P (liquidPortfolio ν p κ a z)) dz d ∧
      P.u (tq P (liquidPortfolio ν p κ a z)) - (dz + ∑ k, d k * (p k + κ k)) =
        tS P (liquidPortfolio ν p κ a z) := by
  set Ω := liquidPortfolio ν p κ a z with hΩdef
  have hΩ : 0 ≤ Ω := by
    rw [hΩdef]; unfold liquidPortfolio
    have : 0 ≤ ∑ k, ν k * a k * (p k + κ k) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hνa k) (hpk k)
    linarith
  set θ := P.c (tq P Ω) / Ω with hθ
  have hc0 : 0 ≤ P.c (tq P Ω) := P.c_nonneg (tq_nonneg Ω)
  have hθ0 : 0 ≤ θ := div_nonneg hc0 hΩ
  have hθ1 : θ ≤ 1 := by
    rcases hΩ.lt_or_eq with h | h
    · exact (div_le_one h).mpr (c_tq_le hΩ)
    · rw [hθ, ← h, div_zero]; exact zero_le_one
  have hθΩ : θ * Ω = P.c (tq P Ω) := by
    rcases hΩ.lt_or_eq with h | h
    · rw [hθ, div_mul_cancel₀ _ h.ne']
    · have h0 : tq P Ω = 0 := by
        rw [← h, tq_eq_min le_rfl, P.cinv_zero]; exact min_eq_right P.qstar_pos.le
      rw [h0, P.c_zero, ← h, mul_zero]
  have hsum : θ * z + ∑ k, θ * (ν k * a k) * (p k + κ k) = θ * Ω := by
    rw [hΩdef]; unfold liquidPortfolio
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨θ * z, fun k => θ * (ν k * a k), ⟨tq_nonneg Ω, ?_, mul_nonneg hθ0 hz, ?_, fun k =>
    ⟨mul_nonneg hθ0 (hνa k), ?_⟩⟩, ?_⟩
  · rw [hsum, hθΩ]
  · nlinarith
  · nlinarith [hνa k]
  · rw [hsum, hθΩ, tS_eq_surplus, DMPrefs.surplus]

/-- Nosal and Rocheteau (2011), (11.29) p. 301: `U^b(Ω) = u(q*) − c(q*)` if `Ω ≥ c(q*)`, and
`u∘c⁻¹(Ω) − Ω` otherwise (`Ω ≥ 0`). -/
theorem Ub_eq {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    tS P Ω = if P.c P.qstar ≤ Ω then P.u P.qstar - P.c P.qstar else P.u (P.cinv Ω) - Ω := by
  split_ifs with h
  · rw [tS_of_le h, DMPrefs.surplus]
  · push Not at h
    rw [tS_eq_g hΩ h.le, g]

/-- Nosal and Rocheteau (2011), p. 301: changing the holding of asset `k` to `t` changes the
liquid portfolio by `ν_k(t − a_k)(p_k + κ_k)`. -/
theorem liquidPortfolio_update [DecidableEq ι] (ν p κ a : ι → ℝ) (z : ℝ) (k : ι) (t : ℝ) :
    liquidPortfolio ν p κ (Function.update a k t) z =
      liquidPortfolio ν p κ a z + ν k * (t - a k) * (p k + κ k) := by
  unfold liquidPortfolio
  have : ∑ j, ν j * Function.update a k t j * (p j + κ j) =
      ∑ j, (ν j * a j * (p j + κ j) + if j = k then ν j * (t - a j) * (p j + κ j) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = k
    · subst hj; simp only [Function.update_self, ↓reduceIte]; ring
    · simp only [Function.update_of_ne hj, hj, ↓reduceIte, add_zero]
  rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- Nosal and Rocheteau (2011), p. 301: under `DMPrefs.Smooth`, `∂U^b/∂z = M(q(Ω)) − 1` at every
liquid portfolio `Ω > 0` (`u'(q)/c'(q) − 1` when the constraint binds, `0` beyond). -/
theorem hasDerivAt_Ub_z (hS : P.Smooth) {ν p κ a : ι → ℝ} {z : ℝ}
    (hΩ : 0 < liquidPortfolio ν p κ a z) :
    HasDerivAt (fun z' => tS P (liquidPortfolio ν p κ a z'))
      (ratio P (tq P (liquidPortfolio ν p κ a z)) - 1) z := by
  have h := (hasDerivAt_tS_pos hS hΩ).comp z
    ((hasDerivAt_id z).add_const (∑ k, ν k * a k * (p k + κ k)))
  rw [mul_one] at h
  exact h

/-- Nosal and Rocheteau (2011), p. 301: under `DMPrefs.Smooth`,
`∂U^b/∂a_k = ν_k(p_k + κ_k)(M(q(Ω)) − 1)` at every liquid portfolio `Ω > 0`. -/
theorem hasDerivAt_Ub_a [DecidableEq ι] (hS : P.Smooth) {ν p κ a : ι → ℝ} {z : ℝ} (k : ι)
    (hΩ : 0 < liquidPortfolio ν p κ a z) :
    HasDerivAt (fun t => tS P (liquidPortfolio ν p κ (Function.update a k t) z))
      (ν k * (p k + κ k) * (ratio P (tq P (liquidPortfolio ν p κ a z)) - 1)) (a k) := by
  have hin : HasDerivAt (fun t => liquidPortfolio ν p κ a z + ν k * (t - a k) * (p k + κ k))
      (ν k * 1 * (p k + κ k)) (a k) :=
    ((((hasDerivAt_id (a k)).sub_const (a k)).const_mul (ν k)).mul_const (p k + κ k)).const_add _
  have hpt : liquidPortfolio ν p κ a z + ν k * (a k - a k) * (p k + κ k) =
      liquidPortfolio ν p κ a z := by ring
  have hΩ' : 0 < liquidPortfolio ν p κ a z + ν k * (a k - a k) * (p k + κ k) := by
    rw [hpt]; exact hΩ
  have h := (hasDerivAt_tS_pos hS hΩ').comp (a k) hin
  rw [hpt] at h
  have hfun : (fun t => tS P (liquidPortfolio ν p κ (Function.update a k t) z)) =
      (tS P ∘ fun t => liquidPortfolio ν p κ a z + ν k * (t - a k) * (p k + κ k)) := by
    funext t; simp only [Function.comp, liquidPortfolio_update]
  rw [hfun]
  convert h using 1
  ring

/-- Nosal and Rocheteau (2011), p. 301 ("`(p_k + κ_k)⁻¹ ∂U^b/∂a_k = ν_k ∂U^b/∂z`"): under
`DMPrefs.Smooth`, at a liquid portfolio `Ω > 0` with `p_k + κ_k ≠ 0`, any derivatives `D_k` of
`U^b` in `a_k` and `D_z` in `z` satisfy `(p_k + κ_k)⁻¹ D_k = ν_k D_z`. -/
theorem marginal_ratio [DecidableEq ι] (hS : P.Smooth) {ν p κ a : ι → ℝ} {z Dk Dz : ℝ} (k : ι)
    (hΩ : 0 < liquidPortfolio ν p κ a z) (hpk : p k + κ k ≠ 0)
    (hk : HasDerivAt (fun t => tS P (liquidPortfolio ν p κ (Function.update a k t) z)) Dk (a k))
    (hz : HasDerivAt (fun z' => tS P (liquidPortfolio ν p κ a z')) Dz z) :
    (p k + κ k)⁻¹ * Dk = ν k * Dz := by
  rw [hk.unique (hasDerivAt_Ub_a hS k hΩ), hz.unique (hasDerivAt_Ub_z hS hΩ)]
  field_simp

/-! ### The CM portfolio problem, (11.30)–(11.34) -/

/-- Nosal and Rocheteau (2011), (11.30) p. 302: the holding costs: `i` for money (`none`) and
`r(p_k − p_k*) = rp_k − κ_k` for asset `k`. -/
def holdCost (i r : ℝ) (p κ : ι → ℝ) : Option ι → ℝ :=
  fun o => Option.elim o i fun k => r * p k - κ k

/-- Nosal and Rocheteau (2011), (11.30) p. 302: the liquidity weights: `1` for money and
`ν_k(p_k + κ_k)` for asset `k`. -/
def liqWeight (ν p κ : ι → ℝ) : Option ι → ℝ :=
  fun o => Option.elim o 1 fun k => ν k * (p k + κ k)

/-- Nosal and Rocheteau (2011), p. 302: the portfolio with real balances `z` and asset holdings
`a`. -/
def portfolio (a : ι → ℝ) (z : ℝ) : Option ι → ℝ := fun o => Option.elim o z a

/-- Nosal and Rocheteau (2011), (11.30) p. 302: the core portfolio objective with `holdCost` and
`liqWeight` is `−iz − Σ_k a_k r(p_k − p_k*) + σ U^b(Ω)`, `p_k* = κ_k/r`. -/
theorem objective_eq_1130 {i r σ : ℝ} {ν p κ a : ι → ℝ} {z : ℝ} (hr : r ≠ 0) :
    objective (holdCost i r p κ) (liqWeight ν p κ) σ (tS P) (portfolio a z) =
      -(i * z) - ∑ k, a k * (r * (p k - κ k / r)) + σ * tS P (liquidPortfolio ν p κ a z) := by
  unfold objective aggregate liquidPortfolio
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [holdCost, liqWeight, portfolio, Option.elim, one_mul]
  have : ∑ k, (r * p k - κ k) * a k = ∑ k, a k * (r * (p k - κ k / r)) :=
    Finset.sum_congr rfl fun k _ => by field_simp
  have h2 : ∑ k, ν k * (p k + κ k) * a k = ∑ k, ν k * a k * (p k + κ k) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [this, h2]
  ring

/-- Nosal and Rocheteau (2011), (11.31) p. 302: substituting `z = Ω − Σ ν_k a_k (p_k + κ_k)`,
`−iz − Σ a_k r(p_k − p_k*) = −iΩ + Σ a_k [iν_k(p_k + κ_k) − r(p_k − p_k*)]`. -/
theorem eq_1131 {i r Ω : ℝ} {ν p κ a pstar : ι → ℝ} :
    -(i * (Ω - ∑ k, ν k * a k * (p k + κ k))) - ∑ k, a k * (r * (p k - pstar k)) =
      -(i * Ω) + ∑ k, a k * (i * ν k * (p k + κ k) - r * (p k - pstar k)) := by
  have : ∑ k, a k * (i * ν k * (p k + κ k) - r * (p k - pstar k)) =
      i * ∑ k, ν k * a k * (p k + κ k) - ∑ k, a k * (r * (p k - pstar k)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]; ring

/-- Nosal and Rocheteau (2011), (11.33) p. 302: in a monetary equilibrium (`z > 0`, the supply
`A_k > 0` held, `ν_k(p_k + κ_k) ≥ 0`) buyers are indifferent between asset `k` and money,
`iν_k(p_k + κ_k) = r(p_k − p_k*)`, so `p_k = (1 + iν_k)κ_k/(r − iν_k)` when `r ≠ iν_k`; and
("it is obvious that `r > iν_k`") `r > iν_k` when `p_k > 0`, `κ_k > 0`, `i ≥ 0`, `ν_k ≥ 0`. -/
theorem price_1133 {σ i r : ℝ} {ν p κ A : ι → ℝ} {z : ℝ}
    (hopt : IsOptimal (holdCost i r p κ) (liqWeight ν p κ) σ (tS P) (portfolio A z))
    (hz : 0 < z) {k : ι} (hA : 0 < A k) (hg : 0 ≤ ν k * (p k + κ k)) :
    r * p k - κ k = i * (ν k * (p k + κ k)) ∧
      (r - i * ν k ≠ 0 → p k = (1 + i * ν k) * κ k / (r - i * ν k)) ∧
      (0 < p k → 0 < κ k → 0 ≤ i → 0 ≤ ν k → i * ν k < r) := by
  have htie := assetPricing_tie (m := none) (k := some k) hopt rfl rfl rfl rfl hg hz hA
  exact ⟨htie, fun hne => assetPrice_eq htie hne, fun hp hκ hi hν =>
    rate_gt_of_held htie hp hκ hi hν⟩

/-- Nosal and Rocheteau (2011), (11.33)–(11.34) p. 303: at the prices (11.33),
`p_k + κ_k = κ_k(1 + r)/(r − iν_k)`. -/
theorem price_add_dividend {i r ν κ : ℝ} (hne : r - i * ν ≠ 0) :
    (1 + i * ν) * κ / (r - i * ν) + κ = κ * (1 + r) / (r - i * ν) := by
  field_simp; ring

/-- Nosal and Rocheteau (2011), (11.33) p. 302: the prices (11.33) make every asset tie with
money, `rp_k − κ_k = iν_k(p_k + κ_k)`. -/
theorem tie_of_price {i r ν κ p : ℝ} (hne : r - i * ν ≠ 0)
    (hp : p = (1 + i * ν) * κ / (r - i * ν)) : r * p - κ = i * (ν * (p + κ)) := by
  rw [hp]; field_simp; ring

/-- Nosal and Rocheteau (2011), (11.34) p. 303 (sufficiency): with the prices (11.33)
(`r > iν_k`, `ν_k, κ_k, A_k ≥ 0`), `i, σ > 0` and `Ω ≥ 0` optimal in the reduced problem
(`ℓ(i)`), if the liquid value of the asset supplies `L = Σ ν_k A_k κ_k(1 + r)/(r − iν_k)` is at
most `Ω`, then holding the supplies and `z = Ω − L` real balances is optimal. -/
theorem isOptimal_of_1134 {σ i r Ω : ℝ} {ν p κ A : ι → ℝ}
    (hri : ∀ k, i * ν k < r) (hν : ∀ k, 0 ≤ ν k) (hκ : ∀ k, 0 ≤ κ k) (hA : ∀ k, 0 ≤ A k)
    (hi : 0 ≤ i) (hp : ∀ k, p k = (1 + i * ν k) * κ k / (r - i * ν k))
    (hΩ : IsMaxOn (reduced i σ (tS P)) (Set.Ici 0) Ω)
    (hL : ∑ k, ν k * A k * (κ k * (1 + r) / (r - i * ν k)) ≤ Ω) :
    IsOptimal (holdCost i r p κ) (liqWeight ν p κ) σ (tS P)
      (portfolio A (Ω - ∑ k, ν k * A k * (κ k * (1 + r) / (r - i * ν k)))) := by
  have hne : ∀ k, r - i * ν k ≠ 0 := fun k => (sub_pos.mpr (hri k)).ne'
  have hpk : ∀ k, p k + κ k = κ k * (1 + r) / (r - i * ν k) := fun k => by
    rw [hp k, price_add_dividend (hne k)]
  have hpk0 : ∀ k, 0 ≤ p k + κ k := fun k => by
    rw [hpk k]
    have h1 : 0 < 1 + r := by
      have := hri k; nlinarith [mul_nonneg hi (hν k)]
    exact div_nonneg (mul_nonneg (hκ k) h1.le) (sub_pos.mpr (hri k)).le
  have hg : ∀ o, 0 ≤ liqWeight ν p κ o := fun o => by
    cases o with
    | none => exact zero_le_one
    | some k => exact mul_nonneg (hν k) (hpk0 k)
  have htie : ∀ o, holdCost i r p κ o = i * liqWeight ν p κ o := fun o => by
    cases o with
    | none => simp [holdCost, liqWeight]
    | some k => exact tie_of_price (hne k) (hp k)
  have hρ : IsBestRatio (holdCost i r p κ) (liqWeight ν p κ) i :=
    ⟨fun o => (htie o).ge, ⟨none, zero_lt_one, by simp [holdCost, liqWeight]⟩⟩
  refine (isOptimal_iff hρ hg).mpr ⟨fun o => ?_, fun o _ => htie o, ?_⟩
  · cases o with
    | none => simp only [portfolio, Option.elim]; linarith
    | some k => exact hA k
  · have : aggregate (liqWeight ν p κ)
        (portfolio A (Ω - ∑ k, ν k * A k * (κ k * (1 + r) / (r - i * ν k)))) = Ω := by
      unfold aggregate
      rw [Fintype.sum_option]
      simp only [liqWeight, portfolio, Option.elim, one_mul]
      have : ∑ k, ν k * (p k + κ k) * A k = ∑ k, ν k * A k * (κ k * (1 + r) / (r - i * ν k)) :=
        Finset.sum_congr rfl fun k _ => by rw [hpk k]; ring
      rw [this]; ring
    rw [this]; exact hΩ

/-- Nosal and Rocheteau (2011), (11.34) p. 303 ("fiat money is valued if"): with the prices
(11.33), `i, σ > 0`, and `ℓ(i) = Ω ≥ 0` the optimal liquid wealth, money is valued in an
equilibrium (some `z > 0` makes the supplies plus `z` optimal) iff
`Σ ν_k A_k κ_k(1 + r)/(r − iν_k) < ℓ(i)`. -/
theorem money_valued_iff {σ i r Ω : ℝ} {ν p κ A : ι → ℝ} (hσ : 0 < σ) (hi : 0 < i)
    (hri : ∀ k, i * ν k < r) (hν : ∀ k, 0 ≤ ν k) (hκ : ∀ k, 0 ≤ κ k) (hA : ∀ k, 0 ≤ A k)
    (hp : ∀ k, p k = (1 + i * ν k) * κ k / (r - i * ν k)) (hΩ0 : 0 ≤ Ω)
    (hΩ : IsMaxOn (reduced i σ (tS P)) (Set.Ici 0) Ω) :
    (∃ z, 0 < z ∧ IsOptimal (holdCost i r p κ) (liqWeight ν p κ) σ (tS P) (portfolio A z)) ↔
      ∑ k, ν k * A k * (κ k * (1 + r) / (r - i * ν k)) < Ω := by
  constructor
  · rintro ⟨z, hz, hopt⟩
    have hne : ∀ k, r - i * ν k ≠ 0 := fun k => (sub_pos.mpr (hri k)).ne'
    have hpk : ∀ k, p k + κ k = κ k * (1 + r) / (r - i * ν k) := fun k => by
      rw [hp k, price_add_dividend (hne k)]
    have hg : ∀ o, 0 ≤ liqWeight ν p κ o := fun o => by
      cases o with
      | none => exact zero_le_one
      | some k =>
        have h1 : 0 < 1 + r := by have := hri k; nlinarith [mul_nonneg hi.le (hν k)]
        exact mul_nonneg (hν k) (by
          rw [hpk k]; exact div_nonneg (mul_nonneg (hκ k) h1.le) (sub_pos.mpr (hri k)).le)
    have hρ : IsBestRatio (holdCost i r p κ) (liqWeight ν p κ) i := by
      refine ⟨fun o => ?_, ⟨none, zero_lt_one, by simp [holdCost, liqWeight]⟩⟩
      cases o with
      | none => simp [holdCost, liqWeight]
      | some k => exact (tie_of_price (hne k) (hp k)).ge
    have hagg := hopt.isMaxOn_aggregate hρ hg
    have heq := isMaxOn_reduced_unique tS_surplusShape hi hσ
      (aggregate_nonneg hg hopt.1) hΩ0 hagg hΩ
    unfold aggregate at heq
    rw [Fintype.sum_option] at heq
    simp only [liqWeight, portfolio, Option.elim, one_mul] at heq
    have : ∑ k, ν k * (p k + κ k) * A k = ∑ k, ν k * A k * (κ k * (1 + r) / (r - i * ν k)) :=
      Finset.sum_congr rfl fun k _ => by rw [hpk k]; ring
    rw [this] at heq
    linarith
  · intro hL
    exact ⟨_, sub_pos.mpr hL,
      isOptimal_of_1134 hri hν hκ hA hi.le hp hΩ hL.le⟩

/-! ### Asset prices and monetary policy, p. 303 -/

/-- Nosal and Rocheteau (2011), p. 303: `∂ln p_k/∂i = ν_k(1 + r)/((1 + iν_k)(r − iν_k))` for
`κ_k > 0`, `1 + iν_k > 0`, `r − iν_k > 0`, with `p_k(i) = (1 + iν_k)κ_k/(r − iν_k)`. -/
theorem hasDerivAt_log_price {r κ ν i : ℝ} (hκ : 0 < κ) (h1 : 0 < 1 + i * ν)
    (h2 : 0 < r - i * ν) :
    HasDerivAt (fun j => Real.log ((1 + j * ν) * κ / (r - j * ν)))
      (ν * (1 + r) / ((1 + i * ν) * (r - i * ν))) i := by
  have hn : HasDerivAt (fun j => (1 + j * ν) * κ) (1 * ν * κ) i :=
    (((hasDerivAt_id i).mul_const ν).const_add 1).mul_const κ
  have hd : HasDerivAt (fun j => r - j * ν) (-(1 * ν)) i :=
    ((hasDerivAt_id i).mul_const ν).const_sub r
  have hq : HasDerivAt (fun j => (1 + j * ν) * κ / (r - j * ν))
      ((1 * ν * κ * (r - i * ν) - (1 + i * ν) * κ * -(1 * ν)) / (r - i * ν) ^ 2) i :=
    hn.div hd h2.ne'
  have hpos : (1 + i * ν) * κ / (r - i * ν) ≠ 0 := (div_pos (mul_pos h1 hκ) h2).ne'
  have := h1.ne'
  have := h2.ne'
  have := hκ.ne'
  convert hq.log hpos using 1
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 303 ("If `ν_k = 0` ... the asset will be priced at its
fundamental value, `κ_k/r`"): with `ν = 0`, (11.33) gives `p = κ/r` for every `i`, and
`∂ln p/∂i = 0`. -/
theorem price_illiquid {r κ i : ℝ} :
    (1 + i * 0) * κ / (r - i * 0) = κ / r ∧
      (0 : ℝ) * (1 + r) / ((1 + i * 0) * (r - i * 0)) = 0 := by
  simp

/-- Nosal and Rocheteau (2011), p. 303 ("The price of real asset `k` increases with inflation,
provided that `ν_k > 0`"): `∂ln p_k/∂i > 0` iff `ν_k > 0` (given `1 + r > 0` and the positive
factors). -/
theorem dlogPrice_pos_iff {r ν i : ℝ} (hr : 0 < 1 + r) (h1 : 0 < 1 + i * ν)
    (h2 : 0 < r - i * ν) : 0 < ν * (1 + r) / ((1 + i * ν) * (r - i * ν)) ↔ 0 < ν := by
  rw [div_pos_iff_of_pos_right (mul_pos h1 h2)]
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; positivity

/-- Nosal and Rocheteau (2011), p. 303 ("`∂ln p_k/∂i` is increasing with `ν_k`"): for `r > 0` and
`i ≥ 0`, `ν ↦ ν(1 + r)/((1 + iν)(r − iν))` is strictly increasing on `{ν ≥ 0, iν < r}`. -/
theorem dlogPrice_strictMonoOn {r i : ℝ} (hr : 0 < r) (hi : 0 ≤ i) :
    StrictMonoOn (fun ν => ν * (1 + r) / ((1 + i * ν) * (r - i * ν)))
      {ν | 0 ≤ ν ∧ i * ν < r} := by
  intro a ⟨ha0, har⟩ b ⟨hb0, hbr⟩ hab
  have hDa : 0 < (1 + i * a) * (r - i * a) := mul_pos (by positivity) (sub_pos.mpr har)
  have hDb : 0 < (1 + i * b) * (r - i * b) := mul_pos (by positivity) (sub_pos.mpr hbr)
  simp only
  rw [div_lt_div_iff₀ hDa hDb]
  have key : b * (1 + r) * ((1 + i * a) * (r - i * a)) - a * (1 + r) * ((1 + i * b) * (r - i * b))
      = (1 + r) * (b - a) * (r + i ^ 2 * a * b) := by ring
  have : 0 < (1 + r) * (b - a) * (r + i ^ 2 * a * b) :=
    mul_pos (mul_pos (by linarith) (sub_pos.mpr hab)) (by positivity)
  linarith

/-! ### Rates of return, (11.35)–(11.36) and p. 304 -/

/-- Nosal and Rocheteau (2011), (11.35) p. 303: the gross return of an asset with liquidity `ν`,
`R(ν) = (1 + r)/(1 + iν)`; money (`ν = 1`) earns `γ⁻¹ = (1 + r)/(1 + i)`. -/
noncomputable def ret (r i ν : ℝ) : ℝ := (1 + r) / (1 + i * ν)

/-- Nosal and Rocheteau (2011), (11.35) p. 303: in a monetary equilibrium with `p_k > 0`,
`R_k = (κ_k + p_k)/p_k = (1 + r)/(1 + iν_k)` (the core `assetReturn_eq` applied to the tie of
`price_1133`). -/
theorem return_eq_1135 {σ i r : ℝ} {ν p κ A : ι → ℝ} {z : ℝ}
    (hopt : IsOptimal (holdCost i r p κ) (liqWeight ν p κ) σ (tS P) (portfolio A z))
    (hz : 0 < z) {k : ι} (hA : 0 < A k) (hg : 0 ≤ ν k * (p k + κ k)) (hp : 0 < p k)
    (hd : 1 + i * ν k ≠ 0) : (κ k + p k) / p k = ret r i (ν k) :=
  assetReturn_eq (price_1133 hopt hz hA hg).1 hp hd

/-- Nosal and Rocheteau (2011), p. 303 ("`R_K ≥ R_{K−1} ≥ … ≥ R_1 ≥ γ⁻¹`"): if the liquidity
coefficients are ordered `ν_1 ≥ ν_2 ≥ …` (antitone), lie in `[0, 1]`, `i ≥ 0` and `r > −1`, the
returns are ordered the other way and all are at least `γ⁻¹ = R(1)`. -/
theorem returns_ordered {κι : Type*} [Preorder κι] {r i : ℝ} {ν : κι → ℝ} (hν : Antitone ν)
    (h0 : ∀ k, 0 ≤ ν k) (h1 : ∀ k, ν k ≤ 1) (hi : 0 ≤ i) (hr : -1 < r) :
    Monotone (fun k => ret r i (ν k)) ∧ ∀ k, ret r i 1 ≤ ret r i (ν k) := by
  have hr1 : 0 ≤ 1 + r := by linarith
  refine ⟨fun a b hab => ?_, fun k => ?_⟩
  · simp only [ret]
    exact div_le_div_of_nonneg_left hr1 (by have := h0 b; positivity)
      (by have := hν hab; nlinarith)
  · simp only [ret]
    exact div_le_div_of_nonneg_left hr1 (by have := h0 k; positivity)
      (by have := h1 k; nlinarith)

/-- Nosal and Rocheteau (2011), p. 303 ("If the nominal interest rate, `i`, is strictly positive,
then the model predicts a nondegenerate distribution of rates of return"): for `i > 0`,
`r > −1` and `0 ≤ ν' < ν`, `R(ν) < R(ν')`. -/
theorem return_lt_of_lt {r i ν ν' : ℝ} (hi : 0 < i) (hr : -1 < r) (hν' : 0 ≤ ν')
    (hνν : ν' < ν) : ret r i ν < ret r i ν' := by
  simp only [ret]
  exact div_lt_div_of_pos_left (by linarith) (by positivity) (by nlinarith)

/-- Nosal and Rocheteau (2011), (11.36) p. 303 as printed: `R_{k'}/R_k = (1 + iν_k)/(1 + iν_{k'})
> 0` holds trivially for every `i ≥ 0` and `ν_k, ν_{k'} ≥ 0`, including `i = 0`. -/
theorem printed_1136_trivial {i ν ν' : ℝ} (hi : 0 ≤ i) (hν : 0 ≤ ν) (hν' : 0 ≤ ν') :
    0 < (1 + i * ν) / (1 + i * ν') := by positivity

/-- Nosal and Rocheteau (2011), (11.36) p. 303, counterexample: the printed "`> 0`" does not give
the ordering `R_{k'} > R_k`: at `i = 0`, `r = 1`, `ν_k = 1 > ν_{k'} = 0` the printed ratio is
positive but the returns are equal. -/
theorem printed_1136_insufficient :
    ∃ r i ν ν' : ℝ, 0 ≤ i ∧ 0 ≤ ν' ∧ ν' < ν ∧ 0 < (1 + i * ν) / (1 + i * ν') ∧
      ¬ ret r i ν < ret r i ν' :=
  ⟨1, 0, 1, 0, le_rfl, le_rfl, one_pos, by norm_num, by simp [ret]⟩

/-- Nosal and Rocheteau (2011), (11.36) p. 303, corrected: for `0 ≤ ν' < ν` and `i ≥ 0`, the
ratio `(1 + iν)/(1 + iν')` exceeds `1` iff `i > 0` (the core `assetReturn_ratio_gt_one` gives
the "if" direction with the identification `R_{k'}/R_k = (1 + iν_k)/(1 + iν_{k'})`). -/
theorem ratio_gt_one_iff {i ν ν' : ℝ} (hi : 0 ≤ i) (hν' : 0 ≤ ν') (hνν : ν' < ν) :
    1 < (1 + i * ν) / (1 + i * ν') ↔ 0 < i := by
  have h1 : 0 < 1 + i * ν' := by positivity
  rw [one_lt_div h1]
  constructor
  · intro h; by_contra h'; push Not at h'
    have : i = 0 := le_antisymm h' hi
    subst this; simp at h
  · intro h; nlinarith

/-- Nosal and Rocheteau (2011), (11.36) p. 303, corrected, from the core: for `i > 0`,
`0 ≤ ν' < ν` and `r > −1`, `R(ν')/R(ν) = (1 + iν)/(1 + iν') > 1`. -/
theorem return_ratio_gt_one {r i ν ν' : ℝ} (hi : 0 < i) (hν' : 0 ≤ ν') (hνν : ν' < ν)
    (hr : -1 < r) : 1 < ret r i ν' / ret r i ν ∧ ret r i ν' / ret r i ν =
      (1 + i * ν) / (1 + i * ν') :=
  assetReturn_ratio_gt_one hi hν' hνν hr

/-- Nosal and Rocheteau (2011), p. 304: `∂ln R_k/∂i = −ν_k/(1 + iν_k)` (for `1 + r > 0`,
`1 + iν_k > 0`). -/
theorem hasDerivAt_log_return {r ν i : ℝ} (hr : 0 < 1 + r) (h1 : 0 < 1 + i * ν) :
    HasDerivAt (fun j => Real.log (ret r j ν)) (-(ν / (1 + i * ν))) i := by
  have hd : HasDerivAt (fun j => 1 + j * ν) (1 * ν) i :=
    ((hasDerivAt_id i).mul_const ν).const_add 1
  have hq : HasDerivAt (fun j => ret r j ν)
      ((0 * (1 + i * ν) - (1 + r) * (1 * ν)) / (1 + i * ν) ^ 2) i :=
    (hasDerivAt_const i (1 + r)).div hd h1.ne'
  have hpos : ret r i ν ≠ 0 := (div_pos hr h1).ne'
  have := hq.log hpos
  convert this using 1
  have := h1.ne'
  have := hr.ne'
  simp only [ret]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 304 ("`|∂ln R_k/∂i|` increases with `ν_k`"): `ν ↦ ν/(1 + iν)`
is strictly increasing on `{ν : 1 + iν > 0}`. -/
theorem dlogReturn_strictMonoOn (i : ℝ) :
    StrictMonoOn (fun ν => ν / (1 + i * ν)) {ν | 0 < 1 + i * ν} := by
  intro a (ha : 0 < 1 + i * a) b (hb : 0 < 1 + i * b) hab
  simp only
  rw [div_lt_div_iff₀ ha hb]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 304 ("as inflation increases, the rates of return of the real
assets decrease"; the yield structure at `i` dominates the one at `i' > i`): for `ν > 0` and
`r > −1`, `i ↦ R(ν)` is strictly decreasing on `[0, ∞)`. -/
theorem return_strictAntiOn {r ν : ℝ} (hr : -1 < r) (hν : 0 < ν) :
    StrictAntiOn (fun i => ret r i ν) (Set.Ici 0) := by
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  simp only [ret]
  exact div_lt_div_of_pos_left (by linarith) (by positivity) (by nlinarith)

/-- Nosal and Rocheteau (2011), p. 304 ("`ln R_{k'} − ln R_k ≈ i(ν_k − ν_{k'})`"), made precise:
the difference vanishes at `i = 0` and has derivative `ν_k − ν_{k'}` there, so it equals
`i(ν_k − ν_{k'}) + o(i)`. -/
theorem log_return_diff_approx {r ν ν' : ℝ} (hr : 0 < 1 + r) :
    Real.log (ret r 0 ν') - Real.log (ret r 0 ν) = 0 ∧
      HasDerivAt (fun j => Real.log (ret r j ν') - Real.log (ret r j ν)) (ν - ν') 0 := by
  refine ⟨by simp [ret], ?_⟩
  have h1 := hasDerivAt_log_return (ν := ν') (i := 0) hr (by simp)
  have h2 := hasDerivAt_log_return (ν := ν) (i := 0) hr (by simp)
  convert h1.sub h2 using 1
  simp only [zero_mul, add_zero, div_one]
  ring

/-- Nosal and Rocheteau (2011), p. 304: the liquidity premium
`R_{k'} − R_k = (1 + r)i(ν_k − ν_{k'})/((1 + iν_k)(1 + iν_{k'}))`. -/
theorem premium_eq {r i ν ν' : ℝ} (h1 : 0 < 1 + i * ν) (h2 : 0 < 1 + i * ν') :
    ret r i ν' - ret r i ν = (1 + r) * i * (ν - ν') / ((1 + i * ν) * (1 + i * ν')) := by
  simp only [ret]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 304 ("If `i > 0`, then `R_{k'} − R_k > 0`"): for `i > 0`,
`0 ≤ ν' < ν` and `r > −1`. -/
theorem premium_pos {r i ν ν' : ℝ} (hi : 0 < i) (hν' : 0 ≤ ν') (hνν : ν' < ν) (hr : -1 < r) :
    0 < ret r i ν' - ret r i ν := by
  have h1 : 0 < 1 + i * ν := by nlinarith
  have h2 : 0 < 1 + i * ν' := by positivity
  rw [premium_eq h1 h2]
  have : 0 < 1 + r := by linarith
  have : 0 < ν - ν' := sub_pos.mpr hνν
  positivity

/-- Nosal and Rocheteau (2011), p. 304: for `i > 0`, `0 ≤ ν' < ν`, `r > −1`,
`∂ln(R_{k'} − R_k)/∂i = (1 − i²ν_kν_{k'})/(i(1 + iν_k)(1 + iν_{k'}))`. -/
theorem hasDerivAt_log_premium {r i ν ν' : ℝ} (hi : 0 < i) (hν' : 0 ≤ ν') (hνν : ν' < ν)
    (hr : -1 < r) :
    HasDerivAt (fun j => Real.log (ret r j ν' - ret r j ν))
      ((1 - i ^ 2 * ν * ν') / (i * (1 + i * ν) * (1 + i * ν'))) i := by
  have h1 : 0 < 1 + i * ν := by nlinarith
  have h2 : 0 < 1 + i * ν' := by positivity
  have hd1 : HasDerivAt (fun j => 1 + j * ν') (1 * ν') i :=
    ((hasDerivAt_id i).mul_const ν').const_add 1
  have hd2 : HasDerivAt (fun j => 1 + j * ν) (1 * ν) i :=
    ((hasDerivAt_id i).mul_const ν).const_add 1
  have hR' : HasDerivAt (fun j => ret r j ν')
      ((0 * (1 + i * ν') - (1 + r) * (1 * ν')) / (1 + i * ν') ^ 2) i :=
    (hasDerivAt_const i (1 + r)).div hd1 h2.ne'
  have hR : HasDerivAt (fun j => ret r j ν)
      ((0 * (1 + i * ν) - (1 + r) * (1 * ν)) / (1 + i * ν) ^ 2) i :=
    (hasDerivAt_const i (1 + r)).div hd2 h1.ne'
  have hpos := (premium_pos hi hν' hνν hr).ne'
  have hsub : HasDerivAt (fun j => ret r j ν' - ret r j ν)
      ((0 * (1 + i * ν') - (1 + r) * (1 * ν')) / (1 + i * ν') ^ 2 -
        (0 * (1 + i * ν) - (1 + r) * (1 * ν)) / (1 + i * ν) ^ 2) i := hR'.sub hR
  have := hsub.log hpos
  convert this using 1
  have hr1 : 0 < 1 + r := by linarith
  have hνν' : ν - ν' ≠ 0 := (sub_pos.mpr hνν).ne'
  have := h1.ne'
  have := h2.ne'
  have := hr1.ne'
  have := hi.ne'
  rw [premium_eq h1 h2]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 304 ("`∂ln(R_{k'} − R_k)/∂i > 0` if and only if
`1 − i²ν_kν_{k'} > 0`"): for `i > 0` and `ν, ν' ≥ 0`. -/
theorem dlogPremium_pos_iff {i ν ν' : ℝ} (hi : 0 < i) (hν : 0 ≤ ν) (hν' : 0 ≤ ν') :
    0 < (1 - i ^ 2 * ν * ν') / (i * (1 + i * ν) * (1 + i * ν')) ↔ 0 < 1 - i ^ 2 * ν * ν' :=
  div_pos_iff_of_pos_right (by positivity)

/-- Nosal and Rocheteau (2011), p. 304 ("In the case where `ν_{k'} = 0` ... then
`∂ln(R_k − R_{k'})/∂i > 0` always holds"). -/
theorem dlogPremium_pos_of_illiquid {i ν : ℝ} (hi : 0 < i) (hν : 0 ≤ ν) :
    0 < (1 - i ^ 2 * ν * 0) / (i * (1 + i * ν) * (1 + i * 0)) := by
  simp only [mul_zero, sub_zero, add_zero]
  positivity

/-- Nosal and Rocheteau (2011), p. 304 ("the premia paid to the less liquid asset ... increases
with inflation, provided that `i` is not too large"): for `0 ≤ ν' < ν` and `r > −1`, the
premium is strictly increasing on `{i ≥ 0 : i²νν' < 1}`. -/
theorem premium_strictMonoOn {r ν ν' : ℝ} (hν' : 0 ≤ ν') (hνν : ν' < ν) (hr : -1 < r) :
    StrictMonoOn (fun i => ret r i ν' - ret r i ν) {i | 0 ≤ i ∧ i ^ 2 * ν * ν' < 1} := by
  intro a ⟨ha, ha1⟩ b ⟨hb, hb1⟩ hab
  have hν : 0 ≤ ν := hν'.trans hνν.le
  simp only
  rw [premium_eq (by positivity) (by positivity), premium_eq (by positivity) (by positivity)]
  have hDa : 0 < (1 + a * ν) * (1 + a * ν') := by positivity
  have hDb : 0 < (1 + b * ν) * (1 + b * ν') := by positivity
  rw [div_lt_div_iff₀ hDa hDb]
  have hC : 0 < (1 + r) * (ν - ν') := mul_pos (by linarith) (sub_pos.mpr hνν)
  have hab1 : a * b * ν * ν' < 1 := by
    have : a * b * ν * ν' ≤ b ^ 2 * ν * ν' := by
      have := mul_le_mul_of_nonneg_right hab.le (mul_nonneg hb (mul_nonneg hν hν'))
      nlinarith
    linarith
  have key : (1 + r) * b * (ν - ν') * ((1 + a * ν) * (1 + a * ν')) -
      (1 + r) * a * (ν - ν') * ((1 + b * ν) * (1 + b * ν')) =
      (1 + r) * (ν - ν') * ((b - a) * (1 - a * b * ν * ν')) := by ring
  have : 0 < (1 + r) * (ν - ν') * ((b - a) * (1 - a * b * ν * ν')) :=
    mul_pos hC (mul_pos (sub_pos.mpr hab) (by linarith))
  linarith

/-- Nosal and Rocheteau (2011), p. 304 (the converse regime, "provided that `i` is not too
large"): for `0 ≤ ν' < ν` and `r > −1`, the premium is strictly decreasing on
`{i ≥ 0 : i²νν' > 1}`. -/
theorem premium_strictAntiOn {r ν ν' : ℝ} (hν' : 0 ≤ ν') (hνν : ν' < ν) (hr : -1 < r) :
    StrictAntiOn (fun i => ret r i ν' - ret r i ν) {i | 0 ≤ i ∧ 1 < i ^ 2 * ν * ν'} := by
  intro a ⟨ha, ha1⟩ b ⟨hb, hb1⟩ hab
  have hν : 0 ≤ ν := hν'.trans hνν.le
  simp only
  rw [premium_eq (by positivity) (by positivity), premium_eq (by positivity) (by positivity)]
  have hDa : 0 < (1 + a * ν) * (1 + a * ν') := by positivity
  have hDb : 0 < (1 + b * ν) * (1 + b * ν') := by positivity
  rw [div_lt_div_iff₀ hDb hDa]
  have hC : 0 < (1 + r) * (ν - ν') := mul_pos (by linarith) (sub_pos.mpr hνν)
  have hab1 : 1 < a * b * ν * ν' := by
    have : a ^ 2 * ν * ν' ≤ a * b * ν * ν' := by
      have := mul_le_mul_of_nonneg_right hab.le (mul_nonneg ha (mul_nonneg hν hν'))
      nlinarith
    linarith
  have key : (1 + r) * a * (ν - ν') * ((1 + b * ν) * (1 + b * ν')) -
      (1 + r) * b * (ν - ν') * ((1 + a * ν) * (1 + a * ν')) =
      (1 + r) * (ν - ν') * ((b - a) * (a * b * ν * ν' - 1)) := by ring
  have : 0 < (1 + r) * (ν - ν') * ((b - a) * (a * b * ν * ν' - 1)) :=
    mul_pos hC (mul_pos (sub_pos.mpr hab) (by linarith))
  linarith

/-! ### Instance: a monetary equilibrium with positive inflation -/

/-- Nosal and Rocheteau (2011), (4.14) with `u = 2√q`, `c = q`, `σ = i = 1`: `ℓ(1) = 1/4`
maximises the reduced problem with the core surplus `tS`. -/
theorem sqrt_tS_isMaxOn :
    IsMaxOn (reduced 1 1 (tS NosalRocheteau.Environment.Examples.sqrtLinear)) (Set.Ici 0)
      (1 / 4) := by
  have h := sqrt_isMaxOn_quarter
  rw [isMaxOn_iff] at h ⊢
  intro x hx
  have := h x hx
  simp only [reduced] at this ⊢
  rw [tS_eq_tioliSurplus (Set.mem_Ici.mp hx), tS_eq_tioliSurplus (by norm_num)]
  exact this

/-- Nosal and Rocheteau (2011), p. 303 ("it is now possible to have a monetary equilibrium with
a strictly positive inflation rate"): with `u = 2√q`, `c = q`, `σ = 1`, `r = 1/2`, `i = 1 > r`
(so `γ = (1 + i)/(1 + r) = 4/3 > 1`) and one asset with `ν = 1/4`, `κ = 1/4`, `A = 1/3`, the
price (11.33) is `p = 5/4` and holding the asset with `z = 1/8` real balances is optimal. -/
theorem instance_positive_inflation :
    IsOptimal (holdCost 1 (1 / 2) (fun _ : Fin 1 => 5 / 4) (fun _ => 1 / 4))
        (liqWeight (fun _ => 1 / 4) (fun _ => 5 / 4) (fun _ => 1 / 4)) 1
        (tS NosalRocheteau.Environment.Examples.sqrtLinear)
        (portfolio (fun _ => 1 / 3) (1 / 8)) ∧
      (1 : ℝ) < (1 + 1) / (1 + 1 / 2) := by
  refine ⟨?_, by norm_num⟩
  have h := isOptimal_of_1134 (P := NosalRocheteau.Environment.Examples.sqrtLinear)
    (ι := Fin 1) (σ := 1) (i := 1) (r := 1 / 2) (Ω := 1 / 4) (ν := fun _ => 1 / 4)
    (p := fun _ => 5 / 4) (κ := fun _ => 1 / 4) (A := fun _ => 1 / 3)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    zero_le_one (fun _ => by norm_num) sqrt_tS_isMaxOn (by simp; norm_num)
  have e : (1 / 4 : ℝ) - ∑ k : Fin 1, (fun _ : Fin 1 => (1 / 4 : ℝ)) k *
      (fun _ : Fin 1 => (1 / 3 : ℝ)) k * ((fun _ : Fin 1 => (1 / 4 : ℝ)) k * (1 + 1 / 2) /
        (1 / 2 - 1 * (fun _ : Fin 1 => (1 / 4 : ℝ)) k)) = 1 / 8 := by
    simp; norm_num
  rw [e] at h
  exact h

end NosalRocheteau.AssetPrices.YieldStructure
