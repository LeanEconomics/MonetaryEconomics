/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.PortfolioLink
import NRMoneyInEquilibrium.SteadyState
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# A monetary approach to asset prices: the Lucas tree as means of payment

Nosal and Rocheteau (2011), Chapter 11 "Liquidity, Monetary Policy, and Asset Prices",
Section 11.1 "A Monetary Approach to Asset Prices", pp. 286–291, eqs. (11.1)–(11.8).

A real asset in fixed supply `A > 0` pays a dividend `κ > 0` in every CM and trades there at
price `p`; buyers use it as means of payment in the DM, where they make take-it-or-leave-it
offers. With linear CM values (`cm_objective_eq`, `Vb_eq`) the buyer's choice of assets solves
(11.5), `max_{a ≥ 0} −a r (p − p*) + σ[u(q) − c(q)]` with `c(q) = min(c(q*), a(p + κ))` and the
fundamental value `p* = κ/r` (`buyerObj`, `cm_choice_eq`). Problem (11.5) is the core reduced
liquidity problem with cost `r(p − p*)/(p + κ)` per unit of liquid wealth (`liqCost`,
`isMaxOn_buyerObj_iff`).

Main results (T11.1–T11.3 of the chapter survey):
* **The buyer's problem.** No solution for `p < p*` (`not_isMaxOn_of_lt_pstar`); at `p = p*` the
  solutions are exactly `a ≥ c(q*)/(p* + κ)`, with `q = q*` (`isMaxOn_pstar_iff`); for `p > p*`
  the unique solution is `a(p) = c(q)/(p + κ)` with `q < q*` solving the first-order condition
  (11.6) (`isMaxOn_iff_eq_demand`, `isMaxOn_iff_foc`), and `a(p)` is strictly decreasing
  (`demand_strictAntiOn`). Sellers hold the asset only at `p = p*` (`seller_isMaxOn_iff_of_gt`).
* **The demand correspondence and market clearing (11.7).** The aggregate demand of the unit
  interval of buyers (integrals of measurable selections, `aggDemand`) is empty, the half-line
  `[c(q*)/(p* + κ), ∞)` or the singleton `{a(p)}` (`aggDemand_of_lt`, `aggDemand_pstar`,
  `aggDemand_of_gt`). For every `A > 0` there is a unique market-clearing price
  (`existsUnique_marketClears`); it is at least `p*`, and equals `p*` iff
  `A ≥ c(q*)/(p* + κ)` (`pe_eq_pstar_iff`), otherwise it carries a liquidity premium.
* **The pricing formula (11.8)** `p = p* + σ(u'(q)/c'(q) − 1)(p + κ)/r` (`pe_eq_118`).
* **Comparative statics.** When `q < q*` the price is strictly increasing in `σ` and strictly
  decreasing in `r` (`pe_strictMonoOn_sigma`, `pe_strictAntiOn_r`); in the satiated region
  `p = κ/r` does not depend on `σ` and has derivative `−κ/r² < 0` (`pe_sigma_eq_of_le`,
  `hasDerivAt_pstar`).
* **The limit `κ → 0`.** The equilibrium quantity tends to the solution of (4.14) with
  `φ_{t+1} = φ_t` (the steady-state `q^ss` of Ch 4) and the price to the value `c(q^ss)/A` of fiat
  money (`tendsto_qe_kappa`, `tendsto_pe_kappa`).
* **Instance** `u = 2√q`, `c = q`, `σ = r = κ = 1`: `A = 3/16` gives `p = 2 > p* = 1`
  (`sqrt_pe`), `A = 1` gives `p = p* = 1` (`sqrt_pe_satiated`).

Continuity of the money demand `z(i)` of Ch 4 in `i > 0`, needed for the intermediate-value
argument, is proved here from its strict monotonicity and surjectivity (`zD_continuousAt`).
-/

namespace NosalRocheteau.AssetPrices.LucasTree

open Filter Topology MeasureTheory
open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand NosalRocheteau.MoneyInEquilibrium.SteadyState
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioExamples
open NosalRocheteau.MoneyInEquilibrium.PortfolioLink

variable {P : DMPrefs}

/-! ### The CM and DM values (11.1)–(11.5) -/

/-- Nosal and Rocheteau (2011), (11.5) p. 288: the fundamental value of the asset, the
discounted sum of its dividends, `p* = κ/r`. -/
noncomputable def pstar (κ r : ℝ) : ℝ := κ / r

/-- Nosal and Rocheteau (2011), (11.5) p. 288: the buyer's objective
`−a r (p − p*) + σ[u(q) − c(q)]` with `c(q) = min(c(q*), a(p + κ))`. -/
noncomputable def buyerObj (P : DMPrefs) (σ r κ p a : ℝ) : ℝ :=
  -(a * r * (p - pstar κ r)) + σ * tioliSurplus P (a * (p + κ))

/-- Nosal and Rocheteau (2011), (11.1)–(11.3) p. 287: substituting the budget constraint
(11.2) `pa' + x = y + a(p + κ)` into the CM objective gives
`x − y + βV = a(p + κ) + (−pa' + βV)`, linear in the wealth `a(p + κ)`. -/
theorem cm_objective_eq {p κ β a a' x y V : ℝ} (hb : p * a' + x = y + a * (p + κ)) :
    x - y + β * V = a * (p + κ) + (-(p * a') + β * V) := by
  linarith

/-- Nosal and Rocheteau (2011), p. 287: the take-it-or-leave-it payment is
`(p + κ)d_a = c(q) = min(c(q*), a(p + κ))`, for liquid wealth `Ω = a(p + κ) ≥ 0`. -/
theorem c_tq_eq_min {Ω : ℝ} (hΩ : 0 ≤ Ω) : P.c (tq P Ω) = min (P.c P.qstar) Ω := by
  rcases le_total (P.c P.qstar) Ω with h | h
  · rw [tq_of_le h, min_eq_left h]
  · rcases h.lt_or_eq with h' | h'
    · rw [tq_of_lt h', P.c_cinv hΩ, min_eq_right h]
    · rw [tq_of_le h'.symm.le, min_eq_right h, h']

/-- Nosal and Rocheteau (2011), (11.4) p. 288: the buyer's DM surplus `u(q) − c(q)` with
`q = q(Ω)` the take-it-or-leave-it quantity is the core surplus `tioliSurplus` of liquid
wealth. -/
theorem tioliSurplus_eq_tq {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    tioliSurplus P Ω = P.u (tq P Ω) - P.c (tq P Ω) := by
  rw [← tS_eq_tioliSurplus hΩ, tS_eq_surplus]
  rfl

/-- Nosal and Rocheteau (2011), (11.4) p. 288: with a linear CM value
`W(a) = a(p + κ) + W(0)` and a payment `d` with `(p + κ)d = c(q)`,
`σ[u(q) + W(a − d)] + (1 − σ)W(a) = σ[u(q) − c(q)] + a(p + κ) + W(0)`. -/
theorem Vb_eq {σ p κ a d q W0 : ℝ} {W : ℝ → ℝ} (hW : ∀ x, W x = x * (p + κ) + W0)
    (hd : (p + κ) * d = P.c q) :
    σ * (P.u q + W (a - d)) + (1 - σ) * W a = σ * (P.u q - P.c q) + a * (p + κ) + W0 := by
  rw [hW, hW]
  linear_combination (-σ) * hd

/-- Nosal and Rocheteau (2011), (11.3)–(11.5) p. 288: with `β = 1/(1 + r)` and
`V(a) = σ[u(q) − c(q)] + a(p + κ) + W(0)` from (11.4), the CM choice objective `−pa + βV(a)`
equals `β` times the objective (11.5) plus a constant. -/
theorem cm_choice_eq {σ r κ p a W0 : ℝ} (hr : 0 < r) :
    -(p * a) + 1 / (1 + r) * (σ * tioliSurplus P (a * (p + κ)) + a * (p + κ) + W0) =
      1 / (1 + r) * (buyerObj P σ r κ p a + W0) := by
  unfold buyerObj pstar
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (11.3)–(11.5) p. 288: the buyer's CM choice of asset holdings
`max_{a ≥ 0} −pa + βV(a)` has the same solutions as (11.5). -/
theorem cm_choice_isMaxOn_iff {σ r κ p a W0 : ℝ} (hr : 0 < r) :
    IsMaxOn (fun a => -(p * a) + 1 / (1 + r) *
        (σ * tioliSurplus P (a * (p + κ)) + a * (p + κ) + W0)) (Set.Ici 0) a ↔
      IsMaxOn (buyerObj P σ r κ p) (Set.Ici 0) a := by
  have hb : 0 < 1 / (1 + r) := by positivity
  simp only [isMaxOn_iff, cm_choice_eq hr]
  constructor
  · intro h x hx
    have := h x hx
    nlinarith
  · intro h x hx
    have := h x hx
    nlinarith

/-! ### The cost of liquidity -/

/-- Nosal and Rocheteau (2011), p. 288 ("`r(p − p*)/(p + κ)` is increasing in `p`"): the cost of
holding a unit of liquid wealth in the asset, `r(p − p*)/(p + κ) = (rp − κ)/(p + κ)`. -/
noncomputable def liqCost (r κ p : ℝ) : ℝ := (r * p - κ) / (p + κ)

/-- Nosal and Rocheteau (2011), (11.5) p. 288: `r(p − p*) = rp − κ`. -/
theorem mul_sub_pstar {r κ p : ℝ} (hr : r ≠ 0) : r * (p - pstar κ r) = r * p - κ := by
  unfold pstar; field_simp

/-- Nosal and Rocheteau (2011), p. 288: `liqCost = r − κ(1 + r)/(p + κ)`. -/
theorem liqCost_eq_sub {r κ p : ℝ} (hpk : p + κ ≠ 0) :
    liqCost r κ p = r - κ * (1 + r) / (p + κ) := by
  unfold liqCost; field_simp; ring

/-- Nosal and Rocheteau (2011), p. 288: the derivative of the cost of liquidity in `p` is
`κ(1 + r)/(p + κ)²`. -/
theorem hasDerivAt_liqCost {r κ p : ℝ} (hpk : p + κ ≠ 0) :
    HasDerivAt (liqCost r κ) (κ * (1 + r) / (p + κ) ^ 2) p := by
  have h1 : HasDerivAt (fun x => r * x - κ) r p := by
    simpa using ((hasDerivAt_id' p).const_mul r).sub_const κ
  have h2 : HasDerivAt (fun x => x + κ) 1 p := (hasDerivAt_id' p).add_const κ
  have he : liqCost r κ = fun x => (r * x - κ) / (x + κ) := rfl
  rw [he]
  convert h1.div h2 hpk using 1
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 288 ("`r(p − p*)/(p + κ)` is increasing in `p`"): for
`κ > 0` and `r > −1` the cost of liquidity is strictly increasing on `(−κ, ∞)`. -/
theorem liqCost_strictMonoOn {r κ : ℝ} (hκ : 0 < κ) (hr : -1 < r) :
    StrictMonoOn (liqCost r κ) (Set.Ioi (-κ)) := by
  intro x (hx : -κ < x) y (hy : -κ < y) hxy
  have hx' : 0 < x + κ := by linarith
  have hy' : 0 < y + κ := by linarith
  rw [liqCost_eq_sub hx'.ne', liqCost_eq_sub hy'.ne']
  have hk : 0 < κ * (1 + r) := mul_pos hκ (by linarith)
  have : κ * (1 + r) / (y + κ) < κ * (1 + r) / (x + κ) :=
    div_lt_div_of_pos_left hk hx' (by linarith)
  linarith

/-- Nosal and Rocheteau (2011), p. 288: with `r > 0` and `p + κ > 0` the cost of liquidity is
negative iff `p < p*`. -/
theorem liqCost_neg_iff {r κ p : ℝ} (hr : 0 < r) (hpk : 0 < p + κ) :
    liqCost r κ p < 0 ↔ p < pstar κ r := by
  unfold liqCost pstar
  rw [div_lt_iff₀ hpk, lt_div_iff₀ hr]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 288: the cost of liquidity is zero iff `p = p*`. -/
theorem liqCost_eq_zero_iff {r κ p : ℝ} (hr : 0 < r) (hpk : 0 < p + κ) :
    liqCost r κ p = 0 ↔ p = pstar κ r := by
  unfold liqCost pstar
  rw [div_eq_zero_iff, eq_div_iff hr.ne']
  constructor
  · rintro (h | h)
    · linarith
    · linarith
  · intro h; left; linarith

/-- Nosal and Rocheteau (2011), p. 288: the cost of liquidity is positive iff `p > p*`. -/
theorem liqCost_pos_iff {r κ p : ℝ} (hr : 0 < r) (hpk : 0 < p + κ) :
    0 < liqCost r κ p ↔ pstar κ r < p := by
  unfold liqCost pstar
  rw [lt_div_iff₀ hpk, div_lt_iff₀ hr]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 288: `p* > 0` for `κ, r > 0`. -/
theorem pstar_pos {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) : 0 < pstar κ r := div_pos hκ hr

/-- Nosal and Rocheteau (2011), p. 288: a price `p ≥ p*` has `p + κ > 0`. -/
theorem add_pos_of_pstar_le {κ r p : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hp : pstar κ r ≤ p) :
    0 < p + κ := by
  have := pstar_pos hκ hr; linarith

/-- Nosal and Rocheteau (2011), (11.5) p. 288: for `r ≠ 0` and `p + κ ≠ 0`, the objective
(11.5) is the reduced liquidity problem `−ρΩ + σS(Ω)` at `Ω = a(p + κ)` with
`ρ = r(p − p*)/(p + κ)`. -/
theorem buyerObj_eq_reduced {σ r κ p : ℝ} (hr : r ≠ 0) (hpk : p + κ ≠ 0) (a : ℝ) :
    buyerObj P σ r κ p a = reduced (liqCost r κ p) σ (tioliSurplus P) (a * (p + κ)) := by
  have : a * r * (p - pstar κ r) = liqCost r κ p * (a * (p + κ)) := by
    unfold liqCost pstar; field_simp
  rw [buyerObj, reduced, this]

/-- Nosal and Rocheteau (2011), (11.5) p. 288: for `r ≠ 0` and `p + κ > 0`, `a ≥ 0` solves (11.5)
iff its liquid wealth `a(p + κ)` solves the reduced liquidity problem. -/
theorem isMaxOn_buyerObj_iff {σ r κ p a : ℝ} (hr : r ≠ 0) (hpk : 0 < p + κ) :
    IsMaxOn (buyerObj P σ r κ p) (Set.Ici 0) a ↔
      IsMaxOn (reduced (liqCost r κ p) σ (tioliSurplus P)) (Set.Ici 0) (a * (p + κ)) := by
  constructor
  · intro h
    refine isMaxOn_iff.mpr fun Ω (hΩ : 0 ≤ Ω) => ?_
    have := (isMaxOn_iff.mp h) (Ω / (p + κ)) (Set.mem_Ici.mpr (div_nonneg hΩ hpk.le))
    rwa [buyerObj_eq_reduced hr hpk.ne', buyerObj_eq_reduced hr hpk.ne',
      div_mul_cancel₀ _ hpk.ne'] at this
  · intro h
    refine isMaxOn_iff.mpr fun a' (ha' : 0 ≤ a') => ?_
    rw [buyerObj_eq_reduced hr hpk.ne', buyerObj_eq_reduced hr hpk.ne']
    exact (isMaxOn_iff.mp h) _ (Set.mem_Ici.mpr (mul_nonneg ha' hpk.le))

/-- Nosal and Rocheteau (2011), (4.14) p. 67 and (11.6) p. 288: for `σ > 0` and a positive cost
of liquidity `ρ`, `Ω ≥ 0` solves the reduced take-it-or-leave-it problem iff `Ω = c(q(ρ))`,
with `q(ρ)` the core money-demand quantity solving `u'/c' = 1 + ρ/σ`. -/
theorem reduced_tioli_iff (hS : P.Smooth) {σ ρ Ω : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (hΩ : 0 ≤ Ω) :
    IsMaxOn (reduced ρ σ (tioliSurplus P)) (Set.Ici 0) Ω ↔ Ω = P.c (qD P σ ρ) := by
  rw [← isMaxOn_tS_iff hΩ]
  exact tioli_isMaxOn_iff hS hσ hρ hΩ

/-! ### The liquidity demand `c(q(ρ))` -/

/-- Nosal and Rocheteau (2011), p. 288 and (11.14) p. 293: the liquid wealth `c(q(ρ))` a buyer
carries when a unit of liquid wealth costs `ρ`, with `u'(q(ρ))/c'(q(ρ)) = 1 + ρ/σ`. -/
noncomputable def liq (P : DMPrefs) (σ ρ : ℝ) : ℝ := P.c (qD P σ ρ)

/-- Nosal and Rocheteau (2011), (4.14) p. 67: for `σ, ρ > 0`, `c(q(ρ)) = z(ρ)`, the core money
demand of the take-it-or-leave-it surplus. -/
theorem liq_eq_zD (hS : P.Smooth) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    liq P σ ρ = zD (tS P) σ ρ :=
  (qD_mem hS hσ hρ).2

/-- Nosal and Rocheteau (2011), p. 288: `0 < c(q(ρ)) < c(q*)` for `σ, ρ > 0`. -/
theorem liq_mem (hS : P.Smooth) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    liq P σ ρ ∈ Set.Ioo 0 (P.c P.qstar) := by
  rw [liq_eq_zD hS hσ hρ]
  exact zD_mem tS_demandShape (tS_demandSmooth hS) hσ hρ

/-- Nosal and Rocheteau (2011), Ch 4, p. 70, and (11.14): the money demand `z(i)` of the
take-it-or-leave-it surplus is continuous at every `i > 0` (it is strictly decreasing and maps
`(0, ∞)` onto `(0, c(q*))`). -/
theorem zD_continuousAt (hS : P.Smooth) {σ i : ℝ} (hσ : 0 < σ) (hi : 0 < i) :
    ContinuousAt (zD (tS P) σ) i := by
  have hm : MonotoneOn (fun j => -zD (tS P) σ j) (Set.Ioi 0) := fun x hx y hy hxy =>
    neg_le_neg ((zD_strictAntiOn tS_demandShape (tS_demandSmooth hS) hσ).antitoneOn hx hy hxy)
  have hmem := zD_mem (σ := σ) tS_demandShape (tS_demandSmooth hS) hσ hi
  have himg : Set.Ioo (-P.c P.qstar) 0 ⊆ (fun j => -zD (tS P) σ j) '' Set.Ioi 0 := by
    intro y hy
    have h0 : 0 < -y := by linarith [hy.2]
    have h1 : -y < P.c P.qstar := by linarith [hy.1]
    have hpos := iD_pos tS_demandShape (tS_demandSmooth hS) tS_strictMonoOn hσ h0 h1
    refine ⟨iD (tS P) σ (-y), hpos, ?_⟩
    simp only [zD_iD tS_demandShape (tS_demandSmooth hS) hσ h0 h1 hpos, neg_neg]
  have hc := continuousAt_of_monotoneOn_of_image_mem_nhds hm (Ioi_mem_nhds hi)
    (Filter.mem_of_superset (Ioo_mem_nhds (by linarith [hmem.2]) (by linarith [hmem.1])) himg)
  have h2 : ContinuousAt (fun j => -(-zD (tS P) σ j)) i := hc.neg
  simpa only [neg_neg] using h2

/-- Nosal and Rocheteau (2011), p. 288: `c(q(ρ))` is continuous at every `ρ > 0`. -/
theorem liq_continuousAt (hS : P.Smooth) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    ContinuousAt (liq P σ) ρ := by
  refine (zD_continuousAt hS hσ hρ).congr ?_
  filter_upwards [Ioi_mem_nhds hρ] with x (hx : 0 < x)
  exact (liq_eq_zD hS hσ hx).symm

/-- Nosal and Rocheteau (2011), Ch 4, (4.14): the take-it-or-leave-it quantity `q(ρ)` is
continuous at every `ρ > 0`. -/
theorem qD_continuousAt (hS : P.Smooth) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    ContinuousAt (qD P σ) ρ :=
  (P.cinv_continuousAt (zD_mem (σ := σ) tS_demandShape (tS_demandSmooth hS) hσ hρ).1).comp
    (zD_continuousAt hS hσ hρ)

/-- Nosal and Rocheteau (2011), p. 288 and p. 302 (`ℓ'(i) < 0`): `c(q(ρ))` is strictly
decreasing in `ρ > 0`. -/
theorem liq_strictAntiOn (hS : P.Smooth) {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (liq P σ) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [liq_eq_zD hS hσ hx, liq_eq_zD hS hσ hy]
  exact zD_strictAntiOn tS_demandShape (tS_demandSmooth hS) hσ hx hy hxy

/-- Nosal and Rocheteau (2011), p. 290 (`∂p/∂σ > 0`): `c(q(ρ))` is strictly increasing in
`σ > 0`. -/
theorem liq_strictMonoOn_sigma (hS : P.Smooth) {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMonoOn (fun σ => liq P σ ρ) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have hqx := (qD_mem hS hx hρ).1
  have hqy := (qD_mem hS hy hρ).1
  exact P.c_strictMonoOn (Set.mem_Ici.mpr hqx.1.le) (Set.mem_Ici.mpr hqy.1.le)
    (qD_strictMonoOn_sigma hS hρ hx hy hxy)

/-- Nosal and Rocheteau (2011), p. 295 ("as `i` tends to zero, ... `ℓ` tends to `c(q*)`"):
`c(q(ρ)) → c(q*)` as `ρ → 0⁺`. -/
theorem tendsto_liq (hS : P.Smooth) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (liq P σ) (𝓝[>] 0) (𝓝 (P.c P.qstar)) :=
  ((P.c_continuousOn.continuousAt (Ici_mem_nhds P.qstar_pos)).tendsto).comp (tendsto_qD hS hσ)

/-! ### The buyer's problem (11.5)–(11.6): T11.1 -/

/-- Nosal and Rocheteau (2011), p. 288 ("if `p < p*`, then (11.5) has no solution; ... there
would be an infinite demand for the asset"): for `σ ≥ 0`, `r > 0` and `−κ < p < p*` no
`a ≥ 0` solves (11.5). -/
theorem not_isMaxOn_of_lt_pstar {σ r κ p a : ℝ} (hσ : 0 ≤ σ) (hr : 0 < r) (hpk : -κ < p)
    (hp : p < pstar κ r) (ha : 0 ≤ a) : ¬ IsMaxOn (buyerObj P σ r κ p) (Set.Ici 0) a := by
  have hpk' : 0 < p + κ := by linarith
  rw [isMaxOn_buyerObj_iff hr.ne' hpk']
  exact not_isMaxOn_reduced_of_neg (tioliSurplus_shape P).monotoneOn_Ici hσ
    ((liqCost_neg_iff hr hpk').mpr hp) (mul_nonneg ha hpk'.le)

/-- Nosal and Rocheteau (2011), p. 288 ("if `p = p*` ... any `a ≥ c(q*)/(p* + κ)` is a solution"):
for `σ, r, κ > 0`, at the fundamental price `a ≥ 0` solves (11.5) iff
`a ≥ c(q*)/(p* + κ)`. -/
theorem isMaxOn_pstar_iff {σ r κ a : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ) (ha : 0 ≤ a) :
    IsMaxOn (buyerObj P σ r κ (pstar κ r)) (Set.Ici 0) a ↔
      P.c P.qstar / (pstar κ r + κ) ≤ a := by
  have hpk := add_pos_of_pstar_le hκ hr le_rfl
  rw [isMaxOn_buyerObj_iff hr.ne' hpk, (liqCost_eq_zero_iff hr hpk).mpr rfl,
    isMaxOn_reduced_zero_cost_iff (tioliSurplus_shape P) hσ (mul_nonneg ha hpk.le),
    div_le_iff₀ hpk]

/-- Nosal and Rocheteau (2011), p. 288 ("if `p = p*`, then `u'(q) = c'(q)`, i.e. `q = q*`"): with
`a ≥ c(q*)/(p* + κ)` the buyer trades `q*`. -/
theorem tq_eq_qstar_of_le {r κ a : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (ha : P.c P.qstar / (pstar κ r + κ) ≤ a) : tq P (a * (pstar κ r + κ)) = P.qstar := by
  have hpk := add_pos_of_pstar_le hκ hr le_rfl
  exact tq_of_le ((div_le_iff₀ hpk).mp ha)

/-- Nosal and Rocheteau (2011), p. 288: the buyer's demand for the asset at `p > p*`,
`a(p) = c(q)/(p + κ)` with `q = q(r(p − p*)/(p + κ))` solving (11.6). -/
noncomputable def demand (P : DMPrefs) (σ r κ p : ℝ) : ℝ := liq P σ (liqCost r κ p) / (p + κ)

/-- Nosal and Rocheteau (2011), p. 288 ("if `p > p*`, then there is a unique `a` that solves
(11.6)"): for `σ, r, κ > 0` and `p > p*`, `a ≥ 0` solves (11.5) iff `a = a(p)`. -/
theorem isMaxOn_iff_eq_demand (hS : P.Smooth) {σ r κ p a : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hκ : 0 < κ) (hp : pstar κ r < p) (ha : 0 ≤ a) :
    IsMaxOn (buyerObj P σ r κ p) (Set.Ici 0) a ↔ a = demand P σ r κ p := by
  have hpk := add_pos_of_pstar_le hκ hr hp.le
  rw [isMaxOn_buyerObj_iff hr.ne' hpk,
    reduced_tioli_iff hS hσ ((liqCost_pos_iff hr hpk).mpr hp) (mul_nonneg ha hpk.le), demand,
    eq_div_iff hpk.ne']
  rfl

/-- Nosal and Rocheteau (2011), p. 288: for `p > p*` the solution of (11.5) exists and is
unique. -/
theorem existsUnique_isMaxOn_of_gt (hS : P.Smooth) {σ r κ p : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hκ : 0 < κ) (hp : pstar κ r < p) :
    ∃! a, 0 ≤ a ∧ IsMaxOn (buyerObj P σ r κ p) (Set.Ici 0) a := by
  have hpk := add_pos_of_pstar_le hκ hr hp.le
  have hd : 0 ≤ demand P σ r κ p :=
    div_nonneg (liq_mem hS hσ ((liqCost_pos_iff hr hpk).mpr hp)).1.le hpk.le
  refine ⟨demand P σ r κ p, ⟨hd, (isMaxOn_iff_eq_demand hS hσ hr hκ hp hd).mpr rfl⟩, ?_⟩
  rintro a ⟨ha, hmax⟩
  exact (isMaxOn_iff_eq_demand hS hσ hr hκ hp ha).mp hmax

/-- Nosal and Rocheteau (2011), p. 288: for `p > p*` the demand `a(p)` is positive. -/
theorem demand_pos (hS : P.Smooth) {σ r κ p : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hp : pstar κ r < p) : 0 < demand P σ r κ p := by
  have hpk := add_pos_of_pstar_le hκ hr hp.le
  exact div_pos (liq_mem hS hσ ((liqCost_pos_iff hr hpk).mpr hp)).1 hpk

/-- Nosal and Rocheteau (2011), (11.6) p. 288 and p. 288 ("`p > p*` implies ... `q < q*`"): at
`p > p*` the buyer's demand satisfies the first-order condition
`−r(p − p*) + σ(u'(q)/c'(q) − 1)(p + κ) = 0` with `q = c⁻¹(a(p)(p + κ)) < q*`. -/
theorem foc_demand (hS : P.Smooth) {σ r κ p : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hp : pstar κ r < p) :
    -(r * (p - pstar κ r)) +
        σ * (ratio P (P.cinv (demand P σ r κ p * (p + κ))) - 1) * (p + κ) = 0 ∧
      P.cinv (demand P σ r κ p * (p + κ)) < P.qstar := by
  have hpk := add_pos_of_pstar_le hκ hr hp.le
  have hρ := (liqCost_pos_iff hr hpk).mpr hp
  have hq := (qD_mem hS hσ hρ).1
  have he : P.cinv (demand P σ r κ p * (p + κ)) = qD P σ (liqCost r κ p) := by
    rw [demand, div_mul_cancel₀ _ hpk.ne', liq, P.cinv_c hq.1.le]
  rw [he, ratio_qD hS hσ hρ, mul_sub_pstar hr.ne']
  refine ⟨?_, hq.2⟩
  unfold liqCost
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (11.6) p. 288 (necessary and sufficient): for `p > p*`, a
positive `a` solves (11.5) iff the first-order condition (11.6) holds at
`q = c⁻¹(a(p + κ))`. -/
theorem isMaxOn_iff_foc (hS : P.Smooth) {σ r κ p a : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hp : pstar κ r < p) (ha : 0 < a) :
    IsMaxOn (buyerObj P σ r κ p) (Set.Ici 0) a ↔
      -(r * (p - pstar κ r)) + σ * (ratio P (P.cinv (a * (p + κ))) - 1) * (p + κ) = 0 := by
  have hpk := add_pos_of_pstar_le hκ hr hp.le
  rw [isMaxOn_iff_eq_demand hS hσ hr hκ hp ha.le]
  constructor
  · rintro rfl
    exact (foc_demand hS hσ hr hκ hp).1
  · intro h
    have hρ := (liqCost_pos_iff hr hpk).mpr hp
    have hΩ : 0 < a * (p + κ) := mul_pos ha hpk
    have hr' : ratio P (P.cinv (a * (p + κ))) = 1 + liqCost r κ p / σ := by
      rw [mul_sub_pstar hr.ne'] at h
      unfold liqCost
      field_simp
      linarith
    have hq := (eq_qD_iff hS hσ hρ (P.cinv_pos hΩ)).mp hr'
    rw [demand, liq, ← hq, P.c_cinv hΩ.le, mul_div_cancel_right₀ _ hpk.ne']

/-- Nosal and Rocheteau (2011), p. 289 (Fig. 11.2): for `p > p*` the demand is strictly below
`c(q*)/(p* + κ)`. -/
theorem demand_lt (hS : P.Smooth) {σ r κ p : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hp : pstar κ r < p) : demand P σ r κ p < P.c P.qstar / (pstar κ r + κ) := by
  have hpk := add_pos_of_pstar_le hκ hr hp.le
  have hpk0 := add_pos_of_pstar_le hκ hr le_rfl
  have hl := liq_mem hS hσ ((liqCost_pos_iff hr hpk).mpr hp)
  calc demand P σ r κ p < P.c P.qstar / (p + κ) := div_lt_div_of_pos_right hl.2 hpk
    _ ≤ P.c P.qstar / (pstar κ r + κ) :=
      div_le_div_of_nonneg_left (zbar_pos P).le hpk0 (by linarith)

/-- Nosal and Rocheteau (2011), p. 288 ("it is decreasing with `p`"): the demand `a(p)` is strictly
decreasing on `(p*, ∞)`. -/
theorem demand_strictAntiOn (hS : P.Smooth) {σ r κ : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ) :
    StrictAntiOn (demand P σ r κ) (Set.Ioi (pstar κ r)) := by
  intro x (hx : pstar κ r < x) y (hy : pstar κ r < y) hxy
  have hxk := add_pos_of_pstar_le hκ hr hx.le
  have hyk := add_pos_of_pstar_le hκ hr hy.le
  have hρx := (liqCost_pos_iff hr hxk).mpr hx
  have hρy := (liqCost_pos_iff hr hyk).mpr hy
  have hρ : liqCost r κ x < liqCost r κ y :=
    liqCost_strictMonoOn hκ (by linarith) (by simp only [Set.mem_Ioi]; linarith)
      (by simp only [Set.mem_Ioi]; linarith) hxy
  have hl : liq P σ (liqCost r κ y) < liq P σ (liqCost r κ x) :=
    liq_strictAntiOn hS hσ hρx hρy hρ
  have hly := (liq_mem hS hσ hρy).1
  calc demand P σ r κ y < liq P σ (liqCost r κ x) / (y + κ) := div_lt_div_of_pos_right hl hyk
    _ ≤ demand P σ r κ x :=
      div_le_div_of_nonneg_left (hly.trans hl).le hxk (by linarith)

/-! ### Sellers -/

/-- Nosal and Rocheteau (2011), p. 289: the seller's CM choice of asset holdings,
`max_{a ≥ 0} −a r (p − p*)` (sellers get no DM surplus). -/
noncomputable def sellerObj (r κ p a : ℝ) : ℝ := -(a * r * (p - pstar κ r))

/-- Nosal and Rocheteau (2011), p. 289: for `r > 0` and `p > p*` the seller holds no asset. -/
theorem seller_isMaxOn_iff_of_gt {r κ p a : ℝ} (hr : 0 < r) (hp : pstar κ r < p) (ha : 0 ≤ a) :
    IsMaxOn (sellerObj r κ p) (Set.Ici 0) a ↔ a = 0 := by
  have hc : 0 < r * (p - pstar κ r) := mul_pos hr (by linarith)
  constructor
  · intro h
    have := (isMaxOn_iff.mp h) 0 (Set.mem_Ici.mpr le_rfl)
    simp only [sellerObj] at this
    nlinarith
  · rintro rfl
    refine isMaxOn_iff.mpr fun x (hx : 0 ≤ x) => ?_
    simp only [sellerObj]
    nlinarith

/-- Nosal and Rocheteau (2011), p. 289 ("at that price, they are indifferent"): at `p = p*` every
holding is optimal for the seller. -/
theorem seller_isMaxOn_pstar {r κ a : ℝ} : IsMaxOn (sellerObj r κ (pstar κ r)) (Set.Ici 0) a :=
  isMaxOn_iff.mpr fun x _ => by simp [sellerObj]

/-- Nosal and Rocheteau (2011), p. 289 ("in any equilibrium, `p ≥ p*`"): for `p < p*` the
seller's problem has no solution. -/
theorem seller_not_isMaxOn_of_lt {r κ p a : ℝ} (hr : 0 < r) (hp : p < pstar κ r) (ha : 0 ≤ a) :
    ¬ IsMaxOn (sellerObj r κ p) (Set.Ici 0) a := by
  intro h
  have hc : r * (p - pstar κ r) < 0 := mul_neg_of_pos_of_neg hr (by linarith)
  have := (isMaxOn_iff.mp h) (a + 1) (Set.mem_Ici.mpr (by linarith))
  simp only [sellerObj] at this
  nlinarith

/-! ### The aggregate demand correspondence and market clearing (11.7): T11.2 -/

/-- Nosal and Rocheteau (2011), p. 289: the aggregate of individual choices in a set `D` over the
unit interval of buyers, `{∫_{[0,1]} a(j) dj : a(j) ∈ D}` (integrable selections). -/
def aggOf (D : Set ℝ) : Set ℝ :=
  {x | ∃ a : ℝ → ℝ, IntegrableOn a (Set.Icc 0 1) ∧ (∀ j ∈ Set.Icc (0 : ℝ) 1, a j ∈ D) ∧
    x = ∫ j in Set.Icc (0 : ℝ) 1, a j}

/-- Nosal and Rocheteau (2011), p. 289: the aggregate of an empty choice set is empty. -/
theorem aggOf_empty : aggOf ∅ = ∅ := by
  ext x
  simp only [aggOf, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨a, _, ha, _⟩
  exact ha 0 ⟨le_rfl, zero_le_one⟩

/-- Nosal and Rocheteau (2011), p. 289 ("single-valued for all `p > p*`"): the aggregate of a
singleton choice set `{d}` is `{d}`. -/
theorem aggOf_singleton (d : ℝ) : aggOf {d} = {d} := by
  ext x
  simp only [aggOf, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, _, ha, rfl⟩
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => d) ha, setIntegral_const,
      Real.volume_real_Icc_of_le zero_le_one]
    simp
  · intro hx
    refine ⟨fun _ => d, (continuous_const).integrableOn_Icc, fun _ _ => rfl, ?_⟩
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, hx]
    simp

/-- Nosal and Rocheteau (2011), p. 289 ("equal to `[c(q*)/(p* + κ), +∞)` for `p = p*`"): the
aggregate of the choice set `[L, ∞)` is `[L, ∞)`. -/
theorem aggOf_Ici (L : ℝ) : aggOf (Set.Ici L) = Set.Ici L := by
  ext x
  simp only [aggOf, Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · rintro ⟨a, hint, ha, rfl⟩
    have h := setIntegral_mono_on (continuous_const (y := L)).integrableOn_Icc hint
      measurableSet_Icc ha
    rwa [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul] at h
  · intro hx
    refine ⟨fun _ => x, (continuous_const).integrableOn_Icc, fun _ _ => hx, ?_⟩
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]
    simp

/-- Nosal and Rocheteau (2011), p. 289: the individual buyer's demand set at price `p`, the
solutions of (11.5). -/
def buyerDemand (P : DMPrefs) (σ r κ p : ℝ) : Set ℝ :=
  {a | 0 ≤ a ∧ IsMaxOn (buyerObj P σ r κ p) (Set.Ici 0) a}

/-- Nosal and Rocheteau (2011), p. 289: the aggregate demand correspondence
`A^d(p) = {∫_{[0,1]} a(j) dj : a(j) solves (11.5)}`. -/
def aggDemand (P : DMPrefs) (σ r κ p : ℝ) : Set ℝ := aggOf (buyerDemand P σ r κ p)

/-- Nosal and Rocheteau (2011), p. 288: for `−κ < p < p*` the demand is empty. -/
theorem aggDemand_of_lt {σ r κ p : ℝ} (hσ : 0 ≤ σ) (hr : 0 < r) (hpk : -κ < p)
    (hp : p < pstar κ r) : aggDemand P σ r κ p = ∅ := by
  have : buyerDemand P σ r κ p = ∅ := by
    ext a
    simp only [buyerDemand, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun ha => not_isMaxOn_of_lt_pstar hσ hr hpk hp ha
  rw [aggDemand, this, aggOf_empty]

/-- Nosal and Rocheteau (2011), p. 289: `A^d(p*) = [c(q*)/(p* + κ), ∞)`. -/
theorem aggDemand_pstar {σ r κ : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ) :
    aggDemand P σ r κ (pstar κ r) = Set.Ici (P.c P.qstar / (pstar κ r + κ)) := by
  have hpk := add_pos_of_pstar_le hκ hr le_rfl
  have : buyerDemand P σ r κ (pstar κ r) = Set.Ici (P.c P.qstar / (pstar κ r + κ)) := by
    ext a
    simp only [buyerDemand, Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨ha, h⟩; exact (isMaxOn_pstar_iff hσ hr hκ ha).mp h
    · intro h
      have ha : 0 ≤ a := (div_nonneg (zbar_pos P).le hpk.le).trans h
      exact ⟨ha, (isMaxOn_pstar_iff hσ hr hκ ha).mpr h⟩
  rw [aggDemand, this, aggOf_Ici]

/-- Nosal and Rocheteau (2011), p. 289 ("single-valued for all `p > p*`"): `A^d(p) = {a(p)}`. -/
theorem aggDemand_of_gt (hS : P.Smooth) {σ r κ p : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hp : pstar κ r < p) : aggDemand P σ r κ p = {demand P σ r κ p} := by
  have : buyerDemand P σ r κ p = {demand P σ r κ p} := by
    ext a
    simp only [buyerDemand, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ha, h⟩; exact (isMaxOn_iff_eq_demand hS hσ hr hκ hp ha).mp h
    · rintro rfl
      have hd := (demand_pos hS hσ hr hκ hp).le
      exact ⟨hd, (isMaxOn_iff_eq_demand hS hσ hr hκ hp hd).mpr rfl⟩
  rw [aggDemand, this, aggOf_singleton]

/-- Nosal and Rocheteau (2011), (11.7) p. 289: the asset market clears at price `p`,
`A ∈ A^d(p)` (sellers hold no assets). -/
def MarketClears (P : DMPrefs) (σ r κ A p : ℝ) : Prop := A ∈ aggDemand P σ r κ p

/-- Nosal and Rocheteau (2011), p. 289: the satiation threshold `c(q*)/(p* + κ)` of the asset
supply. -/
noncomputable def satThreshold (P : DMPrefs) (r κ : ℝ) : ℝ := P.c P.qstar / (pstar κ r + κ)

/-- Nosal and Rocheteau (2011), p. 289: `c(q*)/(p* + κ) = r c(q*)/(κ(1 + r))`. -/
theorem satThreshold_eq {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) :
    satThreshold P r κ = r * P.c P.qstar / (κ * (1 + r)) := by
  unfold satThreshold pstar
  field_simp

/-- Nosal and Rocheteau (2011), p. 289: the satiation threshold is positive. -/
theorem satThreshold_pos {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) : 0 < satThreshold P r κ :=
  div_pos (zbar_pos P) (add_pos_of_pstar_le hκ hr le_rfl)

/-- Nosal and Rocheteau (2011), pp. 289–290: the satiation threshold is strictly increasing in
`r` (a higher `r` lowers the fundamental value `p*`). -/
theorem satThreshold_lt {r₁ r₂ κ : ℝ} (hr : 0 < r₁) (hκ : 0 < κ) (h : r₁ < r₂) :
    satThreshold P r₁ κ < satThreshold P r₂ κ := by
  have h2 : 0 < r₂ := hr.trans h
  have : pstar κ r₂ < pstar κ r₁ := div_lt_div_of_pos_left hκ hr h
  exact div_lt_div_of_pos_left (zbar_pos P) (add_pos_of_pstar_le hκ h2 le_rfl) (by linarith)

/-- Nosal and Rocheteau (2011), (11.7) p. 289: for `p > −κ` the market clears iff either
`p = p*` and `A ≥ c(q*)/(p* + κ)`, or `p > p*` and `A = a(p)`. -/
theorem marketClears_iff (hS : P.Smooth) {σ r κ A p : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hpk : -κ < p) :
    MarketClears P σ r κ A p ↔
      (p = pstar κ r ∧ satThreshold P r κ ≤ A) ∨ (pstar κ r < p ∧ A = demand P σ r κ p) := by
  unfold MarketClears
  rcases lt_trichotomy p (pstar κ r) with h | rfl | h
  · rw [aggDemand_of_lt hσ.le hr hpk h]
    simp only [Set.mem_empty_iff_false, false_iff, not_or, not_and]
    exact ⟨fun h' => absurd h' h.ne, fun h' => absurd h' (not_lt.mpr h.le)⟩
  · rw [aggDemand_pstar hσ hr hκ, Set.mem_Ici, satThreshold]
    simp
  · rw [aggDemand_of_gt hS hσ hr hκ h, Set.mem_singleton_iff]
    simp only [h, true_and, h.ne', false_and, false_or]

/-- Nosal and Rocheteau (2011), p. 289: if `A < c(q*)/(p* + κ)` there is `p > p*` with
`a(p) = A` (intermediate value theorem in the cost of liquidity `ρ = r(p − p*)/(p + κ)`, along
`p = κ(1 + ρ)/(r − ρ)`, `ρ ∈ (0, r)`). -/
theorem exists_demand_eq (hS : P.Smooth) {σ r κ A : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hA : 0 < A) (hAL : A < satThreshold P r κ) :
    ∃ p, pstar κ r < p ∧ demand P σ r κ p = A := by
  set G : ℝ → ℝ := fun ρ => liq P σ ρ * (r - ρ) with hG
  have hlim : Tendsto G (𝓝[>] 0) (𝓝 (P.c P.qstar * (r - 0))) :=
    (tendsto_liq hS hσ).mul (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds))
  have hlt : A * κ * (1 + r) < P.c P.qstar * (r - 0) := by
    rw [satThreshold_eq hr hκ, lt_div_iff₀ (by positivity)] at hAL
    linarith
  obtain ⟨ε, hεG, hε⟩ := ((hlim.eventually (lt_mem_nhds hlt)).and (Ioo_mem_nhdsGT hr)).exists
  have hcont : ContinuousOn G (Set.Icc ε r) := fun x hx =>
    (((liq_continuousAt hS hσ (hε.1.trans_le hx.1)).mul
      (continuousAt_const.sub continuousAt_id))).continuousWithinAt
  have hGr : G r = 0 := by simp [hG]
  have hmem : A * κ * (1 + r) ∈ Set.Icc (G r) (G ε) := by
    rw [hGr]; exact ⟨by positivity, hεG.le⟩
  obtain ⟨ρ, hρ, hGρ⟩ := intermediate_value_Icc' hε.2.le hcont hmem
  have hρ0 : 0 < ρ := hε.1.trans_le hρ.1
  have hρr : ρ < r := by
    rcases hρ.2.lt_or_eq with h | h
    · exact h
    · rw [h, hGr] at hGρ
      have : 0 < A * κ * (1 + r) := by positivity
      linarith
  have hrρ : 0 < r - ρ := by linarith
  refine ⟨κ * (1 + ρ) / (r - ρ), ?_, ?_⟩
  · unfold pstar
    rw [div_lt_div_iff₀ hr hrρ]
    nlinarith [mul_pos hκ hρ0, mul_pos (mul_pos hκ hρ0) hr]
  · have hpk : κ * (1 + ρ) / (r - ρ) + κ = κ * (1 + r) / (r - ρ) := by
      field_simp; ring
    have hc : liqCost r κ (κ * (1 + ρ) / (r - ρ)) = ρ := by
      rw [liqCost, hpk]
      field_simp
      ring
    rw [demand, hc, hpk]
    simp only [hG] at hGρ
    field_simp
    linarith

/-- Nosal and Rocheteau (2011), (11.7) p. 289 ("there is a unique `p ≥ p*` that solves (11.7)"):
for `A > 0` there is exactly one price `p > −κ` that clears the asset market. -/
theorem existsUnique_marketClears (hS : P.Smooth) {σ r κ A : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hκ : 0 < κ) (hA : 0 < A) : ∃! p, -κ < p ∧ MarketClears P σ r κ A p := by
  have hp0 := pstar_pos hκ hr
  have hex : ∃ p, -κ < p ∧ MarketClears P σ r κ A p := by
    rcases le_or_gt (satThreshold P r κ) A with h | h
    · exact ⟨pstar κ r, by linarith, (marketClears_iff hS hσ hr hκ (by linarith)).mpr
        (Or.inl ⟨rfl, h⟩)⟩
    · obtain ⟨p, hp, hd⟩ := exists_demand_eq hS hσ hr hκ hA h
      exact ⟨p, by linarith, (marketClears_iff hS hσ hr hκ (by linarith)).mpr
        (Or.inr ⟨hp, hd.symm⟩)⟩
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, hp, fun p' hp' => ?_⟩
  have h1 := (marketClears_iff hS hσ hr hκ hp.1).mp hp.2
  have h2 := (marketClears_iff hS hσ hr hκ hp'.1).mp hp'.2
  rcases h1 with ⟨e1, l1⟩ | ⟨g1, d1⟩ <;> rcases h2 with ⟨e2, l2⟩ | ⟨g2, d2⟩
  · rw [e1, e2]
  · have := demand_lt hS hσ hr hκ g2
    rw [← d2] at this
    exact absurd l1 (not_le.mpr this)
  · have := demand_lt hS hσ hr hκ g1
    rw [← d1] at this
    exact absurd l2 (not_le.mpr this)
  · exact (demand_strictAntiOn hS hσ hr hκ).injOn g2 g1 (d2.symm.trans d1)

/-- Nosal and Rocheteau (2011), p. 289 (Fig. 11.2): the market-clearing price `p_e` (`0` when it
does not exist, which never happens for `A, σ, r, κ > 0` by `existsUnique_marketClears`). -/
noncomputable def pe (P : DMPrefs) (σ r κ A : ℝ) : ℝ := by
  classical exact if h : ∃ p, -κ < p ∧ MarketClears P σ r κ A p then h.choose else 0

/-- Nosal and Rocheteau (2011), (11.7) p. 289: `p_e` clears the market. -/
theorem pe_spec (hS : P.Smooth) {σ r κ A : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hA : 0 < A) : -κ < pe P σ r κ A ∧ MarketClears P σ r κ A (pe P σ r κ A) := by
  have h := (existsUnique_marketClears hS hσ hr hκ hA).exists
  unfold pe
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- Nosal and Rocheteau (2011), (11.7) p. 289: a price `p > −κ` equals `p_e` iff it clears the
market. -/
theorem pe_eq_iff (hS : P.Smooth) {σ r κ A p : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hA : 0 < A) (hpk : -κ < p) : pe P σ r κ A = p ↔ MarketClears P σ r κ A p := by
  constructor
  · rintro rfl; exact (pe_spec hS hσ hr hκ hA).2
  · intro h
    exact (existsUnique_marketClears hS hσ hr hκ hA).unique (pe_spec hS hσ hr hκ hA) ⟨hpk, h⟩

/-- Nosal and Rocheteau (2011), p. 289: `p_e` either equals `p*` with `A ≥ c(q*)/(p* + κ)`, or
exceeds `p*` with `A = a(p_e)`. -/
theorem pe_cases (hS : P.Smooth) {σ r κ A : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hA : 0 < A) :
    (pe P σ r κ A = pstar κ r ∧ satThreshold P r κ ≤ A) ∨
      (pstar κ r < pe P σ r κ A ∧ A = demand P σ r κ (pe P σ r κ A)) :=
  (marketClears_iff hS hσ hr hκ (pe_spec hS hσ hr hκ hA).1).mp (pe_spec hS hσ hr hκ hA).2

/-- Nosal and Rocheteau (2011), p. 289 ("in any equilibrium, `p ≥ p*`"): `p_e ≥ p*`. -/
theorem pstar_le_pe (hS : P.Smooth) {σ r κ A : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hA : 0 < A) : pstar κ r ≤ pe P σ r κ A := by
  rcases pe_cases hS hσ hr hκ hA with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · exact h.le

/-- Nosal and Rocheteau (2011), p. 289 ("if `A ≥ c(q*)/(κ + p*)` ... `p = p*`"): the asset is
priced at its fundamental value iff `A ≥ c(q*)/(p* + κ)`. -/
theorem pe_eq_pstar_iff (hS : P.Smooth) {σ r κ A : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hA : 0 < A) : pe P σ r κ A = pstar κ r ↔ satThreshold P r κ ≤ A := by
  constructor
  · intro h
    rcases pe_cases hS hσ hr hκ hA with ⟨_, l⟩ | ⟨g, _⟩
    · exact l
    · rw [h] at g; exact absurd g (lt_irrefl _)
  · intro h
    rcases pe_cases hS hσ hr hκ hA with ⟨e, _⟩ | ⟨g, d⟩
    · exact e
    · have := demand_lt hS hσ hr hκ g
      rw [← d] at this
      exact absurd h (not_le.mpr this)

/-- Nosal and Rocheteau (2011), p. 289 ("if `A < c(q*)/(κ + p*)` ... `p` is above its fundamental
value"): `p_e > p*` iff `A < c(q*)/(p* + κ)`, and then `a(p_e) = A`. -/
theorem pstar_lt_pe_iff (hS : P.Smooth) {σ r κ A : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hA : 0 < A) : pstar κ r < pe P σ r κ A ↔ A < satThreshold P r κ := by
  rw [lt_iff_le_and_ne, ← not_le, ← pe_eq_pstar_iff hS hσ hr hκ hA]
  exact ⟨fun h => fun e => h.2 e.symm, fun h => ⟨pstar_le_pe hS hσ hr hκ hA, fun e => h e.symm⟩⟩

/-- Nosal and Rocheteau (2011), p. 289: when `A < c(q*)/(p* + κ)`, `a(p_e) = A`. -/
theorem demand_pe (hS : P.Smooth) {σ r κ A : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hA : 0 < A) (hAL : A < satThreshold P r κ) : demand P σ r κ (pe P σ r κ A) = A := by
  rcases pe_cases hS hσ hr hκ hA with ⟨_, l⟩ | ⟨_, d⟩
  · exact absurd l (not_le.mpr hAL)
  · exact d.symm

/-! ### The pricing formula (11.8) -/

/-- Nosal and Rocheteau (2011), (11.8) p. 290: the equilibrium DM quantity
`q = q(A(p_e + κ))`, with `c(q) = min(c(q*), A(p_e + κ))`. -/
noncomputable def qe (P : DMPrefs) (σ r κ A : ℝ) : ℝ := tq P (A * (pe P σ r κ A + κ))

/-- Nosal and Rocheteau (2011), (11.8) p. 290: `c(q) = min(c(q*), A(p + κ))`. -/
theorem c_qe (hS : P.Smooth) {σ r κ A : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hA : 0 < A) : P.c (qe P σ r κ A) = min (P.c P.qstar) (A * (pe P σ r κ A + κ)) :=
  c_tq_eq_min (mul_nonneg hA.le (add_pos_of_pstar_le hκ hr (pstar_le_pe hS hσ hr hκ hA)).le)

/-- Nosal and Rocheteau (2011), (11.8) p. 290: when `A < c(q*)/(p* + κ)` the equilibrium
quantity is `q(ρ)` at the cost of liquidity `ρ = r(p_e − p*)/(p_e + κ)`, and `q < q*`. -/
theorem qe_eq_qD (hS : P.Smooth) {σ r κ A : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hA : 0 < A) (hAL : A < satThreshold P r κ) :
    qe P σ r κ A = qD P σ (liqCost r κ (pe P σ r κ A)) := by
  have hp := (pstar_lt_pe_iff hS hσ hr hκ hA).mpr hAL
  have hpk := add_pos_of_pstar_le hκ hr hp.le
  have hρ := (liqCost_pos_iff hr hpk).mpr hp
  have hd := demand_pe hS hσ hr hκ hA hAL
  have hΩ : A * (pe P σ r κ A + κ) = liq P σ (liqCost r κ (pe P σ r κ A)) := by
    rw [demand, div_eq_iff hpk.ne'] at hd
    exact hd.symm
  rw [qe, hΩ, tq_of_lt (liq_mem hS hσ hρ).2, liq, P.cinv_c (qD_mem hS hσ hρ).1.1.le]

/-- Nosal and Rocheteau (2011), p. 289: the equilibrium quantity is `q*` iff
`A ≥ c(q*)/(p* + κ)`, and below `q*` otherwise. -/
theorem qe_lt_qstar_iff (hS : P.Smooth) {σ r κ A : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hA : 0 < A) : qe P σ r κ A < P.qstar ↔ A < satThreshold P r κ := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have he := (pe_eq_pstar_iff hS hσ hr hκ hA).mpr hle
    have hpk := add_pos_of_pstar_le hκ hr le_rfl
    have : qe P σ r κ A = P.qstar := by
      rw [qe, he]
      exact tq_eq_qstar_of_le hr hκ hle
    exact lt_irrefl _ (this ▸ h)
  · intro h
    have hp := (pstar_lt_pe_iff hS hσ hr hκ hA).mpr h
    have hpk := add_pos_of_pstar_le hκ hr hp.le
    rw [qe_eq_qD hS hσ hr hκ hA h]
    exact (qD_mem hS hσ ((liqCost_pos_iff hr hpk).mpr hp)).1.2

/-- Nosal and Rocheteau (2011), (11.8) p. 290: the equilibrium price is the fundamental value
plus the liquidity value, `p = p* + σ(u'(q)/c'(q) − 1)(p + κ)/r` with
`c(q) = min(c(q*), A(p + κ))`. -/
theorem pe_eq_118 (hS : P.Smooth) {σ r κ A : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hA : 0 < A) :
    pe P σ r κ A = pstar κ r +
      σ * (ratio P (qe P σ r κ A) - 1) * (pe P σ r κ A + κ) / r := by
  rcases le_or_gt (satThreshold P r κ) A with h | h
  · have he := (pe_eq_pstar_iff hS hσ hr hκ hA).mpr h
    have hq : qe P σ r κ A = P.qstar := by rw [qe, he]; exact tq_eq_qstar_of_le hr hκ h
    rw [hq, ratio_qstar hS, he]
    ring
  · have hp := (pstar_lt_pe_iff hS hσ hr hκ hA).mpr h
    have hpk := add_pos_of_pstar_le hκ hr hp.le
    have hρ := (liqCost_pos_iff hr hpk).mpr hp
    rw [qe_eq_qD hS hσ hr hκ hA h, ratio_qD hS hσ hρ]
    unfold liqCost pstar
    field_simp
    ring

/-- Nosal and Rocheteau (2011), (11.8) p. 290 ("the second term is the liquidity value of the
asset"): the liquidity premium `p_e − p*` is positive iff `A < c(q*)/(p* + κ)`. -/
theorem liquidityPremium_pos_iff (hS : P.Smooth) {σ r κ A : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hκ : 0 < κ) (hA : 0 < A) : 0 < pe P σ r κ A - pstar κ r ↔ A < satThreshold P r κ := by
  rw [sub_pos]; exact pstar_lt_pe_iff hS hσ hr hκ hA

/-! ### Comparative statics (11.8): T11.3 -/

/-- Nosal and Rocheteau (2011), p. 290 ("as the trading friction `σ` is reduced, the asset price
increases, `∂p/∂σ > 0`"): for `A < c(q*)/(p* + κ)` (i.e. `q < q*`) the equilibrium price is
strictly increasing in `σ > 0`. -/
theorem pe_strictMonoOn_sigma (hS : P.Smooth) {r κ A : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hA : 0 < A) (hAL : A < satThreshold P r κ) :
    StrictMonoOn (fun σ => pe P σ r κ A) (Set.Ioi 0) := by
  intro σ₁ (h₁ : 0 < σ₁) σ₂ (h₂ : 0 < σ₂) hσ
  simp only
  set p₁ := pe P σ₁ r κ A
  set p₂ := pe P σ₂ r κ A
  have hp₁ : pstar κ r < p₁ := (pstar_lt_pe_iff hS h₁ hr hκ hA).mpr hAL
  have hp₂ : pstar κ r < p₂ := (pstar_lt_pe_iff hS h₂ hr hκ hA).mpr hAL
  have d₁ := demand_pe hS h₁ hr hκ hA hAL
  have d₂ := demand_pe hS h₂ hr hκ hA hAL
  by_contra hle
  push Not at hle
  have hpk₁ := add_pos_of_pstar_le hκ hr hp₁.le
  have hρ₁ := (liqCost_pos_iff hr hpk₁).mpr hp₁
  have a1 : demand P σ₂ r κ p₁ ≤ demand P σ₂ r κ p₂ :=
    (demand_strictAntiOn hS h₂ hr hκ).antitoneOn hp₂ hp₁ hle
  have a2 : demand P σ₁ r κ p₁ < demand P σ₂ r κ p₁ :=
    div_lt_div_of_pos_right (liq_strictMonoOn_sigma hS hρ₁ h₁ h₂ hσ) hpk₁
  linarith

/-- Nosal and Rocheteau (2011), p. 290 ("as agents become more impatient, the asset price falls,
`∂p/∂r < 0`"): for `0 < r₁ < r₂` and `A < c(q*)/(p* + κ)` at `r₁` (so also at `r₂`), the
equilibrium price at `r₂` is strictly lower. -/
theorem pe_strictAntiOn_r (hS : P.Smooth) {σ κ A r₁ r₂ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hA : 0 < A) (hr : 0 < r₁) (hrr : r₁ < r₂) (hAL : A < satThreshold P r₁ κ) :
    pe P σ r₂ κ A < pe P σ r₁ κ A := by
  have hr₂ : 0 < r₂ := hr.trans hrr
  have hAL₂ : A < satThreshold P r₂ κ := hAL.trans (satThreshold_lt hr hκ hrr)
  set p₁ := pe P σ r₁ κ A
  set p₂ := pe P σ r₂ κ A
  have hp₁ : pstar κ r₁ < p₁ := (pstar_lt_pe_iff hS hσ hr hκ hA).mpr hAL
  have hp₂ : pstar κ r₂ < p₂ := (pstar_lt_pe_iff hS hσ hr₂ hκ hA).mpr hAL₂
  have hps : pstar κ r₂ < pstar κ r₁ := div_lt_div_of_pos_left hκ hr hrr
  have d₁ := demand_pe hS hσ hr hκ hA hAL
  have d₂ := demand_pe hS hσ hr₂ hκ hA hAL₂
  by_contra hle
  push Not at hle
  have hpk₁ := add_pos_of_pstar_le hκ hr hp₁.le
  have hρ₁ := (liqCost_pos_iff hr hpk₁).mpr hp₁
  have hp0 : 0 < p₁ := (pstar_pos hκ hr).trans hp₁
  have hρ : liqCost r₁ κ p₁ < liqCost r₂ κ p₁ := by
    unfold liqCost
    exact div_lt_div_of_pos_right (by nlinarith) hpk₁
  have a1 : demand P σ r₂ κ p₂ ≤ demand P σ r₂ κ p₁ :=
    (demand_strictAntiOn hS hσ hr₂ hκ).antitoneOn (hps.trans hp₁) hp₂ hle
  have a2 : demand P σ r₂ κ p₁ < demand P σ r₁ κ p₁ :=
    div_lt_div_of_pos_right (liq_strictAntiOn hS hσ hρ₁ (hρ₁.trans hρ) hρ) hpk₁
  linarith

/-- Nosal and Rocheteau (2011), p. 290: in the satiated region (`q = q*`) the price `p* = κ/r`
does not depend on `σ`, so the book's hypothesis `q < q*` for `∂p/∂σ > 0` is needed. -/
theorem pe_sigma_eq_of_le (hS : P.Smooth) {σ₁ σ₂ r κ A : ℝ} (h₁ : 0 < σ₁) (h₂ : 0 < σ₂)
    (hr : 0 < r) (hκ : 0 < κ) (hA : 0 < A) (hAL : satThreshold P r κ ≤ A) :
    pe P σ₁ r κ A = pe P σ₂ r κ A := by
  rw [(pe_eq_pstar_iff hS h₁ hr hκ hA).mpr hAL, (pe_eq_pstar_iff hS h₂ hr hκ hA).mpr hAL]

/-- Nosal and Rocheteau (2011), p. 290: in the satiated region `p = κ/r` and
`∂p/∂r = −κ/r² < 0`. -/
theorem hasDerivAt_pstar {κ r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => pstar κ r) (-(κ / r ^ 2)) r := by
  unfold pstar
  have := (hasDerivAt_inv hr).const_mul κ
  convert this using 1
  · ext x; simp [div_eq_mul_inv]
  · field_simp

/-! ### The limit `κ → 0`: fiat money (4.14) -/

/-- Nosal and Rocheteau (2011), p. 291 ("as `κ` tends to zero ... `p* → 0`"): `p* = κ/r → 0`. -/
theorem tendsto_pstar_kappa {r : ℝ} : Tendsto (fun κ => pstar κ r) (𝓝[>] 0) (𝓝 0) := by
  have : Tendsto (fun κ : ℝ => κ / r) (𝓝 0) (𝓝 (0 / r)) := tendsto_id.div_const r
  rw [zero_div] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- Nosal and Rocheteau (2011), p. 291: for `0 < κ < r c(q*)/(A(1 + r))` the supply is below the
satiation threshold, `A < c(q*)/(p* + κ)`. -/
theorem lt_satThreshold_of_kappa {r κ A : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hA : 0 < A)
    (h : κ < r * P.c P.qstar / (A * (1 + r))) : A < satThreshold P r κ := by
  rw [satThreshold_eq hr hκ, lt_div_iff₀ (by positivity)]
  rw [lt_div_iff₀ (by positivity)] at h
  linarith

/-- Nosal and Rocheteau (2011), p. 291: when `A < c(q*)/(p* + κ)` the equilibrium cost of
liquidity `ρ = r(p_e − p*)/(p_e + κ)` lies in `(0, r)` and satisfies
`c(q(ρ))(r − ρ) = Aκ(1 + r)`. -/
theorem liqCost_pe_spec (hS : P.Smooth) {σ r κ A : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ)
    (hA : 0 < A) (hAL : A < satThreshold P r κ) :
    0 < liqCost r κ (pe P σ r κ A) ∧ liqCost r κ (pe P σ r κ A) < r ∧
      liq P σ (liqCost r κ (pe P σ r κ A)) * (r - liqCost r κ (pe P σ r κ A)) =
        A * κ * (1 + r) := by
  have hp := (pstar_lt_pe_iff hS hσ hr hκ hA).mpr hAL
  have hpk := add_pos_of_pstar_le hκ hr hp.le
  have hd := demand_pe hS hσ hr hκ hA hAL
  have hsub : r - liqCost r κ (pe P σ r κ A) = κ * (1 + r) / (pe P σ r κ A + κ) := by
    rw [liqCost_eq_sub hpk.ne']; ring
  refine ⟨(liqCost_pos_iff hr hpk).mpr hp, ?_, ?_⟩
  · have : 0 < κ * (1 + r) / (pe P σ r κ A + κ) := by positivity
    linarith
  · rw [demand, div_eq_iff hpk.ne'] at hd
    rw [hsub, hd]
    field_simp

/-- Nosal and Rocheteau (2011), p. 291: as `κ → 0⁺` the equilibrium cost of liquidity tends to
`r` (the asset becomes like fiat money, whose cost of holding is `r` when `φ_{t+1} = φ_t`). -/
theorem tendsto_liqCost_kappa (hS : P.Smooth) {σ r A : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hA : 0 < A) :
    Tendsto (fun κ => liqCost r κ (pe P σ r κ A)) (𝓝[>] 0) (𝓝 r) := by
  have hl := (liq_mem hS hσ hr).1
  have hκ0 : 0 < r * P.c P.qstar / (A * (1 + r)) := by
    have := zbar_pos P; positivity
  have hev : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ∈ Set.Ioo 0 (r * P.c P.qstar / (A * (1 + r))) :=
    Ioo_mem_nhdsGT hκ0
  have hlow : Tendsto (fun κ => r - A * κ * (1 + r) / liq P σ r) (𝓝[>] 0) (𝓝 r) := by
    have : Tendsto (fun κ : ℝ => r - A * κ * (1 + r) / liq P σ r) (𝓝 0)
        (𝓝 (r - A * 0 * (1 + r) / liq P σ r)) := by
      refine tendsto_const_nhds.sub ?_
      exact ((tendsto_const_nhds.mul tendsto_id).mul tendsto_const_nhds).div_const _
    rw [mul_zero, zero_mul, zero_div, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with κ hκ
    have hAL := lt_satThreshold_of_kappa hr hκ.1 hA hκ.2
    obtain ⟨h0, h1, h2⟩ := liqCost_pe_spec hS hσ hr hκ.1 hA hAL
    have hmono : liq P σ r < liq P σ (liqCost r κ (pe P σ r κ A)) :=
      liq_strictAntiOn hS hσ h0 hr h1
    rw [sub_le_comm, le_div_iff₀ hl, ← h2]
    nlinarith
  · filter_upwards [hev] with κ hκ
    exact (liqCost_pe_spec hS hσ hr hκ.1 hA (lt_satThreshold_of_kappa hr hκ.1 hA hκ.2)).2.1.le

/-- Nosal and Rocheteau (2011), p. 291 ("as the value of the dividend approaches zero, the price
of the asset approaches the value of fiat money ... (4.14), when `φ_{t+1} = φ_t`"): as `κ → 0⁺`
the equilibrium quantity tends to the Ch 4 steady state `q^ss`, the solution of
`−r + σ(u'(q)/c'(q) − 1) = 0`. -/
theorem tendsto_qe_kappa (hS : P.Smooth) {σ r A : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hA : 0 < A) :
    Tendsto (fun κ => qe P σ r κ A) (𝓝[>] 0) (𝓝 (qss P σ r)) := by
  have hκ0 : 0 < r * P.c P.qstar / (A * (1 + r)) := by
    have := zbar_pos P; positivity
  have h := ((qD_continuousAt hS hσ hr).tendsto).comp (tendsto_liqCost_kappa hS hσ hr hA)
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hκ0] with κ hκ
  exact (qe_eq_qD hS hσ hr hκ.1 hA (lt_satThreshold_of_kappa hr hκ.1 hA hκ.2)).symm

/-- Nosal and Rocheteau (2011), p. 291 (the limit of (4.14)): `q^ss` solves
`−r + σ(u'(q)/c'(q) − 1) = 0`. -/
theorem qss_foc (hS : P.Smooth) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    -r + σ * (ratio P (qss P σ r) - 1) = 0 := by
  rw [qss, ratio_qD hS hσ hr]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 291: as `κ → 0⁺` the asset price tends to `c(q^ss)/A`, the
value of a unit of a fiat money stock `A` in the Ch 4 steady state. -/
theorem tendsto_pe_kappa (hS : P.Smooth) {σ r A : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hA : 0 < A) :
    Tendsto (fun κ => pe P σ r κ A) (𝓝[>] 0) (𝓝 (P.c (qss P σ r) / A)) := by
  have hκ0 : 0 < r * P.c P.qstar / (A * (1 + r)) := by
    have := zbar_pos P; positivity
  have h1 := ((liq_continuousAt hS hσ hr).tendsto).comp (tendsto_liqCost_kappa hS hσ hr hA)
  have h2 : Tendsto (fun κ : ℝ => κ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (h1.div_const A).sub h2
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hκ0] with κ hκ
  have hAL := lt_satThreshold_of_kappa hr hκ.1 hA hκ.2
  have hp := (pstar_lt_pe_iff hS hσ hr hκ.1 hA).mpr hAL
  have hpk := add_pos_of_pstar_le hκ.1 hr hp.le
  have hd := demand_pe hS hσ hr hκ.1 hA hAL
  rw [demand, div_eq_iff hpk.ne'] at hd
  simp only [Function.comp_apply]
  rw [hd]
  field_simp
  ring

/-! ### Instance `u = 2√q`, `c = q` -/

/-- Nosal and Rocheteau (2011), p. 289 with `u = 2√q`, `c = q` (`q* = 1`), `r = κ = 1`: the
satiation threshold is `c(q*)/(p* + κ) = 1/2`. -/
theorem sqrt_satThreshold : satThreshold sqrtLinear 1 1 = 1 / 2 := by
  have hc : sqrtLinear.c sqrtLinear.qstar = 1 := sqrtLinear_qstar
  rw [satThreshold, hc, pstar]
  norm_num

/-- Nosal and Rocheteau (2011), (11.6)–(11.7) with `u = 2√q`, `c = q`, `σ = r = κ = 1` and
`A = 3/16`: the market-clearing price is `p = 2`, above `p* = 1` (liquidity premium `1`). -/
theorem sqrt_pe : pe sqrtLinear 1 1 1 (3 / 16) = 2 ∧ pstar 1 1 = 1 := by
  have hρ : liqCost 1 1 2 = 1 / 3 := by norm_num [liqCost]
  have hq : qD sqrtLinear 1 (1 / 3) = 9 / 16 := by
    rw [sqrtLinear_qD one_pos (by norm_num)]; norm_num
  refine ⟨(pe_eq_iff sqrtLinear_smooth one_pos one_pos one_pos (by norm_num)
    (by norm_num)).mpr ((marketClears_iff sqrtLinear_smooth one_pos one_pos one_pos
    (by norm_num)).mpr (Or.inr ⟨by norm_num [pstar], ?_⟩)), by norm_num [pstar]⟩
  rw [demand, hρ, liq, hq]
  change (3 : ℝ) / 16 = 9 / 16 / (2 + 1)
  norm_num

/-- Nosal and Rocheteau (2011), p. 289 with `u = 2√q`, `c = q`, `σ = r = κ = 1` and `A = 1 ≥ 1/2`:
the asset is priced at its fundamental value `p = p* = 1`. -/
theorem sqrt_pe_satiated : pe sqrtLinear 1 1 1 1 = 1 := by
  have h := (pe_eq_pstar_iff sqrtLinear_smooth one_pos one_pos one_pos one_pos).mpr
    (by rw [sqrt_satThreshold]; norm_num)
  rw [h, pstar]; norm_num

end NosalRocheteau.AssetPrices.LucasTree
