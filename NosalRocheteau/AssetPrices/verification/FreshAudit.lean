import NRMoneyInEquilibrium.PortfolioLink
import NRMoneyInEquilibrium.SteadyState
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue
import NRMoneyInEquilibrium.MoneyDemand
import NREnvironment.Examples
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import NRMoneyInEquilibrium.Proportional
import NRMoneyInEquilibrium.PhaseLine
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Risk and liquidity

Nosal and Rocheteau (2011), Chapter 11 "Liquidity, Monetary Policy, and Asset Prices",
Section 11.3 "Risk and Liquidity", pp. 295–300, eqs. (11.17)–(11.25), and the appendix
"Derivation of (11.23)", pp. 314–315, eqs. (11.52)–(11.54).

A Lucas tree in fixed supply `A` pays a dividend `κ_H` with probability `π_H` and `κ_L < κ_H`
with probability `π_L = 1 − π_H`, revealed before the DM opens (`RiskEnv`); buyers make
take-it-or-leave-it offers and hold money `z` and the tree `a`. Write `q_s = q(a(p + κ_s) + z)`
for the core take-it-or-leave-it quantity (`tq`), `M(q) = u'(q)/c'(q)` (the core `ratio`) and
`κ̄ = π_H κ_H + π_L κ_L`, `p* = κ̄/r`.

* (11.17) and the CM problem: with linear `W^b`, `V^b(a, z) = σ E[u(q_s) − c(q_s)] + a(p + κ̄) +
  z + E W^b(0, 0, κ)` (`Vb_eq_1117`), and the CM choice is `β` times the portfolio objective
  `−iz − ar(p − p*) + σ E S(a(p + κ_s) + z)` plus a constant (`cm_objective_eq`, `obj`).
* (11.18)–(11.19) are necessary and sufficient (`isOpt_iff_foc`): the surplus `S` has derivative
  `M(q(y)) − 1` at every `y > 0` (`hasDerivAt_tS_pos`), the objective is concave
  (`tS_le_add_mul`), and Kuhn–Tucker conditions characterise the optimum.
* (11.20): in equilibrium the asset is held, (11.19) binds (`price_eq_1120`).
* (11.21): `A(p* + κ_L) ≥ c(q*)` is sufficient for an equilibrium at `p = p*` with
  `q_H = q_L = q*` (`isOpt_of_1121`); efficiency forces `p = p*` and, for `i > 0`, `z = 0`
  (`efficient_price_eq`); so for `i > 0` (11.21) is also necessary (`necessary_1121`), but not
  for `i = 0` (`not_necessary_1121_at_zero`). If (11.21) fails and `i > 0`, `q_L < q*` and
  `p > p*` (`premium_of_not_1121`).
* p. 298: every monetary equilibrium has `i ≤ r(p − p*)/(p + κ_L) < r` (`monetary_rate_bound`),
  i.e. deflation `γ < 1`.
* (11.22)–(11.23), appendix (11.52)–(11.54): the covariance `ρ` (`rho`) equals
  `π_H(κ_H − κ̄)(M(q_H) − M(q_L)) = π_Hπ_L(κ_H − κ_L)(M(q_H) − M(q_L))` (`rho_eq`), the bracket
  of (11.54) (`rho_eq_bracket`); (11.53) (`eq_1153`), (11.54) (`eq_1154`); given (11.19), the
  price formula (11.23) holds iff (11.18) binds (`price_1123_iff`). `ρ < 0` iff `q_L < q_H`
  (`rho_neg_iff`); `q_L < q_H` when `a(p + κ_L) + z < c(q*)` (`tq_lt`).
* (11.24) as an identity (`return_eq_1124`), and (11.25): `R_a > γ⁻¹` iff `ρ < 0`
  (`return_gt_iff`); in every monetary equilibrium with `i > 0`, `ρ < 0`, (11.23) holds, and
  `R_a > γ⁻¹` (`monetary_eq_return_gt`); a riskless asset with dividend `κ̄` is dearer
  (`riskless_price_gt`).
* p. 300, as `i → 0`: `q_H, q_L → q*`, `ρ → 0`, `p → p*`, `R_a → 1 + r = β⁻¹`
  (`tendsto_of_foc`, `tendsto_eq_of_monetary`).
* Instance: `u = 2√q`, `c = q`, `r = 1`, `σ = 1/3`, `π_H = 1/2`, `κ_H = 7/36`, `κ_L = 0`,
  `A = 1`, `i = 1/4`: a monetary equilibrium with `p = 49/324`, `z = 8/81`, `q_L = 1/4`,
  `q_H = 4/9`, `ρ = −7/288` (`instance_isOpt`, `instance_rho`, `instance_return_gt`).

Implicit hypotheses made explicit: `(11.23)` uses (11.18) at equality (a monetary equilibrium);
the bound `i < r` uses `κ_L ≥ 0`; the sign of `ρ` uses `q_L, q_H ∈ (0, q*]`.
The p. 315 misprint "`z ∈ [θc(q*) + (1−θ)u(q*) − z, +∞)`" belongs to the concavity appendix of
§11.5 (problem (11.40)), not to the derivation of (11.23) formalised here.
-/

namespace NosalRocheteau.AssetPrices.RiskLiquidity

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand

/-- Nosal and Rocheteau (2011), §11.3, pp. 295–296: the environment with a risky dividend:
discount rate `r > 0`, matching probability `σ > 0`, probability `π_H ∈ (0, 1)` of the high
dividend `κ_H`, and the low dividend `0 ≤ κ_L < κ_H`. -/
structure RiskEnv where
  r : ℝ
  σ : ℝ
  πH : ℝ
  κH : ℝ
  κL : ℝ
  r_pos : 0 < r
  σ_pos : 0 < σ
  πH_pos : 0 < πH
  πH_lt_one : πH < 1
  κL_nonneg : 0 ≤ κL
  κL_lt_κH : κL < κH

namespace RiskEnv

variable (E : RiskEnv)

/-- Nosal and Rocheteau (2011), p. 296: the probability `π_L = 1 − π_H` of the low dividend. -/
def πL : ℝ := 1 - E.πH

/-- Nosal and Rocheteau (2011), p. 296: the expected dividend `κ̄ = π_H κ_H + π_L κ_L`. -/
def κbar : ℝ := E.πH * E.κH + E.πL * E.κL

/-- Nosal and Rocheteau (2011), p. 297: the fundamental value `p* = κ̄/r`. -/
noncomputable def pstar : ℝ := E.κbar / E.r

/-- Nosal and Rocheteau (2011), p. 296: `π_L > 0`. -/
theorem πL_pos : 0 < E.πL := by unfold πL; linarith [E.πH_lt_one]

/-- Nosal and Rocheteau (2011), p. 296: `κ_H − κ̄ = π_L(κ_H − κ_L)`. -/
theorem κH_sub_κbar : E.κH - E.κbar = E.πL * (E.κH - E.κL) := by
  unfold κbar πL; ring

/-- Nosal and Rocheteau (2011), p. 296: `κ_L − κ̄ = −π_H(κ_H − κ_L)`. -/
theorem κL_sub_κbar : E.κL - E.κbar = -(E.πH * (E.κH - E.κL)) := by
  unfold κbar πL; ring

/-- Nosal and Rocheteau (2011), p. 299: the deviations of the dividend from its mean average to
zero, `π_H(κ_H − κ̄) + π_L(κ_L − κ̄) = 0`. -/
theorem sum_dev_eq_zero : E.πH * (E.κH - E.κbar) + E.πL * (E.κL - E.κbar) = 0 := by
  unfold κbar πL; ring

/-- Nosal and Rocheteau (2011), p. 296: `κ_L < κ̄ < κ_H`. -/
theorem κL_lt_κbar : E.κL < E.κbar := by
  have := E.κL_sub_κbar
  nlinarith [E.πH_pos, E.κL_lt_κH]

/-- Nosal and Rocheteau (2011), p. 296: `κ̄ < κ_H`. -/
theorem κbar_lt_κH : E.κbar < E.κH := by
  have := E.κH_sub_κbar
  nlinarith [E.πL_pos, E.κL_lt_κH]

/-- Nosal and Rocheteau (2011), p. 296: `κ̄ > 0`. -/
theorem κbar_pos : 0 < E.κbar := lt_of_le_of_lt E.κL_nonneg E.κL_lt_κbar

/-- Nosal and Rocheteau (2011), p. 297: `p* > 0`. -/
theorem pstar_pos : 0 < E.pstar := div_pos E.κbar_pos E.r_pos

/-- Nosal and Rocheteau (2011), p. 297: `r p* = κ̄`. -/
theorem r_mul_pstar : E.r * E.pstar = E.κbar := by
  have := E.r_pos.ne'
  unfold pstar; field_simp

/-- Nosal and Rocheteau (2011), p. 297: `r(p − p*) = rp − κ̄`. -/
theorem r_mul_sub_pstar (p : ℝ) : E.r * (p - E.pstar) = E.r * p - E.κbar := by
  rw [mul_sub, E.r_mul_pstar]

end RiskEnv

variable (E : RiskEnv) (P : DMPrefs)

/-! ### The buyer's problem, (11.17)–(11.19) -/

/-- Nosal and Rocheteau (2011), (11.17) p. 297: with a linear CM value
`W^b(a, z, κ) = a(p + κ) + z + W^b(0, 0, κ)` and take-it-or-leave-it transfers that pay the
seller's cost, `d_{a,s}(p + κ_s) + d_{z,s} = c(q_s)`, the buyer's DM value is
`σ E[u(q_s) − c(q_s)] + a(p + κ̄) + z + E W^b(0, 0, κ)`. -/
theorem Vb_eq_1117 {W : ℝ → ℝ → ℝ → ℝ} {p a z qH qL daH dzH daL dzL : ℝ}
    (hW : ∀ a z κ, W a z κ = a * (p + κ) + z + W 0 0 κ)
    (hH : daH * (p + E.κH) + dzH = P.c qH) (hL : daL * (p + E.κL) + dzL = P.c qL) :
    E.σ * (E.πH * (P.u qH + W (a - daH) (z - dzH) E.κH) +
        E.πL * (P.u qL + W (a - daL) (z - dzL) E.κL)) +
      (1 - E.σ) * (E.πH * W a z E.κH + E.πL * W a z E.κL) =
    E.σ * (E.πH * (P.u qH - P.c qH) + E.πL * (P.u qL - P.c qL)) + a * (p + E.κbar) + z +
      E.πH * W 0 0 E.κH + E.πL * W 0 0 E.κL := by
  rw [hW (a - daH) (z - dzH) E.κH, hW (a - daL) (z - dzL) E.κL, hW a z E.κH, hW a z E.κL]
  unfold RiskEnv.κbar RiskEnv.πL
  linear_combination (-(E.σ * E.πH)) * hH + (-(E.σ * (1 - E.πH))) * hL

/-- Nosal and Rocheteau (2011), p. 297: the buyer's portfolio objective of the CM problem,
`−iz − ar(p − p*) + σ[π_H S(a(p + κ_H) + z) + π_L S(a(p + κ_L) + z)]`, with the
take-it-or-leave-it surplus `S = u(q) − c(q)` (`tS`). -/
noncomputable def obj (i p a z : ℝ) : ℝ :=
  -(i * z) - a * (E.r * (p - E.pstar)) +
    E.σ * (E.πH * tS P (a * (p + E.κH) + z) + E.πL * tS P (a * (p + E.κL) + z))

/-- Nosal and Rocheteau (2011), (11.9) and (11.17), pp. 291 and 297: substituting (11.17) into
the CM problem, `−pa − γz + βV^b(a, z) = β[−iz − ar(p − p*) + σ E S + C]` when
`β(1 + r) = 1` and `γ = β(1 + i)` (i.e. `i = (γ − β)/β`), for any constant `C`; so the CM
choice maximises `obj`. -/
theorem cm_objective_eq {β γ i p a z C : ℝ} (hβ : β * (1 + E.r) = 1) (hγ : γ = β * (1 + i)) :
    -(p * a) - γ * z + β * (E.σ * (E.πH * tS P (a * (p + E.κH) + z) +
      E.πL * tS P (a * (p + E.κL) + z)) + a * (p + E.κbar) + z + C) =
    β * (obj E P i p a z + C) := by
  unfold obj
  rw [E.r_mul_sub_pstar, hγ]
  linear_combination (p * a) * hβ

/-- Nosal and Rocheteau (2011), p. 297 (the problem `max_{a ≥ 0, z ≥ 0}`): `(a, z)` is an optimal
portfolio at nominal rate `i` and asset price `p`. -/
def IsOpt (i p a z : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ z ∧ ∀ a' z' : ℝ, 0 ≤ a' → 0 ≤ z' → obj E P i p a' z' ≤ obj E P i p a z

/-- Nosal and Rocheteau (2011), (11.18) p. 297: the left side of the first-order condition for
real balances, `−i + σ[π_H(M(q_H) − 1) + π_L(M(q_L) − 1)]`, `M = u'/c'`. -/
noncomputable def foc18 (i qH qL : ℝ) : ℝ :=
  -i + E.σ * (E.πH * (ratio P qH - 1) + E.πL * (ratio P qL - 1))

/-- Nosal and Rocheteau (2011), (11.19) p. 297: the left side of the first-order condition for the
asset, `−r(p − p*) + σ[π_H(p + κ_H)(M(q_H) − 1) + π_L(p + κ_L)(M(q_L) − 1)]`. -/
noncomputable def foc19 (p qH qL : ℝ) : ℝ :=
  -(E.r * (p - E.pstar)) +
    E.σ * (E.πH * ((p + E.κH) * (ratio P qH - 1)) + E.πL * ((p + E.κL) * (ratio P qL - 1)))

variable {E P}

/-- Nosal and Rocheteau (2011), p. 17: under `DMPrefs.Smooth`, `M(q*) = u'(q*)/c'(q*) = 1`. -/
theorem ratio_qstar (hS : P.Smooth) : ratio P P.qstar = 1 := by
  rw [ratio, hS.deriv_u_qstar, div_self (hS.deriv_c_pos P.qstar_pos).ne']

/-- Nosal and Rocheteau (2011), p. 298 ("`u'(q_H)/c'(q_H) − 1 ≥ 0`"): under `DMPrefs.Smooth`,
`M(q) ≥ 1` for `0 < q ≤ q*`. -/
theorem one_le_ratio (hS : P.Smooth) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ P.qstar) :
    1 ≤ ratio P q := by
  rcases hq.lt_or_eq with h | h
  · exact (one_lt_ratio hS hq0 h).le
  · rw [h, ratio_qstar hS]

/-- Nosal and Rocheteau (2011), (4.9) p. 64, used on p. 297: the take-it-or-leave-it quantity is
positive for positive liquid wealth. -/
theorem tq_pos {y : ℝ} (hy : 0 < y) : 0 < tq P y := by
  rw [tq_eq_min hy.le]
  exact lt_min P.qstar_pos (P.cinv_pos hy)

/-- Nosal and Rocheteau (2011), (4.9) p. 64: the take-it-or-leave-it quantity is nondecreasing in
liquid wealth. -/
theorem tq_mono {y y' : ℝ} (hy : 0 ≤ y) (hyy : y ≤ y') : tq P y ≤ tq P y' := by
  rw [tq_eq_min hy, tq_eq_min (hy.trans hyy)]
  exact min_le_min le_rfl (P.cinv_strictMonoOn.monotoneOn hy (hy.trans hyy) hyy)

/-- Nosal and Rocheteau (2011), p. 297 ("if `a(p + κ_L) + z < c(q*)`, then `q_L < q_H`"): if
`0 ≤ y < y'` and `y < c(q*)`, then `q(y) < q(y')`. -/
theorem tq_lt {y y' : ℝ} (hy : 0 ≤ y) (hyy : y < y') (hys : y < P.c P.qstar) :
    tq P y < tq P y' := by
  rw [tq_of_lt hys]
  by_cases h : P.c P.qstar ≤ y'
  · rw [tq_of_le h]
    exact (P.cinv_lt_iff hy P.qstar_pos.le).mpr hys
  · push Not at h
    rw [tq_of_lt h]
    exact P.cinv_strictMonoOn hy (hy.trans hyy.le) hyy

/-- Nosal and Rocheteau (2011), (4.9) p. 64: `q(y) = q*` iff `y ≥ c(q*)` (for `y ≥ 0`). -/
theorem tq_eq_qstar_iff {y : ℝ} (hy : 0 ≤ y) : tq P y = P.qstar ↔ P.c P.qstar ≤ y := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rw [tq_of_lt hlt] at h
    have := (P.cinv_lt_iff hy P.qstar_pos.le).mpr hlt
    linarith
  · exact tq_of_le

/-- Nosal and Rocheteau (2011), (4.14) p. 67 extended to all `y > 0`: under `DMPrefs.Smooth`, the
take-it-or-leave-it surplus `S` has derivative `M(q(y)) − 1` at every `y > 0` (`0` from
`c(q*)` on, including the kink, since `u'(q*) = c'(q*)`). -/
theorem hasDerivAt_tS_pos (hS : P.Smooth) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (tS P) (ratio P (tq P y) - 1) y := by
  have hz := zbar_pos P
  rcases lt_trichotomy y (P.c P.qstar) with h | h | h
  · rw [tq_of_lt h, ratio]
    exact hasDerivAt_tS hS hy h
  · rw [tq_of_le h.ge, ratio_qstar hS, sub_self]
    have hL : HasDerivWithinAt (tS P) 0 (Set.Iic (P.c P.qstar)) (P.c P.qstar) := by
      refine (hasDerivAt_g_zbar hS).hasDerivWithinAt.congr_of_eventuallyEq ?_
        (tS_eq_g hz.le le_rfl)
      filter_upwards [Ioc_mem_nhdsLE hz] with x hx
      exact tS_eq_g hx.1.le hx.2
    have hR : HasDerivWithinAt (tS P) 0 (Set.Ici (P.c P.qstar)) (P.c P.qstar) := by
      refine (hasDerivAt_const (P.c P.qstar) (P.surplus P.qstar)).hasDerivWithinAt.congr
        (fun x hx => tS_of_le hx) (tS_of_le le_rfl)
    have hU := hL.union hR
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hU
    rw [h]; exact hU
  · rw [tq_of_le h.le, ratio_qstar hS, sub_self]
    refine (hasDerivAt_const y (P.surplus P.qstar)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact tS_of_le (le_of_lt hx)

/-- Nosal and Rocheteau (2011), p. 297 ("first-order (necessary and sufficient) conditions"),
the concavity behind sufficiency: under `DMPrefs.Smooth`, for `y > 0` and `y' ≥ 0`,
`S(y') ≤ S(y) + (M(q(y)) − 1)(y' − y)`. -/
theorem tS_le_add_mul (hS : P.Smooth) {y y' : ℝ} (hy : 0 < y) (hy' : 0 ≤ y') :
    tS P y' ≤ tS P y + (ratio P (tq P y) - 1) * (y' - y) := by
  have hd := hasDerivAt_tS_pos hS hy
  have hc := tS_concaveOn (P := P)
  rcases lt_trichotomy y' y with h | h | h
  · have hs := hc.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hy') (Set.mem_Ici.mpr hy.le) h hd
    rw [slope_def_field] at hs
    have := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    nlinarith
  · rw [h]; simp
  · have hs := hc.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hy.le) (Set.mem_Ici.mpr hy') h hd
    rw [slope_def_field] at hs
    have := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    nlinarith

/-- Nosal and Rocheteau (2011), p. 297 (necessity of the first-order conditions), one-dimensional
form: if `f` has derivative `d` at `x` and `f t ≤ f x` for all `t > x`, then `d ≤ 0`. -/
theorem deriv_nonpos_of_right_le {f : ℝ → ℝ} {x d : ℝ} (hd : HasDerivAt f d x)
    (h : ∀ t, x < t → f t ≤ f x) : d ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  have ht' : Tendsto (slope f x) (𝓝[>] x) (𝓝 d) :=
    ht.mono_left (nhdsWithin_mono _ fun t (htx : x < t) => ne_of_gt htx)
  obtain ⟨t, ht1, ht2⟩ := ((ht'.eventually (lt_mem_nhds hpos)).and self_mem_nhdsWithin).exists
  rw [slope_def_field] at ht1
  have hxt : 0 < t - x := sub_pos.mpr ht2
  have h1 : f t - f x ≤ 0 := by linarith [h t ht2]
  have h2 : (f t - f x) / (t - x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hxt.le
  linarith

/-- Nosal and Rocheteau (2011), (11.18) p. 297: the partial derivative of the objective in real
balances is the left side of (11.18), at every portfolio with positive liquid wealth. -/
theorem hasDerivAt_obj_z (hS : P.Smooth) {i p a z : ℝ} (hH : 0 < a * (p + E.κH) + z)
    (hL : 0 < a * (p + E.κL) + z) :
    HasDerivAt (fun z' => obj E P i p a z')
      (foc18 E P i (tq P (a * (p + E.κH) + z)) (tq P (a * (p + E.κL) + z))) z := by
  have h1 : HasDerivAt (fun z' => tS P (a * (p + E.κH) + z'))
      ((ratio P (tq P (a * (p + E.κH) + z)) - 1) * 1) z :=
    (hasDerivAt_tS_pos hS hH).comp z ((hasDerivAt_id z).const_add (a * (p + E.κH)))
  have h2 : HasDerivAt (fun z' => tS P (a * (p + E.κL) + z'))
      ((ratio P (tq P (a * (p + E.κL) + z)) - 1) * 1) z :=
    (hasDerivAt_tS_pos hS hL).comp z ((hasDerivAt_id z).const_add (a * (p + E.κL)))
  have key := (((hasDerivAt_id z).const_mul i).neg.sub_const (a * (E.r * (p - E.pstar)))).add
    (((h1.const_mul E.πH).add (h2.const_mul E.πL)).const_mul E.σ)
  convert key using 1
  · funext z'; simp only [obj, Pi.add_apply, Pi.neg_apply, id]
  · simp only [foc18]; ring

/-- Nosal and Rocheteau (2011), (11.19) p. 297: the partial derivative of the objective in asset
holdings is the left side of (11.19), at every portfolio with positive liquid wealth. -/
theorem hasDerivAt_obj_a (hS : P.Smooth) {i p a z : ℝ} (hH : 0 < a * (p + E.κH) + z)
    (hL : 0 < a * (p + E.κL) + z) :
    HasDerivAt (fun a' => obj E P i p a' z)
      (foc19 E P p (tq P (a * (p + E.κH) + z)) (tq P (a * (p + E.κL) + z))) a := by
  have h1 : HasDerivAt (fun a' => tS P (a' * (p + E.κH) + z))
      ((ratio P (tq P (a * (p + E.κH) + z)) - 1) * (1 * (p + E.κH))) a :=
    (hasDerivAt_tS_pos hS hH).comp a (((hasDerivAt_id a).mul_const (p + E.κH)).add_const z)
  have h2 : HasDerivAt (fun a' => tS P (a' * (p + E.κL) + z))
      ((ratio P (tq P (a * (p + E.κL) + z)) - 1) * (1 * (p + E.κL))) a :=
    (hasDerivAt_tS_pos hS hL).comp a (((hasDerivAt_id a).mul_const (p + E.κL)).add_const z)
  have key := (((hasDerivAt_id a).mul_const (E.r * (p - E.pstar))).const_sub (-(i * z))).add
    (((h1.const_mul E.πH).add (h2.const_mul E.πL)).const_mul E.σ)
  convert key using 1
  · funext a'; simp only [obj, Pi.add_apply, id]
  · simp only [foc19]; ring

/-- Nosal and Rocheteau (2011), (11.18)–(11.19) p. 297 ("The first-order (necessary and
sufficient) conditions"): under `DMPrefs.Smooth`, with `p + κ_L > 0` and positive liquid wealth,
a portfolio `(a, z) ≥ 0` is optimal iff (11.18) holds, with equality if `z > 0`, and (11.19)
holds, with equality if `a > 0`. -/
theorem isOpt_iff_foc (hS : P.Smooth) {i p a z : ℝ} (hp : 0 < p + E.κL) (ha : 0 ≤ a)
    (hz : 0 ≤ z) (hy : 0 < a * (p + E.κL) + z) :
    IsOpt E P i p a z ↔
      (foc18 E P i (tq P (a * (p + E.κH) + z)) (tq P (a * (p + E.κL) + z)) ≤ 0 ∧
        (0 < z → foc18 E P i (tq P (a * (p + E.κH) + z)) (tq P (a * (p + E.κL) + z)) = 0)) ∧
      (foc19 E P p (tq P (a * (p + E.κH) + z)) (tq P (a * (p + E.κL) + z)) ≤ 0 ∧
        (0 < a → foc19 E P p (tq P (a * (p + E.κH) + z)) (tq P (a * (p + E.κL) + z)) = 0)) := by
  have hκ := E.κL_lt_κH
  have hyH : 0 < a * (p + E.κH) + z := by nlinarith
  have hdz := hasDerivAt_obj_z (i := i) hS hyH hy
  have hda := hasDerivAt_obj_a (i := i) hS hyH hy
  constructor
  · rintro ⟨-, -, hopt⟩
    refine ⟨⟨deriv_nonpos_of_right_le hdz fun t ht => hopt a t ha (hz.trans ht.le), fun hz0 => ?_⟩,
      ⟨deriv_nonpos_of_right_le hda fun t ht => hopt t z (ha.trans ht.le) hz, fun ha0 => ?_⟩⟩
    · refine IsLocalMax.hasDerivAt_eq_zero ?_ hdz
      filter_upwards [Ioi_mem_nhds hz0] with t ht
      exact hopt a t ha (le_of_lt ht)
    · refine IsLocalMax.hasDerivAt_eq_zero ?_ hda
      filter_upwards [Ioi_mem_nhds ha0] with t ht
      exact hopt t z (le_of_lt ht) hz
  · rintro ⟨⟨h18, h18z⟩, ⟨h19, h19a⟩⟩
    refine ⟨ha, hz, fun a' z' ha' hz' => ?_⟩
    set F18 := foc18 E P i (tq P (a * (p + E.κH) + z)) (tq P (a * (p + E.κL) + z))
    set F19 := foc19 E P p (tq P (a * (p + E.κH) + z)) (tq P (a * (p + E.κL) + z))
    have hpH : 0 ≤ p + E.κH := by linarith
    have sH := tS_le_add_mul hS hyH (y' := a' * (p + E.κH) + z') (by positivity)
    have sL := tS_le_add_mul hS hy (y' := a' * (p + E.κL) + z') (by positivity)
    have e : obj E P i p a' z' - obj E P i p a z - ((z' - z) * F18 + (a' - a) * F19) =
        E.σ * E.πH * (tS P (a' * (p + E.κH) + z') - tS P (a * (p + E.κH) + z) -
          (ratio P (tq P (a * (p + E.κH) + z)) - 1) *
            (a' * (p + E.κH) + z' - (a * (p + E.κH) + z))) +
        E.σ * E.πL * (tS P (a' * (p + E.κL) + z') - tS P (a * (p + E.κL) + z) -
          (ratio P (tq P (a * (p + E.κL) + z)) - 1) *
            (a' * (p + E.κL) + z' - (a * (p + E.κL) + z))) := by
      simp only [F18, F19, obj, foc18, foc19]; ring
    have w1 : 0 ≤ E.σ * E.πH := mul_nonneg E.σ_pos.le E.πH_pos.le
    have w2 : 0 ≤ E.σ * E.πL := mul_nonneg E.σ_pos.le E.πL_pos.le
    have t1 := mul_nonpos_of_nonneg_of_nonpos w1 (by linarith : tS P (a' * (p + E.κH) + z') -
      tS P (a * (p + E.κH) + z) - (ratio P (tq P (a * (p + E.κH) + z)) - 1) *
        (a' * (p + E.κH) + z' - (a * (p + E.κH) + z)) ≤ 0)
    have t2 := mul_nonpos_of_nonneg_of_nonpos w2 (by linarith : tS P (a' * (p + E.κL) + z') -
      tS P (a * (p + E.κL) + z) - (ratio P (tq P (a * (p + E.κL) + z)) - 1) *
        (a' * (p + E.κL) + z' - (a * (p + E.κL) + z)) ≤ 0)
    have hzz : (z' - z) * F18 ≤ 0 := by
      rcases hz.lt_or_eq with h | h
      · rw [h18z h, mul_zero]
      · rw [← h, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos hz' h18
    have haa : (a' - a) * F19 ≤ 0 := by
      rcases ha.lt_or_eq with h | h
      · rw [h19a h, mul_zero]
      · rw [← h, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos ha' h19
    linarith

/-! ### Equilibrium: (11.20), (11.21) and the bound on `i` -/

/-- Nosal and Rocheteau (2011), p. 297 ("In any equilibrium ... (11.19) must hold at
equality"): if the supply `A > 0` is held optimally, (11.19) binds. -/
theorem foc19_eq_zero (hS : P.Smooth) {i p A z : ℝ} (hopt : IsOpt E P i p A z) (hA : 0 < A)
    (hp : 0 < p + E.κL) :
    foc19 E P p (tq P (A * (p + E.κH) + z)) (tq P (A * (p + E.κL) + z)) = 0 := by
  have hy : 0 < A * (p + E.κL) + z := by nlinarith [hopt.2.1]
  exact ((isOpt_iff_foc hS hp hA.le hopt.2.1 hy).mp hopt).2.2 hA

/-- Nosal and Rocheteau (2011), p. 297 ((11.18) "holds at equality if `z > 0`"): in a monetary
equilibrium, `i = σ[π_H(M(q_H) − 1) + π_L(M(q_L) − 1)]`. -/
theorem foc18_eq_zero (hS : P.Smooth) {i p A z : ℝ} (hopt : IsOpt E P i p A z) (hz : 0 < z)
    (hp : 0 < p + E.κL) :
    foc18 E P i (tq P (A * (p + E.κH) + z)) (tq P (A * (p + E.κL) + z)) = 0 := by
  have hy : 0 < A * (p + E.κL) + z := by nlinarith [hopt.1]
  exact ((isOpt_iff_foc hS hp hopt.1 hz.le hy).mp hopt).1.2 hz

/-- Nosal and Rocheteau (2011), (11.20) p. 297: in equilibrium (`A > 0` held),
`p = p* + (σ/r)[π_H(p + κ_H)(M(q_H) − 1) + π_L(p + κ_L)(M(q_L) − 1)]`. -/
theorem price_eq_1120 (hS : P.Smooth) {i p A z : ℝ} (hopt : IsOpt E P i p A z) (hA : 0 < A)
    (hp : 0 < p + E.κL) :
    p = E.pstar + E.σ / E.r *
      (E.πH * ((p + E.κH) * (ratio P (tq P (A * (p + E.κH) + z)) - 1)) +
        E.πL * ((p + E.κL) * (ratio P (tq P (A * (p + E.κL) + z)) - 1))) := by
  have h := foc19_eq_zero hS hopt hA hp
  unfold foc19 at h
  have hr := E.r_pos.ne'
  have hX : E.r * (p - E.pstar) = E.σ *
      (E.πH * ((p + E.κH) * (ratio P (tq P (A * (p + E.κH) + z)) - 1)) +
        E.πL * ((p + E.κL) * (ratio P (tq P (A * (p + E.κL) + z)) - 1))) := by linarith
  rw [div_mul_eq_mul_div, ← hX, mul_div_cancel_left₀ _ hr]
  ring

/-- Nosal and Rocheteau (2011), p. 298 ("From the pricing equation (11.20) this implies that
`p = p*`, and from (11.18) fiat money will not be valued for any `i > 0`"): in an equilibrium with
`q_H = q_L = q*`, `p = p*`, and `z = 0` if `i > 0`. -/
theorem efficient_price_eq (hS : P.Smooth) {i p A z : ℝ} (hopt : IsOpt E P i p A z)
    (hA : 0 < A) (hp : 0 < p + E.κL) (hH : tq P (A * (p + E.κH) + z) = P.qstar)
    (hL : tq P (A * (p + E.κL) + z) = P.qstar) : p = E.pstar ∧ (0 < i → z = 0) := by
  have h19 := foc19_eq_zero hS hopt hA hp
  unfold foc19 at h19
  rw [hH, hL, ratio_qstar hS] at h19
  refine ⟨?_, fun hi => ?_⟩
  · have hr := E.r_pos
    have : E.r * (p - E.pstar) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  · by_contra hz
    have hz0 : 0 < z := lt_of_le_of_ne hopt.2.1 (Ne.symm hz)
    have h18 := foc18_eq_zero hS hopt hz0 hp
    unfold foc18 at h18
    rw [hH, hL, ratio_qstar hS] at h18
    linarith

/-- Nosal and Rocheteau (2011), (11.21) p. 298 (sufficiency): if `A(p* + κ_L) ≥ c(q*)`, then for
every `i ≥ 0` holding the supply `A > 0` and no money at `p = p*` is optimal, and
`q_H = q_L = q*`: the efficient allocation is an equilibrium without fiat money. -/
theorem isOpt_of_1121 (hS : P.Smooth) {i A : ℝ} (hi : 0 ≤ i) (hA : 0 < A)
    (h : P.c P.qstar ≤ A * (E.pstar + E.κL)) :
    IsOpt E P i E.pstar A 0 ∧ tq P (A * (E.pstar + E.κH) + 0) = P.qstar ∧
      tq P (A * (E.pstar + E.κL) + 0) = P.qstar := by
  have hp : 0 < E.pstar + E.κL := by linarith [E.pstar_pos, E.κL_nonneg]
  have hκ := E.κL_lt_κH
  have hyL : P.c P.qstar ≤ A * (E.pstar + E.κL) + 0 := by linarith
  have hyH : P.c P.qstar ≤ A * (E.pstar + E.κH) + 0 := by nlinarith
  have qL := tq_of_le hyL
  have qH := tq_of_le hyH
  refine ⟨(isOpt_iff_foc hS hp hA.le le_rfl (by positivity)).mpr ?_, qH, qL⟩
  unfold foc18 foc19
  rw [qH, qL, ratio_qstar hS]
  refine ⟨⟨by linarith, fun h0 => absurd h0 (lt_irrefl 0)⟩, ⟨by simp, fun _ => by simp⟩⟩

/-- Nosal and Rocheteau (2011), (11.21) p. 298 (necessity for `i > 0`, which the book leaves
open): if `i > 0` and an equilibrium attains `q_L = q*`, then `A(p* + κ_L) ≥ c(q*)` (and
`p = p*`, `z = 0`, `q_H = q*`). -/
theorem necessary_1121 (hS : P.Smooth) {i p A z : ℝ} (hi : 0 < i) (hopt : IsOpt E P i p A z)
    (hA : 0 < A) (hp : 0 < p + E.κL) (hL : tq P (A * (p + E.κL) + z) = P.qstar) :
    P.c P.qstar ≤ A * (E.pstar + E.κL) ∧ p = E.pstar ∧ z = 0 ∧
      tq P (A * (p + E.κH) + z) = P.qstar := by
  have hz := hopt.2.1
  have hκ := E.κL_lt_κH
  have hyL := (tq_eq_qstar_iff (by positivity)).mp hL
  have hyH : P.c P.qstar ≤ A * (p + E.κH) + z := by nlinarith
  have hH := tq_of_le hyH
  obtain ⟨hpp, hz0⟩ := efficient_price_eq hS hopt hA hp hH hL
  have hz0 := hz0 hi
  refine ⟨?_, hpp, hz0, hH⟩
  rw [hpp, hz0, add_zero] at hyL
  exact hyL

/-- Nosal and Rocheteau (2011), (11.21) p. 298: at `i = 0`, condition (11.21) is not necessary:
for every `A > 0`, `p = p*` with real balances `z = c(q*)` is an equilibrium with
`q_H = q_L = q*`. -/
theorem isOpt_at_zero (hS : P.Smooth) {A : ℝ} (hA : 0 < A) :
    IsOpt E P 0 E.pstar A (P.c P.qstar) ∧ tq P (A * (E.pstar + E.κL) + P.c P.qstar) = P.qstar ∧
      tq P (A * (E.pstar + E.κH) + P.c P.qstar) = P.qstar := by
  have hp : 0 < E.pstar + E.κL := by linarith [E.pstar_pos, E.κL_nonneg]
  have hz := zbar_pos P
  have hκ := E.κL_lt_κH
  have hyL : P.c P.qstar ≤ A * (E.pstar + E.κL) + P.c P.qstar := by nlinarith
  have hyH : P.c P.qstar ≤ A * (E.pstar + E.κH) + P.c P.qstar := by nlinarith
  have qL := tq_of_le hyL
  have qH := tq_of_le hyH
  refine ⟨(isOpt_iff_foc hS hp hA.le hz.le (by positivity)).mpr ?_, qL, qH⟩
  unfold foc18 foc19
  rw [qH, qL, ratio_qstar hS]
  refine ⟨⟨by simp, fun _ => by simp⟩, ⟨by simp, fun _ => by simp⟩⟩

/-- Nosal and Rocheteau (2011), (11.21) p. 298, counterexample to necessity at `i = 0`: there is
a supply `A > 0` with `A(p* + κ_L) < c(q*)` (condition (11.21) fails) and an equilibrium with
`q_L = q* `. -/
theorem not_necessary_1121_at_zero (hS : P.Smooth) :
    ∃ A z : ℝ, 0 < A ∧ A * (E.pstar + E.κL) < P.c P.qstar ∧ IsOpt E P 0 E.pstar A z ∧
      tq P (A * (E.pstar + E.κL) + z) = P.qstar := by
  have hp : 0 < E.pstar + E.κL := by linarith [E.pstar_pos, E.κL_nonneg]
  have hz := zbar_pos P
  refine ⟨P.c P.qstar / (2 * (E.pstar + E.κL)), P.c P.qstar, by positivity, ?_,
    (isOpt_at_zero hS (by positivity)).1, (isOpt_at_zero hS (by positivity)).2.1⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 298 ("If condition (11.21) fails to hold and `i > 0`, then
`q_L < q*`, and the price of the asset will rise above its fundamental value"). -/
theorem premium_of_not_1121 (hS : P.Smooth) {i p A z : ℝ} (hi : 0 < i)
    (hopt : IsOpt E P i p A z) (hA : 0 < A) (hp : 0 < p)
    (h : A * (E.pstar + E.κL) < P.c P.qstar) :
    tq P (A * (p + E.κL) + z) < P.qstar ∧ E.pstar < p := by
  have hpL : 0 < p + E.κL := by linarith [E.κL_nonneg]
  have hz := hopt.2.1
  have hκ := E.κL_lt_κH
  have hyL : 0 < A * (p + E.κL) + z := by positivity
  have hyH : A * (p + E.κL) + z ≤ A * (p + E.κH) + z := by nlinarith
  have hlt : tq P (A * (p + E.κL) + z) < P.qstar := by
    rcases (tq_le_qstar hyL.le).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (necessary_1121 hS hi hopt hA hpL h').1 (not_le.mpr h)
  refine ⟨hlt, ?_⟩
  have h19 := foc19_eq_zero hS hopt hA hpL
  unfold foc19 at h19
  have hM := one_lt_ratio hS (tq_pos hyL) hlt
  have hMH := one_le_ratio hS (tq_pos (hyL.trans_le hyH)) (tq_le_qstar (hyL.le.trans hyH))
  have t1 : 0 ≤ E.πH * ((p + E.κH) * (ratio P (tq P (A * (p + E.κH) + z)) - 1)) :=
    mul_nonneg E.πH_pos.le (mul_nonneg (by linarith) (by linarith))
  have t2 : 0 < E.πL * ((p + E.κL) * (ratio P (tq P (A * (p + E.κL) + z)) - 1)) :=
    mul_pos E.πL_pos (mul_pos hpL (by linarith))
  have : 0 < E.r * (p - E.pstar) := by nlinarith [E.σ_pos]
  have := (pos_iff_pos_of_mul_pos this).mp E.r_pos
  linarith

/-- Nosal and Rocheteau (2011), p. 298 ("In any monetary equilibrium, (11.18) and (11.19) imply
that `i ≤ (p − p*)/(p + κ_L) r < r`"): with `z > 0`, `A > 0` held and `p > 0`. -/
theorem monetary_rate_bound (hS : P.Smooth) {i p A z : ℝ} (hopt : IsOpt E P i p A z)
    (hz : 0 < z) (hA : 0 < A) (hp : 0 < p) :
    i ≤ E.r * (p - E.pstar) / (p + E.κL) ∧ E.r * (p - E.pstar) / (p + E.κL) < E.r ∧
      i < E.r := by
  have hpL : 0 < p + E.κL := by linarith [E.κL_nonneg]
  have hκ := E.κL_lt_κH
  have hyL : 0 < A * (p + E.κL) + z := by positivity
  have hyH : A * (p + E.κL) + z ≤ A * (p + E.κH) + z := by nlinarith
  have h18 := foc18_eq_zero hS hopt hz hpL
  have h19 := foc19_eq_zero hS hopt hA hpL
  unfold foc18 at h18
  unfold foc19 at h19
  have hML := one_le_ratio hS (tq_pos hyL) (tq_le_qstar hyL.le)
  have hMH := one_le_ratio hS (tq_pos (hyL.trans_le hyH)) (tq_le_qstar (hyL.le.trans hyH))
  have k1 : (p + E.κL) * (ratio P (tq P (A * (p + E.κH) + z)) - 1) ≤
      (p + E.κH) * (ratio P (tq P (A * (p + E.κH) + z)) - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have k2 : E.σ * (E.πH * ((p + E.κL) * (ratio P (tq P (A * (p + E.κH) + z)) - 1))) ≤
      E.σ * (E.πH * ((p + E.κH) * (ratio P (tq P (A * (p + E.κH) + z)) - 1))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k1 E.πH_pos.le) E.σ_pos.le
  have hb1 : i ≤ E.r * (p - E.pstar) / (p + E.κL) := by
    rw [le_div_iff₀ hpL]
    nlinarith
  have hb2 : E.r * (p - E.pstar) / (p + E.κL) < E.r := by
    rw [div_lt_iff₀ hpL]
    nlinarith [E.pstar_pos, E.r_pos, E.κL_nonneg]
  exact ⟨hb1, hb2, hb1.trans_lt hb2⟩

/-- Nosal and Rocheteau (2011), p. 298 ("any monetary equilibrium will be characterized by a
negative inflation rate"): with `γ = (1 + i)/(1 + r)`, `γ < 1` iff `i < r`. -/
theorem gamma_lt_one_iff {i r : ℝ} (hr : 0 < 1 + r) : (1 + i) / (1 + r) < 1 ↔ i < r := by
  rw [div_lt_one hr]; constructor <;> intro h <;> linarith

/-! ### The covariance `ρ` and the price (11.22)–(11.23), appendix (11.52)–(11.54) -/

variable (E P) in
/-- Nosal and Rocheteau (2011), (11.22) p. 298: the covariance between the value of the asset and
the marginal return of wealth in the DM,
`ρ = π_H(κ_H − κ̄)(M(q_H) − M̄) + π_L(κ_L − κ̄)(M(q_L) − M̄)`, `M̄ = π_H M(q_H) + π_L M(q_L)`. -/
noncomputable def rho (qH qL : ℝ) : ℝ :=
  E.πH * (E.κH - E.κbar) * (ratio P qH - (E.πH * ratio P qH + E.πL * ratio P qL)) +
    E.πL * (E.κL - E.κbar) * (ratio P qL - (E.πH * ratio P qH + E.πL * ratio P qL))

/-- Nosal and Rocheteau (2011), p. 299: `ρ = π_H(κ_H − κ̄)(M(q_H) − M(q_L))
= π_H π_L (κ_H − κ_L)(M(q_H) − M(q_L))`. -/
theorem rho_eq (qH qL : ℝ) :
    rho E P qH qL = E.πH * (E.κH - E.κbar) * (ratio P qH - ratio P qL) ∧
      rho E P qH qL = E.πH * E.πL * (E.κH - E.κL) * (ratio P qH - ratio P qL) := by
  unfold rho RiskEnv.κbar RiskEnv.πL
  constructor <;> ring

/-- Nosal and Rocheteau (2011), appendix p. 315 ("the `ρ` given by (11.22) is identical to the
above bracketed term"): `ρ = π_H(κ_H − κ̄)(M(q_H) − 1) + π_L(κ_L − κ̄)(M(q_L) − 1)`. -/
theorem rho_eq_bracket (qH qL : ℝ) :
    rho E P qH qL = E.πH * (E.κH - E.κbar) * (ratio P qH - 1) +
      E.πL * (E.κL - E.κbar) * (ratio P qL - 1) := by
  unfold rho RiskEnv.κbar RiskEnv.πL
  ring

/-- Nosal and Rocheteau (2011), p. 299: under `DMPrefs.Smooth`, for `q_H, q_L > 0`, `ρ < 0` iff
`q_L < q_H` (the book proves the "if" direction). -/
theorem rho_neg_iff (hS : P.Smooth) {qH qL : ℝ} (hH : 0 < qH) (hL : 0 < qL) :
    rho E P qH qL < 0 ↔ qL < qH := by
  rw [(rho_eq qH qL).2]
  have hc : 0 < E.πH * E.πL * (E.κH - E.κL) :=
    mul_pos (mul_pos E.πH_pos E.πL_pos) (sub_pos.mpr E.κL_lt_κH)
  have hA : ratio P qH < ratio P qL ↔ qL < qH := (ratio_strictAntiOn hS).lt_iff_gt hH hL
  constructor
  · intro h; apply hA.mp; by_contra h'; push Not at h'; nlinarith
  · intro h; have := hA.mpr h; nlinarith

/-- Nosal and Rocheteau (2011), p. 300: `ρ = 0` when `q_H = q_L` (e.g. both `q*`). -/
theorem rho_self (q : ℝ) : rho E P q q = 0 := by
  rw [(rho_eq q q).1, sub_self, mul_zero]

/-- Nosal and Rocheteau (2011), (11.53) p. 314: if (11.19) binds, `r(p − p*) = (p + κ̄)σ[π_H(M_H −
1) + π_L(M_L − 1)] + σ[π_H(κ_H − κ̄)(M_H − 1) + π_L(κ_L − κ̄)(M_L − 1)]`. -/
theorem eq_1153 {p qH qL : ℝ} (h19 : foc19 E P p qH qL = 0) :
    E.r * (p - E.pstar) =
      (p + E.κbar) * (E.σ * (E.πH * (ratio P qH - 1) + E.πL * (ratio P qL - 1))) +
      E.σ * (E.πH * (E.κH - E.κbar) * (ratio P qH - 1) +
        E.πL * (E.κL - E.κbar) * (ratio P qL - 1)) := by
  unfold foc19 at h19
  linear_combination (-1 : ℝ) * h19

/-- Nosal and Rocheteau (2011), (11.52) and (11.54) pp. 314–315: if (11.18) and (11.19) bind,
`r(p − p*) = i(p + κ̄) + σ[π_H(κ_H − κ̄)(M_H − 1) + π_L(κ_L − κ̄)(M_L − 1)]`. -/
theorem eq_1154 {i p qH qL : ℝ} (h18 : foc18 E P i qH qL = 0) (h19 : foc19 E P p qH qL = 0) :
    E.r * (p - E.pstar) = i * (p + E.κbar) +
      E.σ * (E.πH * (E.κH - E.κbar) * (ratio P qH - 1) +
        E.πL * (E.κL - E.κbar) * (ratio P qL - 1)) := by
  unfold foc18 at h18
  unfold foc19 at h19
  linear_combination (p + E.κbar) * h18 - h19

/-- Nosal and Rocheteau (2011), appendix pp. 314–315 (the rearrangement leading to (11.23)): if
(11.19) binds, `p(r − i) − [(1 + i)κ̄ + σρ] = (p + κ̄) × (left side of (11.18))`. -/
theorem price_identity {i p qH qL : ℝ} (h19 : foc19 E P p qH qL = 0) :
    p * (E.r - i) - ((1 + i) * E.κbar + E.σ * rho E P qH qL) =
      (p + E.κbar) * foc18 E P i qH qL := by
  rw [rho_eq_bracket]
  unfold foc19 at h19
  unfold foc18
  linear_combination (-1 : ℝ) * h19 + E.r_mul_pstar

/-- Nosal and Rocheteau (2011), (11.23) p. 298, with the hypothesis the book uses implicitly:
given (11.19) at equality and `p + κ̄ ≠ 0`, the price formula `p(r − i) = (1 + i)κ̄ + σρ` holds
iff (11.18) holds at equality (a monetary equilibrium). -/
theorem price_1123_iff {i p qH qL : ℝ} (h19 : foc19 E P p qH qL = 0) (hne : p + E.κbar ≠ 0) :
    p * (E.r - i) = (1 + i) * E.κbar + E.σ * rho E P qH qL ↔ foc18 E P i qH qL = 0 := by
  have key := price_identity (i := i) h19
  constructor
  · intro h
    rw [h, sub_self] at key
    exact (mul_eq_zero.mp key.symm).resolve_left hne
  · intro h
    rw [h, mul_zero] at key
    linarith

/-- Nosal and Rocheteau (2011), (11.23) p. 298: if (11.18) and (11.19) bind and `r ≠ i`,
`p = ((1 + i)κ̄ + σρ)/(r − i)`. -/
theorem price_1123 {i p qH qL : ℝ} (h18 : foc18 E P i qH qL = 0) (h19 : foc19 E P p qH qL = 0)
    (hri : E.r ≠ i) : p = ((1 + i) * E.κbar + E.σ * rho E P qH qL) / (E.r - i) := by
  have key := price_identity (i := i) h19
  rw [h18, mul_zero] at key
  rw [eq_div_iff (sub_ne_zero.mpr hri)]
  linarith

/-- Nosal and Rocheteau (2011), (11.24) p. 299: if `p(r − i) = (1 + i)κ̄ + σρ =: D ≠ 0` and
`p ≠ 0`, the gross return `R_a = (p + κ̄)/p` equals `((1 + r)κ̄ + σρ)/D`, which equals
`γ⁻¹[1 + (γ − 1)σρ/D]` with `γ = (1 + i)/(1 + r)` (`1 + r, 1 + i > 0`). -/
theorem return_eq_1124 {i p ρ : ℝ} (hp : p ≠ 0) (hr1 : 0 < 1 + E.r) (hi1 : 0 < 1 + i)
    (h : p * (E.r - i) = (1 + i) * E.κbar + E.σ * ρ) (hD : (1 + i) * E.κbar + E.σ * ρ ≠ 0) :
    (p + E.κbar) / p = ((1 + E.r) * E.κbar + E.σ * ρ) / ((1 + i) * E.κbar + E.σ * ρ) ∧
      ((1 + E.r) * E.κbar + E.σ * ρ) / ((1 + i) * E.κbar + E.σ * ρ) =
        ((1 + i) / (1 + E.r))⁻¹ *
          (1 + ((1 + i) / (1 + E.r) - 1) * E.σ * ρ / ((1 + i) * E.κbar + E.σ * ρ)) := by
  constructor
  · rw [div_eq_div_iff hp hD]
    linear_combination (-E.κbar) * h
  · have := hr1.ne'
    have := hi1.ne'
    rw [show (1 + E.r) * E.κbar + E.σ * ρ = ((1 + i) * E.κbar + E.σ * ρ) + (E.r - i) * E.κbar by
      ring]
    generalize hDd : (1 + i) * E.κbar + E.σ * ρ = D at hD ⊢
    field_simp
    linear_combination (E.r - i) * hDd

/-- Nosal and Rocheteau (2011), (11.24)–(11.25) p. 299: for `0 < γ < 1`, `σ > 0` and `D > 0`,
`γ⁻¹[1 + (γ − 1)σρ/D] > γ⁻¹` iff `ρ < 0`: the return differential `R_a − γ⁻¹` has the sign
opposite to the covariance. -/
theorem return_gt_iff {γ ρ D : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1) (hD : 0 < D) :
    γ⁻¹ < γ⁻¹ * (1 + (γ - 1) * E.σ * ρ / D) ↔ ρ < 0 := by
  rw [lt_mul_iff_one_lt_right (inv_pos.mpr hγ0), lt_add_iff_pos_right,
    div_pos_iff_of_pos_right hD]
  have hσ := E.σ_pos
  have hn : (γ - 1) * E.σ < 0 := mul_neg_of_neg_of_pos (by linarith) hσ
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

/-- Nosal and Rocheteau (2011), (11.23) and (11.25), pp. 298–299: in every monetary equilibrium
with `i > 0` (supply `A > 0` held, `z > 0`, `p > 0`): `q_L < q_H`, the covariance is negative,
the price is `((1 + i)κ̄ + σρ)/(r − i)`, and the asset's return exceeds that of money,
`R_a = (p + κ̄)/p > γ⁻¹ = (1 + r)/(1 + i)`. -/
theorem monetary_eq_return_gt (hS : P.Smooth) {i p A z : ℝ} (hopt : IsOpt E P i p A z)
    (hz : 0 < z) (hA : 0 < A) (hp : 0 < p) (hi : 0 < i) :
    tq P (A * (p + E.κL) + z) < tq P (A * (p + E.κH) + z) ∧
      rho E P (tq P (A * (p + E.κH) + z)) (tq P (A * (p + E.κL) + z)) < 0 ∧
      p = ((1 + i) * E.κbar + E.σ * rho E P (tq P (A * (p + E.κH) + z))
        (tq P (A * (p + E.κL) + z))) / (E.r - i) ∧
      (1 + E.r) / (1 + i) < (p + E.κbar) / p := by
  have hpL : 0 < p + E.κL := by linarith [E.κL_nonneg]
  have hκ := E.κL_lt_κH
  have hyL : 0 < A * (p + E.κL) + z := by positivity
  have hyy : A * (p + E.κL) + z < A * (p + E.κH) + z := by nlinarith
  have h18 := foc18_eq_zero hS hopt hz hpL
  have h19 := foc19_eq_zero hS hopt hA hpL
  have hir := (monetary_rate_bound hS hopt hz hA hp).2.2
  have hsat : A * (p + E.κL) + z < P.c P.qstar := by
    by_contra hge
    push Not at hge
    have hL := tq_of_le hge
    have hH := tq_of_le (hge.trans hyy.le)
    unfold foc18 at h18
    rw [hH, hL, ratio_qstar hS] at h18
    linarith
  have hlt := tq_lt hyL.le hyy hsat
  have hρ := (rho_neg_iff (E := E) hS (tq_pos (hyL.trans hyy)) (tq_pos hyL)).mpr hlt
  have hprice := price_1123 h18 h19 hir.ne'
  refine ⟨hlt, hρ, hprice, ?_⟩
  have key : p * (E.r - i) = (1 + i) * E.κbar +
      E.σ * rho E P (tq P (A * (p + E.κH) + z)) (tq P (A * (p + E.κL) + z)) := by
    rw [hprice, div_mul_cancel₀ _ (sub_ne_zero.mpr hir.ne')]
    rw [← hprice]
  rw [div_lt_div_iff₀ (by linarith) hp]
  nlinarith [E.σ_pos]

/-- Nosal and Rocheteau (2011), p. 299 ("the risk-free real asset with a dividend payment equal
to `κ̄` will be more expensive than a risky real asset"): for `r > i`, `σ > 0` and `ρ < 0`,
`((1 + i)κ̄ + σρ)/(r − i) < (1 + i)κ̄/(r − i)`, the latter being (11.15). -/
theorem riskless_price_gt {i ρ : ℝ} (hri : i < E.r) (hρ : ρ < 0) :
    ((1 + i) * E.κbar + E.σ * ρ) / (E.r - i) < (1 + i) * E.κbar / (E.r - i) :=
  div_lt_div_of_pos_right (by nlinarith [E.σ_pos]) (sub_pos.mpr hri)

/-! ### The Friedman-rule limit, p. 300 -/

/-- Nosal and Rocheteau (2011), p. 300 ("as `i → 0`, `q_H → q*` and `q_L → q*`, which implies
that `ρ → 0`"): if for `i → 0⁺` the quantities satisfy (11.18) at equality with
`0 < q_L ≤ q_H ≤ q*`, then `q_L, q_H → q*` and `ρ → 0`. -/
theorem tendsto_of_foc (hS : P.Smooth) {qH qL : ℝ → ℝ}
    (h : ∀ᶠ i in 𝓝[>] (0 : ℝ), foc18 E P i (qH i) (qL i) = 0 ∧ 0 < qL i ∧ qL i ≤ qH i ∧
      qH i ≤ P.qstar) :
    Tendsto qL (𝓝[>] 0) (𝓝 P.qstar) ∧ Tendsto qH (𝓝[>] 0) (𝓝 P.qstar) ∧
      Tendsto (fun i => rho E P (qH i) (qL i)) (𝓝[>] 0) (𝓝 0) := by
  have hσ := E.σ_pos
  have hπL := E.πL_pos
  have hπH := E.πH_pos
  have hL : Tendsto qL (𝓝[>] 0) (𝓝 P.qstar) := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · set m := (max a 0 + P.qstar) / 2 with hm
      have hm0 : 0 < m := by have := le_max_right a 0; linarith [P.qstar_pos]
      have ham : a < m := by have := le_max_left a 0; linarith
      have hmq : m < P.qstar := by
        have : max a 0 < P.qstar := max_lt ha P.qstar_pos
        linarith
      have hδ := one_lt_ratio hS hm0 hmq
      have hε : 0 < E.σ * E.πL * (ratio P m - 1) := by
        have := sub_pos.mpr hδ
        positivity
      filter_upwards [h, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)] with i hi hlt
      obtain ⟨h18, hq0, hqq, hqs⟩ := hi
      by_contra hle
      push Not at hle
      have hle' : qL i ≤ m := hle.trans ham.le
      have hr1 : ratio P m ≤ ratio P (qL i) :=
        (ratio_strictAntiOn hS).antitoneOn hq0 hm0 hle'
      have hr2 := one_le_ratio hS (hq0.trans_le hqq) hqs
      unfold foc18 at h18
      have hi' : i < E.σ * E.πL * (ratio P m - 1) := hlt
      have t1 : 0 ≤ E.σ * (E.πH * (ratio P (qH i) - 1)) :=
        mul_nonneg hσ.le (mul_nonneg hπH.le (by linarith))
      have t2 : E.σ * E.πL * (ratio P m - 1) ≤ E.σ * (E.πL * (ratio P (qL i) - 1)) := by
        have := mul_le_mul_of_nonneg_left (by linarith : ratio P m - 1 ≤ ratio P (qL i) - 1)
          (mul_nonneg hσ.le hπL.le)
        linarith
      linarith
    · filter_upwards [h] with i hi
      exact lt_of_le_of_lt (hi.2.2.1.trans hi.2.2.2) hb
  have hH : Tendsto qH (𝓝[>] 0) (𝓝 P.qstar) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
      (h.mono fun _ hi => hi.2.2.1) (h.mono fun _ hi => hi.2.2.2)
  refine ⟨hL, hH, ?_⟩
  set K := E.πH * (E.κH - E.κL) with hK
  have hK0 : 0 < K := mul_pos hπH (sub_pos.mpr E.κL_lt_κH)
  have hid0 : Tendsto (fun i : ℝ => i) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlow : Tendsto (fun i : ℝ => -(K / E.σ) * i) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid0.const_mul (-(K / E.σ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [h] with i hi
    obtain ⟨h18, hq0, hqq, hqs⟩ := hi
    have hr2 := one_le_ratio hS (hq0.trans_le hqq) hqs
    unfold foc18 at h18
    have hiv : i = E.σ * (E.πH * (ratio P (qH i) - 1) + E.πL * (ratio P (qL i) - 1)) := by
      linarith
    have e : -(K / E.σ) * i =
        -(K * (E.πH * (ratio P (qH i) - 1) + E.πL * (ratio P (qL i) - 1))) := by
      conv_lhs => rw [hiv]
      field_simp
    rw [e, (rho_eq (qH i) (qL i)).2, hK]
    unfold RiskEnv.πL
    nlinarith
  · filter_upwards [h] with i hi
    obtain ⟨-, hq0, hqq, -⟩ := hi
    have hr : ratio P (qH i) ≤ ratio P (qL i) :=
      (ratio_strictAntiOn hS).antitoneOn hq0 (hq0.trans_le hqq) hqq
    rw [(rho_eq (qH i) (qL i)).2]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hπH.le hπL.le) (sub_pos.mpr E.κL_lt_κH).le) (by linarith)

/-- Nosal and Rocheteau (2011), p. 300 ("as `i → 0`, `q_H → q*` and `q_L → q*` ... `ρ → 0` and
`R_a = γ⁻¹ = β⁻¹`"), for any selection of monetary equilibria `(p(i), z(i))` with the supply
`A > 0`: `q_H, q_L → q*`, `ρ → 0`, `p → p*` and `R_a = (p + κ̄)/p → 1 + r = β⁻¹`. -/
theorem tendsto_eq_of_monetary (hS : P.Smooth) {A : ℝ} {p z : ℝ → ℝ} (hA : 0 < A)
    (h : ∀ᶠ i in 𝓝[>] (0 : ℝ), IsOpt E P i (p i) A (z i) ∧ 0 < z i ∧ 0 < p i) :
    Tendsto (fun i => tq P (A * (p i + E.κL) + z i)) (𝓝[>] 0) (𝓝 P.qstar) ∧
      Tendsto (fun i => tq P (A * (p i + E.κH) + z i)) (𝓝[>] 0) (𝓝 P.qstar) ∧
      Tendsto (fun i => rho E P (tq P (A * (p i + E.κH) + z i)) (tq P (A * (p i + E.κL) + z i)))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto p (𝓝[>] 0) (𝓝 E.pstar) ∧
      Tendsto (fun i => (p i + E.κbar) / p i) (𝓝[>] 0) (𝓝 (1 + E.r)) := by
  have hκ := E.κL_lt_κH
  have hfoc : ∀ᶠ i in 𝓝[>] (0 : ℝ),
      foc18 E P i (tq P (A * (p i + E.κH) + z i)) (tq P (A * (p i + E.κL) + z i)) = 0 ∧
      0 < tq P (A * (p i + E.κL) + z i) ∧
      tq P (A * (p i + E.κL) + z i) ≤ tq P (A * (p i + E.κH) + z i) ∧
      tq P (A * (p i + E.κH) + z i) ≤ P.qstar := by
    filter_upwards [h] with i hi
    obtain ⟨hopt, hz, hp⟩ := hi
    have hpL : 0 < p i + E.κL := by linarith [E.κL_nonneg]
    have hyL : 0 < A * (p i + E.κL) + z i := by positivity
    have hyy : A * (p i + E.κL) + z i ≤ A * (p i + E.κH) + z i := by nlinarith
    exact ⟨foc18_eq_zero hS hopt hz hpL, tq_pos hyL, tq_mono hyL.le hyy,
      tq_le_qstar (hyL.le.trans hyy)⟩
  obtain ⟨hL, hH, hρ⟩ := tendsto_of_foc hS hfoc
  have hid : Tendsto (fun i : ℝ => i) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hnum := ((tendsto_const_nhds (x := (1 : ℝ))).add hid |>.mul
    (tendsto_const_nhds (x := E.κbar))).add ((tendsto_const_nhds (x := E.σ)).mul hρ)
  have hden := (tendsto_const_nhds (x := E.r)).sub hid
  have hfrac := hnum.div hden (by simpa using E.r_pos.ne')
  have hlim : ((1 + 0) * E.κbar + E.σ * 0) / (E.r - 0) = E.pstar := by
    simp [RiskEnv.pstar]
  rw [hlim] at hfrac
  have hp : Tendsto p (𝓝[>] 0) (𝓝 E.pstar) := by
    refine hfrac.congr' ?_
    filter_upwards [h] with i hi
    obtain ⟨hopt, hz, hpi⟩ := hi
    have hpL : 0 < p i + E.κL := by linarith [E.κL_nonneg]
    have hir := (monetary_rate_bound hS hopt hz hA hpi).2.2
    exact (price_1123 (foc18_eq_zero hS hopt hz hpL) (foc19_eq_zero hS hopt hA hpL)
      hir.ne').symm
  refine ⟨hL, hH, hρ, hp, ?_⟩
  have hR := (hp.add_const E.κbar).div hp E.pstar_pos.ne'
  have hv : (E.pstar + E.κbar) / E.pstar = 1 + E.r := by
    have := E.r_pos.ne'
    have := E.κbar_pos.ne'
    unfold RiskEnv.pstar
    field_simp
  rwa [hv] at hR

/-! ### Instance: `u = 2√q`, `c = q` -/

/-- Nosal and Rocheteau (2011), §11.3 with numbers: `r = 1`, `σ = 1/3`, `π_H = 1/2`,
`κ_H = 7/36`, `κ_L = 0`. -/
noncomputable def sqrtEnv : RiskEnv where
  r := 1
  σ := 1 / 3
  πH := 1 / 2
  κH := 7 / 36
  κL := 0
  r_pos := one_pos
  σ_pos := by norm_num
  πH_pos := by norm_num
  πH_lt_one := by norm_num
  κL_nonneg := le_rfl
  κL_lt_κH := by norm_num

/-- Nosal and Rocheteau (2011), Ch 9 example `u = 2√q`, `c = q`: `M(q) = u'(q)/c'(q) = 1/√q`
for `q > 0`. -/
theorem sqrt_ratio {q : ℝ} (hq : 0 < q) : ratio NosalRocheteau.Environment.Examples.sqrtLinear q =
    1 / Real.sqrt q := by
  have hd := HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt hq.ne')
  have hu : HasDerivAt NosalRocheteau.Environment.Examples.sqrtLinear.u
      (2 * (1 / (2 * Real.sqrt q))) q := hd
  have hc : HasDerivAt NosalRocheteau.Environment.Examples.sqrtLinear.c 1 q := hasDerivAt_id q
  have hs := (Real.sqrt_pos.mpr hq).ne'
  rw [ratio, hu.deriv, hc.deriv]
  field_simp

/-- Nosal and Rocheteau (2011), §11.3 with `u = 2√q`, `c = q` and `sqrtEnv`: at `i = 1/4`, the
portfolio `A = 1`, `z = 8/81` is optimal at `p = 49/324`: a monetary equilibrium (liquid wealth
`1/4` and `4/9` in the two states). -/
theorem instance_isOpt :
    IsOpt sqrtEnv NosalRocheteau.Environment.Examples.sqrtLinear (1 / 4) (49 / 324) 1 (8 / 81) ∧
      tq NosalRocheteau.Environment.Examples.sqrtLinear (1 * (49 / 324 + sqrtEnv.κL) + 8 / 81) =
        1 / 4 ∧
      tq NosalRocheteau.Environment.Examples.sqrtLinear (1 * (49 / 324 + sqrtEnv.κH) + 8 / 81) =
        4 / 9 := by
  have hc : NosalRocheteau.Environment.Examples.sqrtLinear.c
      NosalRocheteau.Environment.Examples.sqrtLinear.qstar = 1 :=
    NosalRocheteau.Environment.Examples.sqrtLinear_qstar
  have hyL : (1 : ℝ) * (49 / 324 + sqrtEnv.κL) + 8 / 81 = 1 / 4 := by
    norm_num [sqrtEnv]
  have hyH : (1 : ℝ) * (49 / 324 + sqrtEnv.κH) + 8 / 81 = 4 / 9 := by
    norm_num [sqrtEnv]
  have tL : tq NosalRocheteau.Environment.Examples.sqrtLinear (1 / 4) = 1 / 4 := by
    rw [tq_of_lt (by rw [hc]; norm_num)]
    exact NosalRocheteau.Environment.Examples.sqrtLinear.cinv_c (q := 1 / 4) (by norm_num)
  have tH : tq NosalRocheteau.Environment.Examples.sqrtLinear (4 / 9) = 4 / 9 := by
    rw [tq_of_lt (by rw [hc]; norm_num)]
    exact NosalRocheteau.Environment.Examples.sqrtLinear.cinv_c (q := 4 / 9) (by norm_num)
  have rL : ratio NosalRocheteau.Environment.Examples.sqrtLinear (1 / 4) = 2 := by
    rw [sqrt_ratio (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have rH : ratio NosalRocheteau.Environment.Examples.sqrtLinear (4 / 9) = 3 / 2 := by
    rw [sqrt_ratio (by norm_num), show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨?_, by rw [hyL, tL], by rw [hyH, tH]⟩
  refine (isOpt_iff_foc NosalRocheteau.Environment.Examples.sqrtLinear_smooth
    (by norm_num [sqrtEnv]) zero_le_one (by norm_num) (by rw [hyL]; norm_num)).mpr ?_
  rw [hyL, hyH, tL, tH]
  unfold foc18 foc19
  rw [rL, rH]
  norm_num [sqrtEnv, RiskEnv.pstar, RiskEnv.κbar, RiskEnv.πL]

/-- Nosal and Rocheteau (2011), (11.22) p. 298 in the instance: `ρ = −7/288 < 0`. -/
theorem instance_rho :
    rho sqrtEnv NosalRocheteau.Environment.Examples.sqrtLinear (4 / 9) (1 / 4) = -7 / 288 := by
  rw [(rho_eq _ _).2, sqrt_ratio (by norm_num), sqrt_ratio (by norm_num),
    show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  norm_num [sqrtEnv, RiskEnv.πL]

/-- Nosal and Rocheteau (2011), (11.23)–(11.25) pp. 298–299 in the instance:
`p = ((1 + i)κ̄ + σρ)/(r − i) = 49/324`, and `R_a = 1 + κ̄/p = 81/49 > γ⁻¹ = 8/5`. -/
theorem instance_return_gt :
    ((1 + 1 / 4) * sqrtEnv.κbar + sqrtEnv.σ * (-7 / 288)) / (sqrtEnv.r - 1 / 4) =
        (49 / 324 : ℝ) ∧
      (1 + sqrtEnv.r) / (1 + 1 / 4) < (49 / 324 + sqrtEnv.κbar) / (49 / 324) := by
  norm_num [sqrtEnv, RiskEnv.κbar, RiskEnv.πL]

end NosalRocheteau.AssetPrices.RiskLiquidity

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The proportional surplus of liquid wealth and the concavity of the buyer's problem (11.40)

Nosal and Rocheteau (2011), Chapter 11, Section 11.5.1, pp. 306–308, eqs. (11.37)–(11.40), and
the appendix "Concavity of the Problem (11.40)", pp. 315–316.

**The surplus of liquid wealth.** With proportional bargaining (buyer share `θ ∈ (0, 1]`) a buyer
who can transfer liquid wealth `Ω` buys `q(Ω)` with `ω(q(Ω)) = min(ω(q*), Ω)`, where
`ω(q) = θ c(q) + (1 − θ) u(q)` ((11.37)–(11.38), `zP_qP_eq_min`, `eq_qP_iff`); the match surplus is
`S(Ω) = u(q(Ω)) − c(q(Ω))` (`S`, p. 311). `S` is concave on `[0, ∞)`, strictly concave and strictly
increasing on `[0, ω(q*)]`, constant beyond (`S_concaveOn`, `S_strictConcaveOn`,
`S_strictMonoOn`, `S_of_le`), so not strictly concave on `[0, ∞)` (`S_not_strictConcaveOn`).
Its derivative is `S'(Ω) = (u' − c')/(θ c' + (1 − θ) u')` at `q(Ω)` for every `Ω > 0`, including
the kink `ω(q*)` where it is `0` (`hasDerivAt_S`); with second derivatives (`C2Prefs`),
`S''(Ω) = Δ(q(Ω))` with `Δ = (u''c' − u'c'')/(θ c' + (1 − θ) u')³` (`hasDerivAt_liq_qP`).
The curvature hypothesis the book uses, `Δ < 0` (i.e. `u''c' − u'c'' < 0`), is not an extra
assumption: it follows from `u'' < 0`, `c'' ≥ 0`, `u', c' > 0` (`curv_neg`), and `u = 2√q`,
`c = q` is an instance (`sqrtLinear_curv`). The strict concavity itself is derivative-free.

**The buyer's problem (11.40).** `Ψ(a, z) = −iz − a r(p − p*) + σνθ S(z + (p + κ)a) +
σ(1 − ν)θ S(z)` (`Psi`) is jointly concave on `[0, ∞)²` (`Psi_concaveOn`) and strictly jointly
concave on `{z + (p + κ)a ≤ ω(q*)}` when `ν ∈ (0, 1)` (`Psi_strictConcaveOn`). Its partial
derivatives are the book's (`hasDerivAt_Psi_z`, `hasDerivAt_Psi_a`), its second partials
`Ψ_zz = σθ(νΔ + (1 − ν)Δᵘ)`, `Ψ_za = σνθ(p + κ)Δ`, `Ψ_aa = σνθ(p + κ)²Δ` (`hasDerivAt_PsiZ_z`,
`hasDerivAt_PsiZ_a`, `hasDerivAt_PsiA_a`), and `det H = (σθ)² ν (1 − ν)(p + κ)² Δ Δᵘ`
(`det_hessian`), positive iff `ν ∈ (0, 1)` (`det_hessian_pos_iff`). `Ψ_za < 0` and `Ψ_aa < 0`
need `ν > 0` (`hessian_za_neg_iff`, `hessian_aa_neg_iff`).

**Corrections (p. 316).** "If `p > p*`, then the buyer's problem has a unique solution" is false
at `ν = 1`: then `det H = 0` and, at `p = (1 + i)κ/(r − i) > p*`, `Ψ` depends on the portfolio
only through `z + (p + κ)a` (`Psi_nu_one_eq`), so every portfolio with `z + (p + κ)a = ω(q₁)` is
optimal (`isMaxOn_Psi_nu_one_iff`); with `u = 2√q`, `c = q`, `θ = 1/2`, `σ = 1`, `i = 1/2`,
`r = κ = 1`, `p = 3` both `(a, z) = (0, 7/18)` and `(7/72, 0)` are optimal
(`buyer_not_unique_nu_one`). The corrected statement: for `ν ∈ [0, 1)`, `i > 0` and `p > p*`
the solution is unique (`buyer_unique`; every solution has `z + (p + κ)a ≤ ω(q*)`,
`le_sat_of_isMaxOn_Psi`). **p. 315:** at `p = p*` (with `ν ∈ (0, 1)`, `i > 0`) the solutions are
exactly `z = ω(q^u)` with `q^u` given by the money-demand condition at rate `σ(1 − ν)` and
`a ≥ (ω(q*) − z)/(p* + κ)` — the printed "`z ∈ [θc(q*) + (1 − θ)u(q*) − z, +∞)`" is a misprint
for this set of `a` (`isMaxOn_Psi_pstar_iff`).
-/

namespace NosalRocheteau.AssetPrices.ProportionalSurplus

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Proportional
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PhaseLine NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.Proportional.Inverse

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), Ch 11, p. 311 (and (11.37)–(11.38), p. 306): the match surplus
as a function of the buyer's liquid wealth, `S(Ω) = u(q(Ω)) − c(q(Ω))`, with
`ω(q(Ω)) = min(ω(q*), Ω)`. -/
noncomputable def S (θ Ω : ℝ) : ℝ := P.surplus (qP P θ Ω)

/-- Nosal and Rocheteau (2011), Ch 11, (11.41)–(11.42), p. 307: the marginal value of liquid
wealth in a match, `(u'(q) − c'(q))/(θ c'(q) + (1 − θ) u'(q))`. -/
noncomputable def liq (θ q : ℝ) : ℝ :=
  (deriv P.u q - deriv P.c q) / (θ * deriv P.c q + (1 - θ) * deriv P.u q)

/-- Nosal and Rocheteau (2011), Ch 11, appendix, p. 316: `ω'(q) = θ c'(q) + (1 − θ) u'(q)`. -/
noncomputable def zP' (θ q : ℝ) : ℝ := θ * deriv P.c q + (1 - θ) * deriv P.u q

/-- Nosal and Rocheteau (2011), Ch 11, appendix, p. 316: the curvature
`Δ(q) = (u''(q)c'(q) − u'(q)c''(q))/(θ c'(q) + (1 − θ) u'(q))³`. -/
noncomputable def curv (hC : C2Prefs P) (θ q : ℝ) : ℝ :=
  (hC.u2 q * deriv P.c q - deriv P.u q * hC.c2 q) / zP' P θ q ^ 3

/-- Nosal and Rocheteau (2011), Ch 11, p. 307 and appendix p. 315: the buyer's objective (11.40),
`Ψ(a, z) = −iz − a r(p − p*) + σνθ S(z + (p + κ)a) + σ(1 − ν)θ S(z)`, `p* = κ/r`. -/
noncomputable def Psi (θ σ i r κ p ν a z : ℝ) : ℝ :=
  -i * z - a * (r * (p - κ / r)) + σ * ν * θ * S P θ (z + (p + κ) * a) +
    σ * (1 - ν) * θ * S P θ z

variable {P} {θ : ℝ}

/-! ### The surplus of liquid wealth -/

/-- Nosal and Rocheteau (2011), Ch 11, p. 307 (the buyer's share): `θ S(Ω)` is the buyer's
proportional surplus `propSb` of Ch 4. -/
theorem theta_mul_S (θ Ω : ℝ) : θ * S P θ Ω = propSb P θ Ω := rfl

/-- Nosal and Rocheteau (2011), Ch 11, (11.37)–(11.38), p. 306: `ω(q(Ω)) = min(ω(q*), Ω)` for
liquid wealth `Ω ≥ 0`. -/
theorem zP_qP_eq_min (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    zP P θ (qP P θ Ω) = min (zP P θ P.qstar) Ω := by
  rw [zP_qP h0 h1 hΩ, min_comm]

/-- Nosal and Rocheteau (2011), Ch 11, (11.37)–(11.38), p. 306: for `Ω ≥ 0`, a quantity
`q ∈ [0, q*]` solves `ω(q) = min(ω(q*), Ω)` iff `q = q(Ω)`. -/
theorem eq_qP_iff (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Ω q : ℝ} (hΩ : 0 ≤ Ω)
    (hq : q ∈ Set.Icc 0 P.qstar) : q = qP P θ Ω ↔ zP P θ q = min (zP P θ P.qstar) Ω := by
  constructor
  · rintro rfl
    exact zP_qP_eq_min h0 h1 hΩ
  · intro h
    rw [← zP_qP_eq_min h0 h1 hΩ] at h
    exact (zP_strictMonoOn_Icc h0 h1).injOn hq (qP_mem θ Ω) h

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: `S(Ω) = u(q*) − c(q*)` for `Ω ≥ ω(q*)`. -/
theorem S_of_le (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Ω : ℝ} (hΩ : zP P θ P.qstar ≤ Ω) :
    S P θ Ω = P.surplus P.qstar := by
  rw [S, qP_of_le h0 h1 hΩ]

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: `S(Ω) ≤ u(q*) − c(q*)`. -/
theorem S_le (θ Ω : ℝ) : S P θ Ω ≤ P.surplus P.qstar :=
  P.qstar_isMaxOn (Set.mem_Ici.mpr (qP_mem θ Ω).1)

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: `S(0) = 0`. -/
theorem S_zero (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : S P θ 0 = 0 := by
  have h := qP_zP (P := P) h0 h1 (q := 0) ⟨le_rfl, P.qstar_pos.le⟩
  rw [zP_zero] at h
  rw [S, h, P.surplus_zero]

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: `S` has the `SurplusShape` of the Ch 4/10 core,
with satiation at `ω(q*)`. -/
theorem S_surplusShape (h0 : 0 < θ) (h1 : θ ≤ 1) : SurplusShape (S P θ) (zP P θ P.qstar) where
  sat_pos := zP_qstar_pos h0.le h1
  strictConcaveOn := by
    refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have h := (propSb_strictConcaveOn (P := P) h0 h1).2 hx hy hxy ha hb hab
    simp only [smul_eq_mul, ← theta_mul_S] at h ⊢
    have h' : θ * (a * S P θ x + b * S P θ y) < θ * S P θ (a * x + b * y) := by linarith
    exact lt_of_mul_lt_mul_left h' h0.le
  monotoneOn := fun x hx y hy hxy =>
    P.surplus_strictMonoOn.monotoneOn (qP_mem θ x) (qP_mem θ y) (qP_monotone h0.le h1 hxy)
  continuousOn := (P.surplus_continuousOn.comp_continuous (qP_continuous h0.le h1)
    fun z => Set.mem_Ici.mpr (qP_mem θ z).1).continuousOn
  const z hz := by rw [S_of_le h0.le h1 hz, S_of_le h0.le h1 le_rfl]

/-- Nosal and Rocheteau (2011), Ch 11, p. 311 (T11.10): "the surplus `S(Ω)` … is concave". -/
theorem S_concaveOn (h0 : 0 < θ) (h1 : θ ≤ 1) : ConcaveOn ℝ (Set.Ici 0) (S P θ) :=
  (S_surplusShape h0 h1).concaveOn_Ici

/-- Nosal and Rocheteau (2011), Ch 11, p. 311 (T11.10): "and strictly concave if
`Ω < θ c(q*) + (1 − θ) u(q*)`" (on the closed interval `[0, ω(q*)]`). -/
theorem S_strictConcaveOn (h0 : 0 < θ) (h1 : θ ≤ 1) :
    StrictConcaveOn ℝ (Set.Icc 0 (zP P θ P.qstar)) (S P θ) :=
  (S_surplusShape h0 h1).strictConcaveOn

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: `S` is strictly increasing on `[0, ω(q*)]`. -/
theorem S_strictMonoOn (h0 : 0 < θ) (h1 : θ ≤ 1) :
    StrictMonoOn (S P θ) (Set.Icc 0 (zP P θ P.qstar)) :=
  (S_surplusShape h0 h1).strictMonoOn

/-- Nosal and Rocheteau (2011), Ch 11, p. 311 and appendix p. 315: `S` is concave but not
strictly concave on `[0, ∞)` (it is constant beyond `ω(q*)`). -/
theorem S_not_strictConcaveOn (h0 : 0 < θ) (h1 : θ ≤ 1) :
    ¬ StrictConcaveOn ℝ (Set.Ici 0) (S P θ) := by
  intro h
  set w := zP P θ P.qstar
  have hw := zP_qstar_pos (P := P) h0.le h1
  have hx : w ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hw.le
  have hy : w + 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
  have := h.2 hx hy (by linarith) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at this
  rw [S_of_le h0.le h1 le_rfl, S_of_le h0.le h1 (by linarith),
    S_of_le h0.le h1 (by linarith)] at this
  linarith

/-! ### The marginal value of liquid wealth -/

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `ω'(q) = θ c'(q) + (1 − θ) u'(q) > 0` for `q > 0`
and `θ ∈ (0, 1]`. -/
theorem zP'_pos (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    0 < zP' P θ q := by
  have hc := hS.deriv_c_pos hq
  have hu := hS.deriv_u_pos hq
  unfold zP'
  have : 0 ≤ (1 - θ) * deriv P.u q := mul_nonneg (by linarith) hu.le
  have : 0 < θ * deriv P.c q := mul_pos h0 hc
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `ω(q) = θ c(q) + (1 − θ) u(q)` has derivative
`ω'(q)` at `q > 0`. -/
theorem hasDerivAt_zP (hS : P.Smooth) (θ : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (zP P θ) (zP' P θ q) q :=
  ((hS.c_differentiableAt q hq).hasDerivAt.const_mul θ).add
    ((hS.u_differentiableAt q hq).hasDerivAt.const_mul (1 - θ))

/-- Nosal and Rocheteau (2011), Ch 11, p. 307 (and p. 17): at `q*` the marginal value of
liquidity is `0` (`u'(q*) = c'(q*)`). -/
theorem liq_qstar (hS : P.Smooth) (θ : ℝ) : liq P θ P.qstar = 0 := by
  rw [liq, hS.deriv_u_qstar, sub_self, zero_div]

/-- Nosal and Rocheteau (2011), Ch 11, (11.41)–(11.42), p. 307: in terms of `u'/c'`,
`(u' − c')/(θ c' + (1 − θ) u') = (u'/c' − 1)/(θ + (1 − θ) u'/c')`. -/
theorem liq_eq_ratio (hS : P.Smooth) (θ : ℝ) {q : ℝ} (hq : 0 < q) :
    liq P θ q = (ratio P q - 1) / (θ + (1 - θ) * ratio P q) := by
  have hc := (hS.deriv_c_pos hq).ne'
  rw [liq, ratio]
  rw [show deriv P.u q / deriv P.c q - 1 = (deriv P.u q - deriv P.c q) / deriv P.c q by
      field_simp,
    show θ + (1 - θ) * (deriv P.u q / deriv P.c q) =
      (θ * deriv P.c q + (1 - θ) * deriv P.u q) / deriv P.c q by field_simp,
    div_div_div_cancel_right₀ hc]

/-- Nosal and Rocheteau (2011), Ch 11, (11.41), (11.45), p. 309: the marginal value of liquidity
is strictly decreasing in `q > 0` (`u'/c'` is strictly decreasing). -/
theorem liq_strictAntiOn (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    StrictAntiOn (liq P θ) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [liq_eq_ratio hS θ hx, liq_eq_ratio hS θ hy]
  have hR := ratio_strictAntiOn (P := P) hS hx hy hxy
  have hRy : 0 < ratio P y := div_pos (hS.deriv_u_pos hy) (hS.deriv_c_pos hy)
  have hdx : 0 < θ + (1 - θ) * ratio P x := by
    have : 0 ≤ (1 - θ) * ratio P x := mul_nonneg (by linarith) (hRy.le.trans hR.le)
    linarith
  have hdy : 0 < θ + (1 - θ) * ratio P y := by
    have : 0 ≤ (1 - θ) * ratio P y := mul_nonneg (by linarith) hRy.le
    linarith
  rw [div_lt_div_iff₀ hdy hdx]
  have : (ratio P x - 1) * (θ + (1 - θ) * ratio P y) - (ratio P y - 1) * (θ + (1 - θ) *
    ratio P x) = ratio P x - ratio P y := by ring
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: the marginal value of liquidity is positive below
`q*`. -/
theorem liq_pos (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q)
    (hqs : q < P.qstar) : 0 < liq P θ q := by
  have := liq_strictAntiOn hS h0 h1 (Set.mem_Ioi.mpr hq) (Set.mem_Ioi.mpr P.qstar_pos) hqs
  rwa [liq_qstar hS] at this

/-- Nosal and Rocheteau (2011), Ch 11, (11.45), (11.48), p. 309–310 (= (4.43)): the Ch 4
proportional money-demand quantity solves `(u' − c')/(θ c' + (1 − θ) u') = i/(σθ)`. -/
theorem liq_qProp (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i : ℝ} (hσ : 0 < σ)
    (hi : 0 < i) (hA : 0 < σ * θ - i * (1 - θ)) :
    liq P θ (qProp P θ σ i) = i / (σ * θ) := by
  rw [liq, prop_foc_443 hS h0 h1 hσ hi hA, mul_comm θ σ]

/-- Nosal and Rocheteau (2011), Ch 11, (11.45), (11.48), pp. 309–310: the solution `q > 0` of
`(u' − c')/(θ c' + (1 − θ) u') = i/(σθ)` is unique, the Ch 4 quantity `qProp`. -/
theorem eq_qProp_of_liq (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i q : ℝ} (hσ : 0 < σ)
    (hi : 0 < i) (hA : 0 < σ * θ - i * (1 - θ)) (hq : 0 < q) (h : liq P θ q = i / (σ * θ)) :
    q = qProp P θ σ i :=
  (liq_strictAntiOn hS h0 h1).injOn (Set.mem_Ioi.mpr hq)
    (Set.mem_Ioi.mpr (qProp_mem hS hi hA).1) (by rw [h, liq_qProp hS h0 h1 hσ hi hA])

/-! ### The derivative of `S` -/

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: an inverse of `ω` on `[0, 2q*]`, which agrees
with `q(Ω)` up to `ω(q*)` and is differentiable across `ω(q*)` (used for the kink of `S`). -/
noncomputable def qE (P : DMPrefs) (θ Ω : ℝ) : ℝ := invQ (zP P θ) (2 * P.qstar) Ω

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `qE` lies in `[0, 2q*]`. -/
theorem qE_mem (θ Ω : ℝ) : qE P θ Ω ∈ Set.Icc 0 (2 * P.qstar) :=
  invQ_mem (by linarith [P.qstar_pos]) ((zP_continuousOn θ).mono Set.Icc_subset_Ici_self)
    (zP_zero θ) Ω

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `ω(qE(Ω)) = Ω` for `Ω ∈ [0, ω(2q*)]`. -/
theorem zP_qE (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Ω : ℝ} (hΩ : Ω ∈ Set.Icc 0 (zP P θ (2 * P.qstar))) :
    zP P θ (qE P θ Ω) = Ω :=
  f_invQ_of_mem (by linarith [P.qstar_pos]) ((zP_strictMonoOn h0 h1).mono Set.Icc_subset_Ici_self)
    ((zP_continuousOn θ).mono Set.Icc_subset_Ici_self) (zP_zero θ) hΩ

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `ω(q*) < ω(2q*)`. -/
theorem zP_qstar_lt (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : zP P θ P.qstar < zP P θ (2 * P.qstar) :=
  zP_strictMonoOn h0 h1 (Set.mem_Ici.mpr P.qstar_pos.le)
    (Set.mem_Ici.mpr (by linarith [P.qstar_pos])) (by linarith [P.qstar_pos])

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `qE = q(·)` on `(−∞, ω(q*)]`. -/
theorem qE_eq_qP (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Ω : ℝ} (hΩ : Ω ≤ zP P θ P.qstar) :
    qE P θ Ω = qP P θ Ω := by
  rcases le_or_gt Ω 0 with h | h
  · simp only [qE, qP, invQ, h, ↓reduceIte]
  · have hE := zP_qE (P := P) h0 h1 ⟨h.le, hΩ.trans (zP_qstar_lt h0 h1).le⟩
    have hP := zP_qP_of_le (P := P) h0 h1 h.le hΩ
    exact (zP_strictMonoOn h0 h1).injOn (Set.mem_Ici.mpr (qE_mem θ Ω).1)
      (Set.mem_Ici.mpr (qP_mem θ Ω).1) (by rw [hE, hP])

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `q(Ω) > 0` for `Ω > 0`. -/
theorem qP_pos (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Ω : ℝ} (hΩ : 0 < Ω) : 0 < qP P θ Ω := by
  rcases (qP_mem (P := P) θ Ω).1.lt_or_eq with h | h
  · exact h
  · have h2 := zP_qP (P := P) h0 h1 hΩ.le
    rw [← h, zP_zero] at h2
    have h3 : 0 < min Ω (zP P θ P.qstar) := lt_min hΩ (zP_qstar_pos (P := P) h0 h1)
    linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 307 ("`dq/dz = 1/ω'(q)`"): `qE` has derivative
`1/ω'(qE(Ω))` at `Ω ∈ (0, ω(2q*))`. -/
theorem hasDerivAt_qE (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {Ω : ℝ}
    (hΩ : Ω ∈ Set.Ioo 0 (zP P θ (2 * P.qstar))) :
    HasDerivAt (qE P θ) (zP' P θ (qE P θ Ω))⁻¹ Ω := by
  have hE := zP_qE (P := P) h0.le h1 ⟨hΩ.1.le, hΩ.2.le⟩
  have hpos : 0 < qE P θ Ω := by
    rcases (qE_mem (P := P) θ Ω).1.lt_or_eq with h | h
    · exact h
    · rw [← h, zP_zero] at hE
      linarith [hΩ.1]
  refine HasDerivAt.of_local_left_inverse
    ((invQ_continuous (by linarith [P.qstar_pos])
      ((zP_strictMonoOn h0.le h1).mono Set.Icc_subset_Ici_self)
      ((zP_continuousOn θ).mono Set.Icc_subset_Ici_self) (zP_zero θ)).continuousAt)
    (hasDerivAt_zP hS θ hpos) (zP'_pos hS h0 h1 hpos).ne' ?_
  filter_upwards [Ioo_mem_nhds hΩ.1 hΩ.2] with y hy
  exact zP_qE h0.le h1 ⟨hy.1.le, hy.2.le⟩

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: for `Ω ∈ (0, ω(q*))`, `q(·)` has derivative
`1/ω'(q(Ω))`. -/
theorem hasDerivAt_qP (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {Ω : ℝ}
    (hΩ : Ω ∈ Set.Ioo 0 (zP P θ P.qstar)) :
    HasDerivAt (qP P θ) (zP' P θ (qP P θ Ω))⁻¹ Ω := by
  have h := hasDerivAt_qE hS h0 h1 ⟨hΩ.1, hΩ.2.trans (zP_qstar_lt h0.le h1)⟩
  rw [qE_eq_qP h0.le h1 hΩ.2.le] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Iic_mem_nhds hΩ.2] with y (hy : y ≤ _)
  exact (qE_eq_qP h0.le h1 hy).symm

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: from the left of `ω(q*)` (inclusive), `S` has
derivative `(u' − c')/ω'` at `q(Ω)`. -/
theorem hasDerivWithinAt_S_Iic (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {Ω : ℝ}
    (hΩ : Ω ∈ Set.Ioc 0 (zP P θ P.qstar)) :
    HasDerivWithinAt (S P θ) (liq P θ (qP P θ Ω)) (Set.Iic (zP P θ P.qstar)) Ω := by
  have hE := hasDerivAt_qE hS h0 h1 ⟨hΩ.1, hΩ.2.trans_lt (zP_qstar_lt h0.le h1)⟩
  have heq := qE_eq_qP (P := P) h0.le h1 hΩ.2
  have hq := qP_pos (P := P) h0.le h1 hΩ.1
  rw [heq] at hE
  have hsur : HasDerivAt P.surplus (deriv P.u (qE P θ Ω) - deriv P.c (qE P θ Ω))
      (qE P θ Ω) := by
    rw [heq]
    exact (hS.u_differentiableAt _ hq).hasDerivAt.sub (hS.c_differentiableAt _ hq).hasDerivAt
  have hc := hsur.comp Ω hE
  rw [heq, ← div_eq_mul_inv] at hc
  exact hc.hasDerivWithinAt.congr_of_mem (fun y (hy : y ≤ _) => by
    simp only [S, Function.comp_apply, qE_eq_qP h0.le h1 hy]) hΩ.2

/-- Nosal and Rocheteau (2011), Ch 11, p. 307 and appendix p. 315: for every `Ω > 0`,
`S'(Ω) = (u'(q) − c'(q))/(θ c'(q) + (1 − θ) u'(q))` at `q = q(Ω)` (the book's `[·]⁺`: it is `0`
from `ω(q*)` on, and `S` is differentiable at the kink `ω(q*)`). -/
theorem hasDerivAt_S (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {Ω : ℝ} (hΩ : 0 < Ω) :
    HasDerivAt (S P θ) (liq P θ (qP P θ Ω)) Ω := by
  rcases lt_trichotomy Ω (zP P θ P.qstar) with hlt | heq | hgt
  · exact (hasDerivWithinAt_S_Iic hS h0 h1 ⟨hΩ, hlt.le⟩).hasDerivAt (Iic_mem_nhds hlt)
  · have hL := hasDerivWithinAt_S_Iic hS h0 h1 ⟨hΩ, heq.le⟩
    rw [qP_of_le h0.le h1 heq.ge, liq_qstar hS] at hL ⊢
    have hR : HasDerivWithinAt (S P θ) 0 (Set.Ici (zP P θ P.qstar)) Ω :=
      (hasDerivWithinAt_const Ω _ (P.surplus P.qstar)).congr_of_mem
        (fun y (hy : _ ≤ y) => S_of_le h0.le h1 hy) (Set.mem_Ici.mpr heq.ge)
    have hU := hL.union hR
    rw [Set.Iic_union_Ici] at hU
    exact hasDerivWithinAt_univ.mp hU
  · rw [qP_of_le h0.le h1 hgt.le, liq_qstar hS]
    refine (hasDerivAt_const Ω (P.surplus P.qstar)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with y (hy : _ < y)
    exact S_of_le h0.le h1 hy.le

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315 (concavity, supergradient form): for
`Ω > 0` and `Ω' ≥ 0`, `S(Ω') ≤ S(Ω) + S'(Ω)(Ω' − Ω)`. -/
theorem S_le_tangent (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {Ω Ω' : ℝ} (hΩ : 0 < Ω)
    (hΩ' : 0 ≤ Ω') : S P θ Ω' ≤ S P θ Ω + liq P θ (qP P θ Ω) * (Ω' - Ω) := by
  have hd := hasDerivAt_S hS h0 h1 hΩ
  have hc := S_concaveOn (P := P) h0 h1
  rcases lt_trichotomy Ω' Ω with h | h | h
  · have hs := hc.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hΩ') (Set.mem_Ici.mpr hΩ.le) h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    nlinarith
  · rw [h]; simp
  · have hs := hc.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hΩ.le) (Set.mem_Ici.mpr hΩ') h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    nlinarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 311 (strict concavity, tangent form): for
`Ω ∈ (0, ω(q*)]` and `Ω' ∈ [0, ω(q*)]`, `Ω' ≠ Ω`, `S(Ω') < S(Ω) + S'(Ω)(Ω' − Ω)`. -/
theorem S_lt_tangent (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {Ω Ω' : ℝ}
    (hΩ : Ω ∈ Set.Ioc 0 (zP P θ P.qstar)) (hΩ' : Ω' ∈ Set.Icc 0 (zP P θ P.qstar))
    (hne : Ω' ≠ Ω) : S P θ Ω' < S P θ Ω + liq P θ (qP P θ Ω) * (Ω' - Ω) := by
  have hd := hasDerivAt_S hS h0 h1 hΩ.1
  have hc := S_strictConcaveOn (P := P) h0 h1
  have hm : Ω ∈ Set.Icc 0 (zP P θ P.qstar) := ⟨hΩ.1.le, hΩ.2⟩
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := hc.lt_slope_of_hasDerivAt hΩ' hm h hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h)] at hs
    nlinarith
  · have hs := hc.slope_lt_of_hasDerivAt hm hΩ' h hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h)] at hs
    nlinarith

/-! ### Second derivatives and the curvature `Δ` -/

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316: with second derivatives (`C2Prefs`),
the marginal value of liquidity `(u' − c')/ω'` has derivative
`((u'' − c'')ω' − (u' − c')ω'')/ω'²` at `q > 0`. -/
theorem hasDerivAt_liq (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : 0 < q) :
    HasDerivAt (liq P θ) (((hC.u2 q - hC.c2 q) * zP' P θ q - (deriv P.u q - deriv P.c q) *
      (θ * hC.c2 q + (1 - θ) * hC.u2 q)) / zP' P θ q ^ 2) q := by
  have hn := (hC.hasDerivAt_deriv_u q hq).sub (hC.hasDerivAt_deriv_c q hq)
  have hd := ((hC.hasDerivAt_deriv_c q hq).const_mul θ).add
    ((hC.hasDerivAt_deriv_u q hq).const_mul (1 - θ))
  exact hn.div hd (zP'_pos hS h0 h1 hq).ne'

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316: under `C2Prefs`, the marginal value of
liquidity is continuous on `(0, ∞)`. -/
theorem liq_continuousOn (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    ContinuousOn (liq P θ) (Set.Ioi 0) := fun _ hq =>
  (hasDerivAt_liq hS hC h0 h1 hq).continuousAt.continuousWithinAt

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316: `S''(Ω) = Δ(q(Ω))` for
`Ω ∈ (0, ω(q*))`, with `Δ = (u''c' − u'c'')/(θ c' + (1 − θ) u')³`. -/
theorem hasDerivAt_liq_qP (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {Ω : ℝ}
    (hΩ : Ω ∈ Set.Ioo 0 (zP P θ P.qstar)) :
    HasDerivAt (fun Ω => liq P θ (qP P θ Ω)) (curv P hC θ (qP P θ Ω)) Ω := by
  have hq := qP_pos (P := P) h0.le h1 hΩ.1
  have h := (hasDerivAt_liq hS hC h0 h1 hq).comp Ω (hasDerivAt_qP hS h0 h1 hΩ)
  refine h.congr_deriv ?_
  have hz := (zP'_pos hS h0 h1 hq).ne'
  rw [curv]
  unfold zP' at hz ⊢
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316: the curvature `Δ` is negative. The book
uses `Δ < 0`; it is not an extra hypothesis: `u'' < 0`, `c'' ≥ 0` and `u', c' > 0` give
`u''c' − u'c'' < 0`. -/
theorem curv_neg (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : 0 < q) : curv P hC θ q < 0 := by
  have hc := hS.deriv_c_pos hq
  have hu := hS.deriv_u_pos hq
  have hu2 := hC.u2_neg q hq
  have hc2 := hC.c2_nonneg hS hq
  have hz := zP'_pos hS h0 h1 hq
  rw [curv]
  refine div_neg_of_neg_of_pos ?_ (pow_pos hz 3)
  nlinarith [mul_nonneg hu.le hc2]

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316 (non-vacuity): for `u = 2√q`, `c = q`
the curvature is negative. -/
theorem sqrtLinear_curv (h0 : 0 < θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    curv Examples.sqrtLinear sqrtLinear_C2 θ q < 0 :=
  curv_neg Examples.sqrtLinear_smooth sqrtLinear_C2 h0 h1 hq

/-! ### The buyer's objective (11.40): concavity -/

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: the region
`{(a, z) : a, z ≥ 0, z + (p + κ)a ≤ ω(q*)}` where `q < q*` (closed version). -/
def region (P : DMPrefs) (θ p κ : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 + (p + κ) * x.1 ≤ zP P θ P.qstar}

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: "the objective function `Ψ(a, z)` is
concave" on `[0, ∞)²` (for `ν ∈ [0, 1]`, `σ ≥ 0`, `p + κ ≥ 0`). -/
theorem Psi_concaveOn (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν : ℝ} (hσ : 0 ≤ σ) (hν0 : 0 ≤ ν)
    (hν1 : ν ≤ 1) (hpk : 0 ≤ p + κ) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2) := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), ?_⟩
  rintro ⟨a₁, z₁⟩ ⟨ha₁, hz₁⟩ ⟨a₂, z₂⟩ ⟨ha₂, hz₂⟩ s t hs ht hst
  simp only [Set.mem_Ici] at ha₁ hz₁ ha₂ hz₂
  simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
  have hc := S_concaveOn (P := P) h0 h1
  have hΩ := hc.2 (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ z₁ + (p + κ) * a₁))
    (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ z₂ + (p + κ) * a₂)) hs ht hst
  have hz := hc.2 (Set.mem_Ici.mpr hz₁) (Set.mem_Ici.mpr hz₂) hs ht hst
  simp only [smul_eq_mul] at hΩ hz
  rw [show s * (z₁ + (p + κ) * a₁) + t * (z₂ + (p + κ) * a₂) =
    s * z₁ + t * z₂ + (p + κ) * (s * a₁ + t * a₂) by ring] at hΩ
  have hA : 0 ≤ σ * ν * θ := by positivity
  have hB : 0 ≤ σ * (1 - ν) * θ := mul_nonneg (mul_nonneg hσ (by linarith)) h0.le
  have e1 := mul_le_mul_of_nonneg_left hΩ hA
  have e2 := mul_le_mul_of_nonneg_left hz hB
  simp only [Psi]
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: the region `z + (p + κ)a ≤ ω(q*)` is
convex. -/
theorem convex_region (θ p κ : ℝ) : Convex ℝ (region P θ p κ) := by
  rintro ⟨a₁, z₁⟩ ⟨ha₁, hz₁, h₁⟩ ⟨a₂, z₂⟩ ⟨ha₂, hz₂, h₂⟩ s t hs ht hst
  simp only at ha₁ hz₁ h₁ ha₂ hz₂ h₂
  refine ⟨?_, ?_, ?_⟩ <;> simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
  · positivity
  · positivity
  · have e1 := mul_le_mul_of_nonneg_left h₁ hs
    have e2 := mul_le_mul_of_nonneg_left h₂ ht
    have : s * zP P θ P.qstar + t * zP P θ P.qstar = zP P θ P.qstar := by
      rw [← add_mul, hst, one_mul]
    nlinarith

/-- Nosal and Rocheteau (2011), Ch 11, appendix pp. 315–316 (corrected): for `ν ∈ (0, 1)`,
`σ > 0` and `p + κ > 0`, `Ψ` is strictly jointly concave on `{z + (p + κ)a ≤ ω(q*)}`. The
proof is derivative-free (strict concavity of `S` below `ω(q*)`). -/
theorem Psi_strictConcaveOn (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν : ℝ} (hσ : 0 < σ)
    (hν0 : 0 < ν) (hν1 : ν < 1) (hpk : 0 < p + κ) :
    StrictConcaveOn ℝ (region P θ p κ) (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2) := by
  refine ⟨convex_region θ p κ, ?_⟩
  rintro ⟨a₁, z₁⟩ ⟨ha₁, hz₁, h₁⟩ ⟨a₂, z₂⟩ ⟨ha₂, hz₂, h₂⟩ hxy s t hs ht hst
  simp only at ha₁ hz₁ h₁ ha₂ hz₂ h₂
  simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
  have hc := S_strictConcaveOn (P := P) h0 h1
  have m₁ : z₁ + (p + κ) * a₁ ∈ Set.Icc 0 (zP P θ P.qstar) := ⟨by positivity, h₁⟩
  have m₂ : z₂ + (p + κ) * a₂ ∈ Set.Icc 0 (zP P θ P.qstar) := ⟨by positivity, h₂⟩
  have n₁ : z₁ ∈ Set.Icc 0 (zP P θ P.qstar) := ⟨hz₁, by nlinarith⟩
  have n₂ : z₂ ∈ Set.Icc 0 (zP P θ P.qstar) := ⟨hz₂, by nlinarith⟩
  have hΩ := hc.concaveOn.2 m₁ m₂ hs.le ht.le hst
  have hz := hc.concaveOn.2 n₁ n₂ hs.le ht.le hst
  simp only [smul_eq_mul] at hΩ hz
  have harg : s * (z₁ + (p + κ) * a₁) + t * (z₂ + (p + κ) * a₂) =
      s * z₁ + t * z₂ + (p + κ) * (s * a₁ + t * a₂) := by ring
  rw [harg] at hΩ
  have hA : 0 < σ * ν * θ := by positivity
  have hB : 0 < σ * (1 - ν) * θ := mul_pos (mul_pos hσ (by linarith)) h0
  have e1 := mul_le_mul_of_nonneg_left hΩ hA.le
  have e2 := mul_le_mul_of_nonneg_left hz hB.le
  simp only [Psi]
  by_cases hzz : z₁ = z₂
  · subst hzz
    have hne : z₁ + (p + κ) * a₁ ≠ z₁ + (p + κ) * a₂ := by
      intro h
      apply hxy
      have : a₁ = a₂ := by
        have := mul_left_cancel₀ hpk.ne' (add_left_cancel h)
        exact this
      rw [this]
    have hs' := hc.2 m₁ m₂ hne hs ht hst
    simp only [smul_eq_mul] at hs'
    rw [harg] at hs'
    have e3 := mul_lt_mul_of_pos_left hs' hA
    nlinarith
  · have hs' := hc.2 n₁ n₂ hzz hs ht hst
    simp only [smul_eq_mul] at hs'
    have e3 := mul_lt_mul_of_pos_left hs' hB
    nlinarith

/-! ### Partial derivatives and the Hessian -/

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: the partial derivative
`Ψ_z = −i + σνθ S'(z + (p + κ)a) + σ(1 − ν)θ S'(z)`. -/
noncomputable def PsiZ (P : DMPrefs) (θ σ i κ p ν a z : ℝ) : ℝ :=
  -i + σ * ν * θ * liq P θ (qP P θ (z + (p + κ) * a)) + σ * (1 - ν) * θ * liq P θ (qP P θ z)

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: the partial derivative
`Ψ_a = −r(p − p*) + σνθ S'(z + (p + κ)a)(p + κ)`. -/
noncomputable def PsiA (P : DMPrefs) (θ σ r κ p ν a z : ℝ) : ℝ :=
  -(r * (p - κ / r)) + σ * ν * θ * liq P θ (qP P θ (z + (p + κ) * a)) * (p + κ)

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: `Ψ_z` is the derivative of `Ψ` in `z`
(at `z > 0`, `z + (p + κ)a > 0`). -/
theorem hasDerivAt_Psi_z (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν a z : ℝ}
    (hz : 0 < z) (hΩ : 0 < z + (p + κ) * a) :
    HasDerivAt (fun z' => Psi P θ σ i r κ p ν a z') (PsiZ P θ σ i κ p ν a z) z := by
  have hA := (hasDerivAt_S hS h0 h1 hΩ).comp_add_const z ((p + κ) * a)
  have h := ((((hasDerivAt_id z).const_mul (-i)).sub_const (a * (r * (p - κ / r)))).add
    (hA.const_mul (σ * ν * θ))).add ((hasDerivAt_S hS h0 h1 hz).const_mul (σ * (1 - ν) * θ))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · simp only [PsiZ]
    ring
  · simp only [Psi, id, Pi.add_apply]

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: `Ψ_a` is the derivative of `Ψ` in `a`
(at `z + (p + κ)a > 0`). -/
theorem hasDerivAt_Psi_a (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν a z : ℝ}
    (hΩ : 0 < z + (p + κ) * a) :
    HasDerivAt (fun a' => Psi P θ σ i r κ p ν a' z) (PsiA P θ σ r κ p ν a z) a := by
  have hl : HasDerivAt (fun a' => z + (p + κ) * a') ((p + κ) * 1) a :=
    ((hasDerivAt_id a).const_mul (p + κ)).const_add z
  have hA := (hasDerivAt_S hS h0 h1 hΩ).comp a hl
  have h := ((((hasDerivAt_id a).mul_const (r * (p - κ / r))).const_sub (-i * z)).add
    (hA.const_mul (σ * ν * θ))).add_const (σ * (1 - ν) * θ * S P θ z)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · simp only [PsiA]
    ring
  · simp only [Psi, Function.comp_apply, id, Pi.add_apply]

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315:
`Ψ_zz = σνθΔ + σ(1 − ν)θΔᵘ` (`Δ` at `q`, `Δᵘ` at `qᵘ`), for `z` and `z + (p + κ)a` in
`(0, ω(q*))`. -/
theorem hasDerivAt_PsiZ_z (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1)
    {σ i κ p ν a z : ℝ} (hz : z ∈ Set.Ioo 0 (zP P θ P.qstar))
    (hΩ : z + (p + κ) * a ∈ Set.Ioo 0 (zP P θ P.qstar)) :
    HasDerivAt (fun z' => PsiZ P θ σ i κ p ν a z')
      (σ * ν * θ * curv P hC θ (qP P θ (z + (p + κ) * a)) +
        σ * (1 - ν) * θ * curv P hC θ (qP P θ z)) z := by
  have hA := (hasDerivAt_liq_qP hS hC h0 h1 hΩ).comp_add_const z ((p + κ) * a)
  have h := (((hA.const_mul (σ * ν * θ)).const_add (-i)).add
    ((hasDerivAt_liq_qP hS hC h0 h1 hz).const_mul (σ * (1 - ν) * θ)))
  exact h

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: `Ψ_za = σνθ(p + κ)Δ`. -/
theorem hasDerivAt_PsiZ_a (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1)
    {σ i κ p ν a z : ℝ} (hΩ : z + (p + κ) * a ∈ Set.Ioo 0 (zP P θ P.qstar)) :
    HasDerivAt (fun a' => PsiZ P θ σ i κ p ν a' z)
      (σ * ν * θ * (p + κ) * curv P hC θ (qP P θ (z + (p + κ) * a))) a := by
  have hl : HasDerivAt (fun a' => z + (p + κ) * a') ((p + κ) * 1) a :=
    ((hasDerivAt_id a).const_mul (p + κ)).const_add z
  have hA := (hasDerivAt_liq_qP hS hC h0 h1 hΩ).comp a hl
  have h := ((hA.const_mul (σ * ν * θ)).const_add (-i)).add_const
    (σ * (1 - ν) * θ * liq P θ (qP P θ z))
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only [PsiZ, Function.comp_apply]

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: `Ψ_az = σνθ(p + κ)Δ = Ψ_za`. -/
theorem hasDerivAt_PsiA_z (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1)
    {σ r κ p ν a z : ℝ} (hΩ : z + (p + κ) * a ∈ Set.Ioo 0 (zP P θ P.qstar)) :
    HasDerivAt (fun z' => PsiA P θ σ r κ p ν a z')
      (σ * ν * θ * (p + κ) * curv P hC θ (qP P θ (z + (p + κ) * a))) z := by
  have hA := (hasDerivAt_liq_qP hS hC h0 h1 hΩ).comp_add_const z ((p + κ) * a)
  have h := ((hA.const_mul (σ * ν * θ)).mul_const (p + κ)).const_add (-(r * (p - κ / r)))
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only [PsiA]

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: `Ψ_aa = σνθ(p + κ)²Δ`. -/
theorem hasDerivAt_PsiA_a (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1)
    {σ r κ p ν a z : ℝ} (hΩ : z + (p + κ) * a ∈ Set.Ioo 0 (zP P θ P.qstar)) :
    HasDerivAt (fun a' => PsiA P θ σ r κ p ν a' z)
      (σ * ν * θ * (p + κ) ^ 2 * curv P hC θ (qP P θ (z + (p + κ) * a))) a := by
  have hl : HasDerivAt (fun a' => z + (p + κ) * a') ((p + κ) * 1) a :=
    ((hasDerivAt_id a).const_mul (p + κ)).const_add z
  have hA := (hasDerivAt_liq_qP hS hC h0 h1 hΩ).comp a hl
  have h := ((hA.const_mul (σ * ν * θ)).mul_const (p + κ)).const_add (-(r * (p - κ / r)))
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only [PsiA, Function.comp_apply]

/-- Nosal and Rocheteau (2011), Ch 11, appendix pp. 315–316: the Hessian of `Ψ` in `(a, z)`,
`[[Ψ_aa, Ψ_az], [Ψ_za, Ψ_zz]]`, in terms of `Δ` (informed match) and `Δᵘ` (uninformed). -/
def hessian (θ σ ν p κ Δ Δu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![σ * ν * θ * (p + κ) ^ 2 * Δ, σ * ν * θ * (p + κ) * Δ;
    σ * ν * θ * (p + κ) * Δ, σ * ν * θ * Δ + σ * (1 - ν) * θ * Δu]

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316: "`det H = (σθ)² ν(1 − ν)(p + κ)² Δ Δᵘ`". -/
theorem det_hessian (θ σ ν p κ Δ Δu : ℝ) :
    (hessian θ σ ν p κ Δ Δu).det = (σ * θ) ^ 2 * ν * (1 - ν) * (p + κ) ^ 2 * Δ * Δu := by
  rw [hessian, Matrix.det_fin_two_of]
  ring

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316 (corrected): with `Δ, Δᵘ < 0`,
`σθ ≠ 0` and `p + κ ≠ 0`, `det H > 0` iff `ν ∈ (0, 1)`; the printed "`det H > 0`" fails at
`ν ∈ {0, 1}`. -/
theorem det_hessian_pos_iff {θ σ ν p κ Δ Δu : ℝ} (hσθ : σ * θ ≠ 0) (hpk : p + κ ≠ 0)
    (hΔ : Δ < 0) (hΔu : Δu < 0) :
    0 < (hessian θ σ ν p κ Δ Δu).det ↔ 0 < ν ∧ ν < 1 := by
  rw [det_hessian]
  have hK : 0 < (σ * θ) ^ 2 * (p + κ) ^ 2 * (Δ * Δu) := by
    have := mul_pos_of_neg_of_neg hΔ hΔu
    positivity
  rw [show (σ * θ) ^ 2 * ν * (1 - ν) * (p + κ) ^ 2 * Δ * Δu =
    ((σ * θ) ^ 2 * (p + κ) ^ 2 * (Δ * Δu)) * (ν * (1 - ν)) by ring]
  rw [mul_pos_iff_of_pos_left hK]
  constructor
  · intro h
    rcases lt_or_ge 0 ν with hν | hν
    · exact ⟨hν, by nlinarith⟩
    · nlinarith
  · rintro ⟨h0, h1⟩
    exact mul_pos h0 (by linarith)

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316: at `ν = 1`, `det H = 0`. -/
theorem det_hessian_nu_one (θ σ p κ Δ Δu : ℝ) : (hessian θ σ 1 p κ Δ Δu).det = 0 := by
  rw [det_hessian]
  ring

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315 (corrected): with `σθ(p + κ) > 0` and
`Δ < 0`, `Ψ_za = σνθ(p + κ)Δ < 0` iff `ν > 0` (the printed "`Ψ_za < 0`" needs `ν > 0`). -/
theorem hessian_za_neg_iff {θ σ ν p κ Δ Δu : ℝ} (hk : 0 < σ * θ * (p + κ)) (hΔ : Δ < 0) :
    hessian θ σ ν p κ Δ Δu 1 0 < 0 ↔ 0 < ν := by
  simp only [hessian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [show σ * ν * θ * (p + κ) * Δ = ν * (σ * θ * (p + κ) * (-Δ)) * (-1) by ring]
  have hk' : 0 < σ * θ * (p + κ) * (-Δ) := mul_pos hk (by linarith)
  constructor
  · intro h
    by_contra hν
    have : ν * (σ * θ * (p + κ) * (-Δ)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hν) hk'.le
    linarith
  · intro hν
    have := mul_pos hν hk'
    linarith

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315 (corrected): with `σθ > 0`,
`p + κ ≠ 0` and `Δ < 0`, `Ψ_aa = σνθ(p + κ)²Δ < 0` iff `ν > 0`. -/
theorem hessian_aa_neg_iff {θ σ ν p κ Δ Δu : ℝ} (hk : 0 < σ * θ) (hpk : p + κ ≠ 0)
    (hΔ : Δ < 0) : hessian θ σ ν p κ Δ Δu 0 0 < 0 ↔ 0 < ν := by
  simp only [hessian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  have hp2 : 0 < (p + κ) ^ 2 := by positivity
  rw [show σ * ν * θ * (p + κ) ^ 2 * Δ = ν * (σ * θ * (p + κ) ^ 2 * (-Δ)) * (-1) by ring]
  have hk' : 0 < σ * θ * (p + κ) ^ 2 * (-Δ) := mul_pos (mul_pos hk hp2) (by linarith)
  constructor
  · intro h
    by_contra hν
    have : ν * (σ * θ * (p + κ) ^ 2 * (-Δ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hν) hk'.le
    linarith
  · intro hν
    have := mul_pos hν hk'
    linarith

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: `Ψ_zz < 0` for every `ν ∈ [0, 1]`
(with `σθ > 0`, `Δ, Δᵘ < 0`). -/
theorem hessian_zz_neg {θ σ ν p κ Δ Δu : ℝ} (hk : 0 < σ * θ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hΔ : Δ < 0) (hΔu : Δu < 0) : hessian θ σ ν p κ Δ Δu 1 1 < 0 := by
  simp only [hessian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases hν0.lt_or_eq with h | h
  · have e1 : σ * ν * θ * Δ < 0 := by
      have := mul_pos hk h
      nlinarith
    have e2 : σ * (1 - ν) * θ * Δu ≤ 0 := by
      have := mul_nonneg hk.le (by linarith : (0 : ℝ) ≤ 1 - ν)
      nlinarith
    linarith
  · subst h
    nlinarith

/-! ### The buyer's problem: optimal portfolios -/

/-- Nosal and Rocheteau (2011), Ch 11, (11.40), p. 307: an optimal portfolio on `[0, ∞)²` is
optimal in `z` for its `a`. -/
theorem isMaxOn_snd {F : ℝ → ℝ → ℝ} {a z : ℝ} (ha : 0 ≤ a)
    (h : IsMaxOn (fun x : ℝ × ℝ => F x.1 x.2) (Set.Ici 0 ×ˢ Set.Ici 0) (a, z)) :
    IsMaxOn (fun z' => F a z') (Set.Ici 0) z :=
  isMaxOn_iff.mpr fun z' hz' => isMaxOn_iff.mp h (a, z') ⟨Set.mem_Ici.mpr ha, hz'⟩

/-- Nosal and Rocheteau (2011), Ch 11, (11.40), p. 307: an optimal portfolio on `[0, ∞)²` is
optimal in `a` for its `z`. -/
theorem isMaxOn_fst {F : ℝ → ℝ → ℝ} {a z : ℝ} (hz : 0 ≤ z)
    (h : IsMaxOn (fun x : ℝ × ℝ => F x.1 x.2) (Set.Ici 0 ×ˢ Set.Ici 0) (a, z)) :
    IsMaxOn (fun a' => F a' z) (Set.Ici 0) a :=
  isMaxOn_iff.mpr fun a' ha' => isMaxOn_iff.mp h (a', z) ⟨ha', Set.mem_Ici.mpr hz⟩

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315 ("we can restrict our attention to
portfolios such that `z + (p + κ)a < θc(q*) + (1 − θ)u(q*)`", closed form): for `i > 0` and
`p > p*` every optimal portfolio has `z + (p + κ)a ≤ ω(q*)`. -/
theorem le_sat_of_isMaxOn_Psi (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν a z : ℝ}
    (hi : 0 < i) (hp : 0 < r * (p - κ / r)) (hpk : 0 < p + κ) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hmax : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (a, z)) :
    z + (p + κ) * a ≤ zP P θ P.qstar := by
  by_contra hgt
  push Not at hgt
  set w := zP P θ P.qstar with hw_def
  have hw := zP_qstar_pos (P := P) h0.le h1
  have hm := isMaxOn_iff.mp hmax
  rcases ha.lt_or_eq with ha' | ha'
  · set ε := min a ((z + (p + κ) * a - w) / (p + κ))
    have hε : 0 < ε := lt_min ha' (div_pos (by linarith) hpk)
    have hεa : ε ≤ a := min_le_left _ _
    have hεb : (p + κ) * ε ≤ z + (p + κ) * a - w := by
      have := min_le_right a ((z + (p + κ) * a - w) / (p + κ))
      rw [le_div_iff₀ hpk] at this
      linarith
    have h2 := hm (a - ε, z) ⟨Set.mem_Ici.mpr (by linarith), Set.mem_Ici.mpr hz⟩
    simp only [Psi] at h2
    rw [S_of_le h0.le h1 (show w ≤ z + (p + κ) * (a - ε) by nlinarith),
      S_of_le h0.le h1 hgt.le] at h2
    nlinarith [mul_pos hε hp]
  · subst ha'
    simp only [mul_zero, add_zero] at hgt
    have h2 := hm (0, w) ⟨Set.mem_Ici.mpr le_rfl, Set.mem_Ici.mpr hw.le⟩
    simp only [Psi, mul_zero, add_zero, zero_mul, sub_zero] at h2
    rw [S_of_le h0.le h1 le_rfl, S_of_le h0.le h1 hgt.le] at h2
    nlinarith [mul_pos hi (sub_pos.mpr hgt)]

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316 (`ν = 0`, "uniqueness holds trivially"):
with `ν = 0`, `i > 0` and `p > p*`, an optimal portfolio holds no asset and its real balances
solve the money-demand problem `max −iz + σθ S(z)`. -/
theorem isMaxOn_Psi_nu_zero {σ i r κ p a z : ℝ}
    (hp : 0 < r * (p - κ / r)) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hmax : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p 0 x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (a, z)) :
    a = 0 ∧ IsMaxOn (reduced i σ (propSb P θ)) (Set.Ici 0) z := by
  have hm := isMaxOn_iff.mp hmax
  have hPsi : ∀ a' z', Psi P θ σ i r κ p 0 a' z' =
      reduced i σ (propSb P θ) z' - a' * (r * (p - κ / r)) := by
    intro a' z'
    simp only [Psi, reduced, ← theta_mul_S]
    ring
  refine ⟨?_, isMaxOn_iff.mpr fun z' hz' => ?_⟩
  · by_contra hne
    have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
    have h2 := hm (0, z) ⟨Set.mem_Ici.mpr le_rfl, Set.mem_Ici.mpr hz⟩
    simp only [hPsi] at h2
    nlinarith [mul_pos ha' hp]
  · have h2 := hm (0, z') ⟨Set.mem_Ici.mpr le_rfl, hz'⟩
    have h3 := hm (a, z) ⟨Set.mem_Ici.mpr ha, Set.mem_Ici.mpr hz⟩
    simp only [hPsi] at h2 h3
    have h4 : 0 ≤ a * (r * (p - κ / r)) := mul_nonneg ha hp.le
    linarith

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316 (corrected): for `ν ∈ [0, 1)`, `i > 0`,
`σ > 0` and `p > p*` the buyer's problem (11.40) has at most one solution. -/
theorem buyer_unique (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν : ℝ} (hσ : 0 < σ) (hν0 : 0 ≤ ν)
    (hν1 : ν < 1) (hi : 0 < i) (hp : 0 < r * (p - κ / r)) (hpk : 0 < p + κ) {x y : ℝ × ℝ}
    (hx : x ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (hy : y ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
    (hmx : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2) (Set.Ici 0 ×ˢ Set.Ici 0) x)
    (hmy : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2) (Set.Ici 0 ×ˢ Set.Ici 0) y) :
    x = y := by
  obtain ⟨a₁, z₁⟩ := x
  obtain ⟨a₂, z₂⟩ := y
  obtain ⟨ha₁, hz₁⟩ := hx
  obtain ⟨ha₂, hz₂⟩ := hy
  simp only [Set.mem_Ici] at ha₁ hz₁ ha₂ hz₂
  rcases hν0.lt_or_eq with hν | hν
  · have hsub : region P θ p κ ⊆ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) :=
      fun x hx => ⟨Set.mem_Ici.mpr hx.1, Set.mem_Ici.mpr hx.2.1⟩
    have m₁ : ((a₁, z₁) : ℝ × ℝ) ∈ region P θ p κ :=
      ⟨ha₁, hz₁, le_sat_of_isMaxOn_Psi h0 h1 hi hp hpk ha₁ hz₁ hmx⟩
    have m₂ : ((a₂, z₂) : ℝ × ℝ) ∈ region P θ p κ :=
      ⟨ha₂, hz₂, le_sat_of_isMaxOn_Psi h0 h1 hi hp hpk ha₂ hz₂ hmy⟩
    exact (Psi_strictConcaveOn h0 h1 hσ hν hν1 hpk).eq_of_isMaxOn (hmx.on_subset hsub)
      (hmy.on_subset hsub) m₁ m₂
  · subst hν
    obtain ⟨e₁, r₁⟩ := isMaxOn_Psi_nu_zero hp ha₁ hz₁ hmx
    obtain ⟨e₂, r₂⟩ := isMaxOn_Psi_nu_zero hp ha₂ hz₂ hmy
    rw [e₁, e₂, isMaxOn_reduced_unique (propSb_surplusShape h0 h1) hi hσ hz₁ hz₂ r₁ r₂]

/-- Nosal and Rocheteau (2011), Ch 11, (11.40) and p. 309: with `ν = 1` and the asset price
`p` that equalises the costs of holding the asset and money, `r(p − p*) = i(p + κ)`, the
objective depends on the portfolio only through liquid wealth `z + (p + κ)a`. -/
theorem Psi_nu_one_eq {σ i r κ p : ℝ} (hpr : r * (p - κ / r) = i * (p + κ)) (a z : ℝ) :
    Psi P θ σ i r κ p 1 a z = demandObj (propSb P θ) σ i (z + (p + κ) * a) := by
  simp only [Psi, demandObj, ← theta_mul_S, hpr]
  ring

/-- Nosal and Rocheteau (2011), Ch 11, p. 309 and appendix p. 316: with `ν = 1` and
`r(p − p*) = i(p + κ)`, a portfolio is optimal iff its liquid wealth is `ω(q₁)`, `q₁` the
solution of (11.45): optimal portfolios are not unique. -/
theorem isMaxOn_Psi_nu_one_iff (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p a z : ℝ}
    (hσ : 0 < σ) (hi : 0 < i) (hA : 0 < σ * θ - i * (1 - θ))
    (hpr : r * (p - κ / r) = i * (p + κ)) (hpk : 0 ≤ p + κ) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p 1 x.1 x.2) (Set.Ici 0 ×ˢ Set.Ici 0) (a, z) ↔
      z + (p + κ) * a = zP P θ (qProp P θ σ i) := by
  have hΩ : 0 ≤ z + (p + κ) * a := by positivity
  rw [← prop_isMaxOn_demand_iff hS h0 h1 hσ hi hA hΩ]
  constructor
  · intro h
    refine isMaxOn_iff.mpr fun Ω' hΩ' => ?_
    have := isMaxOn_iff.mp h (0, Ω') ⟨Set.mem_Ici.mpr le_rfl, hΩ'⟩
    simp only [Psi_nu_one_eq hpr, mul_zero, add_zero] at this
    exact this
  · intro h
    refine isMaxOn_iff.mpr fun x hx => ?_
    have h₁ : 0 ≤ x.1 := hx.1
    have h₂ : 0 ≤ x.2 := hx.2
    simp only [Psi_nu_one_eq hpr]
    exact isMaxOn_iff.mp h _ (Set.mem_Ici.mpr (by positivity))

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: `√(1/9) = 1/3`. -/
theorem sqrt_one_ninth : Real.sqrt (1 / 9) = 1 / 3 := by
  rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316 (**printed error**: "if `p > p*`, then the
buyer's problem has a unique solution"): counterexample with `ν = 1`. For `u = 2√q`, `c = q`,
`θ = 1/2`, `σ = 1`, `i = 1/2`, `r = κ = 1` and `p = 3 > p* = 1` (the price `(1 + i)κ/(r − i)`),
both `(a, z) = (0, 7/18)` and `(7/72, 0)` solve (11.40). -/
theorem buyer_not_unique_nu_one :
    (1 : ℝ) / 1 < 3 ∧
    IsMaxOn (fun x : ℝ × ℝ => Psi Examples.sqrtLinear (1 / 2) 1 (1 / 2) 1 1 3 1 x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (0, 7 / 18) ∧
    IsMaxOn (fun x : ℝ × ℝ => Psi Examples.sqrtLinear (1 / 2) 1 (1 / 2) 1 1 3 1 x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (7 / 72, 0) ∧
    ((0 : ℝ), (7 : ℝ) / 18) ≠ (7 / 72, 0) := by
  have hq : zP Examples.sqrtLinear (1 / 2) (qProp Examples.sqrtLinear (1 / 2) 1 (1 / 2)) =
      7 / 18 := by
    rw [qProp_sqrtLinear_half]
    change (1 / 2 : ℝ) * (1 / 9) + (1 - 1 / 2) * (2 * Real.sqrt (1 / 9)) = 7 / 18
    rw [sqrt_one_ninth]
    norm_num
  have key := fun (a z : ℝ) (ha : 0 ≤ a) (hz : 0 ≤ z) =>
    isMaxOn_Psi_nu_one_iff (P := Examples.sqrtLinear) (θ := 1 / 2) (σ := 1) (i := 1 / 2)
      (r := 1) (κ := 1) (p := 3) Examples.sqrtLinear_smooth (by norm_num) (by norm_num)
      one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hz
  refine ⟨by norm_num, (key 0 (7 / 18) le_rfl (by norm_num)).mpr ?_,
    (key (7 / 72) 0 (by norm_num) le_rfl).mpr ?_, ?_⟩
  · rw [hq]; norm_num
  · rw [hq]; norm_num
  · intro h
    have := congrArg Prod.fst h
    norm_num at this

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315 (**misprint corrected**): at `p = p*`,
with `ν ∈ (0, 1)`, `i > 0` and money valued in uninformed matches
(`σ(1 − ν)θ − i(1 − θ) > 0`), a portfolio solves (11.40) iff `z = ω(qᵘ)`, `qᵘ` given by
`(u' − c')/ω' = i/(σ(1 − ν)θ)`, and `a ∈ [(ω(q*) − z)/(p* + κ), +∞)` (printed:
"`z ∈ [θc(q*) + (1 − θ)u(q*) − z, +∞)`"). -/
theorem isMaxOn_Psi_pstar_iff (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ ν a z : ℝ}
    (hσ : 0 < σ) (hν0 : 0 < ν) (hν1 : ν < 1) (hi : 0 < i) (hpk : 0 < κ / r + κ)
    (hA : 0 < σ * (1 - ν) * θ - i * (1 - θ)) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ (κ / r) ν x.1 x.2) (Set.Ici 0 ×ˢ Set.Ici 0)
        (a, z) ↔
      z = zP P θ (qProp P θ (σ * (1 - ν)) i) ∧ (zP P θ P.qstar - z) / (κ / r + κ) ≤ a := by
  set σ' := σ * (1 - ν) with hσ'_def
  have hσ' : 0 < σ' := mul_pos hσ (by linarith)
  set g := demandObj (propSb P θ) σ' i with hg_def
  set zu := zP P θ (qProp P θ σ' i) with hzu_def
  set w := zP P θ P.qstar with hw_def
  have hw := zP_qstar_pos (P := P) h0.le h1
  have hm0 := qProp_mem (θ := θ) (σ := σ') hS hi hA
  have hzu : 0 ≤ zu := by
    rw [hzu_def, ← zP_zero (P := P) θ]
    exact (zP_strictMonoOn (P := P) h0.le h1).monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hm0.1.le) hm0.1.le
  have hgmax : IsMaxOn g (Set.Ici 0) zu := (prop_isMaxOn_demand_iff hS h0 h1 hσ' hi hA hzu).mpr rfl
  have hPsi : ∀ a' z', Psi P θ σ i r κ (κ / r) ν a' z' =
      g z' + σ * ν * θ * S P θ (z' + (κ / r + κ) * a') := by
    intro a' z'
    simp only [Psi, hg_def, demandObj, ← theta_mul_S, sub_self, mul_zero, hσ'_def]
    ring
  have hcoef : 0 < σ * ν * θ := by positivity
  have hiff : (w - z) / (κ / r + κ) ≤ a ↔ w ≤ z + (κ / r + κ) * a := by
    rw [div_le_iff₀ hpk]
    constructor <;> intro h <;> linarith
  rw [hiff]
  constructor
  · intro hmax
    have hm := isMaxOn_iff.mp hmax
    have ha0 : 0 ≤ w / (κ / r + κ) := div_nonneg hw.le hpk.le
    have h2 := hm (w / (κ / r + κ), zu) ⟨Set.mem_Ici.mpr ha0, Set.mem_Ici.mpr hzu⟩
    simp only [hPsi] at h2
    rw [S_of_le h0.le h1 (show w ≤ zu + (κ / r + κ) * (w / (κ / r + κ)) by
      rw [mul_div_cancel₀ _ hpk.ne']; linarith)] at h2
    have hS' := S_le (P := P) θ (z + (κ / r + κ) * a)
    have h3 := mul_le_mul_of_nonneg_left hS' hcoef.le
    have hgz : g zu ≤ g z := by linarith
    have hzmax : IsMaxOn g (Set.Ici 0) z :=
      isMaxOn_iff.mpr fun z' hz' => (isMaxOn_iff.mp hgmax z' hz').trans hgz
    have hzeq : z = zu := (prop_isMaxOn_demand_iff hS h0 h1 hσ' hi hA hz).mp hzmax
    refine ⟨hzeq, ?_⟩
    have hgeq : g z = g zu := by rw [hzeq]
    have h4 : P.surplus P.qstar ≤ S P θ (z + (κ / r + κ) * a) := by
      have : σ * ν * θ * P.surplus P.qstar ≤ σ * ν * θ * S P θ (z + (κ / r + κ) * a) := by
        linarith
      exact le_of_mul_le_mul_left this hcoef
    by_contra hlt
    push Not at hlt
    have hΩ0 : 0 ≤ z + (κ / r + κ) * a := by positivity
    have h5 := S_strictMonoOn (P := P) h0 h1 ⟨hΩ0, hlt.le⟩ ⟨hw.le, le_rfl⟩ hlt
    rw [S_of_le h0.le h1 le_rfl] at h5
    linarith
  · rintro ⟨rfl, hΩ⟩
    refine isMaxOn_iff.mpr fun x hx => ?_
    simp only [hPsi]
    rw [S_of_le h0.le h1 hΩ]
    have h₁ := isMaxOn_iff.mp hgmax x.2 hx.2
    have h₂ := mul_le_mul_of_nonneg_left (S_le (P := P) θ (x.2 + (κ / r + κ) * x.1)) hcoef.le
    linarith

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: for `p > p*` and `i > 0` (any `ν`),
every optimal portfolio has `z + (p + κ)a < ω(q*)` strictly ("which implies that `q < q*`"). -/
theorem lt_sat_of_isMaxOn_Psi (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν a z : ℝ}
    (hi : 0 < i) (hp : 0 < r * (p - κ / r)) (hpk : 0 < p + κ) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hmax : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (a, z)) :
    z + (p + κ) * a < zP P θ P.qstar := by
  have hle := le_sat_of_isMaxOn_Psi h0 h1 hi hp hpk ha hz hmax
  refine lt_of_le_of_ne hle fun heq => ?_
  have hw := zP_qstar_pos (P := P) h0.le h1
  have hΩ : 0 < z + (p + κ) * a := by rw [heq]; exact hw
  have hq : qP P θ (z + (p + κ) * a) = P.qstar := qP_of_le h0.le h1 heq.ge
  rcases ha.lt_or_eq with ha' | ha'
  · have hloc := (isMaxOn_fst hz hmax).isLocalMax (Ici_mem_nhds ha')
    have hd := hloc.hasDerivAt_eq_zero (hasDerivAt_Psi_a hS h0 h1 hΩ)
    simp only [PsiA, hq, liq_qstar hS] at hd
    linarith
  · subst ha'
    simp only [mul_zero, add_zero] at heq hq hΩ
    have hloc := (isMaxOn_snd le_rfl hmax).isLocalMax (Ici_mem_nhds hΩ)
    have hd := hloc.hasDerivAt_eq_zero (hasDerivAt_Psi_z hS h0 h1 (a := 0) hΩ (by simpa using hΩ))
    simp only [PsiZ, mul_zero, add_zero, hq, liq_qstar hS] at hd
    linarith

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: "If `i > 0`, then `q = q*` if and only if
`p = p*`" (at an optimal portfolio, `ν ∈ (0, 1)`, `p ≥ p*`, money valued in uninformed
matches). -/
theorem qP_eq_qstar_iff (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν a z : ℝ}
    (hσ : 0 < σ) (hν0 : 0 < ν) (hν1 : ν < 1) (hi : 0 < i) (hr : 0 < r) (hκ : 0 < κ)
    (hpp : κ / r ≤ p) (hA : 0 < σ * (1 - ν) * θ - i * (1 - θ)) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hmax : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (a, z)) :
    qP P θ (z + (p + κ) * a) = P.qstar ↔ p = κ / r := by
  have hpk : 0 < p + κ := by have := div_pos hκ hr; linarith
  constructor
  · intro hq
    by_contra hne
    have hp : 0 < r * (p - κ / r) := mul_pos hr (by
      have := lt_of_le_of_ne hpp (Ne.symm hne); linarith)
    have hlt := lt_sat_of_isMaxOn_Psi hS h0 h1 hi hp hpk ha hz hmax
    have h2 := qP_strictMonoOn (P := P) h0.le h1 ⟨by positivity, hlt.le⟩
      ⟨(zP_qstar_pos h0.le h1).le, le_rfl⟩ hlt
    rw [hq, qP_of_le h0.le h1 le_rfl] at h2
    exact lt_irrefl _ h2
  · intro hp
    subst hp
    obtain ⟨-, hΩ⟩ := (isMaxOn_Psi_pstar_iff hS h0 h1 hσ hν0 hν1 hi hpk hA ha hz).mp hmax
    rw [div_le_iff₀ hpk] at hΩ
    exact qP_of_le h0.le h1 (by linarith)

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: "for all `(a, z)` such that
`z + (p + κ)a ≥ θc(q*) + (1 − θ)u(q*)`, `q = q*` and `Ψ_a(a, z) = −r(p − p*)`". -/
theorem PsiA_of_le (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {σ r κ p ν a z : ℝ}
    (hΩ : zP P θ P.qstar ≤ z + (p + κ) * a) :
    qP P θ (z + (p + κ) * a) = P.qstar ∧ PsiA P θ σ r κ p ν a z = -(r * (p - κ / r)) := by
  have hq := qP_of_le h0 h1 hΩ
  refine ⟨hq, ?_⟩
  simp only [PsiA, hq, liq_qstar hS]
  ring

end NosalRocheteau.AssetPrices.ProportionalSurplus

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Endogenous recognizability, information and liquidity

Nosal and Rocheteau (2011), Chapter 11, Section 11.5 "Endogenous Recognizability, Information,
and Liquidity", pp. 305–313, eqs. (11.37)–(11.51).

A seller can pay `ψ > 0` to recognise genuine claims on the real asset; `ν` is the fraction of
informed sellers. Buyers bargain proportionally (share `θ ∈ (0, 1)`), `ω(q) = θc(q) + (1 − θ)u(q)`,
`S(Ω) = u(q(Ω)) − c(q(Ω))` (`ProportionalSurplus`).

**Equilibrium (pp. 306–308).** The CM problem (11.9) with the DM value (11.39) reduces to (11.40)
(`cm_objective_eq`). Its first-order conditions (11.41)–(11.42) are necessary and sufficient
(`isMaxOn_iff_foc`, wherever the buyer holds money or `ν = 1`); a solution exists only if
`p ≥ p*` (`pstar_le_of_isMaxOn`). The seller's choice (11.43) gives (11.44)
(`seller_choice_iff`). A stationary symmetric equilibrium is `IsEquilibrium` ((11.37) with
`a = A`, (11.38), buyer optimality, (11.44)).

**Recognizable assets, `ν = 1` (pp. 308–309).** `q₁` solves (11.45) (`liq_qProp`),
`p₁ = (1 + i)κ/(r − i)` (`p1_identity`), `z₁ = ω(q₁) − (p₁ + κ)A` (11.46). `z₁` is strictly
decreasing in `i` (`z1_strictAntiOn`), tends to `ω(q*) − (p* + κ)A` as `i → 0`
(`tendsto_z1_zero`) and to `−∞` as `i → r` (`tendsto_z1_r`); if `(p* + κ)A < ω(q*)` there is
`ī ∈ (0, r)` with `z₁ > 0` iff `i < ī` (`exists_ibar`, intermediate value theorem). The monetary
equilibrium with `ν = 1` exists iff `ψ ≤ ψ₁` (11.47) (`isEquilibrium_one_iff`), and is the only
`ν = 1` equilibrium with valued money (`isEquilibrium_one_unique`); `ψ₁ > 0` (`psi1_pos`). For
`i ≥ ī` it is nonmonetary, priced by (11.42) at equality with `ω(q) = (p + κ)A`
(`isEquilibrium_one_nonmonetary_iff`, `not_isEquilibrium_one_monetary`), and if
`(p* + κ)A ≥ ω(q*)` money is never valued and `q = q*` (`z1_neg_of_le`,
`isEquilibrium_one_satiated_iff`). The book's implicit hypothesis: money is valued under (4.43)
for every `i < r`, `σθ − r(1 − θ) ≥ 0` (`wedge_pos`).

**Unrecognizable assets, `ν = 0` (pp. 309–310).** `q₀ᵘ` solves (11.48), `p₀ = p*`, `z₀ = ω(q₀ᵘ)`;
the equilibrium exists iff `ψ ≥ ψ₀` (11.49) (`isEquilibrium_zero_iff`) and is the only `ν = 0`
equilibrium with valued money (`isEquilibrium_zero_unique`). As `i → 0`, `q₀ᵘ, q₀ → q*` and
`ψ₀ → 0` (`tendsto_q0u`, `tendsto_q0`, `tendsto_psi0`): the Friedman rule.

**Multiplicity (pp. 310–312).** If the `ν = 1` monetary equilibrium exists, (11.50) and (11.51)
hold (`ineq_1150`, `ineq_1151`), so `ψ₀ < ψ₁` (`psi0_lt_psi1`) and for `ψ ∈ [ψ₀, ψ₁]` both
equilibria exist (`multiple_equilibria`). The two special cases: `i → 0` with
`(p* + κ)A < ω(q*)` (`tendsto_psi1`, `special_case_one`) and `(p* + κ)A ≥ ω(q*)`
(`special_case_two`).

**Corrections (p. 311).** The deviant uninformed seller's quantity in the first special case is
`q₁ᵘ = ω⁻¹(z₁) → ω⁻¹[ω(q*) − (p* + κ)A]`, not the printed `ω⁻¹[(p* + κ)A]`
(`tendsto_qu1`, `printed_qu1_limit_wrong`). "`q₀ᵘ = ω⁻¹(z₀) = q*`" and "`ψ₀ = 0`" hold only in
the limit `i → 0`: for every `i > 0`, `q₀ᵘ < q*` and `ψ₀ > 0` (`q0u_lt_qstar`, `psi0_pos`).
-/

namespace NosalRocheteau.AssetPrices.Recognizability

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Proportional
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PhaseLine NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.AssetPrices.ProportionalSurplus

/-! ### The buyer's problem (11.39)–(11.42) -/

/-- Nosal and Rocheteau (2011), Ch 11, (11.39), p. 307: the buyer's DM value with portfolio
`(a, z)`, `σνθ[u(q) − c(q)] + σ(1 − ν)θ[u(qᵘ) − c(qᵘ)] + z + a(p + κ) + W^b(0, 0)`. -/
noncomputable def Vb (P : DMPrefs) (θ σ κ p ν W0 a z : ℝ) : ℝ :=
  σ * ν * θ * P.surplus (qP P θ (z + (p + κ) * a)) + σ * (1 - ν) * θ * P.surplus (qP P θ z) +
    z + a * (p + κ) + W0

/-- Nosal and Rocheteau (2011), Ch 11, (11.9), (11.39)–(11.40), p. 307: with `β = 1/(1 + r)` and
`γ = β(1 + i)`, the CM portfolio objective `−pa − γz + βV^b(a, z)` is `β[Ψ(a, z) + W^b(0, 0)]`,
`Ψ` the objective of (11.40). -/
theorem cm_objective_eq (P : DMPrefs) {θ σ i r κ p ν W0 : ℝ} (hr : 0 < r) (a z : ℝ) :
    -p * a - (1 / (1 + r) * (1 + i)) * z + 1 / (1 + r) * Vb P θ σ κ p ν W0 a z =
      1 / (1 + r) * (Psi P θ σ i r κ p ν a z + W0) := by
  have h1 : (1 + r) ≠ 0 := by linarith
  simp only [Vb, Psi, S]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 11, (11.39), p. 307: "`u(q) − ω(q) = θ[u(q) − c(q)]`", the
buyer's share of the match surplus (Ch 4 core `u_sub_zP`). -/
theorem u_sub_omega (P : DMPrefs) (θ q : ℝ) : P.u q - zP P θ q = θ * P.surplus q :=
  u_sub_zP θ q

/-- Nosal and Rocheteau (2011), Ch 11, (11.41), p. 307: the first-order condition for real
balances, `−i/(σθ) + ν S'(q) + (1 − ν) S'(qᵘ) ≤ 0`, with equality if `z > 0`. -/
def Foc1141 (P : DMPrefs) (θ σ i ν q qu z : ℝ) : Prop :=
  -(i / (σ * θ)) + ν * liq P θ q + (1 - ν) * liq P θ qu ≤ 0 ∧
    (0 < z → -(i / (σ * θ)) + ν * liq P θ q + (1 - ν) * liq P θ qu = 0)

/-- Nosal and Rocheteau (2011), Ch 11, (11.42), p. 307: the first-order condition for the real
asset, `−r(p − p*)/(σθ(p + κ)) + ν S'(q) ≤ 0`, with equality if `a > 0`. -/
def Foc1142 (P : DMPrefs) (θ σ r κ p ν q a : ℝ) : Prop :=
  -(r * (p - κ / r) / (σ * θ * (p + κ))) + ν * liq P θ q ≤ 0 ∧
    (0 < a → -(r * (p - κ / r) / (σ * θ * (p + κ))) + ν * liq P θ q = 0)

/-- Nosal and Rocheteau (2011), Ch 11, pp. 307–308: rescaling a Kuhn–Tucker condition by a
positive factor. -/
theorem kkt_scale_iff {k L : ℝ} (hk : 0 < k) (c : Prop) :
    (L ≤ 0 ∧ (c → L = 0)) ↔ (k * L ≤ 0 ∧ (c → k * L = 0)) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mul_nonpos_of_nonneg_of_nonpos hk.le h1, fun hc => by rw [h2 hc, mul_zero]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, fun hc => (mul_eq_zero.mp (h2 hc)).resolve_left hk.ne'⟩

/-- Nosal and Rocheteau (2011), Ch 11, pp. 307–308 ("condition (11.41) is satisfied with an
equality if `z > 0`"): a maximiser `x ≥ 0` of `g` on `[0, ∞)` with derivative `G` has `G ≤ 0`,
and `G = 0` if `x > 0`. -/
theorem kkt_of_isMaxOn {g : ℝ → ℝ} {x G : ℝ} (hx : 0 ≤ x) (hmax : IsMaxOn g (Set.Ici 0) x)
    (hd : HasDerivAt g G x) : G ≤ 0 ∧ (0 < x → G = 0) := by
  have hpos : 0 < x → G = 0 := fun h => (hmax.isLocalMax (Ici_mem_nhds h)).hasDerivAt_eq_zero hd
  refine ⟨?_, hpos⟩
  rcases hx.lt_or_eq with h | h
  · rw [hpos h]
  · subst h
    have hred : reduced 0 1 g = g := by
      funext y
      simp only [reduced, zero_mul, neg_zero, one_mul, zero_add]
    have := mul_rightDeriv_le_of_isMaxOn le_rfl (hred ▸ hmax) hd.hasDerivWithinAt
    linarith

namespace EqmDef

variable (P : DMPrefs) (θ σ i r κ A ψ q qu z p ν : ℝ)

/-- Nosal and Rocheteau (2011), Ch 11, p. 308: a stationary symmetric equilibrium
`(q, qᵘ, z, p, ν)`: (11.37) with `a = A`, (11.38), the buyer's portfolio `(A, z)` solves (11.40)
(equivalently (11.41)–(11.42), `isMaxOn_iff_foc`), and the measure of informed sellers satisfies
(11.44). -/
structure IsEquilibrium : Prop where
  nu_mem : ν ∈ Set.Icc (0 : ℝ) 1
  z_nonneg : 0 ≤ z
  eq_1137 : q = qP P θ (z + (p + κ) * A)
  eq_1138 : qu = qP P θ z
  buyer : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2) (Set.Ici 0 ×ˢ Set.Ici 0) (A, z)
  seller_informed : 0 < ν → σ * (1 - θ) * P.surplus qu ≤ -ψ + σ * (1 - θ) * P.surplus q
  seller_uninformed : ν < 1 → -ψ + σ * (1 - θ) * P.surplus q ≤ σ * (1 - θ) * P.surplus qu

end EqmDef

open EqmDef

variable {P : DMPrefs} {θ : ℝ}

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: `S(Ω) ≥ 0`. -/
theorem S_nonneg (θ Ω : ℝ) : 0 ≤ S P θ Ω := by
  have hm := qP_mem (P := P) θ Ω
  have := P.surplus_strictMonoOn.monotoneOn ⟨le_rfl, P.qstar_pos.le⟩ hm hm.1
  rw [P.surplus_zero] at this
  exact this

/-- Nosal and Rocheteau (2011), Ch 11, p. 307 (as p. 288 for (11.5)): the buyer's problem (11.40)
has a solution only if `r(p − p*) ≥ 0` (else holding more of the asset is profitable without
bound). -/
theorem pstar_le_of_isMaxOn (h0 : 0 ≤ θ) {σ i r κ p ν a z : ℝ} (hσ : 0 ≤ σ)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hz : 0 ≤ z)
    (hmax : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (a, z)) :
    0 ≤ r * (p - κ / r) := by
  by_contra hneg
  push Not at hneg
  set K := r * (p - κ / r)
  set V := Psi P θ σ i r κ p ν a z
  have hK : 0 < -K := by linarith
  set a' := (|V| + |i * z| + 1) / (-K) with ha'_def
  have ha' : 0 ≤ a' := div_nonneg (by positivity) hK.le
  have hprod : a' * (-K) = |V| + |i * z| + 1 := div_mul_cancel₀ _ hK.ne'
  have h2 := isMaxOn_iff.mp hmax (a', z) ⟨Set.mem_Ici.mpr ha', Set.mem_Ici.mpr hz⟩
  have e1 := mul_nonneg (mul_nonneg (mul_nonneg hσ hν0) h0)
    (S_nonneg (P := P) θ (z + (p + κ) * a'))
  have e2 := mul_nonneg (mul_nonneg (mul_nonneg hσ (by linarith : (0 : ℝ) ≤ 1 - ν)) h0)
    (S_nonneg (P := P) θ z)
  have h3 : -i * z - a' * K ≤ Psi P θ σ i r κ p ν a' z := by
    simp only [Psi]
    linarith
  have h4 := le_abs_self V
  have h5 := le_abs_self (i * z)
  have h2' : Psi P θ σ i r κ p ν a' z ≤ V := h2
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, (11.43)–(11.44), p. 308: a fraction `ν ∈ [0, 1]` of
informed sellers is optimal for the sellers (the payoff `ν(−ψ + X) + (1 − ν)Y` of informed
`X = σ(1 − θ)[u(q) − c(q)]` and uninformed `Y = σ(1 − θ)[u(qᵘ) − c(qᵘ)]` sellers is maximal
over `[0, 1]`) iff (11.44): `ν = 1` if `−ψ + X > Y`, `ν = 0` if `<`, any `ν` if `=`. -/
theorem seller_choice_iff {ψ X Y ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    IsMaxOn (fun v => v * (-ψ + X) + (1 - v) * Y) (Set.Icc 0 1) ν ↔
      (0 < ν → Y ≤ -ψ + X) ∧ (ν < 1 → -ψ + X ≤ Y) := by
  obtain ⟨hν0, hν1⟩ := hν
  constructor
  · intro hmax
    have h0 := isMaxOn_iff.mp hmax 0 ⟨le_rfl, zero_le_one⟩
    have h1 := isMaxOn_iff.mp hmax 1 ⟨zero_le_one, le_rfl⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hc
      push Not at hc
      nlinarith
    · by_contra hc
      push Not at hc
      nlinarith
  · rintro ⟨hA, hB⟩
    refine isMaxOn_iff.mpr fun v hv => ?_
    obtain ⟨hv0, hv1⟩ := hv
    rcases lt_trichotomy (-ψ + X) Y with h | h | h
    · have hν : ν = 0 := by
        by_contra hne
        have := hA (lt_of_le_of_ne hν0 (Ne.symm hne))
        linarith
      subst hν
      nlinarith
    · rw [h]
      ring_nf
      exact le_refl _
    · have hν : ν = 1 := by
        by_contra hne
        have := hB (lt_of_le_of_ne hν1 hne)
        linarith
      subst hν
      nlinarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: with `ν = 1` the uninformed matches carry no
weight, and `Ψ` has derivative `Ψ_z` in `z` wherever `z + (p + κ)a > 0` (also at `z = 0`). -/
theorem hasDerivAt_Psi_z_one (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p a z : ℝ}
    (hΩ : 0 < z + (p + κ) * a) :
    HasDerivAt (fun z' => Psi P θ σ i r κ p 1 a z') (PsiZ P θ σ i κ p 1 a z) z := by
  have hA := (hasDerivAt_S hS h0 h1 hΩ).comp_add_const z ((p + κ) * a)
  have h := (((hasDerivAt_id z).const_mul (-i)).sub_const (a * (r * (p - κ / r)))).add
    (hA.const_mul (σ * 1 * θ))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · simp only [PsiZ]
    ring
  · simp only [Psi, id, Pi.add_apply]
    ring

/-- Nosal and Rocheteau (2011), Ch 11, (11.41)–(11.42), p. 307: "the first-order (necessary and
sufficient) conditions". For a portfolio `(a, z) ≥ 0` with liquid wealth `z + (p + κ)a > 0` and
either `z > 0` or `ν = 1` (where `S'(qᵘ)` at `qᵘ = 0` is not needed), `(a, z)` solves (11.40) iff
(11.41) and (11.42) hold. -/
theorem isMaxOn_iff_foc (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν a z : ℝ}
    (hσ : 0 < σ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hpk : 0 < p + κ) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hΩ : 0 < z + (p + κ) * a) (hzν : 0 < z ∨ ν = 1) :
    IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2) (Set.Ici 0 ×ˢ Set.Ici 0) (a, z) ↔
      Foc1141 P θ σ i ν (qP P θ (z + (p + κ) * a)) (qP P θ z) z ∧
        Foc1142 P θ σ r κ p ν (qP P θ (z + (p + κ) * a)) a := by
  have hk : 0 < σ * θ := mul_pos hσ h0
  have hk2 : 0 < σ * θ * (p + κ) := mul_pos hk hpk
  have eZ : PsiZ P θ σ i κ p ν a z = σ * θ * (-(i / (σ * θ)) +
      ν * liq P θ (qP P θ (z + (p + κ) * a)) + (1 - ν) * liq P θ (qP P θ z)) := by
    simp only [PsiZ]
    field_simp
  have eA : PsiA P θ σ r κ p ν a z = σ * θ * (p + κ) * (-(r * (p - κ / r) / (σ * θ * (p + κ))) +
      ν * liq P θ (qP P θ (z + (p + κ) * a))) := by
    simp only [PsiA]
    field_simp
  have hdz : HasDerivAt (fun z' => Psi P θ σ i r κ p ν a z') (PsiZ P θ σ i κ p ν a z) z := by
    rcases hzν with h | h
    · exact hasDerivAt_Psi_z hS h0 h1 h hΩ
    · subst h
      exact hasDerivAt_Psi_z_one hS h0 h1 hΩ
  have hda := hasDerivAt_Psi_a (σ := σ) (i := i) (r := r) (ν := ν) hS h0 h1 hΩ
  have e1 : Foc1141 P θ σ i ν (qP P θ (z + (p + κ) * a)) (qP P θ z) z ↔
      (PsiZ P θ σ i κ p ν a z ≤ 0 ∧ (0 < z → PsiZ P θ σ i κ p ν a z = 0)) := by
    rw [Foc1141, eZ]
    exact kkt_scale_iff hk _
  have e2 : Foc1142 P θ σ r κ p ν (qP P θ (z + (p + κ) * a)) a ↔
      (PsiA P θ σ r κ p ν a z ≤ 0 ∧ (0 < a → PsiA P θ σ r κ p ν a z = 0)) := by
    rw [Foc1142, eA]
    exact kkt_scale_iff hk2 _
  rw [e1, e2]
  constructor
  · intro hmax
    exact ⟨kkt_of_isMaxOn hz (isMaxOn_snd ha hmax) hdz,
      kkt_of_isMaxOn ha (isMaxOn_fst hz hmax) hda⟩
  · rintro ⟨⟨hZ1, hZ2⟩, ⟨hA1, hA2⟩⟩
    refine isMaxOn_iff.mpr fun x hx => ?_
    obtain ⟨a', z'⟩ := x
    obtain ⟨ha', hz'⟩ := hx
    simp only [Set.mem_Ici] at ha' hz'
    change Psi P θ σ i r κ p ν a' z' ≤ Psi P θ σ i r κ p ν a z
    have hc1 : 0 ≤ σ * ν * θ := by positivity
    have hc2 : 0 ≤ σ * (1 - ν) * θ := mul_nonneg (mul_nonneg hσ.le (by linarith)) h0.le
    have hT1 := mul_le_mul_of_nonneg_left (S_le_tangent hS h0 h1 hΩ
      (show 0 ≤ z' + (p + κ) * a' by positivity)) hc1
    have hT2 : σ * (1 - ν) * θ * S P θ z' ≤
        σ * (1 - ν) * θ * (S P θ z + liq P θ (qP P θ z) * (z' - z)) := by
      rcases hzν with h | h
      · exact mul_le_mul_of_nonneg_left (S_le_tangent hS h0 h1 h hz') hc2
      · subst h
        simp
    have hG : PsiZ P θ σ i κ p ν a z * (z' - z) ≤ 0 := by
      rcases hz.lt_or_eq with h | h
      · rw [hZ2 h, zero_mul]
      · rw [show z' - z = z' by rw [← h, sub_zero]]
        exact mul_nonpos_of_nonpos_of_nonneg hZ1 hz'
    have hH : PsiA P θ σ r κ p ν a z * (a' - a) ≤ 0 := by
      rcases ha.lt_or_eq with h | h
      · rw [hA2 h, zero_mul]
      · rw [show a' - a = a' by rw [← h, sub_zero]]
        exact mul_nonpos_of_nonpos_of_nonneg hA1 ha'
    simp only [PsiZ, PsiA] at hG hH
    simp only [Psi]
    nlinarith

/-! ### Equilibria with recognizable assets, `ν = 1` (pp. 308–309) -/

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: the asset price with informed sellers,
`p₁ = (1 + i)κ/(r − i)`. -/
noncomputable def p1 (κ r i : ℝ) : ℝ := (1 + i) * κ / (r - i)

/-- Nosal and Rocheteau (2011), Ch 11, (11.46), p. 309: real balances with informed sellers,
`z₁ = ω(q₁) − (p₁ + κ)A`, `q₁` the solution of (11.45). -/
noncomputable def z1 (P : DMPrefs) (θ σ r κ A i : ℝ) : ℝ :=
  zP P θ (qProp P θ σ i) - (p1 κ r i + κ) * A

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: the output `q₁ᵘ = ω⁻¹(z₁)` if a seller stays
uninformed when all others are informed (`0` if `z₁ ≤ 0`). -/
noncomputable def qu1 (P : DMPrefs) (θ σ r κ A i : ℝ) : ℝ := qP P θ (z1 P θ σ r κ A i)

/-- Nosal and Rocheteau (2011), Ch 11, (11.47), p. 309:
`ψ₁ = σ(1 − θ){[u(q₁) − c(q₁)] − [u(q₁ᵘ) − c(q₁ᵘ)]}`. -/
noncomputable def psi1 (P : DMPrefs) (θ σ r κ A i : ℝ) : ℝ :=
  σ * (1 - θ) * (P.surplus (qProp P θ σ i) - P.surplus (qu1 P θ σ r κ A i))

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "the cost of investing in one unit of the asset,
`r(p₁ − p*)`, must equal the cost of obtaining an equivalent payoff by holding money,
`i(p₁ + κ)`". -/
theorem p1_identity {κ r i : ℝ} (hr : r ≠ 0) (hir : i ≠ r) :
    r * (p1 κ r i - κ / r) = i * (p1 κ r i + κ) := by
  have : r - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hir)
  simp only [p1]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: `p₁` is the only price with
`r(p − p*) = i(p + κ)`. -/
theorem p1_unique {κ r i p : ℝ} (hr : r ≠ 0) (hir : i ≠ r)
    (h : r * (p - κ / r) = i * (p + κ)) : p = p1 κ r i := by
  have hri : r - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hir)
  have h' : r * p - κ = i * (p + κ) := by
    rw [← h, mul_sub, mul_div_cancel₀ _ hr]
  rw [p1, eq_div_iff hri]
  linear_combination h'

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: "`p₁ ≥ p₀ = p*`", strictly for `i ∈ (0, r)`. -/
theorem pstar_lt_p1 {κ r i : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hi : 0 < i) (hir : i < r) :
    κ / r < p1 κ r i := by
  rw [p1, div_lt_div_iff₀ hr (sub_pos.mpr hir)]
  nlinarith [mul_pos (mul_pos hκ hi) (by linarith : (0 : ℝ) < 1 + r)]

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: `p₁` is strictly increasing in `i < r`. -/
theorem p1_strictMonoOn {κ r : ℝ} (hr : 0 < r) (hκ : 0 < κ) :
    StrictMonoOn (p1 κ r) (Set.Iio r) := by
  intro i (hi : i < r) j (hj : j < r) hij
  rw [p1, p1, div_lt_div_iff₀ (sub_pos.mpr hi) (sub_pos.mpr hj)]
  nlinarith [mul_pos hκ (mul_pos (sub_pos.mpr hij) (by linarith : (0 : ℝ) < 1 + r))]

/-- Nosal and Rocheteau (2011), Ch 11, p. 309 (the book's implicit hypothesis): if money is
valued under (4.43) at `i = r`, i.e. `σθ − r(1 − θ) ≥ 0`, then `σθ − i(1 − θ) > 0` for every
`i < r` (Ch 4 `wedge_pos_iff`). -/
theorem wedge_pos (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r i : ℝ} (hσ : 0 < σ)
    (hW : 0 ≤ σ * θ - r * (1 - θ)) (hir : i < r) : 0 < σ * θ - i * (1 - θ) := by
  rcases h1.lt_or_eq with h | h
  · nlinarith [mul_pos (sub_pos.mpr hir) (sub_pos.mpr h)]
  · subst h
    simp only [sub_self, mul_zero, sub_zero, mul_one]
    exact hσ

/-- Nosal and Rocheteau (2011), Ch 11, (11.45), p. 309: `q₁` is strictly decreasing in
`i ∈ (0, r)`. -/
theorem qProp_strictAntiOn (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r : ℝ} (hσ : 0 < σ)
    (hW : 0 ≤ σ * θ - r * (1 - θ)) :
    StrictAntiOn (fun i => qProp P θ σ i) (Set.Ioo 0 r) := by
  intro i hi j hj hij
  have wi := wedge_pos h0 h1 hσ hW hi.2
  have wj := wedge_pos h0 h1 hσ hW hj.2
  have hlt : i / (σ * θ - i * (1 - θ)) < j / (σ * θ - j * (1 - θ)) := by
    rw [div_lt_div_iff₀ wi wj]
    nlinarith [mul_pos (mul_pos hσ h0) (sub_pos.mpr hij)]
  exact qD_strictAntiOn hS one_pos (div_pos hi.1 wi) (div_pos hj.1 wj) hlt

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: `0 ≤ ω(q) ≤ ω(q*)` on `[0, q*]`. -/
theorem zP_mem (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : q ∈ Set.Icc 0 P.qstar) :
    zP P θ q ∈ Set.Icc 0 (zP P θ P.qstar) := by
  refine ⟨?_, (zP_strictMonoOn h0 h1).monotoneOn (Set.mem_Ici.mpr hq.1)
    (Set.mem_Ici.mpr P.qstar_pos.le) hq.2⟩
  rw [← zP_zero (P := P) θ]
  exact (zP_strictMonoOn h0 h1).monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hq.1) hq.1

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: `ω(q₁) < ω(q*)`. -/
theorem zP_qProp_lt (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i : ℝ} (hi : 0 < i)
    (hW : 0 < σ * θ - i * (1 - θ)) : zP P θ (qProp P θ σ i) < zP P θ P.qstar := by
  have hm := qProp_mem (θ := θ) (σ := σ) hS hi hW
  exact zP_strictMonoOn h0.le h1 (Set.mem_Ici.mpr hm.1.le) (Set.mem_Ici.mpr P.qstar_pos.le) hm.2

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "the right side of (11.46) is decreasing in
`i`" (strictly, on `(0, r)`). -/
theorem z1_strictAntiOn (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r κ A : ℝ} (hσ : 0 < σ)
    (hr : 0 < r) (hκ : 0 < κ) (hA : 0 ≤ A) (hW : 0 ≤ σ * θ - r * (1 - θ)) :
    StrictAntiOn (z1 P θ σ r κ A) (Set.Ioo 0 r) := by
  intro i hi j hj hij
  have hq := qProp_strictAntiOn (P := P) hS h0 h1 hσ hW hi hj hij
  have mi := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi.1 (wedge_pos h0 h1 hσ hW hi.2)
  have mj := qProp_mem (θ := θ) (σ := σ) (P := P) hS hj.1 (wedge_pos h0 h1 hσ hW hj.2)
  have hz := zP_strictMonoOn (P := P) h0.le h1 (Set.mem_Ici.mpr mj.1.le)
    (Set.mem_Ici.mpr mi.1.le) hq
  have hp := p1_strictMonoOn hr hκ (Set.mem_Iio.mpr hi.2) (Set.mem_Iio.mpr hj.2) hij
  have := mul_le_mul_of_nonneg_right (by linarith : p1 κ r i + κ ≤ p1 κ r j + κ) hA
  simp only [z1] at *
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "if `i = 0`, then `z₁ = ω(q*) − (p* + κ)A`" (as
the limit `i → 0⁺`). -/
theorem tendsto_z1_zero (hS : P.Smooth) (h0 : 0 < θ) {σ r κ A : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    Tendsto (z1 P θ σ r κ A) (𝓝[>] 0) (𝓝 (zP P θ P.qstar - (κ / r + κ) * A)) := by
  have hq := tendsto_qProp (P := P) hS h0 hσ
  have hzc : ContinuousAt (zP P θ) P.qstar :=
    (zP_continuousOn θ).continuousAt (Ici_mem_nhds P.qstar_pos)
  have hpc : ContinuousAt (p1 κ r) 0 :=
    ((continuousAt_const.add continuousAt_id).mul continuousAt_const).div
      (continuousAt_const.sub continuousAt_id) (by simp only [sub_zero]; exact hr.ne')
  have hp : Tendsto (p1 κ r) (𝓝[>] 0) (𝓝 (κ / r)) := by
    have := hpc.tendsto
    rw [show p1 κ r 0 = κ / r by simp [p1]] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact (hzc.tendsto.comp hq).sub ((hp.add_const κ).mul_const A)

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "as `i` approaches `r`, `z₁` approaches minus
infinity". -/
theorem tendsto_z1_r (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r κ A : ℝ} (hσ : 0 < σ)
    (hr : 0 < r) (hκ : 0 < κ) (hA : 0 < A) (hW : 0 ≤ σ * θ - r * (1 - θ)) :
    Tendsto (z1 P θ σ r κ A) (𝓝[<] r) atBot := by
  have hnum : Tendsto (fun i : ℝ => (1 + i) * κ) (𝓝[<] r) (𝓝 ((1 + r) * κ)) :=
    (((continuous_const.add continuous_id).mul continuous_const).tendsto r).mono_left
      nhdsWithin_le_nhds
  have hsub : Tendsto (fun i : ℝ => r - i) (𝓝[<] r) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun i : ℝ => r - i := continuous_const.sub continuous_id
      have := hc.tendsto r
      simp only [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with i (hi : i < r)
      exact sub_pos.mpr hi
  have hden := tendsto_inv_nhdsGT_zero.comp hsub
  have hp : Tendsto (p1 κ r) (𝓝[<] r) atTop := by
    refine (hnum.pos_mul_atTop (by positivity) hden).congr fun i => ?_
    simp only [p1, Function.comp_apply, div_eq_mul_inv]
  have hX := (tendsto_atTop_add_const_right _ κ hp).atTop_mul_const hA
  have hB := tendsto_atBot_add_const_left _ (zP P θ P.qstar) (tendsto_neg_atTop_atBot.comp hX)
  refine tendsto_atBot_mono' _ ?_ hB
  filter_upwards [Ioo_mem_nhdsLT hr] with i hi
  have := zP_qProp_lt (P := P) (σ := σ) hS h0 h1 hi.1 (wedge_pos h0 h1 hσ hW hi.2)
  simp only [z1, Function.comp_apply]
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "if `(p* + κ)A < θc(q*) + (1 − θ)u(q*)`, then
there is a `ī ∈ (0, r)` such that for all `i < ī` there is an equilibrium with informed sellers
and valued fiat money" (and none for `i ≥ ī`): `z₁(ī) = 0` and `z₁(i) > 0` iff `i < ī` (by
the intermediate value theorem; uses `C2Prefs` for continuity of `q₁` in `i`). -/
theorem exists_ibar (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r κ A : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hκ : 0 < κ) (hA : 0 < A) (hW : 0 ≤ σ * θ - r * (1 - θ))
    (hlow : (κ / r + κ) * A < zP P θ P.qstar) :
    ∃ ib ∈ Set.Ioo 0 r, z1 P θ σ r κ A ib = 0 ∧
      ∀ i ∈ Set.Ioo 0 r, (0 < z1 P θ σ r κ A i ↔ i < ib) := by
  have hk : 0 < σ * θ := mul_pos hσ h0
  have hpos : 0 < zP P θ P.qstar - (κ / r + κ) * A := by linarith
  obtain ⟨i₁, hi₁z, hi₁⟩ := (((tendsto_z1_zero (P := P) (A := A) (κ := κ) hS h0 hσ hr).eventually
    (lt_mem_nhds hpos)).and (Ioo_mem_nhdsGT hr)).exists
  obtain ⟨i₀, hi₀z, hi₀⟩ := (((tendsto_z1_r (P := P) hS h0 h1 hσ hr hκ hA hW).eventually
    (eventually_lt_atBot 0)).and (Ioo_mem_nhdsLT hi₁.2)).exists
  have hi₀' : i₀ ∈ Set.Ioo 0 r := ⟨hi₁.1.trans hi₀.1, hi₀.2⟩
  have hanti := z1_strictAntiOn (P := P) hS h0 h1 hσ hr hκ hA.le hW
  have hqa := qProp_strictAntiOn (P := P) hS h0 h1 hσ hW
  have hL := liq_strictAntiOn (P := P) hS h0 h1
  set g : ℝ → ℝ := fun q => zP P θ q - (p1 κ r (σ * θ * liq P θ q) + κ) * A with hg
  have hgq : ∀ i ∈ Set.Ioo 0 r, g (qProp P θ σ i) = z1 P θ σ r κ A i := by
    intro i hi
    simp only [hg, z1]
    rw [liq_qProp hS h0 h1 hσ hi.1 (wedge_pos h0 h1 hσ hW hi.2), mul_div_cancel₀ _ hk.ne']
  set qa := qProp P θ σ i₀
  set qb := qProp P θ σ i₁
  have hab : qa < qb := hqa hi₁ hi₀' hi₀.1
  have ma := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi₀'.1 (wedge_pos h0 h1 hσ hW hi₀'.2)
  have mb := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi₁.1 (wedge_pos h0 h1 hσ hW hi₁.2)
  have hla : σ * θ * liq P θ qa = i₀ := by
    rw [liq_qProp hS h0 h1 hσ hi₀'.1 (wedge_pos h0 h1 hσ hW hi₀'.2), mul_div_cancel₀ _ hk.ne']
  have hlb : σ * θ * liq P θ qb = i₁ := by
    rw [liq_qProp hS h0 h1 hσ hi₁.1 (wedge_pos h0 h1 hσ hW hi₁.2), mul_div_cancel₀ _ hk.ne']
  have hliq : ∀ q ∈ Set.Icc qa qb, σ * θ * liq P θ q ∈ Set.Icc i₁ i₀ := by
    intro q hq
    have hq0 : 0 < q := ma.1.trans_le hq.1
    constructor
    · rw [← hlb]
      exact mul_le_mul_of_nonneg_left (hL.antitoneOn (Set.mem_Ioi.mpr hq0)
        (Set.mem_Ioi.mpr mb.1) hq.2) hk.le
    · rw [← hla]
      exact mul_le_mul_of_nonneg_left (hL.antitoneOn (Set.mem_Ioi.mpr ma.1)
        (Set.mem_Ioi.mpr hq0) hq.1) hk.le
  have hsub : Set.Icc qa qb ⊆ Set.Ioi 0 := fun q hq => ma.1.trans_le hq.1
  have hlc : ContinuousOn (fun q => σ * θ * liq P θ q) (Set.Icc qa qb) :=
    continuousOn_const.mul ((liq_continuousOn hS hC h0 h1).mono hsub)
  have hcont : ContinuousOn g (Set.Icc qa qb) := by
    refine ((zP_continuousOn θ).mono fun q hq => Set.mem_Ici.mpr (hsub hq).le).sub
      (ContinuousOn.mul (ContinuousOn.add (ContinuousOn.div ((continuousOn_const.add hlc).mul
        continuousOn_const) (continuousOn_const.sub hlc) fun q hq => ?_) continuousOn_const)
        continuousOn_const)
    have := hliq q hq
    have : σ * θ * liq P θ q < r := this.2.trans_lt hi₀.2
    exact (sub_pos.mpr this).ne'
  have hga : g qa < 0 := by rw [hgq i₀ hi₀']; exact hi₀z
  have hgb : 0 < g qb := by rw [hgq i₁ hi₁]; exact hi₁z
  obtain ⟨qbar, hqbar, hg0⟩ := intermediate_value_Icc hab.le hcont ⟨hga.le, hgb.le⟩
  set ib := σ * θ * liq P θ qbar with hib_def
  have hib : ib ∈ Set.Icc i₁ i₀ := hliq qbar hqbar
  have hibr : ib ∈ Set.Ioo 0 r := ⟨hi₁.1.trans_le hib.1, hib.2.trans_lt hi₀.2⟩
  have hq1 : qbar = qProp P θ σ ib := by
    refine eq_qProp_of_liq hS h0 h1 hσ hibr.1 (wedge_pos h0 h1 hσ hW hibr.2)
      (ma.1.trans_le hqbar.1) ?_
    rw [hib_def, mul_div_cancel_left₀ _ hk.ne']
  have hz : z1 P θ σ r κ A ib = 0 := by rw [← hgq ib hibr, ← hq1]; exact hg0
  refine ⟨ib, hibr, hz, fun i hi => ⟨fun hp => ?_, fun hlt => ?_⟩⟩
  · by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with h | h
    · have := hanti hibr hi h
      linarith
    · rw [← h] at hp
      linarith
  · have := hanti hi hibr hlt
    linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "if `(p* + κ)A ≥ θc(q*) + (1 − θ)u(q*)`, then fiat
money is not valued": `z₁ < 0` for every `i ∈ (0, r)`. -/
theorem z1_neg_of_le (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r κ A i : ℝ} (hr : 0 < r)
    (hκ : 0 < κ) (hA : 0 ≤ A) (hi : 0 < i) (hir : i < r) (hW : 0 < σ * θ - i * (1 - θ))
    (hhigh : zP P θ P.qstar ≤ (κ / r + κ) * A) : z1 P θ σ r κ A i < 0 := by
  have h1' := zP_qProp_lt (P := P) (σ := σ) hS h0 h1 hi hW
  have h2 := mul_le_mul_of_nonneg_right
    (by linarith [pstar_lt_p1 hr hκ hi hir] : κ / r + κ ≤ p1 κ r i + κ) hA
  simp only [z1]
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `q(Ω) = 0` for `Ω ≤ 0`. -/
theorem qP_of_nonpos {Ω : ℝ} (h : Ω ≤ 0) : qP P θ Ω = 0 := by
  simp only [qP, Inverse.invQ, h, ↓reduceIte]

/-- Nosal and Rocheteau (2011), Ch 11, (11.37)–(11.47), pp. 306–309: with `i ∈ (0, r)` and
`z₁ > 0`, `(q₁, q₁ᵘ, z₁, p₁, ν = 1)` is an equilibrium iff `ψ ≤ ψ₁` (11.47): "there exists an
equilibrium where all sellers are informed, provided that the cost to be informed is
sufficiently low". -/
theorem isEquilibrium_one_iff (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ A ψ : ℝ}
    (hσ : 0 < σ) (hi : 0 < i) (hir : i < r) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hW : 0 < σ * θ - i * (1 - θ)) (hz : 0 < z1 P θ σ r κ A i) :
    IsEquilibrium P θ σ i r κ A ψ (qProp P θ σ i) (qu1 P θ σ r κ A i) (z1 P θ σ r κ A i)
      (p1 κ r i) 1 ↔ ψ ≤ psi1 P θ σ r κ A i := by
  have hr : 0 < r := hi.trans hir
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hΩ : z1 P θ σ r κ A i + (p1 κ r i + κ) * A = zP P θ (qProp P θ σ i) := by
    simp only [z1]
    ring
  have hpk : 0 ≤ p1 κ r i + κ := by linarith [pstar_lt_p1 hr hκ hi hir, div_pos hκ hr]
  have hbuy := (isMaxOn_Psi_nu_one_iff hS h0 h1 hσ hi hW (p1_identity hr.ne' hir.ne) hpk hA
    hz.le).mpr hΩ
  constructor
  · intro h
    have := h.seller_informed one_pos
    simp only [psi1]
    linarith
  · intro hψ
    simp only [psi1] at hψ
    exact
      { nu_mem := ⟨zero_le_one, le_rfl⟩
        z_nonneg := hz.le
        eq_1137 := by rw [hΩ, qP_zP h0.le h1 ⟨hm.1.le, hm.2.le⟩]
        eq_1138 := rfl
        buyer := hbuy
        seller_informed := fun _ => by linarith
        seller_uninformed := fun h => absurd h (lt_irrefl 1) }

/-- Nosal and Rocheteau (2011), Ch 11, (11.45)–(11.46), p. 309: every equilibrium with `ν = 1`
and valued money (`z > 0`) is `(q₁, q₁ᵘ, z₁, p₁)`. -/
theorem isEquilibrium_one_unique (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ A ψ : ℝ}
    (hσ : 0 < σ) (hi : 0 < i) (hir : i < r) (hκ : 0 < κ) (hA : 0 < A)
    (hW : 0 < σ * θ - i * (1 - θ)) {q qu z p : ℝ} (h : IsEquilibrium P θ σ i r κ A ψ q qu z p 1)
    (hz : 0 < z) :
    q = qProp P θ σ i ∧ qu = qu1 P θ σ r κ A i ∧ z = z1 P θ σ r κ A i ∧ p = p1 κ r i := by
  have hr : 0 < r := hi.trans hir
  have hk : 0 < σ * θ := mul_pos hσ h0
  have hpp := pstar_le_of_isMaxOn h0.le hσ.le zero_le_one le_rfl h.z_nonneg h.buyer
  have hpge : κ / r ≤ p := by
    by_contra hc
    push Not at hc
    nlinarith
  have hpk : 0 < p + κ := by linarith [div_pos hκ hr]
  have hΩ : 0 < z + (p + κ) * A := by positivity
  obtain ⟨⟨-, f1⟩, ⟨-, f2⟩⟩ := (isMaxOn_iff_foc hS h0 h1 hσ zero_le_one le_rfl hpk hA.le
    h.z_nonneg hΩ (Or.inl hz)).mp h.buyer
  have e1 := f1 hz
  have e2 := f2 hA
  simp only [sub_self, zero_mul, add_zero, one_mul] at e1 e2
  have hL : liq P θ (qP P θ (z + (p + κ) * A)) = i / (σ * θ) := by linarith
  have hq := eq_qProp_of_liq hS h0 h1 hσ hi hW (qP_pos h0.le h1 hΩ) hL
  have hX : r * (p - κ / r) / (σ * θ * (p + κ)) = i / (σ * θ) := by linarith
  rw [div_eq_div_iff (mul_pos hk hpk).ne' hk.ne'] at hX
  have hpr : r * (p - κ / r) = i * (p + κ) := by
    have : r * (p - κ / r) * (σ * θ) = i * (p + κ) * (σ * θ) := by rw [hX]; ring
    exact mul_right_cancel₀ hk.ne' this
  have hp := p1_unique hr.ne' hir.ne hpr
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hlt : z + (p + κ) * A ≤ zP P θ P.qstar := by
    by_contra hc
    push Not at hc
    have := qP_of_le (P := P) h0.le h1 hc.le
    rw [hq] at this
    exact hm.2.ne this
  have hzP := zP_qP_of_le (P := P) h0.le h1 hΩ.le hlt
  rw [hq] at hzP
  have hzz : z = z1 P θ σ r κ A i := by
    simp only [z1]
    rw [← hp]
    linarith
  refine ⟨h.eq_1137.trans hq, ?_, hzz, hp⟩
  rw [h.eq_1138, hzz]
  rfl

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "hence ... `ψ₁ > 0`" (for `θ < 1`): the deviant
uninformed seller trades less, `q₁ᵘ < q₁`. -/
theorem psi1_pos (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {σ i r κ A : ℝ} (hσ : 0 < σ)
    (hi : 0 < i) (hir : i < r) (hκ : 0 < κ) (hA : 0 < A) (hW : 0 < σ * θ - i * (1 - θ)) :
    0 < psi1 P θ σ r κ A i := by
  have hr : 0 < r := hi.trans hir
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hpk : 0 < p1 κ r i + κ := by linarith [pstar_lt_p1 hr hκ hi hir, div_pos hκ hr]
  have hzlt : z1 P θ σ r κ A i < zP P θ (qProp P θ σ i) := by
    simp only [z1]
    nlinarith [mul_pos hpk hA]
  have hqu : qu1 P θ σ r κ A i < qProp P θ σ i := by
    simp only [qu1]
    rcases le_or_gt (z1 P θ σ r κ A i) 0 with h | h
    · rw [qP_of_nonpos h]
      exact hm.1
    · have hzm := zP_mem (P := P) h0.le h1.le ⟨hm.1.le, hm.2.le⟩
      have := qP_strictMonoOn (P := P) h0.le h1.le ⟨h.le, hzlt.le.trans hzm.2⟩ hzm hzlt
      rwa [qP_zP h0.le h1.le ⟨hm.1.le, hm.2.le⟩] at this
  have hs := P.surplus_strictMonoOn (qP_mem θ _) ⟨hm.1.le, hm.2.le⟩ hqu
  simp only [psi1]
  exact mul_pos (mul_pos hσ (by linarith)) (by simp only [qu1] at hs ⊢; linarith)

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "if `i > ī`, then the equilibrium will be a
nonmonetary one, and the asset price will be given by the solution to (11.42) at equality,
with `ω(q) = (p + κ)A`": for `i ∈ [ī, r)`, `(q₁(ī), 0, 0, p₁(ī), ν = 1)` is an equilibrium iff
`ψ ≤ σ(1 − θ)[u(q) − c(q)]` (with `q₁ᵘ = 0`). -/
theorem isEquilibrium_one_nonmonetary_iff (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1)
    {σ i r κ A ψ ib : ℝ} (hσ : 0 < σ) (hib : ib ∈ Set.Ioo 0 r) (hii : ib ≤ i) (hκ : 0 < κ)
    (hA : 0 < A) (hW : 0 < σ * θ - ib * (1 - θ)) (hz : z1 P θ σ r κ A ib = 0) :
    IsEquilibrium P θ σ i r κ A ψ (qProp P θ σ ib) 0 0 (p1 κ r ib) 1 ↔
      ψ ≤ σ * (1 - θ) * P.surplus (qProp P θ σ ib) := by
  have hr : 0 < r := hib.1.trans hib.2
  have hk : 0 < σ * θ := mul_pos hσ h0
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hib.1 hW
  have hpk : 0 < p1 κ r ib + κ := by linarith [pstar_lt_p1 hr hκ hib.1 hib.2, div_pos hκ hr]
  have hΩe : 0 + (p1 κ r ib + κ) * A = zP P θ (qProp P θ σ ib) := by
    simp only [z1] at hz
    linarith
  have hq : qP P θ (0 + (p1 κ r ib + κ) * A) = qProp P θ σ ib := by
    rw [hΩe, qP_zP h0.le h1 ⟨hm.1.le, hm.2.le⟩]
  have hΩ : 0 < 0 + (p1 κ r ib + κ) * A := by positivity
  have hL := liq_qProp (P := P) hS h0 h1 hσ hib.1 hW
  have hpr := p1_identity (κ := κ) hr.ne' hib.2.ne
  have hbuy : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ (p1 κ r ib) 1 x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (A, 0) := by
    refine (isMaxOn_iff_foc hS h0 h1 hσ zero_le_one le_rfl hpk hA.le le_rfl hΩ
      (Or.inr rfl)).mpr ⟨⟨?_, fun h => absurd h (lt_irrefl 0)⟩, ⟨?_, fun _ => ?_⟩⟩
    · rw [hq, hL]
      simp only [sub_self, zero_mul, add_zero, one_mul]
      rw [neg_add_le_iff_le_add, add_zero]
      exact div_le_div_of_nonneg_right hii hk.le
    · rw [hq, hL, hpr, mul_comm (σ * θ) (p1 κ r ib + κ), ← div_div,
        mul_div_cancel_right₀ _ hpk.ne']
      simp
    · rw [hq, hL, hpr, mul_comm (σ * θ) (p1 κ r ib + κ), ← div_div,
        mul_div_cancel_right₀ _ hpk.ne']
      simp
  have hq0 : qP P θ 0 = 0 := qP_of_nonpos le_rfl
  constructor
  · intro h
    have := h.seller_informed one_pos
    rw [P.surplus_zero, mul_zero] at this
    linarith
  · intro hψ
    exact
      { nu_mem := ⟨zero_le_one, le_rfl⟩
        z_nonneg := le_rfl
        eq_1137 := hq.symm
        eq_1138 := hq0.symm
        buyer := hbuy
        seller_informed := fun _ => by rw [P.surplus_zero, mul_zero]; linarith
        seller_uninformed := fun h => absurd h (lt_irrefl 1) }

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: for `i ∈ [ī, r)` there is no equilibrium with
`ν = 1` and valued money. -/
theorem not_isEquilibrium_one_monetary (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1)
    {σ i r κ A ψ ib : ℝ} (hσ : 0 < σ) (hib : ib ∈ Set.Ioo 0 r) (hii : ib ≤ i) (hir : i < r)
    (hκ : 0 < κ) (hA : 0 < A) (hW : 0 ≤ σ * θ - r * (1 - θ)) (hz : z1 P θ σ r κ A ib = 0)
    {q qu z p : ℝ} (h : IsEquilibrium P θ σ i r κ A ψ q qu z p 1) : ¬ 0 < z := by
  intro hzpos
  have hr : 0 < r := hib.1.trans hib.2
  have hi : 0 < i := hib.1.trans_le hii
  obtain ⟨-, -, hzz, -⟩ := isEquilibrium_one_unique hS h0 h1 hσ hi hir hκ hA
    (wedge_pos h0 h1 hσ hW hir) h hzpos
  have hle : z1 P θ σ r κ A i ≤ z1 P θ σ r κ A ib :=
    (z1_strictAntiOn (P := P) hS h0 h1 hσ hr hκ hA.le hW).antitoneOn hib ⟨hi, hir⟩ hii
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: "if `(p* + κ)A ≥ θc(q*) + (1 − θ)u(q*)`, then fiat
money is not valued and `q₁ = q*` in all matches": `(q*, 0, 0, p*, ν = 1)` is an equilibrium iff
`ψ ≤ σ(1 − θ)[u(q*) − c(q*)]` (then `q₁ᵘ = 0`). -/
theorem isEquilibrium_one_satiated_iff (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ A ψ : ℝ}
    (hσ : 0 ≤ σ) (hi : 0 ≤ i) (hhigh : zP P θ P.qstar ≤ (κ / r + κ) * A) :
    IsEquilibrium P θ σ i r κ A ψ P.qstar 0 0 (κ / r) 1 ↔
      ψ ≤ σ * (1 - θ) * P.surplus P.qstar := by
  have hq : qP P θ (0 + (κ / r + κ) * A) = P.qstar := qP_of_le h0.le h1 (by linarith)
  have hq0 : qP P θ 0 = 0 := qP_of_nonpos le_rfl
  have hbuy : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ (κ / r) 1 x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (A, 0) := by
    refine isMaxOn_iff.mpr fun x hx => ?_
    have hx2 : 0 ≤ x.2 := hx.2
    change Psi P θ σ i r κ (κ / r) 1 x.1 x.2 ≤ Psi P θ σ i r κ (κ / r) 1 A 0
    simp only [Psi, sub_self, mul_zero, zero_mul, add_zero, sub_zero]
    rw [S_of_le h0.le h1 (show zP P θ P.qstar ≤ 0 + (κ / r + κ) * A by linarith)]
    have h2 := mul_le_mul_of_nonneg_left (S_le (P := P) θ (x.2 + (κ / r + κ) * x.1))
      (by positivity : (0 : ℝ) ≤ σ * 1 * θ)
    nlinarith [mul_nonneg hi hx2]
  constructor
  · intro h
    have := h.seller_informed one_pos
    rw [P.surplus_zero, mul_zero] at this
    linarith
  · intro hψ
    exact
      { nu_mem := ⟨zero_le_one, le_rfl⟩
        z_nonneg := le_rfl
        eq_1137 := hq.symm
        eq_1138 := hq0.symm
        buyer := hbuy
        seller_informed := fun _ => by rw [P.surplus_zero, mul_zero]; linarith
        seller_uninformed := fun h => absurd h (lt_irrefl 1) }

/-! ### Equilibria with unrecognizable assets, `ν = 0` (pp. 309–310) -/

/-- Nosal and Rocheteau (2011), Ch 11, p. 310: real balances with uninformed sellers,
`z₀ = ω(q₀ᵘ)`, `q₀ᵘ` the solution of (11.48). -/
noncomputable def z0 (P : DMPrefs) (θ σ i : ℝ) : ℝ := zP P θ (qProp P θ σ i)

/-- Nosal and Rocheteau (2011), Ch 11, p. 310: the output `q₀` if a seller gets informed when all
others are not, given by (11.37) with `p = p*`, `a = A`, `z = z₀`. -/
noncomputable def q0 (P : DMPrefs) (θ σ r κ A i : ℝ) : ℝ := qP P θ (z0 P θ σ i + (κ / r + κ) * A)

/-- Nosal and Rocheteau (2011), Ch 11, (11.49), p. 310:
`ψ₀ = σ(1 − θ){[u(q₀) − c(q₀)] − [u(q₀ᵘ) − c(q₀ᵘ)]}`. -/
noncomputable def psi0 (P : DMPrefs) (θ σ r κ A i : ℝ) : ℝ :=
  σ * (1 - θ) * (P.surplus (q0 P θ σ r κ A i) - P.surplus (qProp P θ σ i))

/-- Nosal and Rocheteau (2011), Ch 11, (11.48), p. 310: `q₀ᵘ` solves
`i/(σθ) = (u'(q) − c'(q))/(θc'(q) + (1 − θ)u'(q))` (identical to (4.43) and to (11.45):
`q₀ᵘ = q₁`). -/
theorem foc_1148 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i : ℝ} (hσ : 0 < σ) (hi : 0 < i)
    (hW : 0 < σ * θ - i * (1 - θ)) : i / (σ * θ) = liq P θ (qProp P θ σ i) :=
  (liq_qProp hS h0 h1 hσ hi hW).symm

/-- Nosal and Rocheteau (2011), Ch 11, (11.48)–(11.49), p. 310: with valued money (`i > 0`,
`σθ − i(1 − θ) > 0`), `(q₀, q₀ᵘ, z₀, p* , ν = 0)` is an equilibrium iff `ψ ≥ ψ₀`: "it is optimal
for sellers to remain uninformed"; the asset is priced at its fundamental value. -/
theorem isEquilibrium_zero_iff (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ A ψ : ℝ}
    (hσ : 0 < σ) (hi : 0 < i) (hW : 0 < σ * θ - i * (1 - θ)) :
    IsEquilibrium P θ σ i r κ A ψ (q0 P θ σ r κ A i) (qProp P θ σ i) (z0 P θ σ i) (κ / r) 0 ↔
      psi0 P θ σ r κ A i ≤ ψ := by
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hzm := zP_mem (P := P) h0.le h1 ⟨hm.1.le, hm.2.le⟩
  have hPsi : ∀ a z, Psi P θ σ i r κ (κ / r) 0 a z = demandObj (propSb P θ) σ i z := by
    intro a z
    simp only [Psi, demandObj, ← theta_mul_S, sub_self, mul_zero]
    ring
  have hdem := (prop_isMaxOn_demand_iff hS h0 h1 hσ hi hW hzm.1).mpr rfl
  have hbuy : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ (κ / r) 0 x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (A, z0 P θ σ i) := by
    refine isMaxOn_iff.mpr fun x hx => ?_
    change Psi P θ σ i r κ (κ / r) 0 x.1 x.2 ≤ Psi P θ σ i r κ (κ / r) 0 A (z0 P θ σ i)
    rw [hPsi, hPsi]
    exact isMaxOn_iff.mp hdem x.2 hx.2
  constructor
  · intro h
    have := h.seller_uninformed zero_lt_one
    simp only [psi0]
    linarith
  · intro hψ
    simp only [psi0] at hψ
    exact
      { nu_mem := ⟨le_rfl, zero_le_one⟩
        z_nonneg := hzm.1
        eq_1137 := rfl
        eq_1138 := (qP_zP h0.le h1 ⟨hm.1.le, hm.2.le⟩).symm
        buyer := hbuy
        seller_informed := fun h => absurd h (lt_irrefl 0)
        seller_uninformed := fun _ => by linarith }

/-- Nosal and Rocheteau (2011), Ch 11, pp. 309–310: every equilibrium with `ν = 0` and valued
money (`z > 0`, `A > 0`) is `(q₀, q₀ᵘ, z₀, p* )`: "the asset is priced at its fundamental value
since it cannot be used as medium of exchange". -/
theorem isEquilibrium_zero_unique (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ A ψ : ℝ}
    (hσ : 0 < σ) (hi : 0 < i) (hr : 0 < r) (hκ : 0 < κ) (hA : 0 < A)
    (hW : 0 < σ * θ - i * (1 - θ)) {q qu z p : ℝ} (h : IsEquilibrium P θ σ i r κ A ψ q qu z p 0)
    (hz : 0 < z) :
    q = q0 P θ σ r κ A i ∧ qu = qProp P θ σ i ∧ z = z0 P θ σ i ∧ p = κ / r := by
  have hk : 0 < σ * θ := mul_pos hσ h0
  have hpp := pstar_le_of_isMaxOn h0.le hσ.le le_rfl zero_le_one h.z_nonneg h.buyer
  have hpge : κ / r ≤ p := by
    by_contra hc
    push Not at hc
    nlinarith
  have hpk : 0 < p + κ := by linarith [div_pos hκ hr]
  have hΩ : 0 < z + (p + κ) * A := by positivity
  obtain ⟨⟨-, f1⟩, ⟨-, f2⟩⟩ := (isMaxOn_iff_foc hS h0 h1 hσ le_rfl zero_le_one hpk hA.le
    h.z_nonneg hΩ (Or.inl hz)).mp h.buyer
  have e1 := f1 hz
  have e2 := f2 hA
  simp only [zero_mul, add_zero, sub_zero, one_mul] at e1 e2
  have hp : p = κ / r := by
    have h3 : r * (p - κ / r) / (σ * θ * (p + κ)) = 0 := by linarith
    rcases div_eq_zero_iff.mp h3 with h4 | h4
    · rcases mul_eq_zero.mp h4 with h5 | h5
      · exact absurd h5 hr.ne'
      · linarith
    · exact absurd h4 (mul_pos hk hpk).ne'
  have hL : liq P θ (qP P θ z) = i / (σ * θ) := by linarith
  have hqu := eq_qProp_of_liq hS h0 h1 hσ hi hW (qP_pos h0.le h1 hz) hL
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hlt : z ≤ zP P θ P.qstar := by
    by_contra hc
    push Not at hc
    have := qP_of_le (P := P) h0.le h1 hc.le
    rw [hqu] at this
    exact hm.2.ne this
  have hzP := zP_qP_of_le (P := P) h0.le h1 hz.le hlt
  rw [hqu] at hzP
  have hzz : z = z0 P θ σ i := hzP.symm
  refine ⟨?_, h.eq_1138.trans hqu, hzz, hp⟩
  rw [h.eq_1137, hzz, hp]
  rfl

/-- Nosal and Rocheteau (2011), Ch 11, p. 310: "if `i` tends to `0`, then `q₀ᵘ` approaches
`q*`". -/
theorem tendsto_q0u (hS : P.Smooth) (h0 : 0 < θ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun i => qProp P θ σ i) (𝓝[>] 0) (𝓝 P.qstar) :=
  tendsto_qProp hS h0 hσ

/-- Nosal and Rocheteau (2011), Ch 11, p. 310: "and `z₀` approaches
`θc(q*) + (1 − θ)u(q*)`". -/
theorem tendsto_z0 (hS : P.Smooth) (h0 : 0 < θ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (z0 P θ σ) (𝓝[>] 0) (𝓝 (zP P θ P.qstar)) :=
  ((zP_continuousOn θ).continuousAt (Ici_mem_nhds P.qstar_pos)).tendsto.comp
    (tendsto_qProp hS h0 hσ)

/-- Nosal and Rocheteau (2011), Ch 11, p. 310: "consequently `q₀ = q*`" (in the limit
`i → 0⁺`). -/
theorem tendsto_q0 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r κ A : ℝ} (hσ : 0 < σ)
    (hpk : 0 ≤ (κ / r + κ) * A) :
    Tendsto (q0 P θ σ r κ A) (𝓝[>] 0) (𝓝 P.qstar) := by
  have h := ((qP_continuous (P := P) h0.le h1).tendsto _).comp
    ((tendsto_z0 (P := P) hS h0 hσ).add_const ((κ / r + κ) * A))
  rwa [qP_of_le h0.le h1 (by linarith)] at h

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `u − c` is continuous at `q*`. -/
theorem surplus_continuousAt_qstar : ContinuousAt P.surplus P.qstar :=
  P.surplus_continuousOn.continuousAt (Ici_mem_nhds P.qstar_pos)

/-- Nosal and Rocheteau (2011), Ch 11, p. 310: "and `ψ₀ = 0`. Hence, if the monetary authority
implements the Friedman rule, then there exists an equilibrium where agents trade the
first-best level of output in all matches" (as the limit `i → 0⁺`). -/
theorem tendsto_psi0 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r κ A : ℝ} (hσ : 0 < σ)
    (hpk : 0 ≤ (κ / r + κ) * A) :
    Tendsto (psi0 P θ σ r κ A) (𝓝[>] 0) (𝓝 0) := by
  have hc := (surplus_continuousAt_qstar (P := P)).tendsto
  have h := ((hc.comp (tendsto_q0 (P := P) hS h0 h1 hσ hpk)).sub
    (hc.comp (tendsto_q0u (P := P) hS h0 hσ))).const_mul (σ * (1 - θ))
  rw [sub_self, mul_zero] at h
  exact h

/-- Nosal and Rocheteau (2011), Ch 11, pp. 310–311 (**printed error**): "`q₀ᵘ = ω⁻¹(z₀) = q*`"
holds only in the limit `i → 0`: for every `i > 0` (with valued money), `q₀ᵘ < q*`. -/
theorem q0u_lt_qstar (hS : P.Smooth) {σ i : ℝ} (hi : 0 < i) (hW : 0 < σ * θ - i * (1 - θ)) :
    qProp P θ σ i < P.qstar :=
  (qProp_mem hS hi hW).2

/-- Nosal and Rocheteau (2011), Ch 11, pp. 310–311 (**printed error**): "`ψ₀ = 0`" holds only in
the limit `i → 0`: for every `i > 0` (with valued money), `θ < 1` and `(p* + κ)A > 0`,
`ψ₀ > 0`. -/
theorem psi0_pos (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {σ i r κ A : ℝ} (hσ : 0 < σ)
    (hi : 0 < i) (hW : 0 < σ * θ - i * (1 - θ)) (hpk : 0 < (κ / r + κ) * A) :
    0 < psi0 P θ σ r κ A i := by
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hzm := zP_mem (P := P) h0.le h1.le ⟨hm.1.le, hm.2.le⟩
  have hlt := zP_qProp_lt (P := P) (σ := σ) hS h0 h1.le hi hW
  have hq : qProp P θ σ i < q0 P θ σ r κ A i := by
    simp only [q0, z0]
    rcases le_or_gt (zP P θ P.qstar) (zP P θ (qProp P θ σ i) + (κ / r + κ) * A) with h | h
    · rw [qP_of_le h0.le h1.le h]
      exact hm.2
    · have := qP_strictMonoOn (P := P) h0.le h1.le hzm ⟨by linarith [hzm.1], h.le⟩
        (by linarith : zP P θ (qProp P θ σ i) < zP P θ (qProp P θ σ i) + (κ / r + κ) * A)
      rwa [qP_zP h0.le h1.le ⟨hm.1.le, hm.2.le⟩] at this
  have hs := P.surplus_strictMonoOn ⟨hm.1.le, hm.2.le⟩ (qP_mem θ _) hq
  simp only [psi0]
  exact mul_pos (mul_pos hσ (by linarith)) (by simp only [q0] at hs ⊢; linarith)

/-! ### Multiple monetary equilibria (pp. 310–312) -/

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: "`z₁ + (p₁ + κ)A = z₀`" (with `q₀ᵘ = q₁`, both the
solution of (11.45) = (11.48)). -/
theorem z1_add_eq_z0 (P : DMPrefs) (θ σ r κ A i : ℝ) :
    z1 P θ σ r κ A i + (p1 κ r i + κ) * A = z0 P θ σ i := by
  simp only [z1, z0]
  ring

/-- Nosal and Rocheteau (2011), Ch 11, (11.50), p. 311: if the `ν = 1` monetary equilibrium exists
(`z₁ > 0`), `σ(1 − θ) S'(z₀)(p₁ + κ)A < ψ₁` (strict concavity of `S`; `S'(z₀) = S'` at
`q₁`). -/
theorem ineq_1150 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {σ i r κ A : ℝ} (hσ : 0 < σ)
    (hi : 0 < i) (hir : i < r) (hκ : 0 < κ) (hA : 0 < A) (hW : 0 < σ * θ - i * (1 - θ))
    (hz : 0 < z1 P θ σ r κ A i) :
    σ * (1 - θ) * liq P θ (qProp P θ σ i) * ((p1 κ r i + κ) * A) < psi1 P θ σ r κ A i := by
  have hr : 0 < r := hi.trans hir
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hzm := zP_mem (P := P) h0.le h1.le ⟨hm.1.le, hm.2.le⟩
  have hpk : 0 < p1 κ r i + κ := by linarith [pstar_lt_p1 hr hκ hi hir, div_pos hκ hr]
  have he := z1_add_eq_z0 P θ σ r κ A i
  simp only [z0] at he
  have hlt : z1 P θ σ r κ A i < zP P θ (qProp P θ σ i) := by nlinarith [mul_pos hpk hA]
  have hstrict := S_lt_tangent hS h0 h1.le (Ω := zP P θ (qProp P θ σ i))
    (Ω' := z1 P θ σ r κ A i) ⟨hz.trans hlt, hzm.2⟩ ⟨hz.le, hlt.le.trans hzm.2⟩ hlt.ne
  have hq := qP_zP (P := P) h0.le h1.le ⟨hm.1.le, hm.2.le⟩
  have hS0 : S P θ (zP P θ (qProp P θ σ i)) = P.surplus (qProp P θ σ i) := by rw [S, hq]
  rw [hq, hS0] at hstrict
  have hsub : z1 P θ σ r κ A i - zP P θ (qProp P θ σ i) = -((p1 κ r i + κ) * A) := by linarith
  rw [hsub] at hstrict
  have hc : 0 < σ * (1 - θ) := mul_pos hσ (by linarith)
  have := mul_lt_mul_of_pos_left
    (show liq P θ (qProp P θ σ i) * ((p1 κ r i + κ) * A) <
      P.surplus (qProp P θ σ i) - S P θ (z1 P θ σ r κ A i) by linarith) hc
  simp only [psi1, qu1]
  rw [S] at this
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, (11.51), p. 311: `ψ₀ < σ(1 − θ) S'(z₀)(p* + κ)A`. -/
theorem ineq_1151 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {σ i r κ A : ℝ} (hσ : 0 < σ)
    (hi : 0 < i) (hW : 0 < σ * θ - i * (1 - θ)) (hpk : 0 < (κ / r + κ) * A) :
    psi0 P θ σ r κ A i < σ * (1 - θ) * liq P θ (qProp P θ σ i) * ((κ / r + κ) * A) := by
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hzm := zP_mem (P := P) h0.le h1.le ⟨hm.1.le, hm.2.le⟩
  have hwlt := zP_qProp_lt (P := P) (σ := σ) hS h0 h1.le hi hW
  have hz0 : 0 < zP P θ (qProp P θ σ i) := by
    have := zP_strictMonoOn (P := P) h0.le h1.le (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hm.1.le) hm.1
    rwa [zP_zero] at this
  set z₀ := zP P θ (qProp P θ σ i) with hz₀
  set h := (κ / r + κ) * A with hh
  set w := zP P θ P.qstar
  set y := min (z₀ + h) w with hy
  have hy1 : z₀ < y := lt_min (by linarith) hwlt
  have hy2 : y ≤ w := min_le_right _ _
  have hy3 : y ≤ z₀ + h := min_le_left _ _
  have hSy : S P θ (z₀ + h) = S P θ y := (S_surplusShape (P := P) h0 h1.le).eq_min
  have hstrict := S_lt_tangent hS h0 h1.le (Ω := z₀) (Ω' := y) ⟨hz0, hzm.2⟩
    ⟨hz0.le.trans hy1.le, hy2⟩ hy1.ne'
  have hq := qP_zP (P := P) h0.le h1.le ⟨hm.1.le, hm.2.le⟩
  rw [hz₀, hq] at hstrict
  rw [← hz₀] at hstrict
  have hD := liq_pos (P := P) hS h0 h1.le hm.1 hm.2
  have hDh := mul_le_mul_of_nonneg_left (show y - z₀ ≤ h by linarith) hD.le
  have hS0 : S P θ z₀ = P.surplus (qProp P θ σ i) := by rw [S, hz₀, hq]
  have hc : 0 < σ * (1 - θ) := mul_pos hσ (by linarith)
  have key : P.surplus (q0 P θ σ r κ A i) - P.surplus (qProp P θ σ i) <
      liq P θ (qProp P θ σ i) * h := by
    have e : P.surplus (q0 P θ σ r κ A i) = S P θ (z₀ + h) := rfl
    rw [e, hSy, ← hS0]
    linarith
  have := mul_lt_mul_of_pos_left key hc
  simp only [psi0]
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: "conditions (11.50) and (11.51) imply that
`ψ₀ < ψ₁`" whenever the `ν = 1` monetary equilibrium exists. -/
theorem psi0_lt_psi1 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {σ i r κ A : ℝ} (hσ : 0 < σ)
    (hi : 0 < i) (hir : i < r) (hκ : 0 < κ) (hA : 0 < A) (hW : 0 < σ * θ - i * (1 - θ))
    (hz : 0 < z1 P θ σ r κ A i) : psi0 P θ σ r κ A i < psi1 P θ σ r κ A i := by
  have hr : 0 < r := hi.trans hir
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hpk : 0 < (κ / r + κ) * A := by have := div_pos hκ hr; positivity
  have h50 := ineq_1150 hS h0 h1 hσ hi hir hκ hA hW hz
  have h51 := ineq_1151 (r := r) (κ := κ) (A := A) hS h0 h1 hσ hi hW hpk
  have hD := liq_pos (P := P) hS h0 h1.le hm.1 hm.2
  have hc : 0 ≤ σ * (1 - θ) * liq P θ (qProp P θ σ i) :=
    (mul_pos (mul_pos hσ (by linarith)) hD).le
  have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by linarith [pstar_lt_p1 hr hκ hi hir] : κ / r + κ ≤ p1 κ r i + κ) hA.le) hc
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 310–311: "if a monetary equilibrium exists with
`ν = 1`, and `ψ ∈ [ψ₀, ψ₁]`, then there is also a monetary equilibrium with `ν = 0` and
`p = p*`": both equilibria exist (and differ: `p₁ ≠ p*`). -/
theorem multiple_equilibria (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {σ i r κ A ψ : ℝ}
    (hσ : 0 < σ) (hi : 0 < i) (hir : i < r) (hκ : 0 < κ) (hA : 0 < A)
    (hW : 0 < σ * θ - i * (1 - θ)) (hz : 0 < z1 P θ σ r κ A i)
    (hψ : ψ ∈ Set.Icc (psi0 P θ σ r κ A i) (psi1 P θ σ r κ A i)) :
    IsEquilibrium P θ σ i r κ A ψ (qProp P θ σ i) (qu1 P θ σ r κ A i) (z1 P θ σ r κ A i)
      (p1 κ r i) 1 ∧
    IsEquilibrium P θ σ i r κ A ψ (q0 P θ σ r κ A i) (qProp P θ σ i) (z0 P θ σ i) (κ / r) 0 ∧
    p1 κ r i ≠ κ / r :=
  ⟨(isEquilibrium_one_iff hS h0 h1.le hσ hi hir hκ hA.le hW hz).mpr hψ.2,
    (isEquilibrium_zero_iff hS h0 h1.le hσ hi hW).mpr hψ.1,
    (pstar_lt_p1 (hi.trans hir) hκ hi hir).ne'⟩

/-! ### The two special cases (pp. 311–312) -/

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: `S` is continuous. -/
theorem S_continuous (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Continuous (S P θ) :=
  P.surplus_continuousOn.comp_continuous (qP_continuous h0 h1)
    fun z => Set.mem_Ici.mpr (qP_mem θ z).1

/-- Nosal and Rocheteau (2011), Ch 11, p. 311 (first special case, **corrected**): as `i → 0`,
the deviant uninformed seller's output `q₁ᵘ = ω⁻¹(z₁)` tends to
`ω⁻¹[ω(q*) − (p* + κ)A]`. -/
theorem tendsto_qu1 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r κ A : ℝ} (hσ : 0 < σ)
    (hr : 0 < r) :
    Tendsto (qu1 P θ σ r κ A) (𝓝[>] 0)
      (𝓝 (qP P θ (zP P θ P.qstar - (κ / r + κ) * A))) :=
  ((qP_continuous (P := P) h0.le h1).tendsto _).comp (tendsto_z1_zero hS h0 hσ hr)

/-- Nosal and Rocheteau (2011), Ch 11, p. 311 (first special case): as `i → 0`,
`ψ₁ → σ(1 − θ){[u(q*) − c(q*)] − [u(q̂) − c(q̂)]}`, `q̂ = ω⁻¹[ω(q*) − (p* + κ)A]`. -/
theorem tendsto_psi1 (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ r κ A : ℝ} (hσ : 0 < σ)
    (hr : 0 < r) :
    Tendsto (psi1 P θ σ r κ A) (𝓝[>] 0)
      (𝓝 (σ * (1 - θ) * (P.surplus P.qstar - S P θ (zP P θ P.qstar - (κ / r + κ) * A)))) :=
  (((surplus_continuousAt_qstar (P := P)).tendsto.comp (tendsto_qProp hS h0 hσ)).sub
    (((S_continuous (P := P) h0.le h1).tendsto _).comp
      (tendsto_z1_zero (A := A) (κ := κ) hS h0 hσ hr))).const_mul (σ * (1 - θ))

/-- Nosal and Rocheteau (2011), Ch 11, p. 311, first special case (`i` close to `0`,
`(p* + κ)A < ω(q*)`): `q₁ → q*`, `q₁ᵘ → q̂ = ω⁻¹[ω(q*) − (p* + κ)A] < q*`, `ψ₀ → 0` and
`ψ₁ → σ(1 − θ){[u(q*) − c(q*)] − [u(q̂) − c(q̂)]} > 0`: "if the cost of acquiring information is
sufficiently small, then there are multiple equilibria". -/
theorem special_case_one (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {σ r κ A : ℝ} (hσ : 0 < σ)
    (hr : 0 < r) (hpk : 0 < (κ / r + κ) * A) (hlow : (κ / r + κ) * A < zP P θ P.qstar) :
    Tendsto (fun i => qProp P θ σ i) (𝓝[>] 0) (𝓝 P.qstar) ∧
    Tendsto (qu1 P θ σ r κ A) (𝓝[>] 0) (𝓝 (qP P θ (zP P θ P.qstar - (κ / r + κ) * A))) ∧
    qP P θ (zP P θ P.qstar - (κ / r + κ) * A) < P.qstar ∧
    Tendsto (psi0 P θ σ r κ A) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (psi1 P θ σ r κ A) (𝓝[>] 0)
      (𝓝 (σ * (1 - θ) * (P.surplus P.qstar - S P θ (zP P θ P.qstar - (κ / r + κ) * A)))) ∧
    0 < σ * (1 - θ) * (P.surplus P.qstar - S P θ (zP P θ P.qstar - (κ / r + κ) * A)) := by
  have hw := zP_qstar_pos (P := P) h0.le h1.le
  have hmem : zP P θ P.qstar - (κ / r + κ) * A ∈ Set.Icc 0 (zP P θ P.qstar) :=
    ⟨by linarith, by linarith⟩
  have hlt : zP P θ P.qstar - (κ / r + κ) * A < zP P θ P.qstar := by linarith
  have hq := qP_strictMonoOn (P := P) h0.le h1.le hmem ⟨hw.le, le_rfl⟩ hlt
  rw [qP_of_le h0.le h1.le le_rfl] at hq
  have hs := S_strictMonoOn (P := P) h0 h1.le hmem ⟨hw.le, le_rfl⟩ hlt
  rw [S_of_le h0.le h1.le le_rfl] at hs
  exact ⟨tendsto_qProp hS h0 hσ, tendsto_qu1 hS h0 h1.le hσ hr, hq,
    tendsto_psi0 hS h0 h1.le hσ hpk.le, tendsto_psi1 hS h0 h1.le hσ hr,
    mul_pos (mul_pos hσ (by linarith)) (by linarith)⟩

/-- Nosal and Rocheteau (2011), Ch 11, p. 311 (**printed error**: "`q₁ᵘ = ω⁻¹[(p* + κ)A]`"):
counterexample with `u = 2√q`, `c = q`, `θ = 1/2`, `σ = r = κ = 1`, `A = 1/4`
(`ω(q*) = 3/2`, `(p* + κ)A = 1/2`): `q₁ᵘ → ω⁻¹(1)`, which differs from the printed
`ω⁻¹(1/2)`. -/
theorem printed_qu1_limit_wrong :
    Tendsto (qu1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 4)) (𝓝[>] 0)
      (𝓝 (qP Examples.sqrtLinear (1 / 2) 1)) ∧
    qP Examples.sqrtLinear (1 / 2) 1 ≠ qP Examples.sqrtLinear (1 / 2) ((1 / 1 + 1) * (1 / 4)) := by
  have hw : zP Examples.sqrtLinear (1 / 2) Examples.sqrtLinear.qstar = 3 / 2 := by
    rw [Examples.sqrtLinear_qstar]
    change (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * (2 * Real.sqrt 1) = 3 / 2
    rw [Real.sqrt_one]
    norm_num
  have ht := tendsto_qu1 (P := Examples.sqrtLinear) (θ := 1 / 2) (σ := 1) (r := 1) (κ := 1)
    (A := 1 / 4) Examples.sqrtLinear_smooth (by norm_num) (by norm_num) one_pos one_pos
  rw [hw, show (3 / 2 : ℝ) - (1 / 1 + 1) * (1 / 4) = 1 by norm_num] at ht
  refine ⟨ht, ?_⟩
  have hmono := qP_strictMonoOn (P := Examples.sqrtLinear) (θ := 1 / 2) (by norm_num)
    (by norm_num)
  rw [hw] at hmono
  have := hmono (a := (1 / 1 + 1) * (1 / 4)) (b := 1) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num)
  exact this.ne'

/-- Nosal and Rocheteau (2011), Ch 11, p. 312, second special case (`(p* + κ)A ≥ ω(q*)`): the
equilibrium with informed sellers has `q₁ = q*`, `q₁ᵘ = 0` and threshold
`ψ₁ = σ(1 − θ)[u(q*) − c(q*)]`; the monetary equilibrium with uninformed sellers has `q₀ = q*`
and `ψ₀ = σ(1 − θ){[u(q*) − c(q*)] − [u(q₀ᵘ) − c(q₀ᵘ)]} < ψ₁` (as `q₀ᵘ > 0`), so both exist for
every `ψ ∈ [ψ₀, ψ₁]`. -/
theorem special_case_two (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {σ i r κ A : ℝ}
    (hσ : 0 < σ) (hi : 0 < i) (hW : 0 < σ * θ - i * (1 - θ))
    (hhigh : zP P θ P.qstar ≤ (κ / r + κ) * A) :
    q0 P θ σ r κ A i = P.qstar ∧
    psi0 P θ σ r κ A i = σ * (1 - θ) * (P.surplus P.qstar - P.surplus (qProp P θ σ i)) ∧
    psi0 P θ σ r κ A i < σ * (1 - θ) * P.surplus P.qstar ∧
    ∀ ψ ∈ Set.Icc (psi0 P θ σ r κ A i) (σ * (1 - θ) * P.surplus P.qstar),
      IsEquilibrium P θ σ i r κ A ψ P.qstar 0 0 (κ / r) 1 ∧
      IsEquilibrium P θ σ i r κ A ψ (q0 P θ σ r κ A i) (qProp P θ σ i) (z0 P θ σ i)
        (κ / r) 0 := by
  have hm := qProp_mem (θ := θ) (σ := σ) (P := P) hS hi hW
  have hzm := zP_mem (P := P) h0.le h1.le ⟨hm.1.le, hm.2.le⟩
  have hq0 : q0 P θ σ r κ A i = P.qstar := by
    simp only [q0, z0]
    exact qP_of_le h0.le h1.le (by linarith [hzm.1])
  have hpsi : psi0 P θ σ r κ A i =
      σ * (1 - θ) * (P.surplus P.qstar - P.surplus (qProp P θ σ i)) := by
    simp only [psi0, hq0]
  have hpos := P.surplus_pos hm.1 (hm.2.trans P.qstar_lt_qbar)
  have hlt : psi0 P θ σ r κ A i < σ * (1 - θ) * P.surplus P.qstar := by
    rw [hpsi]
    have := mul_pos (mul_pos hσ (by linarith : (0 : ℝ) < 1 - θ)) hpos
    nlinarith
  refine ⟨hq0, hpsi, hlt, fun ψ hψ => ⟨?_, ?_⟩⟩
  · exact (isEquilibrium_one_satiated_iff h0 h1.le hσ.le hi.le hhigh).mpr hψ.2
  · exact (isEquilibrium_zero_iff hS h0 h1.le hσ hi hW).mpr hψ.1

/-! ### Instances (non-vacuity) -/

/-- Nosal and Rocheteau (2011), Ch 11, pp. 308–311 (non-vacuity of `IsEquilibrium`): with
`u = 2√q`, `c = q`, `θ = 1/2`, `σ = 1`, `i = 1/2`, `r = κ = 1` and `A = 1/18`, `q₁ = 1/9`,
`p₁ = 3`, `z₁ = 1/6 > 0`, and at `ψ = ψ₁` both the equilibrium with informed sellers and the
one with uninformed sellers exist. -/
theorem equilibria_sqrtLinear :
    z1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) (1 / 2) = 1 / 6 ∧
    IsEquilibrium Examples.sqrtLinear (1 / 2) 1 (1 / 2) 1 1 (1 / 18)
      (psi1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) (1 / 2)) (1 / 9)
      (qu1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) (1 / 2)) (1 / 6) 3 1 ∧
    IsEquilibrium Examples.sqrtLinear (1 / 2) 1 (1 / 2) 1 1 (1 / 18)
      (psi1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) (1 / 2))
      (q0 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) (1 / 2)) (1 / 9)
      (z0 Examples.sqrtLinear (1 / 2) 1 (1 / 2)) (1 / 1) 0 := by
  have hq : qProp Examples.sqrtLinear (1 / 2) 1 (1 / 2) = 1 / 9 := qProp_sqrtLinear_half
  have hzq : zP Examples.sqrtLinear (1 / 2) (1 / 9) = 7 / 18 := by
    change (1 / 2 : ℝ) * (1 / 9) + (1 - 1 / 2) * (2 * Real.sqrt (1 / 9)) = 7 / 18
    rw [sqrt_one_ninth]
    norm_num
  have hp : p1 1 1 (1 / 2) = 3 := by norm_num [p1]
  have hz : z1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) (1 / 2) = 1 / 6 := by
    simp only [z1, hq, hzq, hp]
    norm_num
  obtain ⟨e1, e0, -⟩ := multiple_equilibria (P := Examples.sqrtLinear) (θ := 1 / 2) (σ := 1)
    (i := 1 / 2) (r := 1) (κ := 1) (A := 1 / 18)
    (ψ := psi1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) (1 / 2)) Examples.sqrtLinear_smooth
    (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) one_pos (by norm_num)
    (by norm_num) (by rw [hz]; norm_num)
    ⟨(psi0_lt_psi1 Examples.sqrtLinear_smooth (by norm_num) (by norm_num) one_pos (by norm_num)
      (by norm_num) one_pos (by norm_num) (by norm_num) (by rw [hz]; norm_num)).le, le_rfl⟩
  rw [hq, hz, hp] at e1
  rw [hq] at e0
  exact ⟨hz, e1, e0⟩

/-- Nosal and Rocheteau (2011), Ch 11, p. 309 (non-vacuity of `exists_ibar`): with `u = 2√q`,
`c = q`, `θ = 1/2`, `σ = r = κ = 1` and `A = 1/18` there is `ī ∈ (0, 1)` with `z₁ > 0` iff
`i < ī`. -/
theorem exists_ibar_sqrtLinear :
    ∃ ib ∈ Set.Ioo (0 : ℝ) 1, z1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) ib = 0 ∧
      ∀ i ∈ Set.Ioo (0 : ℝ) 1, (0 < z1 Examples.sqrtLinear (1 / 2) 1 1 1 (1 / 18) i ↔ i < ib) := by
  have hw : zP Examples.sqrtLinear (1 / 2) Examples.sqrtLinear.qstar = 3 / 2 := by
    rw [Examples.sqrtLinear_qstar]
    change (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * (2 * Real.sqrt 1) = 3 / 2
    rw [Real.sqrt_one]
    norm_num
  exact exists_ibar Examples.sqrtLinear_smooth sqrtLinear_C2 (by norm_num) (by norm_num) one_pos
    one_pos one_pos (by norm_num) (by norm_num) (by rw [hw]; norm_num)

end NosalRocheteau.AssetPrices.Recognizability

set_option linter.style.longLine false
#print axioms NosalRocheteau.AssetPrices.LucasTree.pstar
#print axioms NosalRocheteau.AssetPrices.LucasTree.buyerObj
#print axioms NosalRocheteau.AssetPrices.LucasTree.cm_objective_eq
#print axioms NosalRocheteau.AssetPrices.LucasTree.c_tq_eq_min
#print axioms NosalRocheteau.AssetPrices.LucasTree.tioliSurplus_eq_tq
#print axioms NosalRocheteau.AssetPrices.LucasTree.Vb_eq
#print axioms NosalRocheteau.AssetPrices.LucasTree.cm_choice_eq
#print axioms NosalRocheteau.AssetPrices.LucasTree.cm_choice_isMaxOn_iff
#print axioms NosalRocheteau.AssetPrices.LucasTree.liqCost
#print axioms NosalRocheteau.AssetPrices.LucasTree.mul_sub_pstar
#print axioms NosalRocheteau.AssetPrices.LucasTree.liqCost_eq_sub
#print axioms NosalRocheteau.AssetPrices.LucasTree.hasDerivAt_liqCost
#print axioms NosalRocheteau.AssetPrices.LucasTree.liqCost_strictMonoOn
#print axioms NosalRocheteau.AssetPrices.LucasTree.liqCost_neg_iff
#print axioms NosalRocheteau.AssetPrices.LucasTree.liqCost_eq_zero_iff
#print axioms NosalRocheteau.AssetPrices.LucasTree.liqCost_pos_iff
#print axioms NosalRocheteau.AssetPrices.LucasTree.pstar_pos
#print axioms NosalRocheteau.AssetPrices.LucasTree.add_pos_of_pstar_le
#print axioms NosalRocheteau.AssetPrices.LucasTree.buyerObj_eq_reduced
#print axioms NosalRocheteau.AssetPrices.LucasTree.isMaxOn_buyerObj_iff
#print axioms NosalRocheteau.AssetPrices.LucasTree.reduced_tioli_iff
#print axioms NosalRocheteau.AssetPrices.LucasTree.liq
#print axioms NosalRocheteau.AssetPrices.LucasTree.liq_eq_zD
#print axioms NosalRocheteau.AssetPrices.LucasTree.liq_mem
#print axioms NosalRocheteau.AssetPrices.LucasTree.zD_continuousAt
#print axioms NosalRocheteau.AssetPrices.LucasTree.liq_continuousAt
#print axioms NosalRocheteau.AssetPrices.LucasTree.qD_continuousAt
#print axioms NosalRocheteau.AssetPrices.LucasTree.liq_strictAntiOn
#print axioms NosalRocheteau.AssetPrices.LucasTree.liq_strictMonoOn_sigma
#print axioms NosalRocheteau.AssetPrices.LucasTree.tendsto_liq
#print axioms NosalRocheteau.AssetPrices.LucasTree.not_isMaxOn_of_lt_pstar
#print axioms NosalRocheteau.AssetPrices.LucasTree.isMaxOn_pstar_iff
#print axioms NosalRocheteau.AssetPrices.LucasTree.tq_eq_qstar_of_le
#print axioms NosalRocheteau.AssetPrices.LucasTree.demand
#print axioms NosalRocheteau.AssetPrices.LucasTree.isMaxOn_iff_eq_demand
#print axioms NosalRocheteau.AssetPrices.LucasTree.existsUnique_isMaxOn_of_gt
#print axioms NosalRocheteau.AssetPrices.LucasTree.demand_pos
#print axioms NosalRocheteau.AssetPrices.LucasTree.foc_demand
#print axioms NosalRocheteau.AssetPrices.LucasTree.isMaxOn_iff_foc
#print axioms NosalRocheteau.AssetPrices.LucasTree.demand_lt
#print axioms NosalRocheteau.AssetPrices.LucasTree.demand_strictAntiOn
#print axioms NosalRocheteau.AssetPrices.LucasTree.sellerObj
#print axioms NosalRocheteau.AssetPrices.LucasTree.seller_isMaxOn_iff_of_gt
#print axioms NosalRocheteau.AssetPrices.LucasTree.seller_isMaxOn_pstar
#print axioms NosalRocheteau.AssetPrices.LucasTree.seller_not_isMaxOn_of_lt
#print axioms NosalRocheteau.AssetPrices.LucasTree.aggOf
#print axioms NosalRocheteau.AssetPrices.LucasTree.aggOf_empty
#print axioms NosalRocheteau.AssetPrices.LucasTree.aggOf_singleton
#print axioms NosalRocheteau.AssetPrices.LucasTree.aggOf_Ici
#print axioms NosalRocheteau.AssetPrices.LucasTree.buyerDemand
#print axioms NosalRocheteau.AssetPrices.LucasTree.aggDemand
#print axioms NosalRocheteau.AssetPrices.LucasTree.aggDemand_of_lt
#print axioms NosalRocheteau.AssetPrices.LucasTree.aggDemand_pstar
#print axioms NosalRocheteau.AssetPrices.LucasTree.aggDemand_of_gt
#print axioms NosalRocheteau.AssetPrices.LucasTree.MarketClears
#print axioms NosalRocheteau.AssetPrices.LucasTree.satThreshold
#print axioms NosalRocheteau.AssetPrices.LucasTree.satThreshold_eq
#print axioms NosalRocheteau.AssetPrices.LucasTree.satThreshold_pos
#print axioms NosalRocheteau.AssetPrices.LucasTree.satThreshold_lt
#print axioms NosalRocheteau.AssetPrices.LucasTree.marketClears_iff
#print axioms NosalRocheteau.AssetPrices.LucasTree.exists_demand_eq
#print axioms NosalRocheteau.AssetPrices.LucasTree.existsUnique_marketClears
#print axioms NosalRocheteau.AssetPrices.LucasTree.pe
#print axioms NosalRocheteau.AssetPrices.LucasTree.pe_spec
#print axioms NosalRocheteau.AssetPrices.LucasTree.pe_eq_iff
#print axioms NosalRocheteau.AssetPrices.LucasTree.pe_cases
#print axioms NosalRocheteau.AssetPrices.LucasTree.pstar_le_pe
#print axioms NosalRocheteau.AssetPrices.LucasTree.pe_eq_pstar_iff
#print axioms NosalRocheteau.AssetPrices.LucasTree.pstar_lt_pe_iff
#print axioms NosalRocheteau.AssetPrices.LucasTree.demand_pe
#print axioms NosalRocheteau.AssetPrices.LucasTree.qe
#print axioms NosalRocheteau.AssetPrices.LucasTree.c_qe
#print axioms NosalRocheteau.AssetPrices.LucasTree.qe_eq_qD
#print axioms NosalRocheteau.AssetPrices.LucasTree.qe_lt_qstar_iff
#print axioms NosalRocheteau.AssetPrices.LucasTree.pe_eq_118
#print axioms NosalRocheteau.AssetPrices.LucasTree.liquidityPremium_pos_iff
#print axioms NosalRocheteau.AssetPrices.LucasTree.pe_strictMonoOn_sigma
#print axioms NosalRocheteau.AssetPrices.LucasTree.pe_strictAntiOn_r
#print axioms NosalRocheteau.AssetPrices.LucasTree.pe_sigma_eq_of_le
#print axioms NosalRocheteau.AssetPrices.LucasTree.hasDerivAt_pstar
#print axioms NosalRocheteau.AssetPrices.LucasTree.tendsto_pstar_kappa
#print axioms NosalRocheteau.AssetPrices.LucasTree.lt_satThreshold_of_kappa
#print axioms NosalRocheteau.AssetPrices.LucasTree.liqCost_pe_spec
#print axioms NosalRocheteau.AssetPrices.LucasTree.tendsto_liqCost_kappa
#print axioms NosalRocheteau.AssetPrices.LucasTree.tendsto_qe_kappa
#print axioms NosalRocheteau.AssetPrices.LucasTree.qss_foc
#print axioms NosalRocheteau.AssetPrices.LucasTree.tendsto_pe_kappa
#print axioms NosalRocheteau.AssetPrices.LucasTree.sqrt_satThreshold
#print axioms NosalRocheteau.AssetPrices.LucasTree.sqrt_pe
#print axioms NosalRocheteau.AssetPrices.LucasTree.sqrt_pe_satiated
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.nominalRate
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.nominalRate_lt_iff
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.portfolioObj
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.cm_objective_eq
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.Vb_eq
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.cm_choice_eq
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.relCost
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.relCost_eq
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.portfolioObj_eq_1112
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.costs
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.liquidity
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.aggregate_liquidity
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.portfolioObj_eq_objective
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.liquidity_nonneg
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.relCost_eq_mul
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.isBestRatio_asset
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.isBestRatio_money
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.isOptimal_iff_of_relCost_neg
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.isOptimal_iff_of_relCost_pos
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.isOptimal_iff_of_relCost_eq
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.ell
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.eq_ell_iff
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.ell_mem
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.isMaxOn_reduced_iff_ell
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.ell_strictAntiOn
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.tendsto_ell
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.tendsto_q
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.pm
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.relCost_eq_mul_pm
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.relCost_eq_zero_iff
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.relCost_neg_iff
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.relCost_pos_iff
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.pstar_lt_pm
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.pm_add
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.liqCost_pm
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.monThreshold
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.demand_pm
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.monThreshold_lt_satThreshold
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.monThreshold_pos
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.assetDemand
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.assetDemand_of_lt_pstar
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.isOptimal_pstar_iff
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.assetDemand_pstar
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.assetDemand_of_lt_pm
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.isOptimal_pm_iff
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.assetDemand_pm
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.assetDemand_of_gt_pm
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.aggOf_Icc
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.aggAssetDemand
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.mem_aggAssetDemand_iff
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.existsUnique_marketClears
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.IsMonetaryEq
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.IsMonetaryEq.tie
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.IsMonetaryEq.lt_r
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.IsMonetaryEq.gamma_lt_one
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.IsMonetaryEq.price_eq
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.IsMonetaryEq.z_eq
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.exists_monetaryEq_iff
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.IsMonetaryEq.assetReturn_eq
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.assetReturn_eq_gamma_inv
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.assetReturn_gt_one
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.hasDerivAt_pm
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.pm_strictMonoOn
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.tendsto_pm
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.tendsto_assetReturn
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.tendsto_realBalances
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.sqrt_ell
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.sqrt_monThreshold
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.sqrt_monetaryEq
#print axioms NosalRocheteau.AssetPrices.MonetaryPolicy.sqrt_not_sufficient
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.mk
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.r
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.σ
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.πH
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.κH
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.κL
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.r_pos
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.σ_pos
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.πH_pos
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.πH_lt_one
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.κL_nonneg
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.κL_lt_κH
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.πL
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.κbar
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.pstar
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.πL_pos
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.κH_sub_κbar
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.κL_sub_κbar
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.sum_dev_eq_zero
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.κL_lt_κbar
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.κbar_lt_κH
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.κbar_pos
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.pstar_pos
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.r_mul_pstar
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.RiskEnv.r_mul_sub_pstar
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.Vb_eq_1117
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.obj
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.cm_objective_eq
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.IsOpt
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.foc18
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.foc19
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.ratio_qstar
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.one_le_ratio
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.tq_pos
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.tq_mono
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.tq_lt
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.tq_eq_qstar_iff
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.hasDerivAt_tS_pos
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.tS_le_add_mul
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.deriv_nonpos_of_right_le
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.hasDerivAt_obj_z
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.hasDerivAt_obj_a
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.isOpt_iff_foc
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.foc19_eq_zero
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.foc18_eq_zero
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.price_eq_1120
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.efficient_price_eq
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.isOpt_of_1121
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.necessary_1121
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.isOpt_at_zero
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.not_necessary_1121_at_zero
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.premium_of_not_1121
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.monetary_rate_bound
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.gamma_lt_one_iff
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.rho
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.rho_eq
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.rho_eq_bracket
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.rho_neg_iff
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.rho_self
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.eq_1153
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.eq_1154
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.price_identity
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.price_1123_iff
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.price_1123
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.return_eq_1124
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.return_gt_iff
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.monetary_eq_return_gt
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.riskless_price_gt
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.tendsto_of_foc
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.tendsto_eq_of_monetary
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.sqrtEnv
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.sqrt_ratio
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.instance_isOpt
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.instance_rho
#print axioms NosalRocheteau.AssetPrices.RiskLiquidity.instance_return_gt
#print axioms NosalRocheteau.AssetPrices.YieldStructure.liquidPortfolio
#print axioms NosalRocheteau.AssetPrices.YieldStructure.OfferFeasible
#print axioms NosalRocheteau.AssetPrices.YieldStructure.offer_le
#print axioms NosalRocheteau.AssetPrices.YieldStructure.offer_attained
#print axioms NosalRocheteau.AssetPrices.YieldStructure.Ub_eq
#print axioms NosalRocheteau.AssetPrices.YieldStructure.liquidPortfolio_update
#print axioms NosalRocheteau.AssetPrices.YieldStructure.hasDerivAt_Ub_z
#print axioms NosalRocheteau.AssetPrices.YieldStructure.hasDerivAt_Ub_a
#print axioms NosalRocheteau.AssetPrices.YieldStructure.marginal_ratio
#print axioms NosalRocheteau.AssetPrices.YieldStructure.holdCost
#print axioms NosalRocheteau.AssetPrices.YieldStructure.liqWeight
#print axioms NosalRocheteau.AssetPrices.YieldStructure.portfolio
#print axioms NosalRocheteau.AssetPrices.YieldStructure.objective_eq_1130
#print axioms NosalRocheteau.AssetPrices.YieldStructure.eq_1131
#print axioms NosalRocheteau.AssetPrices.YieldStructure.price_1133
#print axioms NosalRocheteau.AssetPrices.YieldStructure.price_add_dividend
#print axioms NosalRocheteau.AssetPrices.YieldStructure.tie_of_price
#print axioms NosalRocheteau.AssetPrices.YieldStructure.isOptimal_of_1134
#print axioms NosalRocheteau.AssetPrices.YieldStructure.money_valued_iff
#print axioms NosalRocheteau.AssetPrices.YieldStructure.hasDerivAt_log_price
#print axioms NosalRocheteau.AssetPrices.YieldStructure.price_illiquid
#print axioms NosalRocheteau.AssetPrices.YieldStructure.dlogPrice_pos_iff
#print axioms NosalRocheteau.AssetPrices.YieldStructure.dlogPrice_strictMonoOn
#print axioms NosalRocheteau.AssetPrices.YieldStructure.ret
#print axioms NosalRocheteau.AssetPrices.YieldStructure.return_eq_1135
#print axioms NosalRocheteau.AssetPrices.YieldStructure.returns_ordered
#print axioms NosalRocheteau.AssetPrices.YieldStructure.return_lt_of_lt
#print axioms NosalRocheteau.AssetPrices.YieldStructure.printed_1136_trivial
#print axioms NosalRocheteau.AssetPrices.YieldStructure.printed_1136_insufficient
#print axioms NosalRocheteau.AssetPrices.YieldStructure.ratio_gt_one_iff
#print axioms NosalRocheteau.AssetPrices.YieldStructure.return_ratio_gt_one
#print axioms NosalRocheteau.AssetPrices.YieldStructure.hasDerivAt_log_return
#print axioms NosalRocheteau.AssetPrices.YieldStructure.dlogReturn_strictMonoOn
#print axioms NosalRocheteau.AssetPrices.YieldStructure.return_strictAntiOn
#print axioms NosalRocheteau.AssetPrices.YieldStructure.log_return_diff_approx
#print axioms NosalRocheteau.AssetPrices.YieldStructure.premium_eq
#print axioms NosalRocheteau.AssetPrices.YieldStructure.premium_pos
#print axioms NosalRocheteau.AssetPrices.YieldStructure.hasDerivAt_log_premium
#print axioms NosalRocheteau.AssetPrices.YieldStructure.dlogPremium_pos_iff
#print axioms NosalRocheteau.AssetPrices.YieldStructure.dlogPremium_pos_of_illiquid
#print axioms NosalRocheteau.AssetPrices.YieldStructure.premium_strictMonoOn
#print axioms NosalRocheteau.AssetPrices.YieldStructure.premium_strictAntiOn
#print axioms NosalRocheteau.AssetPrices.YieldStructure.sqrt_tS_isMaxOn
#print axioms NosalRocheteau.AssetPrices.YieldStructure.instance_positive_inflation
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.S
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.liq
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.zP'
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.curv
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.Psi
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.theta_mul_S
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.zP_qP_eq_min
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.eq_qP_iff
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.S_of_le
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.S_le
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.S_zero
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.S_surplusShape
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.S_concaveOn
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.S_strictConcaveOn
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.S_strictMonoOn
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.S_not_strictConcaveOn
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.zP'_pos
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.hasDerivAt_zP
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.liq_qstar
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.liq_eq_ratio
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.liq_strictAntiOn
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.liq_pos
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.liq_qProp
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.eq_qProp_of_liq
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.qE
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.qE_mem
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.zP_qE
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.zP_qstar_lt
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.qE_eq_qP
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.qP_pos
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.hasDerivAt_qE
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.hasDerivAt_qP
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.hasDerivWithinAt_S_Iic
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.hasDerivAt_S
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.S_le_tangent
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.S_lt_tangent
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.hasDerivAt_liq
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.liq_continuousOn
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.hasDerivAt_liq_qP
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.curv_neg
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.sqrtLinear_curv
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.region
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.Psi_concaveOn
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.convex_region
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.Psi_strictConcaveOn
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.PsiZ
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.PsiA
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.hasDerivAt_Psi_z
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.hasDerivAt_Psi_a
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.hasDerivAt_PsiZ_z
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.hasDerivAt_PsiZ_a
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.hasDerivAt_PsiA_z
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.hasDerivAt_PsiA_a
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.hessian
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.det_hessian
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.det_hessian_pos_iff
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.det_hessian_nu_one
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.hessian_za_neg_iff
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.hessian_aa_neg_iff
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.hessian_zz_neg
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.isMaxOn_snd
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.isMaxOn_fst
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.le_sat_of_isMaxOn_Psi
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.isMaxOn_Psi_nu_zero
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.buyer_unique
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.Psi_nu_one_eq
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.isMaxOn_Psi_nu_one_iff
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.sqrt_one_ninth
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.buyer_not_unique_nu_one
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.isMaxOn_Psi_pstar_iff
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.lt_sat_of_isMaxOn_Psi
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.qP_eq_qstar_iff
#print axioms NosalRocheteau.AssetPrices.ProportionalSurplus.PsiA_of_le
#print axioms NosalRocheteau.AssetPrices.Recognizability.Vb
#print axioms NosalRocheteau.AssetPrices.Recognizability.cm_objective_eq
#print axioms NosalRocheteau.AssetPrices.Recognizability.u_sub_omega
#print axioms NosalRocheteau.AssetPrices.Recognizability.Foc1141
#print axioms NosalRocheteau.AssetPrices.Recognizability.Foc1142
#print axioms NosalRocheteau.AssetPrices.Recognizability.kkt_scale_iff
#print axioms NosalRocheteau.AssetPrices.Recognizability.kkt_of_isMaxOn
#print axioms NosalRocheteau.AssetPrices.Recognizability.EqmDef.IsEquilibrium
#print axioms NosalRocheteau.AssetPrices.Recognizability.EqmDef.IsEquilibrium.mk
#print axioms NosalRocheteau.AssetPrices.Recognizability.EqmDef.IsEquilibrium.nu_mem
#print axioms NosalRocheteau.AssetPrices.Recognizability.EqmDef.IsEquilibrium.z_nonneg
#print axioms NosalRocheteau.AssetPrices.Recognizability.EqmDef.IsEquilibrium.eq_1137
#print axioms NosalRocheteau.AssetPrices.Recognizability.EqmDef.IsEquilibrium.eq_1138
#print axioms NosalRocheteau.AssetPrices.Recognizability.EqmDef.IsEquilibrium.buyer
#print axioms NosalRocheteau.AssetPrices.Recognizability.EqmDef.IsEquilibrium.seller_informed
#print axioms NosalRocheteau.AssetPrices.Recognizability.EqmDef.IsEquilibrium.seller_uninformed
#print axioms NosalRocheteau.AssetPrices.Recognizability.S_nonneg
#print axioms NosalRocheteau.AssetPrices.Recognizability.pstar_le_of_isMaxOn
#print axioms NosalRocheteau.AssetPrices.Recognizability.seller_choice_iff
#print axioms NosalRocheteau.AssetPrices.Recognizability.hasDerivAt_Psi_z_one
#print axioms NosalRocheteau.AssetPrices.Recognizability.isMaxOn_iff_foc
#print axioms NosalRocheteau.AssetPrices.Recognizability.p1
#print axioms NosalRocheteau.AssetPrices.Recognizability.z1
#print axioms NosalRocheteau.AssetPrices.Recognizability.qu1
#print axioms NosalRocheteau.AssetPrices.Recognizability.psi1
#print axioms NosalRocheteau.AssetPrices.Recognizability.p1_identity
#print axioms NosalRocheteau.AssetPrices.Recognizability.p1_unique
#print axioms NosalRocheteau.AssetPrices.Recognizability.pstar_lt_p1
#print axioms NosalRocheteau.AssetPrices.Recognizability.p1_strictMonoOn
#print axioms NosalRocheteau.AssetPrices.Recognizability.wedge_pos
#print axioms NosalRocheteau.AssetPrices.Recognizability.qProp_strictAntiOn
#print axioms NosalRocheteau.AssetPrices.Recognizability.zP_mem
#print axioms NosalRocheteau.AssetPrices.Recognizability.zP_qProp_lt
#print axioms NosalRocheteau.AssetPrices.Recognizability.z1_strictAntiOn
#print axioms NosalRocheteau.AssetPrices.Recognizability.tendsto_z1_zero
#print axioms NosalRocheteau.AssetPrices.Recognizability.tendsto_z1_r
#print axioms NosalRocheteau.AssetPrices.Recognizability.exists_ibar
#print axioms NosalRocheteau.AssetPrices.Recognizability.z1_neg_of_le
#print axioms NosalRocheteau.AssetPrices.Recognizability.qP_of_nonpos
#print axioms NosalRocheteau.AssetPrices.Recognizability.isEquilibrium_one_iff
#print axioms NosalRocheteau.AssetPrices.Recognizability.isEquilibrium_one_unique
#print axioms NosalRocheteau.AssetPrices.Recognizability.psi1_pos
#print axioms NosalRocheteau.AssetPrices.Recognizability.isEquilibrium_one_nonmonetary_iff
#print axioms NosalRocheteau.AssetPrices.Recognizability.not_isEquilibrium_one_monetary
#print axioms NosalRocheteau.AssetPrices.Recognizability.isEquilibrium_one_satiated_iff
#print axioms NosalRocheteau.AssetPrices.Recognizability.z0
#print axioms NosalRocheteau.AssetPrices.Recognizability.q0
#print axioms NosalRocheteau.AssetPrices.Recognizability.psi0
#print axioms NosalRocheteau.AssetPrices.Recognizability.foc_1148
#print axioms NosalRocheteau.AssetPrices.Recognizability.isEquilibrium_zero_iff
#print axioms NosalRocheteau.AssetPrices.Recognizability.isEquilibrium_zero_unique
#print axioms NosalRocheteau.AssetPrices.Recognizability.tendsto_q0u
#print axioms NosalRocheteau.AssetPrices.Recognizability.tendsto_z0
#print axioms NosalRocheteau.AssetPrices.Recognizability.tendsto_q0
#print axioms NosalRocheteau.AssetPrices.Recognizability.surplus_continuousAt_qstar
#print axioms NosalRocheteau.AssetPrices.Recognizability.tendsto_psi0
#print axioms NosalRocheteau.AssetPrices.Recognizability.q0u_lt_qstar
#print axioms NosalRocheteau.AssetPrices.Recognizability.psi0_pos
#print axioms NosalRocheteau.AssetPrices.Recognizability.z1_add_eq_z0
#print axioms NosalRocheteau.AssetPrices.Recognizability.ineq_1150
#print axioms NosalRocheteau.AssetPrices.Recognizability.ineq_1151
#print axioms NosalRocheteau.AssetPrices.Recognizability.psi0_lt_psi1
#print axioms NosalRocheteau.AssetPrices.Recognizability.multiple_equilibria
#print axioms NosalRocheteau.AssetPrices.Recognizability.S_continuous
#print axioms NosalRocheteau.AssetPrices.Recognizability.tendsto_qu1
#print axioms NosalRocheteau.AssetPrices.Recognizability.tendsto_psi1
#print axioms NosalRocheteau.AssetPrices.Recognizability.special_case_one
#print axioms NosalRocheteau.AssetPrices.Recognizability.printed_qu1_limit_wrong
#print axioms NosalRocheteau.AssetPrices.Recognizability.special_case_two
#print axioms NosalRocheteau.AssetPrices.Recognizability.equilibria_sqrtLinear
#print axioms NosalRocheteau.AssetPrices.Recognizability.exists_ibar_sqrtLinear
