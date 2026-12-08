/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.Proportional
import NRMoneyInEquilibrium.PortfolioExamples

/-!
# Linking the money-demand shapes with the portfolio lemma

Nosal and Rocheteau (2011), Chapter 4, (4.12)–(4.14), pp. 66–67, and Section 4.2.3, pp. 82–84,
with the portfolio problem of Chapter 10, (10.4)–(10.7), pp. 255–256.

The money core has two shapes of a buyer surplus: `Protocol.DemandShape` (money demand,
Chapter 4) and `PortfolioSurplus.SurplusShape` (portfolio lemma, Chapters 6, 10, 11).
* The take-it-or-leave-it surplus `TakeItOrLeaveIt.tS` equals
  `PortfolioExamples.tioliSurplus` on `[0, ∞)` (`tS_eq_tioliSurplus`), so the TIOLI money demand
  `MoneyDemand.zD` solves the reduced portfolio problem with `tioliSurplus`
  (`zD_isMaxOn_reduced`).
* `DemandShape` together with monotonicity on `[0, z̄]` gives `SurplusShape`
  (`surplusShape_of_demandShape`), and `SurplusShape` with `S(0) = 0` and the Inada condition
  gives `DemandShape` (`demandShape_of_surplusShape`). Without monotonicity the implication
  `DemandShape → SurplusShape` is false: `S(z) = √(min(z, 1)) − min(z, 1)` is a `DemandShape`
  and a `DemandSmooth` with threshold `1`, but it is not monotone, hence not a `SurplusShape`
  (`cex_demandShape`, `cex_demandSmooth`, `cex_not_surplusShape`).
* Hence the portfolio lemma applies to take-it-or-leave-it (`tS_surplusShape`,
  `tioli_exists_isOptimal_iff`) and to proportional bargaining for every `θ ∈ (0, 1]`
  (`Proportional.propSb_surplusShape`, `prop_exists_isOptimal_iff`, `prop_aggregate_eq`), but
  not to Nash bargaining with `θ < 1` (`NashDemand.nashSb_not_surplusShape`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.PortfolioLink

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioLemma NosalRocheteau.MoneyInEquilibrium.Proportional
open NosalRocheteau.MoneyInEquilibrium.PortfolioExamples

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66, and Ch 10, pp. 254–255: the
take-it-or-leave-it surplus of the money core equals the portfolio chapter's
`tioliSurplus` on `[0, ∞)`. -/
theorem tS_eq_tioliSurplus {z : ℝ} (hz : 0 ≤ z) : tS P z = tioliSurplus P z := by
  unfold tioliSurplus
  rcases le_total z (P.c P.qstar) with h | h
  · rw [min_eq_left h, tS_eq_g hz h, g]
  · rw [min_eq_right h, tS_of_le h, P.cinv_c P.qstar_pos.le, DMPrefs.surplus]

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66, and Ch 10, (10.4), p. 255: the money-demand
objective with `tS` and the reduced portfolio objective with `tioliSurplus` agree on `[0, ∞)`. -/
theorem demandObj_eq_reduced_tioli {σ ρ z : ℝ} (hz : 0 ≤ z) :
    demandObj (tS P) σ ρ z = reduced ρ σ (tioliSurplus P) z := by
  unfold demandObj reduced
  rw [tS_eq_tioliSurplus hz]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66, and Ch 10, (10.4), p. 255: an aggregate is
optimal for the money-demand problem with `tS` iff it is optimal for the reduced portfolio
problem with `tioliSurplus`. -/
theorem isMaxOn_tS_iff {σ ρ z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj (tS P) σ ρ) (Set.Ici 0) z ↔
      IsMaxOn (reduced ρ σ (tioliSurplus P)) (Set.Ici 0) z := by
  constructor
  · intro h y (hy : 0 ≤ y)
    have := h (Set.mem_Ici.mpr hy)
    change demandObj (tS P) σ ρ y ≤ demandObj (tS P) σ ρ z at this
    change reduced ρ σ (tioliSurplus P) y ≤ reduced ρ σ (tioliSurplus P) z
    rwa [demandObj_eq_reduced_tioli hy, demandObj_eq_reduced_tioli hz] at this
  · intro h y (hy : 0 ≤ y)
    have := h (Set.mem_Ici.mpr hy)
    change reduced ρ σ (tioliSurplus P) y ≤ reduced ρ σ (tioliSurplus P) z at this
    change demandObj (tS P) σ ρ y ≤ demandObj (tS P) σ ρ z
    rwa [demandObj_eq_reduced_tioli hy, demandObj_eq_reduced_tioli hz]

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67, and Ch 10, (10.7), p. 256: the
take-it-or-leave-it money demand `z(i)` of the money core solves the reduced portfolio problem
with `tioliSurplus`. -/
theorem zD_isMaxOn_reduced {σ i : ℝ} (hi : 0 < i) :
    IsMaxOn (reduced i σ (tioliSurplus P)) (Set.Ici 0) (zD (tS P) σ i) :=
  (isMaxOn_tS_iff (zD_spec tS_demandShape hi).1).mp (zD_spec tS_demandShape hi).2

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66, and Ch 10, p. 255: a `DemandShape` that is
monotone on `[0, z̄]` is a `SurplusShape`. -/
theorem surplusShape_of_demandShape {S : ℝ → ℝ} {zbar : ℝ} (h : DemandShape S zbar)
    (hm : MonotoneOn S (Set.Icc 0 zbar)) : SurplusShape S zbar where
  sat_pos := h.zbar_pos
  strictConcaveOn := h.strictConcaveOn
  monotoneOn := hm
  continuousOn := h.continuousOn
  const := h.eq_of_le

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66, and Ch 10, p. 255: a `SurplusShape` with
`S(0) = 0` and the Inada condition `S(z)/z → ∞` is a `DemandShape`. -/
theorem demandShape_of_surplusShape {S : ℝ → ℝ} {zbar : ℝ} (h : SurplusShape S zbar)
    (h0 : S 0 = 0) (hi : Tendsto (fun z => S z / z) (𝓝[>] 0) atTop) : DemandShape S zbar where
  zbar_pos := h.sat_pos
  map_zero := h0
  continuousOn := h.continuousOn
  strictConcaveOn := h.strictConcaveOn
  eq_of_le := h.const
  inada := hi

/-- Nosal and Rocheteau (2011), Ch 4, p. 66: the counterexample surplus
`S(z) = √(min(z, 1)) − min(z, 1)`. -/
noncomputable def cexSurplus (z : ℝ) : ℝ := Real.sqrt (min z 1) - min z 1

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66: `cexSurplus` is a `DemandShape` with
threshold `1`. -/
theorem cex_demandShape : DemandShape cexSurplus 1 where
  zbar_pos := one_pos
  map_zero := by simp [cexSurplus]
  continuousOn := ((Real.continuous_sqrt.comp (continuous_id.min continuous_const)).sub
    (continuous_id.min continuous_const)).continuousOn
  strictConcaveOn := by
    have h : StrictConcaveOn ℝ (Set.Icc 0 1) (fun z => Real.sqrt z - z) :=
      (Real.strictConcaveOn_sqrt.subset Set.Icc_subset_Ici_self (convex_Icc 0 1)).sub_convexOn
        (convexOn_id (convex_Icc 0 1))
    refine h.congr fun z hz => ?_
    simp only [cexSurplus, min_eq_left hz.2]
  eq_of_le z hz := by simp only [cexSurplus, min_eq_right hz, min_self]
  inada := by
    have h := tendsto_atTop_add_const_right _ (-1)
      (tendsto_inv_nhdsGT_zero.comp Examples.tendsto_sqrt_nhdsGT)
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with z hz
    have hs := Real.sqrt_pos.mpr hz.1
    have hss := Real.sq_sqrt hz.1.le
    simp only [Function.comp_apply, cexSurplus, min_eq_left hz.2.le]
    rw [eq_div_iff hz.1.ne', add_mul, inv_mul_eq_div, Real.div_sqrt]
    ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: `cexSurplus` is also a `DemandSmooth`
(left derivative `1/2 − 1 = −1/2 ≤ 0` at `1`). -/
theorem cex_demandSmooth : DemandSmooth cexSurplus 1 where
  differentiableAt z hz hz1 := by
    have h : HasDerivAt (fun x => Real.sqrt x - x) (1 / (2 * Real.sqrt z) - 1) z :=
      (Real.hasDerivAt_sqrt hz.ne').sub (hasDerivAt_id z)
    refine (h.congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [Iio_mem_nhds hz1] with x hx
    simp only [cexSurplus, min_eq_left (le_of_lt (Set.mem_Iio.mp hx))]
  leftDeriv_nonpos := by
    refine ⟨1 / (2 * Real.sqrt 1) - 1, by rw [Real.sqrt_one]; norm_num, ?_⟩
    have h : HasDerivAt (fun x => Real.sqrt x - x) (1 / (2 * Real.sqrt 1) - 1) 1 :=
      (Real.hasDerivAt_sqrt one_ne_zero).sub (hasDerivAt_id 1)
    refine h.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
      simp only [cexSurplus, min_eq_left hx.le]
    · simp only [cexSurplus, min_self]

/-- Nosal and Rocheteau (2011), Ch 4, p. 66, and Ch 10, p. 255: `cexSurplus` is not a
`SurplusShape` with satiation point `1` (`S(1/4) = 1/4 > 0 = S(1)`): `DemandShape` (even with
`DemandSmooth`) does not imply `SurplusShape`. -/
theorem cex_not_surplusShape : ¬ SurplusShape cexSurplus 1 := by
  intro h
  have hm := h.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩
    (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have h4 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [cexSurplus, min_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 1), min_self, h4,
    Real.sqrt_one] at hm
  norm_num at hm

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66, and Ch 10, p. 255: the take-it-or-leave-it
surplus is a `SurplusShape` with satiation point `c(q*)`. -/
theorem tS_surplusShape : SurplusShape (tS P) (P.c P.qstar) :=
  surplusShape_of_demandShape tS_demandShape tS_strictMonoOn.monotoneOn

/-- Nosal and Rocheteau (2011), Ch 10, (10.4)–(10.6), p. 255, with take-it-or-leave-it offers
(Ch 4, (4.12)): for `σ > 0` and nonnegative liquidity weights, a portfolio optimum exists iff
all holding costs are nonnegative. -/
theorem tioli_exists_isOptimal_iff {ι : Type*} [Fintype ι] {c g : ι → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hg : ∀ k, 0 ≤ g k) : (∃ x, IsOptimal c g σ (tS P) x) ↔ ∀ k, 0 ≤ c k :=
  exists_isOptimal_iff tS_surplusShape hσ hg

/-- Nosal and Rocheteau (2011), Ch 10, (10.4)–(10.6), p. 255, with proportional bargaining
(Ch 4, Section 4.2.3): for `θ ∈ (0, 1]`, `σ > 0` and nonnegative liquidity weights, a portfolio
optimum exists iff all holding costs are nonnegative. -/
theorem prop_exists_isOptimal_iff {ι : Type*} [Fintype ι] {c g : ι → ℝ} {θ σ : ℝ} (h0 : 0 < θ)
    (h1 : θ ≤ 1) (hσ : 0 < σ) (hg : ∀ k, 0 ≤ g k) :
    (∃ x, IsOptimal c g σ (propSb P θ) x) ↔ ∀ k, 0 ≤ c k :=
  exists_isOptimal_iff (propSb_surplusShape h0 h1) hσ hg

/-- Nosal and Rocheteau (2011), Ch 10, (10.7), p. 256, with proportional bargaining (Ch 4,
Section 4.2.3): with a positive best ratio all optimal portfolios have the same liquid
wealth. -/
theorem prop_aggregate_eq {ι : Type*} [Fintype ι] {c g x y : ι → ℝ} {θ ρ σ : ℝ} (h0 : 0 < θ)
    (h1 : θ ≤ 1) (hσ : 0 < σ) (hρ : IsBestRatio c g ρ) (hρ0 : 0 < ρ) (hg : ∀ k, 0 ≤ g k)
    (hx : IsOptimal c g σ (propSb P θ) x) (hy : IsOptimal c g σ (propSb P θ) y) :
    aggregate g x = aggregate g y :=
  hx.aggregate_eq (propSb_surplusShape h0 h1) hσ hρ hρ0 hg hy

end NosalRocheteau.MoneyInEquilibrium.PortfolioLink
