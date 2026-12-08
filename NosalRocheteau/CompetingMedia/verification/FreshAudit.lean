import NRMoneyInEquilibrium.PortfolioLink
import NRMoneyInEquilibrium.SteadyState
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import NREnvironment.Env
import Mathlib.Analysis.Convex.Extrema
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Money and capital with a linear storage technology

Nosal and Rocheteau (2011), Chapter 10 "Competing Media of Exchange", Section 10.1.1 "Linear
Storage Technology", pp. 252–257, eqs. (10.1)–(10.7).

A buyer carries real balances `φm` and capital `k`, which returns `Rk` in the next DM. Under
buyer take-it-or-leave-it offers the offer problem (10.3) is solved by `q = min(q*, c⁻¹(φm + k))`
with total payment `c(q)`, and the whole portfolio is spent when `φm + k < c(q*)`
(`payoff103_le`, `exists_offer103`). Substituting the linear `W^b` into (10.2)
(`cm_objective_eq`) gives the portfolio problem (10.4) (`obj104`), which is the core portfolio
problem with costs `(1 − β)/β` and `(1 − βR)/(βR)` per unit of DM liquidity
(`obj104_eq_objective`, `isMaxOn_obj104_iff`).

The liquidity return of either asset is `u'(q)/c'(q) − 1` at the traded `q`, which is the
derivative of the buyer's surplus in liquid wealth at every `Ω > 0`, including the kink
`Ω = c(q*)` (`liqReturn`, `hasDerivAt_tioliSurplus`), and equals the book's `[u'/c' − 1]⁺`
(`liqReturn_eq_max`). The Kuhn–Tucker conditions (10.5)–(10.6) are necessary and sufficient, and
holding nothing is never optimal (`isOptimal_iff_kkt`, `isOptimal_iff_105_106`, `aggregate_pos`).

Consequences (p. 256): money and capital coexist only if `R = 1` (`coexist_R_eq_one`); if
`R > 1` money is not valued, `φ = 0` (`phi_eq_zero_of_one_lt`), and `q` solves (10.7)
(`capital_only_107`, `isOptimal_capital_only`); if `R < 1` no capital is held
(`capital_zero_of_lt_one`); a solution exists iff `βR ≤ 1` (`exists_isOptimal_iff`,
`not_isOptimal_of_one_lt`). The quantity `q(R)` of (10.7) is strictly increasing in `R` and tends
to `q*` as `βR → 1` (`qK_strictMonoOn`, `tendsto_qK`). At `R = 1` every `φ ∈ [0, c(q)/M]` is a
steady state with the same `q` (`coexist_isOptimal`, `coexist_phi_mem`). Sellers hold no money
and hold capital only if `βR = 1` (`seller_isMaxOn_iff`). The derivatives `∂q/∂m = φ/c'(q)` and
`∂q/∂k = 1/c'(q)` of p. 255 (`hasDerivAt_q_m`, `hasDerivAt_q_k`). Instance `u = 2√q`, `c = q`:
`q(R) = (σβR/(σβR + 1 − βR))²` (`sqrtLinear_qK`).

Not formalised: the narrative nonstationary equilibria with `R < 1` (p. 256) and the one-time
welfare gain from consuming the capital stock (pp. 256–257), which the book only sketches.
-/

namespace NosalRocheteau.CompetingMedia.LinearStorage

open Filter Topology NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.SteadyState
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioLemma
open NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries
open NosalRocheteau.MoneyInEquilibrium.PortfolioExamples
open NosalRocheteau.MoneyInEquilibrium.PortfolioLink

variable {P : DMPrefs}

/-! ### The take-it-or-leave-it offer (10.3) -/

/-- Nosal and Rocheteau (2011), (10.3) p. 254: an offer `o = (q, d_m, d_k)` is feasible for a
buyer holding `(m, k)` if `q ≥ 0`, `0 ≤ d_m ≤ m`, `0 ≤ d_k ≤ k` and the seller's cost is
covered, `c(q) ≤ d_k + φ d_m`. -/
def Feasible103 (P : DMPrefs) (φ m k : ℝ) (o : ℝ × ℝ × ℝ) : Prop :=
  0 ≤ o.1 ∧ 0 ≤ o.2.1 ∧ o.2.1 ≤ m ∧ 0 ≤ o.2.2 ∧ o.2.2 ≤ k ∧ P.c o.1 ≤ o.2.2 + φ * o.2.1

/-- Nosal and Rocheteau (2011), (10.3) p. 254: the buyer's payoff `u(q) − d_k − φ d_m` from the
offer `o = (q, d_m, d_k)`. -/
def payoff103 (P : DMPrefs) (φ : ℝ) (o : ℝ × ℝ × ℝ) : ℝ := P.u o.1 - o.2.2 - φ * o.2.1

/-- Nosal and Rocheteau (2011), (10.3) p. 254: no feasible offer gives the buyer more than the
match surplus at `q = min(q*, c⁻¹(φm + k))` (core `TakeItOrLeaveIt.tioli_isMaxOn`). -/
theorem payoff103_le {φ m k : ℝ} (hφ : 0 ≤ φ) {o : ℝ × ℝ × ℝ} (ho : Feasible103 P φ m k o) :
    payoff103 P φ o ≤ P.surplus (tq P (φ * m + k)) := by
  obtain ⟨hq, hdm0, hdm, hdk0, hdk, hc⟩ := ho
  have hz : 0 ≤ φ * m + k := by nlinarith
  have hf : Feasible (P := P) (φ * m + k) (o.1, o.2.2 + φ * o.2.1) :=
    ⟨hq, hc, by nlinarith [mul_le_mul_of_nonneg_left hdm hφ]⟩
  have h := (isMaxOn_iff.mp (tioli_isMaxOn (P := P) hz).2) _ hf
  simp only at h
  unfold payoff103 DMPrefs.surplus
  linarith

/-- Nosal and Rocheteau (2011), (10.3) pp. 254–255: the solution of the offer problem:
`q = min(q*, c⁻¹(φm + k))`, total payment `φ d_m + d_k = c(q)`, the buyer's payoff is the match
surplus, and if `φm + k < c(q*)` the whole portfolio is transferred, `(d_m, d_k) = (m, k)`. -/
theorem exists_offer103 {φ m k : ℝ} (hφ : 0 < φ) (hm : 0 ≤ m) (hk : 0 ≤ k) :
    ∃ o : ℝ × ℝ × ℝ, Feasible103 P φ m k o ∧ o.1 = tq P (φ * m + k) ∧
      o.2.2 + φ * o.2.1 = P.c (tq P (φ * m + k)) ∧
      payoff103 P φ o = P.surplus (tq P (φ * m + k)) ∧
      (φ * m + k < P.c P.qstar → o.2.1 = m ∧ o.2.2 = k) := by
  set z := φ * m + k with hzdef
  have hφm : 0 ≤ φ * m := mul_nonneg hφ.le hm
  have hz : 0 ≤ z := by linarith
  set y := P.c (tq P z) with hy
  have hyz : y ≤ z := c_tq_le hz
  have hy0 : 0 ≤ y := P.c_nonneg (tq_nonneg z)
  refine ⟨(tq P z, (y - min k y) / φ, min k y), ⟨tq_nonneg z, ?_, ?_, le_min hk hy0,
    min_le_left _ _, ?_⟩, rfl, ?_, ?_, ?_⟩
  · exact div_nonneg (by linarith [min_le_right k y]) hφ.le
  · rw [div_le_iff₀ hφ]
    rcases le_total k y with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · simp only
    rw [mul_div_cancel₀ _ hφ.ne']
    linarith
  · simp only
    rw [mul_div_cancel₀ _ hφ.ne']
    ring
  · simp only [payoff103, DMPrefs.surplus]
    rw [mul_div_cancel₀ _ hφ.ne']
    ring
  · intro hlt
    have hyeq : y = z := by rw [hy, tq_of_lt hlt, P.c_cinv hz]
    have hkz : k ≤ y := by rw [hyeq]; linarith
    simp only [min_eq_left hkz]
    refine ⟨?_, trivial⟩
    rw [hyeq, hzdef]
    field_simp
    ring

/-! ### The liquidity return -/

/-- Nosal and Rocheteau (2011), p. 255: the liquidity return `u'(q)/c'(q) − 1` of a unit of
liquid wealth `Ω`, at the traded quantity `q = min(q*, c⁻¹(Ω))`. -/
noncomputable def liqReturn (P : DMPrefs) (Ω : ℝ) : ℝ := ratio P (tq P Ω) - 1

/-- Nosal and Rocheteau (2011), p. 255: the traded quantity is positive when liquid wealth is
positive. -/
theorem tq_pos {Ω : ℝ} (hΩ : 0 < Ω) : 0 < tq P Ω := by
  rw [tq_eq_min hΩ.le]
  exact lt_min P.qstar_pos (P.cinv_pos hΩ)

/-- Nosal and Rocheteau (2011), p. 255 ("the liquidity return ... is `u'(q)/c'(q) − 1` ...;
when `q = q*`, the liquidity return for both assets is zero"): under `DMPrefs.Smooth`, the
buyer's surplus `u(q(Ω)) − c(q(Ω))` has derivative `u'(q)/c'(q) − 1` at every `Ω > 0`, including
the kink `Ω = c(q*)`. -/
theorem hasDerivAt_tioliSurplus (hS : P.Smooth) {Ω : ℝ} (hΩ : 0 < Ω) :
    HasDerivAt (tioliSurplus P) (liqReturn P Ω) Ω := by
  rcases lt_trichotomy Ω (P.c P.qstar) with h | h | h
  · have hd := hasDerivAt_tS hS hΩ h
    rw [liqReturn, tq_of_lt h]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hΩ] with y hy
    exact (tS_eq_tioliSurplus (le_of_lt hy)).symm
  · have hL := tioliSurplus_hasDerivWithinAt_sat hS
    have hR : HasDerivWithinAt (tioliSurplus P) 0 (Set.Ici (P.c P.qstar)) (P.c P.qstar) :=
      (hasDerivWithinAt_const (P.c P.qstar) (Set.Ici (P.c P.qstar))
        (tioliSurplus P (P.c P.qstar))).congr (fun y hy => (tioliSurplus_shape P).const y hy)
        rfl
    have hval : liqReturn P Ω = 0 := by
      rw [liqReturn, h, tq_of_le le_rfl, ratio_qstar hS, sub_self]
    rw [hval, h]
    have := (hasDerivWithinAt_Iio_iff_Iic.mp hL).union hR
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have hval : liqReturn P Ω = 0 := by rw [liqReturn, tq_of_le h.le, ratio_qstar hS, sub_self]
    rw [hval]
    refine (hasDerivAt_const Ω (tioliSurplus P (P.c P.qstar))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact (tioliSurplus_shape P).const y (le_of_lt hy)

/-- Nosal and Rocheteau (2011), (10.11) p. 258: for `Ω > 0` the liquidity return is the book's
`[u'(c⁻¹(Ω))/c'(c⁻¹(Ω)) − 1]⁺`. -/
theorem liqReturn_eq_max (hS : P.Smooth) {Ω : ℝ} (hΩ : 0 < Ω) :
    liqReturn P Ω = max (ratio P (P.cinv Ω) - 1) 0 := by
  rcases lt_or_ge Ω (P.c P.qstar) with h | h
  · have hq : P.cinv Ω < P.qstar := (P.cinv_lt_iff hΩ.le P.qstar_pos.le).mpr h
    have := one_lt_ratio hS (P.cinv_pos hΩ) hq
    rw [liqReturn, tq_of_lt h, max_eq_left (by linarith)]
  · have hq : P.qstar ≤ P.cinv Ω :=
      not_lt.mp fun h' => absurd ((P.cinv_lt_iff hΩ.le P.qstar_pos.le).mp h') (not_lt.mpr h)
    have := ratio_le_one hS hq
    rw [liqReturn, tq_of_le h, ratio_qstar hS, max_eq_right (by linarith), sub_self]

/-- Nosal and Rocheteau (2011), p. 255: the liquidity return is nonnegative. -/
theorem liqReturn_nonneg (hS : P.Smooth) {Ω : ℝ} (hΩ : 0 < Ω) : 0 ≤ liqReturn P Ω := by
  rw [liqReturn_eq_max hS hΩ]; exact le_max_right _ _

/-- Nosal and Rocheteau (2011), p. 255 and p. 258: the liquidity return is positive iff the
buyer cannot afford `q*`, `Ω < c(q*)`. -/
theorem liqReturn_pos_iff (hS : P.Smooth) {Ω : ℝ} (hΩ : 0 < Ω) :
    0 < liqReturn P Ω ↔ Ω < P.c P.qstar := by
  constructor
  · intro h
    by_contra hle
    rw [liqReturn, tq_of_le (not_lt.mp hle), ratio_qstar hS, sub_self] at h
    exact lt_irrefl 0 h
  · intro h
    have hq : P.cinv Ω < P.qstar := (P.cinv_lt_iff hΩ.le P.qstar_pos.le).mpr h
    have := one_lt_ratio hS (P.cinv_pos hΩ) hq
    rw [liqReturn, tq_of_lt h]
    linarith

/-- Nosal and Rocheteau (2011), p. 258 ("the right side is decreasing in `k`"): the liquidity
return is nonincreasing in liquid wealth on `(0, ∞)`. -/
theorem liqReturn_antitoneOn (hS : P.Smooth) : AntitoneOn (liqReturn P) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have hmono : tq P x ≤ tq P y :=
    tioli_qMonotone (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hy.le) hxy
  unfold liqReturn
  rcases hmono.lt_or_eq with h | h
  · linarith [ratio_strictAntiOn hS (tq_pos hx) (tq_pos hy) h]
  · rw [h]

/-! ### The reduced problem under take-it-or-leave-it offers -/

/-- Nosal and Rocheteau (2011), (10.7) p. 256 and (4.14): for `σ > 0` and a positive cost of
liquidity `i`, an aggregate `Ω ≥ 0` solves `max −iΩ + σ S(Ω)` iff `Ω = c(q(i))`, `q(i)` the root
of `u'/c' = 1 + i/σ` (core `MoneyDemand.qD`). -/
theorem isMaxOn_reduced_tioli_iff (hS : P.Smooth) {σ i Ω : ℝ} (hσ : 0 < σ) (hi : 0 < i)
    (hΩ : 0 ≤ Ω) :
    IsMaxOn (reduced i σ (tioliSurplus P)) (Set.Ici 0) Ω ↔ Ω = P.c (qD P σ i) := by
  rw [← isMaxOn_tS_iff hΩ]
  exact tioli_isMaxOn_iff hS hσ hi hΩ

/-- Nosal and Rocheteau (2011), (10.7) p. 256: with liquid wealth `c(q(i))` the buyer trades
`q(i)`. -/
theorem tq_c_qD (hS : P.Smooth) {σ i : ℝ} (hσ : 0 < σ) (hi : 0 < i) :
    tq P (P.c (qD P σ i)) = qD P σ i := by
  have hm := (qD_mem hS hσ hi).1
  rw [tq_of_lt (P.c_strictMonoOn (Set.mem_Ici.mpr hm.1.le) (Set.mem_Ici.mpr P.qstar_pos.le) hm.2),
    P.cinv_c hm.1.le]

/-- Nosal and Rocheteau (2011), p. 255 (the Inada condition `u'(0)/c'(0) = ∞`): for `σ > 0`
holding no liquidity is never optimal, whatever the cost `ρ`. -/
theorem aggregate_pos {σ ρ Ω : ℝ} (hσ : 0 < σ) (hΩ : 0 ≤ Ω)
    (hmax : IsMaxOn (reduced ρ σ (tioliSurplus P)) (Set.Ici 0) Ω) : 0 < Ω :=
  pos_of_isMaxOn tS_demandShape hσ ((isMaxOn_tS_iff hΩ).mpr hmax) hΩ

/-! ### The portfolio problem (10.4) -/

/-- Nosal and Rocheteau (2011), (10.4) p. 255: the cost of a unit of DM liquidity in money,
`β⁻¹ − 1 = (1 − β)/β`, and in capital, `(βR)⁻¹ − 1 = (1 − βR)/(βR)`. -/
noncomputable def cost104 (β R : ℝ) : Fin 2 → ℝ := fun j => returnCost β (![1, R] j)

/-- Nosal and Rocheteau (2011), (10.4) p. 255: the cost of money is `r = (1 − β)/β`. -/
theorem cost104_zero {β R : ℝ} (hβ : 0 < β) : cost104 β R 0 = (1 - β) / β := by
  simp [cost104, returnCost_one hβ]

/-- Nosal and Rocheteau (2011), (10.4) p. 255: the cost of capital is `(1 − βR)/(βR)`. -/
theorem cost104_one {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    cost104 β R 1 = (1 - β * R) / (β * R) := by
  simp [cost104, returnCost_eq hβ hR]

/-- Nosal and Rocheteau (2011), (10.4) p. 255: the buyer's portfolio objective
`−((1 − β)/β) φm − ((1 − βR)/(βR)) Rk + σ[u(q) − c(q)]`, `q = q(φm + Rk)`. -/
noncomputable def obj104 (P : DMPrefs) (β σ R φ m k : ℝ) : ℝ :=
  -((1 - β) / β * (φ * m)) - (1 - β * R) / (β * R) * (R * k) +
    σ * P.surplus (tq P (φ * m + R * k))

/-- Nosal and Rocheteau (2011), (10.1)–(10.2) and (10.4) pp. 254–255: with `W^b` linear and the
buyer extracting the whole surplus, `V^b(m, k) = σ[u(q) − c(q)] + φm + k + W₀`, the CM objective
`−φm' − k' + βV^b(m', Rk')` of (10.2) equals `β` times (10.4) plus `βW₀`. -/
theorem cm_objective_eq {β σ R φ m k W₀ : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    -(φ * m) - k + β * (σ * P.surplus (tq P (φ * m + R * k)) + φ * m + R * k + W₀) =
      β * obj104 P β σ R φ m k + β * W₀ := by
  unfold obj104
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (10.4) p. 255: the objective (10.4) is the core portfolio
objective with costs `cost104`, unit liquidity weights and the take-it-or-leave-it surplus, at
the real portfolio `(φm, Rk)`. -/
theorem obj104_eq_objective {β σ R φ m k : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hz : 0 ≤ φ * m + R * k) :
    obj104 P β σ R φ m k =
      objective (cost104 β R) (fun _ => 1) σ (tioliSurplus P) ![φ * m, R * k] := by
  simp only [objective, aggregate, Fin.sum_univ_two, cost104_zero hβ, cost104_one hβ hR,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  rw [← tS_eq_tioliSurplus hz, tS_eq_surplus, obj104]
  ring

/-- Nosal and Rocheteau (2011), (10.4) p. 255: for `φ, R > 0`, `(m, k)` solves (10.4) over
`m, k ≥ 0` iff the real portfolio `(φm, Rk)` is optimal in the core portfolio problem. -/
theorem isMaxOn_obj104_iff {β σ R φ m k : ℝ} (hβ : 0 < β) (hR : 0 < R) (hφ : 0 < φ)
    (hm : 0 ≤ m) (hk : 0 ≤ k) :
    IsMaxOn (fun p : ℝ × ℝ => obj104 P β σ R φ p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} (m, k) ↔
      IsOptimal (cost104 β R) (fun _ => 1) σ (tioliSurplus P) ![φ * m, R * k] := by
  have hx : ∀ j, 0 ≤ (![φ * m, R * k] : Fin 2 → ℝ) j := by
    intro j; fin_cases j
    · exact mul_nonneg hφ.le hm
    · exact mul_nonneg hR.le hk
  have hz : 0 ≤ φ * m + R * k := by
    have := mul_nonneg hφ.le hm; have := mul_nonneg hR.le hk; linarith
  constructor
  · intro h
    refine ⟨hx, fun y hy => ?_⟩
    have h1 := (isMaxOn_iff.mp h) (y 0 / φ, y 1 / R)
      ⟨div_nonneg (hy 0) hφ.le, div_nonneg (hy 1) hR.le⟩
    simp only at h1
    have hy' : (![φ * (y 0 / φ), R * (y 1 / R)] : Fin 2 → ℝ) = y := by
      funext j; fin_cases j
      · simp [mul_div_cancel₀ _ hφ.ne']
      · simp [mul_div_cancel₀ _ hR.ne']
    have hz' : 0 ≤ φ * (y 0 / φ) + R * (y 1 / R) := by
      rw [mul_div_cancel₀ _ hφ.ne', mul_div_cancel₀ _ hR.ne']; linarith [hy 0, hy 1]
    rw [obj104_eq_objective hβ hR hz', obj104_eq_objective hβ hR hz, hy'] at h1
    exact h1
  · rintro ⟨-, hopt⟩
    refine isMaxOn_iff.mpr fun p hp => ?_
    have hp' : ∀ j, 0 ≤ (![φ * p.1, R * p.2] : Fin 2 → ℝ) j := by
      intro j; fin_cases j
      · exact mul_nonneg hφ.le hp.1
      · exact mul_nonneg hR.le hp.2
    have hzp : 0 ≤ φ * p.1 + R * p.2 := by
      have := mul_nonneg hφ.le hp.1; have := mul_nonneg hR.le hp.2; linarith
    simp only
    rw [obj104_eq_objective hβ hR hzp, obj104_eq_objective hβ hR hz]
    exact hopt _ hp'

/-! ### The Kuhn–Tucker conditions (10.5)–(10.6) -/

/-- Nosal and Rocheteau (2011), (10.5)–(10.6) p. 255 ("first-order (necessary and sufficient)
conditions"), for any two fully liquid assets with costs `c₀`, `c₁`: under `DMPrefs.Smooth`,
`σ > 0`, a nonnegative real portfolio with positive value is optimal iff for each asset
`−c_j + σ(u'(q)/c'(q) − 1) ≤ 0`, with equality if the asset is held. -/
theorem isOptimal_iff_kkt (hS : P.Smooth) {σ : ℝ} (hσ : 0 < σ) {c x : Fin 2 → ℝ}
    (hx : ∀ j, 0 ≤ x j) (hΩ : 0 < x 0 + x 1) :
    IsOptimal c (fun _ => 1) σ (tioliSurplus P) x ↔
      ∀ j, -c j + σ * liqReturn P (x 0 + x 1) ≤ 0 ∧
        (0 < x j → -c j + σ * liqReturn P (x 0 + x 1) = 0) := by
  set ρ := min (c 0) (c 1) with hρdef
  have hle : ∀ j, ρ ≤ c j := by
    intro j; fin_cases j
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hρ : IsBestRatio c (fun _ => 1) ρ := by
    refine ⟨fun j => by rw [mul_one]; exact hle j, ?_⟩
    rcases min_choice (c 0) (c 1) with h | h
    · exact ⟨0, one_pos, by rw [mul_one, hρdef, h]⟩
    · exact ⟨1, one_pos, by rw [mul_one, hρdef, h]⟩
  have hagg : aggregate (fun _ : Fin 2 => (1 : ℝ)) x = x 0 + x 1 := by
    simp [aggregate, Fin.sum_univ_two]
  rw [isOptimal_iff hρ fun _ => zero_le_one, hagg,
    isMaxOn_reduced_iff_deriv (tioliSurplus_shape P).concaveOn_Ici hσ.le hΩ
      (hasDerivAt_tioliSurplus hS hΩ)]
  constructor
  · rintro ⟨-, hb, he⟩ j
    refine ⟨by linarith [hle j], fun hj => ?_⟩
    have := hb j hj
    rw [mul_one] at this
    linarith
  · intro h
    have hle' : σ * liqReturn P (x 0 + x 1) ≤ ρ :=
      le_min (by linarith [(h 0).1]) (by linarith [(h 1).1])
    have heq : σ * liqReturn P (x 0 + x 1) = ρ := by
      rcases (hx 0).lt_or_eq with h0 | h0
      · linarith [(h 0).2 h0, hle 0]
      · have h1 : 0 < x 1 := by rw [← h0] at hΩ; linarith
        linarith [(h 1).2 h1, hle 1]
    refine ⟨hx, fun j hj => ?_, heq⟩
    rw [mul_one]
    linarith [(h j).2 hj]

/-- Nosal and Rocheteau (2011), (10.4)–(10.6) p. 255, in the book's form: under
`DMPrefs.Smooth`, `0 < β`, `0 < R`, `σ > 0`, a real portfolio `x = (φm, Rk)` solves (10.4) iff it
is nonnegative, has positive value, and with `q = q(x₀ + x₁)`
`−r + σ(u'(q)/c'(q) − 1) ≤ 0` ("`=`" if `m > 0`) and
`−(1 − βR)/(βR) + σ(u'(q)/c'(q) − 1) ≤ 0` ("`=`" if `k > 0`). -/
theorem isOptimal_iff_105_106 (hS : P.Smooth) {β σ R : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hσ : 0 < σ) {x : Fin 2 → ℝ} :
    IsOptimal (cost104 β R) (fun _ => 1) σ (tioliSurplus P) x ↔
      (∀ j, 0 ≤ x j) ∧ 0 < x 0 + x 1 ∧
      (-((1 - β) / β) + σ * (ratio P (tq P (x 0 + x 1)) - 1) ≤ 0 ∧
        (0 < x 0 → -((1 - β) / β) + σ * (ratio P (tq P (x 0 + x 1)) - 1) = 0)) ∧
      (-((1 - β * R) / (β * R)) + σ * (ratio P (tq P (x 0 + x 1)) - 1) ≤ 0 ∧
        (0 < x 1 → -((1 - β * R) / (β * R)) + σ * (ratio P (tq P (x 0 + x 1)) - 1) = 0)) := by
  have hagg : ∀ y : Fin 2 → ℝ, aggregate (fun _ : Fin 2 => (1 : ℝ)) y = y 0 + y 1 := by
    intro y; simp [aggregate, Fin.sum_univ_two]
  constructor
  · intro hopt
    have hΩ0 : 0 ≤ x 0 + x 1 := by linarith [hopt.1 0, hopt.1 1]
    have hρ := isBestRatio_bestRatio (c := cost104 β R) (g := fun _ => 1) ⟨0, one_pos⟩
      (fun _ => zero_le_one) (fun _ h => absurd h one_ne_zero)
    have hmax := hopt.isMaxOn_aggregate hρ fun _ => zero_le_one
    rw [hagg] at hmax
    have hΩ := aggregate_pos hσ hΩ0 hmax
    have hk := (isOptimal_iff_kkt hS hσ hopt.1 hΩ).mp hopt
    refine ⟨hopt.1, hΩ, ?_, ?_⟩
    · have := hk 0; rw [cost104_zero hβ] at this; exact this
    · have := hk 1; rw [cost104_one hβ hR] at this; exact this
  · rintro ⟨hx, hΩ, h0, h1⟩
    refine (isOptimal_iff_kkt hS hσ hx hΩ).mpr fun j => ?_
    fin_cases j
    · simp only [Fin.zero_eta, cost104_zero hβ]; exact h0
    · simp only [Fin.mk_one, cost104_one hβ hR]; exact h1

/-! ### Consequences, p. 256 -/

/-- Nosal and Rocheteau (2011), p. 256 ("buyers are willing to hold both money and capital if and
only if `R = 1`"), necessity (core `moneyCapital_coexist`). -/
theorem coexist_R_eq_one {β σ R : ℝ} {x : Fin 2 → ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hx : IsOptimal (cost104 β R) (fun _ => 1) σ (tioliSurplus P) x) (h₀ : 0 < x 0)
    (h₁ : 0 < x 1) : R = 1 :=
  moneyCapital_coexist hβ hR hx h₀ h₁

/-- Nosal and Rocheteau (2011), p. 256 ("If `R > 1` ... fiat money will not be valued"): if
`R > 1`, no money is held, so with a positive money supply `M` market clearing `x₀ = φM` forces
`φ = 0`. -/
theorem phi_eq_zero_of_one_lt {β σ R φ M : ℝ} {x : Fin 2 → ℝ} (hβ : 0 < β) (hR : 1 < R)
    (hx : IsOptimal (cost104 β R) (fun _ => 1) σ (tioliSurplus P) x) (hM : 0 < M)
    (hclear : x 0 = φ * M) : x 0 = 0 ∧ φ = 0 := by
  have h0 := moneyCapital_money_zero hβ hR hx
  refine ⟨h0, ?_⟩
  rw [h0] at hclear
  rcases mul_eq_zero.mp hclear.symm with h | h
  · exact h
  · exact absurd h hM.ne'

/-- Nosal and Rocheteau (2011), p. 256 ("If `R < 1` ... buyers will not store any of the general
good"): if `R < 1`, no capital is held in an optimum. -/
theorem capital_zero_of_lt_one {β σ R : ℝ} {x : Fin 2 → ℝ} (hβ : 0 < β) (hR0 : 0 < R)
    (hR : R < 1) (hx : IsOptimal (cost104 β R) (fun _ => 1) σ (tioliSurplus P) x) :
    x 1 = 0 := by
  have hR' : ∀ k, 0 < (![1, R] : Fin 2 → ℝ) k := by
    intro k; fin_cases k
    · simp
    · simpa using hR0
  rcases (hx.1 1).lt_or_eq with h | h
  · have := return_le_of_held hβ hR' hx h 0
    simp at this
    linarith
  · exact h.symm

/-- Nosal and Rocheteau (2011), p. 256 ("`Rβ` cannot be greater than `1`, otherwise the buyer's
problem does not have a solution"): for `0 < β ≤ 1`, `R > 0`, `σ > 0`, problem (10.4) has a
solution iff `βR ≤ 1`. -/
theorem exists_isOptimal_iff {β σ R : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hR : 0 < R)
    (hσ : 0 < σ) :
    (∃ x, IsOptimal (cost104 β R) (fun _ => 1) σ (tioliSurplus P) x) ↔ β * R ≤ 1 := by
  have hR' : ∀ k, 0 < (![1, R] : Fin 2 → ℝ) k := by
    intro k; fin_cases k
    · simp
    · simpa using hR
  rw [show cost104 β R = fun k => returnCost β (![1, R] k) from rfl,
    exists_isOptimal_returns_iff (tioliSurplus_shape P) hσ hβ hR']
  constructor
  · intro h; simpa using h 1
  · intro h k; fin_cases k
    · simpa using hβ1
    · simpa using h

/-- Nosal and Rocheteau (2011), p. 256: if `βR > 1` no portfolio solves (10.4). -/
theorem not_isOptimal_of_one_lt {β σ R : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hR : 0 < R)
    (hσ : 0 < σ) (h : 1 < β * R) (x : Fin 2 → ℝ) :
    ¬ IsOptimal (cost104 β R) (fun _ => 1) σ (tioliSurplus P) x := fun hx =>
  absurd ((exists_isOptimal_iff hβ hβ1 hR hσ).mp ⟨x, hx⟩) (not_le.mpr h)

/-- Nosal and Rocheteau (2011), (10.7) p. 256: the quantity traded when only capital is used,
`q(R) = q(i)` at the cost of capital `i = (1 − βR)/(βR)`. -/
noncomputable def qK (P : DMPrefs) (β σ R : ℝ) : ℝ := qD P σ (returnCost β R)

/-- Nosal and Rocheteau (2011), p. 256: the cost of capital is positive iff `βR < 1`. -/
theorem returnCost_pos {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) (h : β * R < 1) :
    0 < returnCost β R := by
  rw [returnCost_eq hβ hR]; exact div_pos (by linarith) (mul_pos hβ hR)

/-- Nosal and Rocheteau (2011), (10.7) p. 256: `q(R)` solves
`u'(q)/c'(q) = 1 + (1 − βR)/(σβR)` and lies in `(0, q*)` when `βR < 1`. -/
theorem ratio_qK (hS : P.Smooth) {β σ R : ℝ} (hβ : 0 < β) (hR : 0 < R) (hσ : 0 < σ)
    (h : β * R < 1) :
    ratio P (qK P β σ R) = 1 + (1 - β * R) / (σ * β * R) ∧
      qK P β σ R ∈ Set.Ioo 0 P.qstar := by
  refine ⟨?_, (qD_mem hS hσ (returnCost_pos hβ hR h)).1⟩
  rw [qK, ratio_qD hS hσ (returnCost_pos hβ hR h), returnCost_eq hβ hR]
  field_simp

/-- Nosal and Rocheteau (2011), (10.7) p. 256: `q(R)` is the unique positive root of (10.7). -/
theorem eq_qK_iff (hS : P.Smooth) {β σ R q : ℝ} (hβ : 0 < β) (hR : 0 < R) (hσ : 0 < σ)
    (h : β * R < 1) (hq : 0 < q) :
    ratio P q = 1 + (1 - β * R) / (σ * β * R) ↔ q = qK P β σ R := by
  rw [qK, ← eq_qD_iff hS hσ (returnCost_pos hβ hR h) hq, returnCost_eq hβ hR]
  constructor <;> intro e <;> rw [e] <;> field_simp

/-- Nosal and Rocheteau (2011), (10.7) p. 256: if `R > 1` and `βR < 1`, every solution of (10.4)
holds only capital, worth `c(q)` in the DM, and trades the root `q` of (10.7). -/
theorem capital_only_107 (hS : P.Smooth) {β σ R : ℝ} (hβ : 0 < β) (hR : 1 < R) (hσ : 0 < σ)
    (h : β * R < 1) {x : Fin 2 → ℝ}
    (hx : IsOptimal (cost104 β R) (fun _ => 1) σ (tioliSurplus P) x) :
    x 0 = 0 ∧ x 1 = P.c (qK P β σ R) ∧ tq P (x 0 + x 1) = qK P β σ R := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hi := returnCost_pos hβ hR0 h
  have h0 := moneyCapital_money_zero hβ hR hx
  have hρ : IsBestRatio (cost104 β R) (fun _ => 1) (returnCost β R) := by
    refine ⟨fun j => ?_, ⟨1, one_pos, by simp [cost104]⟩⟩
    fin_cases j
    · simp only [Fin.zero_eta, mul_one, cost104]
      simpa using ((returnCost_lt_iff hβ one_pos hR0).mpr hR).le
    · simp [cost104]
  have hmax := hx.isMaxOn_aggregate hρ fun _ => zero_le_one
  have hagg : aggregate (fun _ : Fin 2 => (1 : ℝ)) x = x 0 + x 1 := by
    simp [aggregate, Fin.sum_univ_two]
  rw [hagg] at hmax
  have he := (isMaxOn_reduced_tioli_iff hS hσ hi (by linarith [hx.1 0, hx.1 1])).mp hmax
  refine ⟨h0, ?_, ?_⟩
  · change x 1 = P.c (qD P σ (returnCost β R))
    rw [← he, h0, zero_add]
  rw [he]
  exact tq_c_qD hS hσ hi

/-- Nosal and Rocheteau (2011), (10.7) p. 256, existence: if `R > 1` and `βR < 1`, holding no
money and capital worth `c(q(R))` solves (10.4). -/
theorem isOptimal_capital_only (hS : P.Smooth) {β σ R : ℝ} (hβ : 0 < β) (hR : 1 < R)
    (hσ : 0 < σ) (h : β * R < 1) :
    IsOptimal (cost104 β R) (fun _ => 1) σ (tioliSurplus P) ![0, P.c (qK P β σ R)] := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hi := returnCost_pos hβ hR0 h
  have hρ : IsBestRatio (cost104 β R) (fun _ => 1) (returnCost β R) := by
    refine ⟨fun j => ?_, ⟨1, one_pos, by simp [cost104]⟩⟩
    fin_cases j
    · simp only [Fin.zero_eta, mul_one, cost104]
      simpa using ((returnCost_lt_iff hβ one_pos hR0).mpr hR).le
    · simp [cost104]
  have hc0 : 0 ≤ P.c (qK P β σ R) := P.c_nonneg (qD_mem hS hσ hi).1.1.le
  refine (isOptimal_iff hρ fun _ => zero_le_one).mpr ⟨fun j => ?_, fun j hj => ?_, ?_⟩
  · fin_cases j
    · simp
    · simpa using hc0
  · fin_cases j
    · simp at hj
    · simp [cost104]
  · have : aggregate (fun _ : Fin 2 => (1 : ℝ)) ![0, P.c (qK P β σ R)] = P.c (qK P β σ R) := by
      simp [aggregate, Fin.sum_univ_two]
    rw [this]
    exact (isMaxOn_reduced_tioli_iff hS hσ hi hc0).mpr rfl

/-- Nosal and Rocheteau (2011), p. 256 ("The quantity of DM goods traded ... increases with the
rate of return on capital"): `q(R)` is strictly increasing on `0 < R < 1/β`. -/
theorem qK_strictMonoOn (hS : P.Smooth) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    StrictMonoOn (qK P β σ) (Set.Ioo 0 β⁻¹) := by
  intro R₁ h₁ R₂ h₂ hlt
  have hb : ∀ {R : ℝ}, R ∈ Set.Ioo 0 β⁻¹ → β * R < 1 := fun hR => by
    have := mul_lt_mul_of_pos_left hR.2 hβ
    rwa [mul_inv_cancel₀ hβ.ne'] at this
  exact qD_strictAntiOn hS hσ (returnCost_pos hβ h₂.1 (hb h₂))
    (returnCost_pos hβ h₁.1 (hb h₁)) ((returnCost_lt_iff hβ h₁.1 h₂.1).mpr hlt)

/-- Nosal and Rocheteau (2011), p. 256 ("as ... `Rβ` approaches one, the quantity traded, `q`,
approaches its efficient value, `q*`"): `q(R) → q*` as `R → β⁻¹` from below. -/
theorem tendsto_qK (hS : P.Smooth) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    Tendsto (qK P β σ) (𝓝[<] β⁻¹) (𝓝 P.qstar) := by
  have hbinv : 0 < β⁻¹ := inv_pos.mpr hβ
  have hcont : ContinuousAt (returnCost β) β⁻¹ := by
    unfold returnCost
    exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (by simp [hβ.ne'])).sub continuousAt_const
  have hval : returnCost β β⁻¹ = 0 := by simp [returnCost, hβ.ne']
  have h1 : Tendsto (returnCost β) (𝓝[<] β⁻¹) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := hcont.tendsto
      rw [hval] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hbinv] with R hR
      have hb : β * R < 1 := by
        have := mul_lt_mul_of_pos_left hR.2 hβ
        rwa [mul_inv_cancel₀ hβ.ne'] at this
      exact returnCost_pos hβ hR.1 hb
  exact (tendsto_qD hS hσ).comp h1

/-- Nosal and Rocheteau (2011), p. 256 (coexistence at `R = 1`): with `0 < β < 1`, `σ > 0`,
`M > 0` and `q` the root of `u'(q)/c'(q) = 1 + r/σ`, for every `φ ∈ [0, c(q)/M]` the portfolio of
real balances `φM` and capital `c(q) − φM` solves (10.4) at `R = 1`, and trades `q`. -/
theorem coexist_isOptimal (hS : P.Smooth) {β σ φ M : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hσ : 0 < σ) (hM : 0 < M) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ P.c (qss P σ ((1 - β) / β)) / M) :
    IsOptimal (cost104 β 1) (fun _ => 1) σ (tioliSurplus P)
        ![φ * M, P.c (qss P σ ((1 - β) / β)) - φ * M] ∧
      tq P (φ * M + (P.c (qss P σ ((1 - β) / β)) - φ * M)) = qss P σ ((1 - β) / β) := by
  have hr : 0 < (1 - β) / β := div_pos (by linarith) hβ
  have hc : cost104 β 1 = fun _ => (1 - β) / β := by
    funext j; fin_cases j
    · exact cost104_zero hβ
    · simpa using cost104_one hβ one_pos
  have hρ : IsBestRatio (fun _ : Fin 2 => (1 - β) / β) (fun _ => 1) ((1 - β) / β) :=
    ⟨fun _ => by simp, ⟨0, one_pos, by simp⟩⟩
  have hφM : φ * M ≤ P.c (qss P σ ((1 - β) / β)) := by rwa [le_div_iff₀ hM] at hφ1
  refine ⟨?_, by rw [add_sub_cancel]; exact tq_c_qD hS hσ hr⟩
  rw [hc]
  refine (isOptimal_iff hρ fun _ => zero_le_one).mpr ⟨fun j => ?_, fun _ _ => by simp, ?_⟩
  · fin_cases j
    · simpa using mul_nonneg hφ0 hM.le
    · simpa using hφM
  · have : aggregate (fun _ : Fin 2 => (1 : ℝ)) ![φ * M, P.c (qss P σ ((1 - β) / β)) - φ * M]
        = P.c (qss P σ ((1 - β) / β)) := by
      simp [aggregate, Fin.sum_univ_two]
    rw [this]
    exact (isMaxOn_reduced_tioli_iff hS hσ hr (P.c_nonneg (qss_mem hS hσ hr).1.le)).mpr rfl

/-- Nosal and Rocheteau (2011), p. 256 ("the value of money can be anywhere in the interval
`[0, c(q)/M]`"), necessity: at `R = 1` every solution of (10.4) has total value `φM + k = c(q)`,
and market clearing `x₀ = φM` with `φ ≥ 0` gives `φ ≤ c(q)/M`. -/
theorem coexist_phi_mem (hS : P.Smooth) {β σ φ M : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hσ : 0 < σ) (hM : 0 < M) (hφ0 : 0 ≤ φ) {x : Fin 2 → ℝ}
    (hx : IsOptimal (cost104 β 1) (fun _ => 1) σ (tioliSurplus P) x) (hclear : x 0 = φ * M) :
    x 0 + x 1 = P.c (qss P σ ((1 - β) / β)) ∧ φ ∈ Set.Icc 0 (P.c (qss P σ ((1 - β) / β)) / M) := by
  have hr : 0 < (1 - β) / β := div_pos (by linarith) hβ
  have hc : cost104 β 1 = fun _ => (1 - β) / β := by
    funext j; fin_cases j
    · exact cost104_zero hβ
    · simpa using cost104_one hβ one_pos
  have hρ : IsBestRatio (fun _ : Fin 2 => (1 - β) / β) (fun _ => 1) ((1 - β) / β) :=
    ⟨fun _ => by simp, ⟨0, one_pos, by simp⟩⟩
  rw [hc] at hx
  have hmax := hx.isMaxOn_aggregate hρ fun _ => zero_le_one
  have hagg : aggregate (fun _ : Fin 2 => (1 : ℝ)) x = x 0 + x 1 := by
    simp [aggregate, Fin.sum_univ_two]
  rw [hagg] at hmax
  have he := (isMaxOn_reduced_tioli_iff hS hσ hr (by linarith [hx.1 0, hx.1 1])).mp hmax
  refine ⟨he, hφ0, ?_⟩
  rw [le_div_iff₀ hM, ← hclear]
  have := hx.1 1
  have : x 0 + x 1 = P.c (qD P σ ((1 - β) / β)) := he
  change x 0 ≤ P.c (qD P σ ((1 - β) / β))
  linarith

/-- Nosal and Rocheteau (2011), pp. 255–256 (the seller's problem
`max −((1 − β)/β)φm − ((1 − βR)/(βR))Rk`): for `0 < β < 1`, `R > 0`, `βR ≤ 1` and `φ > 0`,
`(m, k) ≥ 0` is optimal for the seller iff `m = 0` and (`k = 0` or `βR = 1`): sellers never hold
money and are indifferent about capital only when `βR = 1`. -/
theorem seller_isMaxOn_iff {β R φ m k : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hR : 0 < R)
    (hβR : β * R ≤ 1) (hφ : 0 < φ) (hm : 0 ≤ m) (hk : 0 ≤ k) :
    IsMaxOn (fun p : ℝ × ℝ => -((1 - β) / β * (φ * p.1)) - (1 - β * R) / (β * R) * (R * p.2))
        {p | 0 ≤ p.1 ∧ 0 ≤ p.2} (m, k) ↔ m = 0 ∧ (k = 0 ∨ β * R = 1) := by
  have ha : 0 < (1 - β) / β * φ := mul_pos (div_pos (by linarith) hβ) hφ
  have hb0 : 0 ≤ (1 - β * R) / β := div_nonneg (by linarith) hβ.le
  have hfun : ∀ p q : ℝ, -((1 - β) / β * (φ * p)) - (1 - β * R) / (β * R) * (R * q) =
      -((1 - β) / β * φ * p) - (1 - β * R) / β * q := by
    intro p q; field_simp
  rw [isMaxOn_iff]
  simp only [hfun]
  constructor
  · intro h
    have h0 := h (0, 0) ⟨le_rfl, le_rfl⟩
    simp only [mul_zero, neg_zero, sub_zero] at h0
    have hm0 : m = 0 := by
      by_contra hne
      have : 0 < (1 - β) / β * φ * m := mul_pos ha (lt_of_le_of_ne hm (Ne.symm hne))
      nlinarith [mul_nonneg hb0 hk]
    refine ⟨hm0, ?_⟩
    rcases hk.lt_or_eq with hk' | hk'
    · right
      by_contra hne
      have hb : 0 < (1 - β * R) / β := div_pos (by
        rcases hβR.lt_or_eq with h' | h'
        · linarith
        · exact absurd h' hne) hβ
      rw [hm0] at h0
      nlinarith [mul_pos hb hk']
    · left; exact hk'.symm
  · rintro ⟨rfl, hk'⟩ p hp
    have hbk : (1 - β * R) / β * k = 0 := by
      rcases hk' with h | h
      · rw [h, mul_zero]
      · rw [h, sub_self, zero_div, zero_mul]
    simp only [mul_zero, neg_zero, zero_sub, hbk, neg_zero]
    nlinarith [mul_nonneg ha.le hp.1, mul_nonneg hb0 hp.2]

/-! ### The derivatives of `q` (p. 255) -/

/-- Nosal and Rocheteau (2011), p. 255 ("`∂q/∂m = φ/c'(q)`"): under `DMPrefs.Smooth`, if
`0 < φm + k < c(q*)` then `q(φm + k)` has derivative `φ/c'(q)` in `m`. -/
theorem hasDerivAt_q_m (hS : P.Smooth) {φ m k : ℝ} (h0 : 0 < φ * m + k)
    (h1 : φ * m + k < P.c P.qstar) :
    HasDerivAt (fun m' => tq P (φ * m' + k)) (φ / deriv P.c (tq P (φ * m + k))) m := by
  have hin : HasDerivAt (fun m' => φ * m' + k) φ m := by
    simpa using ((hasDerivAt_id m).const_mul φ).add_const k
  have hc := (hS.hasDerivAt_cinv h0).comp m hin
  rw [tq_of_lt h1, div_eq_inv_mul]
  refine hc.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ m' in 𝓝 m, φ * m' + k < P.c P.qstar :=
    (hin.continuousAt.tendsto).eventually (gt_mem_nhds h1)
  filter_upwards [hev] with m' hm'
  exact tq_of_lt hm'

/-- Nosal and Rocheteau (2011), p. 255 ("`∂q/∂k = 1/c'(q)`"): under `DMPrefs.Smooth`, if
`0 < φm + k < c(q*)` then `q(φm + k)` has derivative `1/c'(q)` in `k`. -/
theorem hasDerivAt_q_k (hS : P.Smooth) {φ m k : ℝ} (h0 : 0 < φ * m + k)
    (h1 : φ * m + k < P.c P.qstar) :
    HasDerivAt (fun k' => tq P (φ * m + k')) (1 / deriv P.c (tq P (φ * m + k))) k := by
  have hin : HasDerivAt (fun k' => φ * m + k') 1 k := by
    simpa using (hasDerivAt_id k).const_add (φ * m)
  have hc := (hS.hasDerivAt_cinv h0).comp k hin
  rw [tq_of_lt h1, one_div]
  rw [mul_one] at hc
  refine hc.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ k' in 𝓝 k, φ * m + k' < P.c P.qstar :=
    (hin.continuousAt.tendsto).eventually (gt_mem_nhds h1)
  filter_upwards [hev] with k' hk'
  exact tq_of_lt hk'

/-! ### Instance -/

/-- Nosal and Rocheteau (2011), (10.7) p. 256 with `u = 2√q`, `c = q`: for `β, R, σ > 0` and
`βR < 1`, `q(R) = (σβR/(σβR + 1 − βR))²`. -/
theorem sqrtLinear_qK {β σ R : ℝ} (hβ : 0 < β) (hR : 0 < R) (hσ : 0 < σ) (h : β * R < 1) :
    qK sqrtLinear β σ R = (σ * β * R / (σ * β * R + 1 - β * R)) ^ 2 := by
  rw [qK, sqrtLinear_qD hσ (returnCost_pos hβ hR h), returnCost_eq hβ hR]
  have : 0 < β * R := mul_pos hβ hR
  congr 1
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (10.7) p. 256, numerical instance: `u = 2√q`, `c = q`, `β = 1/2`,
`R = 3/2`, `σ = 1` give `q(R) = 9/16`. -/
theorem sqrtLinear_qK_value : qK sqrtLinear (1 / 2) 1 (3 / 2) = 9 / 16 := by
  rw [sqrtLinear_qK (by norm_num) (by norm_num) one_pos (by norm_num)]
  norm_num

end NosalRocheteau.CompetingMedia.LinearStorage

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Money and capital with a concave storage technology; capital and inflation

Nosal and Rocheteau (2011), Chapter 10 "Competing Media of Exchange", Section 10.1.2
"Concave Storage Technology" and Section 10.1.3 "Capital and Inflation", pp. 257–262,
eqs. (10.8)–(10.17), Figs. 10.2–10.3.

The technology `f` (`StorageTech`): `f(0) = 0`, `f' > 0`, strictly concave, `f'(0⁺) = ∞`,
`f'(∞) = 0`; instance `f(k) = 2√k` (`sqrtTech`). All capital problems of the section have the
form `max_{k ≥ 0} −k + a f(k) + b T(f(k))` (`capObj`) with `T` concave, nondecreasing, continuous
and bounded: a maximiser exists, is positive (Inada), is unique, and is characterised by
`(a + bT'(f(k))) f'(k) = 1` (`exists_isMaxOn_capObj`, `pos_of_isMaxOn_capObj`,
`isMaxOn_capObj_unique`, `isMaxOn_capObj_iff`). With `b = 0` this gives `kOpt f a`, the root
of `a f'(k) = 1` (`deriv_kOpt`, `eq_kOpt_iff`): the efficient (and the seller's) capital
`k* = kOpt f β`, `βf'(k*) = 1` (`seller_isMaxOn_iff`), and the monetary capital
`k^m = f'⁻¹(1/γ) = kOpt f γ` (10.17). `kOpt` is strictly increasing and continuous
(`kOpt_strictMonoOn`, `kOpt_continuousAt`).

Nonmonetary equilibrium: the buyer's capital `k^n` (`kn`) is the unique solution of (10.11)
(`existsUnique_kn`, `eq_kn_iff`); `k^n ≥ k*` (`kstar_le_kn`), with `k^n = k*` iff
`f(k*) ≥ c(q*)` (`kn_eq_kstar_iff`, `kstar_lt_kn_iff`). Fig. 10.2: the left side of (10.11) is
strictly increasing from `−1` to `∞` and zero at `k*`; the right side is nonincreasing from `∞`,
zero iff `f(k) ≥ c(q*)` (`lhs1011_strictMonoOn`, `tendsto_lhs1011_zero`, `tendsto_lhs1011_top`,
`lhs1011_kstar`, `rhs1011_antitoneOn`, `rhs1011_eq_zero_iff`, `tendsto_rhs1011_zero`).

Monetary equilibrium with money growth `γ > β` (`i = (γ − β)/β`, problem (10.14), which is
(10.8) at `γ = 1`, `cm_objective_1014`): the Kuhn–Tucker conditions (10.15)–(10.16) are
necessary and sufficient (`foc_of_isMaxOn_1014`, `isMaxOn_1014_of_foc`); a portfolio with valued
money is optimal iff `k = k^m` and `c(q) = φM + f(k^m)` with `u'(q)/c'(q) = 1 + i/σ`
(`isMaxOn_monetary_iff`); a monetary equilibrium exists iff (10.12) (`exists_monetary_iff_1012`),
iff (10.13) (`iff_1012_1013`), iff `k^n > k^m` (`iff_1012_kn`); then `f'(k^n) < γ⁻¹`
(`deriv_kn_lt`) and `k* < k^n` (`kstar_lt_kn_of_1012`). Tobin effect: `k^m` strictly increasing
in `γ`, `q^m` strictly decreasing, `k^m → k*` and `q^m → q*` as `γ → β`
(`km_strictMonoOn`, `qm_strictAntiOn`, `tendsto_km`, `tendsto_qm`); as `β → 1`, `k* → k^m(1)`
(`tendsto_kstar_one`). At the Friedman rule `γ = β` the optima are exactly `k = k*` with `q = q*`
(`friedman_isMaxOn`, `friedman_foc`), and `(q*, k*)` maximises welfare (`planner_isMaxOn`).
Instance: `u = 2√q`, `c = q`, `f = 2√k`, `kOpt = a²`, and a monetary equilibrium at `β = 1/4`,
`γ = 3/10`, `σ = 1` (`sqrt_kOpt`, `sqrt_monetary_instance`).
-/

namespace NosalRocheteau.CompetingMedia.ConcaveStorage

open Filter Topology NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.SteadyState
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioExamples
open NosalRocheteau.MoneyInEquilibrium.PortfolioLink
open NosalRocheteau.CompetingMedia.LinearStorage

variable (f : ℝ → ℝ)

/-- Nosal and Rocheteau (2011), p. 257: the storage technology, `f(0) = 0`, `f' > 0`, `f'' < 0`
(strict concavity), and the Inada conditions `f'(0) = +∞`, `f'(+∞) = 0`. -/
structure StorageTech : Prop where
  map_zero : f 0 = 0
  continuousOn : ContinuousOn f (Set.Ici 0)
  strictConcaveOn : StrictConcaveOn ℝ (Set.Ici 0) f
  differentiableAt : ∀ k, 0 < k → DifferentiableAt ℝ f k
  deriv_pos : ∀ k, 0 < k → 0 < deriv f k
  inada_zero : Tendsto (deriv f) (𝓝[>] 0) atTop
  inada_top : Tendsto (deriv f) atTop (𝓝 0)

variable {f}

/-- Nosal and Rocheteau (2011), p. 257 (tangent inequality used for (10.9)–(10.16)): a function
concave on `[0, ∞)` with derivative `D` at `x ≥ 0` lies below its tangent there. -/
theorem concave_le_tangent {g : ℝ → ℝ} {x y D : ℝ} (hg : ConcaveOn ℝ (Set.Ici 0) g)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : HasDerivAt g D x) : g y ≤ g x + D * (y - x) := by
  rcases lt_trichotomy y x with h | h | h
  · have hs := hg.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hx) h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    nlinarith
  · rw [h]; simp
  · have hs := hg.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    nlinarith

namespace StorageTech

/-- Nosal and Rocheteau (2011), p. 257 (`f' > 0`): `f` is strictly increasing. -/
theorem strictMonoOn (hf : StorageTech f) : StrictMonoOn f (Set.Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) hf.continuousOn fun x hx => by
    rw [interior_Ici] at hx; exact hf.deriv_pos x hx

/-- Nosal and Rocheteau (2011), p. 257: `f(k) ≥ 0` for `k ≥ 0`. -/
theorem nonneg (hf : StorageTech f) {k : ℝ} (hk : 0 ≤ k) : 0 ≤ f k := by
  rw [← hf.map_zero]
  exact hf.strictMonoOn.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk) hk

/-- Nosal and Rocheteau (2011), p. 257: `f(k) > 0` for `k > 0`. -/
theorem pos (hf : StorageTech f) {k : ℝ} (hk : 0 < k) : 0 < f k := by
  rw [← hf.map_zero]
  exact hf.strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk.le) hk

/-- Nosal and Rocheteau (2011), p. 257 (`f'' < 0`): `f'` is strictly decreasing on `(0, ∞)`. -/
theorem deriv_strictAntiOn (hf : StorageTech f) : StrictAntiOn (deriv f) (Set.Ioi 0) :=
  (hf.strictConcaveOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv
    fun k hk => hf.differentiableAt k hk

/-- Nosal and Rocheteau (2011), p. 257: `f` has derivative `f'(k)` at `k > 0`. -/
theorem hasDerivAt (hf : StorageTech f) {k : ℝ} (hk : 0 < k) : HasDerivAt f (deriv f k) k :=
  (hf.differentiableAt k hk).hasDerivAt

/-- Nosal and Rocheteau (2011), p. 258 (from `f'(0) = ∞`): for every `a > 0` some `k > 0` has
`k < a f(k)`. -/
theorem exists_lt_mul (hf : StorageTech f) {a : ℝ} (ha : 0 < a) : ∃ k, 0 < k ∧ k < a * f k := by
  obtain ⟨k, hk1, hk2⟩ :=
    ((hf.inada_zero.eventually_gt_atTop (1 / a)).and self_mem_nhdsWithin).exists
  have hk : (0 : ℝ) < k := hk2
  have hs := hf.strictConcaveOn.concaveOn.le_slope_of_hasDerivAt (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hk.le) hk (hf.hasDerivAt hk)
  rw [slope_def_field, hf.map_zero, sub_zero, sub_zero, le_div_iff₀ hk] at hs
  refine ⟨k, hk, ?_⟩
  have h1 : 1 / a * k < deriv f k * k := mul_lt_mul_of_pos_right hk1 hk
  have h2 : a * (1 / a * k) = k := by field_simp
  nlinarith [mul_lt_mul_of_pos_left (h1.trans_le hs) ha]

/-- Nosal and Rocheteau (2011), p. 258 (from `f'(∞) = 0`): for every `a > 0` there is `C` with
`−k + a f(k) ≤ C − k/2` for all `k ≥ 0`. -/
theorem exists_bound (hf : StorageTech f) {a : ℝ} (ha : 0 < a) :
    ∃ C, ∀ k, 0 ≤ k → -k + a * f k ≤ C - k / 2 := by
  obtain ⟨k₀, hk1, hk2⟩ :=
    ((hf.inada_top.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * a)))).and
      (eventually_gt_atTop 0)).exists
  refine ⟨a * f k₀, fun k hk => ?_⟩
  have ht := concave_le_tangent hf.strictConcaveOn.concaveOn hk2.le hk (hf.hasDerivAt hk2)
  have hd := hf.deriv_pos k₀ hk2
  have h1 : a * deriv f k₀ < 1 / 2 := by
    have := mul_lt_mul_of_pos_left hk1 ha
    rwa [show a * (1 / (2 * a)) = 1 / 2 by field_simp] at this
  nlinarith [mul_le_mul_of_nonneg_left ht ha.le, mul_nonneg (mul_nonneg ha.le hd.le) hk2.le,
    mul_le_mul_of_nonneg_right h1.le hk]

end StorageTech

/-! ### The generic capital problem -/

/-- Nosal and Rocheteau (2011), (10.8) and (10.14), pp. 257 and 260 (the capital part of the
buyer's and seller's problems): `−k + a f(k) + b T(f(k))`. -/
def capObj (f T : ℝ → ℝ) (a b k : ℝ) : ℝ := -k + a * f k + b * T (f k)

variable {T : ℝ → ℝ} {a b : ℝ}

/-- Nosal and Rocheteau (2011), pp. 258–259: for `a > 0`, `b ≥ 0` and `T` nondecreasing,
continuous and bounded above on `[0, ∞)`, `−k + a f(k) + b T(f(k))` has a maximiser on
`[0, ∞)`. -/
theorem exists_isMaxOn_capObj (hf : StorageTech f) {Tb : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hTcont : ContinuousOn T (Set.Ici 0)) (hTb : ∀ y, 0 ≤ y → T y ≤ Tb) :
    ∃ k, 0 ≤ k ∧ IsMaxOn (capObj f T a b) (Set.Ici 0) k := by
  obtain ⟨C, hC⟩ := hf.exists_bound ha
  set K := max 0 (2 * (C + b * Tb - b * T 0)) with hK
  have hfc : ContinuousOn f (Set.Icc 0 K) := hf.continuousOn.mono Set.Icc_subset_Ici_self
  have hcont : ContinuousOn (capObj f T a b) (Set.Icc 0 K) := by
    have h3 : ContinuousOn (fun k => T (f k)) (Set.Icc 0 K) :=
      hTcont.comp hfc fun k hk => Set.mem_Ici.mpr (hf.nonneg hk.1)
    exact ((continuous_neg.continuousOn).add (continuousOn_const.mul hfc)).add
      (continuousOn_const.mul h3)
  obtain ⟨k, hk, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_max_left 0 _)) hcont
  refine ⟨k, hk.1, isMaxOn_iff.mpr fun y (hy : 0 ≤ y) => ?_⟩
  rcases le_total y K with hyK | hyK
  · exact (isMaxOn_iff.mp hmax) y ⟨hy, hyK⟩
  · have h0 := (isMaxOn_iff.mp hmax) 0 ⟨le_rfl, le_max_left 0 _⟩
    have h1 := hC y hy
    have h2 := mul_le_mul_of_nonneg_left (hTb (f y) (hf.nonneg hy)) hb
    have h3 := le_max_right 0 (2 * (C + b * Tb - b * T 0))
    simp only [capObj, hf.map_zero, mul_zero, neg_zero, zero_add] at h0 ⊢
    linarith

/-- Nosal and Rocheteau (2011), p. 258 ("From the Inada conditions on `f`, the solution ... is
interior"): for `a > 0`, `b ≥ 0`, `T` nondecreasing, a maximiser of `−k + a f(k) + b T(f(k))` on
`[0, ∞)` is positive. -/
theorem pos_of_isMaxOn_capObj (hf : StorageTech f) (ha : 0 < a) (hb : 0 ≤ b)
    (hTm : MonotoneOn T (Set.Ici 0)) {k : ℝ} (hk : 0 ≤ k)
    (hmax : IsMaxOn (capObj f T a b) (Set.Ici 0) k) : 0 < k := by
  rcases hk.lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨y, hy, hlt⟩ := hf.exists_lt_mul ha
  have h1 := (isMaxOn_iff.mp hmax) y (Set.mem_Ici.mpr hy.le)
  rw [← h] at h1
  have h2 := hTm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr (hf.nonneg hy.le))
    (hf.nonneg hy.le)
  simp only [capObj, hf.map_zero, mul_zero, neg_zero, zero_add] at h1
  nlinarith [mul_le_mul_of_nonneg_left h2 hb]

/-- Nosal and Rocheteau (2011), p. 258 ("there is a unique `k^n`"): for `a > 0`, `b ≥ 0`, `T`
concave and nondecreasing on `[0, ∞)`, `−k + a f(k) + b T(f(k))` has at most one maximiser on
`[0, ∞)` (strict concavity of `f`). -/
theorem isMaxOn_capObj_unique (hf : StorageTech f) (ha : 0 < a) (hb : 0 ≤ b)
    (hTc : ConcaveOn ℝ (Set.Ici 0) T) (hTm : MonotoneOn T (Set.Ici 0)) {k₁ k₂ : ℝ}
    (h₁ : 0 ≤ k₁) (h₂ : 0 ≤ k₂) (hm₁ : IsMaxOn (capObj f T a b) (Set.Ici 0) k₁)
    (hm₂ : IsMaxOn (capObj f T a b) (Set.Ici 0) k₂) : k₁ = k₂ := by
  by_contra hne
  have hfc := hf.strictConcaveOn.2 (Set.mem_Ici.mpr h₁) (Set.mem_Ici.mpr h₂) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hfc
  have hm0 : 0 ≤ 1 / 2 * k₁ + 1 / 2 * k₂ := by positivity
  have hT := hTc.2 (Set.mem_Ici.mpr (hf.nonneg h₁)) (Set.mem_Ici.mpr (hf.nonneg h₂))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hT
  have hmid : 0 ≤ 1 / 2 * f k₁ + 1 / 2 * f k₂ := by
    have := hf.nonneg h₁; have := hf.nonneg h₂; positivity
  have hT2 := hTm (Set.mem_Ici.mpr hmid) (Set.mem_Ici.mpr (hf.nonneg hm0)) hfc.le
  have a1 := (isMaxOn_iff.mp hm₁) _ (Set.mem_Ici.mpr hm0)
  have a2 := (isMaxOn_iff.mp hm₁) k₂ (Set.mem_Ici.mpr h₂)
  have a3 := (isMaxOn_iff.mp hm₂) k₁ (Set.mem_Ici.mpr h₁)
  simp only [capObj] at a1 a2 a3
  nlinarith [mul_lt_mul_of_pos_left hfc ha, mul_le_mul_of_nonneg_left (hT.trans hT2) hb]

/-- Nosal and Rocheteau (2011), (10.10)–(10.11) and (10.16)–(10.17), pp. 257–261 (first-order
condition, necessary and sufficient): for `a > 0`, `b ≥ 0`, `T` concave on `[0, ∞)` with
derivative `D ≥ 0` at `f(k)`, `k > 0` maximises `−k + a f(k) + b T(f(k))` iff
`(a + bD) f'(k) = 1`. -/
theorem isMaxOn_capObj_iff (hf : StorageTech f) (ha : 0 < a) (hb : 0 ≤ b)
    (hTc : ConcaveOn ℝ (Set.Ici 0) T) {k D : ℝ} (hk : 0 < k) (hD : HasDerivAt T D (f k))
    (hD0 : 0 ≤ D) : IsMaxOn (capObj f T a b) (Set.Ici 0) k ↔ (a + b * D) * deriv f k = 1 := by
  have hfk := hf.hasDerivAt hk
  have hG : HasDerivAt (capObj f T a b) (-1 + a * deriv f k + b * (D * deriv f k)) k :=
    ((hasDerivAt_id k).neg.add (hfk.const_mul a)).add ((hD.comp k hfk).const_mul b)
  constructor
  · intro hmax
    have := (hmax.isLocalMax (Ici_mem_nhds hk)).hasDerivAt_eq_zero hG
    linear_combination this
  · intro hfoc
    refine isMaxOn_iff.mpr fun y (hy : 0 ≤ y) => ?_
    have h1 := concave_le_tangent hf.strictConcaveOn.concaveOn hk.le hy hfk
    have h2 := concave_le_tangent hTc (hf.nonneg hk.le) (hf.nonneg hy) hD
    have hpos : 0 ≤ a + b * D := by positivity
    have h3 : (a + b * D) * (deriv f k * (y - k)) = y - k := by rw [← mul_assoc, hfoc, one_mul]
    simp only [capObj]
    nlinarith [mul_le_mul_of_nonneg_left h1 hpos, mul_le_mul_of_nonneg_left h2 hb]

/-! ### The efficient capital `k*` and the monetary capital `k^m` -/

/-- Nosal and Rocheteau (2011), p. 257 and (10.17) p. 261: `kOpt f a` maximises `−k + a f(k)`
on `[0, ∞)`, the root of `a f'(k) = 1`: `k* = kOpt f β` (`βf'(k*) = 1`) and
`k^m = kOpt f γ` (`f'(k^m) = γ⁻¹`). -/
noncomputable def kOpt (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  Classical.epsilon fun k => 0 < k ∧ IsMaxOn (fun k => -k + a * f k) (Set.Ici 0) k

/-- Nosal and Rocheteau (2011), p. 257: `−k + a f(k)` is `capObj` with `b = 0`. -/
theorem kObj_eq_capObj (a : ℝ) :
    (fun k => -k + a * f k) = capObj f (fun _ => (0 : ℝ)) a 0 := by
  funext k; simp [capObj]

/-- Nosal and Rocheteau (2011), p. 257: for `a > 0`, `kOpt f a > 0` maximises `−k + a f(k)`. -/
theorem kOpt_spec (hf : StorageTech f) (ha : 0 < a) :
    0 < kOpt f a ∧ IsMaxOn (fun k => -k + a * f k) (Set.Ici 0) (kOpt f a) := by
  have hex : ∃ k, 0 < k ∧ IsMaxOn (fun k => -k + a * f k) (Set.Ici 0) k := by
    obtain ⟨k, hk, hmax⟩ := exists_isMaxOn_capObj (T := fun _ => (0 : ℝ)) (Tb := 0) hf ha
      le_rfl continuousOn_const (fun _ _ => le_rfl)
    refine ⟨k, pos_of_isMaxOn_capObj hf ha le_rfl monotoneOn_const hk hmax, ?_⟩
    rw [kObj_eq_capObj]; exact hmax
  exact Classical.epsilon_spec hex

/-- Nosal and Rocheteau (2011), p. 257: for `a > 0` and `k > 0`, `k` maximises `−k + a f(k)` iff
`a f'(k) = 1`. -/
theorem isMaxOn_kObj_iff_deriv (hf : StorageTech f) (ha : 0 < a) {k : ℝ} (hk : 0 < k) :
    IsMaxOn (fun k => -k + a * f k) (Set.Ici 0) k ↔ a * deriv f k = 1 := by
  rw [kObj_eq_capObj, isMaxOn_capObj_iff hf ha le_rfl (concaveOn_const _ (convex_Ici 0)) hk
    (hasDerivAt_const _ _) le_rfl]
  simp

/-- Nosal and Rocheteau (2011), p. 257 and (10.17) p. 261: `f'(kOpt f a) = 1/a`. -/
theorem deriv_kOpt (hf : StorageTech f) (ha : 0 < a) : deriv f (kOpt f a) = 1 / a := by
  have h := (isMaxOn_kObj_iff_deriv hf ha (kOpt_spec hf ha).1).mp (kOpt_spec hf ha).2
  field_simp
  linarith

/-- Nosal and Rocheteau (2011), p. 257 and (10.17) p. 261: `kOpt f a` is the unique positive root
of `f'(k) = 1/a`. -/
theorem eq_kOpt_iff (hf : StorageTech f) (ha : 0 < a) {k : ℝ} (hk : 0 < k) :
    deriv f k = 1 / a ↔ k = kOpt f a := by
  constructor
  · intro h
    rcases lt_trichotomy k (kOpt f a) with hlt | heq | hgt
    · have := hf.deriv_strictAntiOn hk (kOpt_spec hf ha).1 hlt
      rw [h, deriv_kOpt hf ha] at this
      exact absurd this (lt_irrefl _)
    · exact heq
    · have := hf.deriv_strictAntiOn (kOpt_spec hf ha).1 hk hgt
      rw [h, deriv_kOpt hf ha] at this
      exact absurd this (lt_irrefl _)
  · rintro rfl; exact deriv_kOpt hf ha

/-- Nosal and Rocheteau (2011), p. 259 ("The seller maximizes `−k + βf(k)`, and his capital
choice is `k*`"): for `β > 0`, `k ≥ 0` is a seller's optimal capital iff `k = k* = kOpt f β`. -/
theorem seller_isMaxOn_iff (hf : StorageTech f) {β k : ℝ} (hβ : 0 < β) (hk : 0 ≤ k) :
    IsMaxOn (fun k => -k + β * f k) (Set.Ici 0) k ↔ k = kOpt f β := by
  constructor
  · intro hmax
    rw [kObj_eq_capObj] at hmax
    have h2 := (kOpt_spec hf hβ).2
    rw [kObj_eq_capObj] at h2
    exact isMaxOn_capObj_unique hf hβ le_rfl (concaveOn_const _ (convex_Ici 0)) monotoneOn_const
      hk (kOpt_spec hf hβ).1.le hmax h2
  · rintro rfl; exact (kOpt_spec hf hβ).2

/-- Nosal and Rocheteau (2011), p. 261 (Tobin effect: "as the inflation rate ... increases ...
buyers accumulate more capital"): `kOpt f` is strictly increasing on `(0, ∞)`; in particular
`k^m = kOpt f 1 > k* = kOpt f β` for `β < 1` (p. 259). -/
theorem kOpt_strictMonoOn (hf : StorageTech f) : StrictMonoOn (kOpt f) (Set.Ioi 0) := by
  intro a₁ (h₁ : 0 < a₁) a₂ (h₂ : 0 < a₂) hlt
  have e₁ := deriv_kOpt hf h₁
  have e₂ := deriv_kOpt hf h₂
  by_contra hle
  push Not at hle
  have hd : deriv f (kOpt f a₂) ≥ deriv f (kOpt f a₁) :=
    hf.deriv_strictAntiOn.antitoneOn (kOpt_spec hf h₂).1 (kOpt_spec hf h₁).1 hle
  rw [e₁, e₂] at hd
  exact absurd hd (not_le.mpr (one_div_lt_one_div_of_lt h₁ hlt))

/-- Nosal and Rocheteau (2011), p. 262 ("As `γ` approaches `β`, `k^m` tends to `k*`") and p. 260:
`kOpt f` is continuous at every `a > 0` (a strictly increasing map of `(0, ∞)` onto `(0, ∞)`). -/
theorem kOpt_continuousAt (hf : StorageTech f) (ha : 0 < a) : ContinuousAt (kOpt f) a := by
  have himg : kOpt f '' Set.Ioi 0 = Set.Ioi 0 := by
    ext k
    constructor
    · rintro ⟨a', ha', rfl⟩; exact (kOpt_spec hf ha').1
    · intro (hk : 0 < k)
      have hd := hf.deriv_pos k hk
      refine ⟨1 / deriv f k, one_div_pos.mpr hd, ?_⟩
      exact ((eq_kOpt_iff hf (one_div_pos.mpr hd) hk).mp (one_div_one_div _).symm).symm
  refine continuousAt_of_monotoneOn_of_image_mem_nhds (kOpt_strictMonoOn hf).monotoneOn
    (Ioi_mem_nhds ha) ?_
  rw [himg]
  exact Ioi_mem_nhds (kOpt_spec hf ha).1

/-! ### The nonmonetary equilibrium (10.11) -/

/-- Nosal and Rocheteau (2011), (10.8) p. 257 and (10.14) p. 260: the buyer's portfolio objective
with real balances `z = φ_{t+1} m`, `−iz − (k − βf(k))/β + σ[u(q) − c(q)]`,
`c(q) = min(c(q*), f(k) + z)`; (10.8) is the case `i = r = (1 − β)/β`. -/
noncomputable def obj1014 (P : DMPrefs) (f : ℝ → ℝ) (β σ i z k : ℝ) : ℝ :=
  -(i * z) - (k - β * f k) / β + σ * tioliSurplus P (z + f k)

/-- Nosal and Rocheteau (2011), (10.8) p. 257: the surplus term of `obj1014` is
`u(q) − c(q)` with `q = min(q*, c⁻¹(z + f(k)))`. -/
theorem tioliSurplus_eq_surplus {P : DMPrefs} {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    tioliSurplus P Ω = P.surplus (tq P Ω) := by
  rw [← tS_eq_tioliSurplus hΩ, tS_eq_surplus]

/-- Nosal and Rocheteau (2011), (10.14) p. 260: with `φ_t = γφ_{t+1}` and `i = (γ − β)/β`, the CM
objective `−φ_t m − k + β(σ[u(q) − c(q)] + φ_{t+1} m + f(k))` equals `β` times (10.14). -/
theorem cm_objective_1014 {P : DMPrefs} {β σ γ φ m k : ℝ} (hβ : 0 < β) :
    -(γ * φ * m) - k + β * (σ * tioliSurplus P (φ * m + f k) + φ * m + f k) =
      β * obj1014 P f β σ ((γ - β) / β) (φ * m) k := by
  unfold obj1014
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (10.8) p. 257 with `m = 0`: `β` times the buyer's nonmonetary
objective is `capObj f S β (βσ)`. -/
theorem capObj_eq_obj1014 {P : DMPrefs} {β σ i k : ℝ} (hβ : 0 < β) :
    capObj f (tioliSurplus P) β (β * σ) k = β * obj1014 P f β σ i 0 k := by
  unfold capObj obj1014
  field_simp
  ring_nf

/-- Nosal and Rocheteau (2011), (10.11) p. 258: the nonmonetary capital stock `k^n`, the buyer's
optimal capital when money is not valued. -/
noncomputable def kn (P : DMPrefs) (f : ℝ → ℝ) (β σ : ℝ) : ℝ :=
  Classical.epsilon fun k => 0 < k ∧ IsMaxOn (capObj f (tioliSurplus P) β (β * σ)) (Set.Ici 0) k

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), p. 258: for `β > 0`, `σ ≥ 0`, `k^n > 0` solves the nonmonetary
problem. -/
theorem kn_spec (hf : StorageTech f) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) :
    0 < kn P f β σ ∧ IsMaxOn (capObj f (tioliSurplus P) β (β * σ)) (Set.Ici 0) (kn P f β σ) := by
  have hb : 0 ≤ β * σ := mul_nonneg hβ.le hσ
  have hex : ∃ k, 0 < k ∧ IsMaxOn (capObj f (tioliSurplus P) β (β * σ)) (Set.Ici 0) k := by
    obtain ⟨k, hk, hmax⟩ := exists_isMaxOn_capObj hf hβ hb
      (tioliSurplus_shape P).continuousOn_Ici fun y hy => (tioliSurplus_shape P).le_sat hy
    exact ⟨k, pos_of_isMaxOn_capObj hf hβ hb (tioliSurplus_shape P).monotoneOn_Ici hk hmax, hmax⟩
  exact Classical.epsilon_spec hex

/-- Nosal and Rocheteau (2011), p. 258 ("there is a unique `k^n`"): for `β > 0`, `σ ≥ 0`, `k ≥ 0`
solves the nonmonetary problem `max −(k − βf(k))/β + σ[u(q) − c(q)]`, `c(q) = min(c(q*), f(k))`,
iff `k = k^n`. -/
theorem isMaxOn_kn_iff (hf : StorageTech f) {β σ i k : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ)
    (hk : 0 ≤ k) :
    IsMaxOn (fun k => obj1014 P f β σ i 0 k) (Set.Ici 0) k ↔ k = kn P f β σ := by
  have hscale : ∀ k', IsMaxOn (fun k => obj1014 P f β σ i 0 k) (Set.Ici 0) k' ↔
      IsMaxOn (capObj f (tioliSurplus P) β (β * σ)) (Set.Ici 0) k' := by
    intro k'
    simp only [isMaxOn_iff, capObj_eq_obj1014 (P := P) (σ := σ) (i := i) hβ]
    exact forall₂_congr fun y _ => (mul_le_mul_iff_of_pos_left hβ).symm
  rw [hscale]
  constructor
  · intro hmax
    exact isMaxOn_capObj_unique hf hβ (mul_nonneg hβ.le hσ) (tioliSurplus_shape P).concaveOn_Ici
      (tioliSurplus_shape P).monotoneOn_Ici hk (kn_spec hf hβ hσ).1.le hmax (kn_spec hf hβ hσ).2
  · rintro rfl; exact (kn_spec hf hβ hσ).2

/-- Nosal and Rocheteau (2011), p. 258: the nonmonetary capital stock exists and is unique. -/
theorem existsUnique_kn (hf : StorageTech f) {β σ i : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) :
    ∃! k, 0 ≤ k ∧ IsMaxOn (fun k => obj1014 P f β σ i 0 k) (Set.Ici 0) k :=
  ⟨kn P f β σ, ⟨(kn_spec hf hβ hσ).1.le, (isMaxOn_kn_iff hf hβ hσ (kn_spec hf hβ hσ).1.le).mpr rfl⟩,
    fun _ hk => (isMaxOn_kn_iff hf hβ hσ hk.1).mp hk.2⟩

/-- Nosal and Rocheteau (2011), (10.11) p. 258: the first-order condition
`(β + βσL) f'(k) = 1` is `1/(βf'(k)) − 1 = σL`. -/
theorem foc_iff_1011 {β σ L F : ℝ} (hβ : 0 < β) (hF : 0 < F) :
    (β + β * σ * L) * F = 1 ↔ 1 / (β * F) - 1 = σ * L := by
  have hne : β * F ≠ 0 := (mul_pos hβ hF).ne'
  rw [sub_eq_iff_eq_add, div_eq_iff hne]
  constructor <;> intro h <;> linear_combination -h

/-- Nosal and Rocheteau (2011), (10.11) p. 258: under `DMPrefs.Smooth`, for `β > 0`, `σ ≥ 0`, a
positive `k` solves `1/(βf'(k)) − 1 = σ[u'(q)/c'(q) − 1]`, `q = min(q*, c⁻¹(f(k)))`, iff
`k = k^n`. -/
theorem eq_kn_iff (hS : P.Smooth) (hf : StorageTech f) {β σ k : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ)
    (hk : 0 < k) : 1 / (β * deriv f k) - 1 = σ * liqReturn P (f k) ↔ k = kn P f β σ := by
  have hb : 0 ≤ β * σ := mul_nonneg hβ.le hσ
  rw [← foc_iff_1011 hβ (hf.deriv_pos k hk), ← isMaxOn_capObj_iff hf hβ hb
    (tioliSurplus_shape P).concaveOn_Ici hk (hasDerivAt_tioliSurplus hS (hf.pos hk))
    (liqReturn_nonneg hS (hf.pos hk))]
  constructor
  · intro hmax
    exact isMaxOn_capObj_unique hf hβ hb (tioliSurplus_shape P).concaveOn_Ici
      (tioliSurplus_shape P).monotoneOn_Ici hk.le (kn_spec hf hβ hσ).1.le hmax
      (kn_spec hf hβ hσ).2
  · rintro rfl; exact (kn_spec hf hβ hσ).2

/-- Nosal and Rocheteau (2011), (10.11) p. 258: `k^n` solves (10.11). -/
theorem kn_1011 (hS : P.Smooth) (hf : StorageTech f) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) :
    1 / (β * deriv f (kn P f β σ)) - 1 = σ * liqReturn P (f (kn P f β σ)) :=
  (eq_kn_iff hS hf hβ hσ (kn_spec hf hβ hσ).1).mpr rfl

/-- Nosal and Rocheteau (2011), p. 258: `1/(βf'(k*)) − 1 = 0`. -/
theorem lhs_kstar (hf : StorageTech f) {β : ℝ} (hβ : 0 < β) :
    1 / (β * deriv f (kOpt f β)) - 1 = 0 := by
  rw [deriv_kOpt hf hβ]; field_simp; ring

/-- Nosal and Rocheteau (2011), p. 258 ("there is a unique `k^n ≥ k*`"): `k* ≤ k^n`. -/
theorem kstar_le_kn (hS : P.Smooth) (hf : StorageTech f) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) :
    kOpt f β ≤ kn P f β σ := by
  have h := kn_1011 (P := P) hS hf hβ hσ
  have hn := (kn_spec (P := P) hf hβ hσ).1
  have hL := liqReturn_nonneg hS (P := P) (hf.pos hn)
  have hpos : 0 < β * deriv f (kn P f β σ) := mul_pos hβ (hf.deriv_pos _ hn)
  have h1 : 1 ≤ 1 / (β * deriv f (kn P f β σ)) := by nlinarith [mul_nonneg hσ hL]
  rw [one_le_div hpos] at h1
  by_contra hlt
  push Not at hlt
  have := hf.deriv_strictAntiOn hn (kOpt_spec hf hβ).1 hlt
  rw [deriv_kOpt hf hβ] at this
  have h2 : β * (1 / β) < β * deriv f (kn P f β σ) := mul_lt_mul_of_pos_left this hβ
  rw [mul_one_div_cancel hβ.ne'] at h2
  linarith

/-- Nosal and Rocheteau (2011), p. 258 ("if `f(k*) ≥ c(q*)` ... `k^n = k*`", and conversely
"if instead `f(k*) < c(q*)` ... `k^n > k*`"): for `σ > 0`, `k^n = k*` iff `f(k*) ≥ c(q*)`. -/
theorem kn_eq_kstar_iff (hS : P.Smooth) (hf : StorageTech f) {β σ : ℝ} (hβ : 0 < β)
    (hσ : 0 < σ) : kn P f β σ = kOpt f β ↔ P.c P.qstar ≤ f (kOpt f β) := by
  have hks := (kOpt_spec hf hβ).1
  constructor
  · intro h
    have h1 := kn_1011 (P := P) hS hf hβ hσ.le
    rw [h, lhs_kstar hf hβ] at h1
    have hL : liqReturn P (f (kOpt f β)) = 0 := by
      rcases mul_eq_zero.mp h1.symm with h' | h'
      · exact absurd h' hσ.ne'
      · exact h'
    by_contra hlt
    push Not at hlt
    have := (liqReturn_pos_iff hS (hf.pos hks)).mpr hlt
    linarith
  · intro hle
    have hL : liqReturn P (f (kOpt f β)) = 0 := by
      rcases (liqReturn_nonneg hS (hf.pos hks)).lt_or_eq with h | h
      · exact absurd ((liqReturn_pos_iff hS (hf.pos hks)).mp h) (not_lt.mpr hle)
      · exact h.symm
    refine ((eq_kn_iff hS hf hβ hσ.le hks).mp ?_).symm
    rw [lhs_kstar hf hβ, hL, mul_zero]

/-- Nosal and Rocheteau (2011), p. 259 ("buyers will overaccumulate capital, i.e., `k^n > k*`"):
for `σ > 0`, `k* < k^n` iff `f(k*) < c(q*)`. -/
theorem kstar_lt_kn_iff (hS : P.Smooth) (hf : StorageTech f) {β σ : ℝ} (hβ : 0 < β)
    (hσ : 0 < σ) : kOpt f β < kn P f β σ ↔ f (kOpt f β) < P.c P.qstar := by
  rw [lt_iff_le_and_ne, ← not_le, ← kn_eq_kstar_iff hS hf hβ hσ]
  constructor
  · rintro ⟨-, h⟩; exact fun h' => h h'.symm
  · intro h; exact ⟨kstar_le_kn hS hf hβ hσ.le, fun h' => h h'.symm⟩

/-! ### Figure 10.2 -/

/-- Nosal and Rocheteau (2011), (10.11) p. 258: the left side `1/(βf'(k)) − 1`. -/
noncomputable def lhs1011 (f : ℝ → ℝ) (β k : ℝ) : ℝ := 1 / (β * deriv f k) - 1

/-- Nosal and Rocheteau (2011), (10.11) p. 258: the right side `σ[u'(q)/c'(q) − 1]⁺`,
`q = c⁻¹(f(k))`. -/
noncomputable def rhs1011 (P : DMPrefs) (f : ℝ → ℝ) (σ k : ℝ) : ℝ := σ * liqReturn P (f k)

/-- Nosal and Rocheteau (2011), p. 258 ("The left side of (10.11) is increasing in `k`"). -/
theorem lhs1011_strictMonoOn (hf : StorageTech f) {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (lhs1011 f β) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have hd := hf.deriv_strictAntiOn hx hy hxy
  have hpy := mul_pos hβ (hf.deriv_pos y hy)
  unfold lhs1011
  have : 1 / (β * deriv f x) < 1 / (β * deriv f y) :=
    one_div_lt_one_div_of_lt hpy (mul_lt_mul_of_pos_left hd hβ)
  linarith

/-- Nosal and Rocheteau (2011), p. 258 ("from `−1`, when `k = 0`"): the left side of (10.11)
tends to `−1` as `k → 0⁺`. -/
theorem tendsto_lhs1011_zero (hf : StorageTech f) {β : ℝ} (hβ : 0 < β) :
    Tendsto (lhs1011 f β) (𝓝[>] 0) (𝓝 (-1)) := by
  have h1 := (tendsto_inv_atTop_zero.comp (hf.inada_zero.const_mul_atTop hβ)).sub_const 1
  simp only [zero_sub] at h1
  refine h1.congr fun k => ?_
  simp [lhs1011, one_div]

/-- Nosal and Rocheteau (2011), p. 258 ("to infinity, when `k = ∞`"): the left side of (10.11)
tends to `∞` as `k → ∞`. -/
theorem tendsto_lhs1011_top (hf : StorageTech f) {β : ℝ} (hβ : 0 < β) :
    Tendsto (lhs1011 f β) atTop atTop := by
  have h0 : Tendsto (fun k => β * deriv f k) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hf.inada_top.const_mul β, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact mul_pos hβ (hf.deriv_pos k hk)
  refine (tendsto_atTop_add_const_right _ (-1) (tendsto_inv_nhdsGT_zero.comp h0)).congr
    fun k => ?_
  simp [lhs1011, one_div, sub_eq_add_neg]

/-- Nosal and Rocheteau (2011), p. 258 ("is equal to zero when `k = k*`"). -/
theorem lhs1011_kstar (hf : StorageTech f) {β : ℝ} (hβ : 0 < β) :
    lhs1011 f β (kOpt f β) = 0 :=
  lhs_kstar hf hβ

/-- Nosal and Rocheteau (2011), p. 258 ("the right side is decreasing in `k`"): for `σ ≥ 0` the
right side of (10.11) is nonincreasing on `(0, ∞)`. -/
theorem rhs1011_antitoneOn (hS : P.Smooth) (hf : StorageTech f) {σ : ℝ} (hσ : 0 ≤ σ) :
    AntitoneOn (rhs1011 P f σ) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have := liqReturn_antitoneOn hS (P := P) (hf.pos hx) (hf.pos hy)
    (hf.strictMonoOn.monotoneOn (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hy.le) hxy)
  exact mul_le_mul_of_nonneg_left this hσ

/-- Nosal and Rocheteau (2011), p. 258 ("to `0`, when `f(k) ≥ c(q*)`"): for `σ > 0`, `k > 0`, the
right side of (10.11) vanishes iff `f(k) ≥ c(q*)`. -/
theorem rhs1011_eq_zero_iff (hS : P.Smooth) (hf : StorageTech f) {σ k : ℝ} (hσ : 0 < σ)
    (hk : 0 < k) : rhs1011 P f σ k = 0 ↔ P.c P.qstar ≤ f k := by
  unfold rhs1011
  rw [mul_eq_zero, or_iff_right hσ.ne', ← not_lt, ← liqReturn_pos_iff hS (hf.pos hk)]
  have := liqReturn_nonneg hS (P := P) (hf.pos hk)
  constructor
  · intro h h'; linarith
  · intro h; exact le_antisymm (not_lt.mp h) this

/-- Nosal and Rocheteau (2011), p. 258 ("the right side is decreasing in `k` from infinity, when
`k = 0`"): for `σ > 0` the right side of (10.11) tends to `∞` as `k → 0⁺`. -/
theorem tendsto_rhs1011_zero (hS : P.Smooth) (hf : StorageTech f) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (rhs1011 P f σ) (𝓝[>] 0) atTop := by
  have hf0 : Tendsto f (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := (hf.continuousOn 0 (Set.mem_Ici.mpr le_rfl)).tendsto
      rw [hf.map_zero] at h
      exact h.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
      exact hf.pos hk
  have hq := (tendsto_ratio_atTop (P := P) hS).comp (P.tendsto_cinv_nhdsGT.comp hf0)
  have hev : ∀ᶠ k in 𝓝[>] 0, f k < P.c P.qstar :=
    hf0.eventually (nhdsWithin_le_nhds (gt_mem_nhds (P.c_pos P.qstar_pos)))
  refine ((tendsto_atTop_add_const_right _ (-1) hq).const_mul_atTop hσ).congr' ?_
  filter_upwards [hev, self_mem_nhdsWithin] with k hk (hk0 : 0 < k)
  simp only [Function.comp_apply, rhs1011, liqReturn, tq_of_lt hk, sub_eq_add_neg]

/-! ### Monetary equilibrium, (10.12)–(10.17) -/

/-- Nosal and Rocheteau (2011), (10.15)–(10.16) p. 261 (necessity; (10.9)–(10.10) at `i = r`):
under `DMPrefs.Smooth`, `β > 0`, `σ ≥ 0`, if `(z, k) ≥ 0` solves (10.14) then `k > 0`,
`−i + σ(u'(q)/c'(q) − 1) ≤ 0` with equality if `z > 0`, and (10.16) holds with equality,
`1/(βf'(k)) − 1 = σ(u'(q)/c'(q) − 1)`, `q = q(z + f(k))`. -/
theorem foc_of_isMaxOn_1014 (hS : P.Smooth) (hf : StorageTech f) {β σ i z k : ℝ} (hβ : 0 < β)
    (hσ : 0 ≤ σ) (hz : 0 ≤ z) (hk : 0 ≤ k)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj1014 P f β σ i p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} (z, k)) :
    0 < k ∧ σ * liqReturn P (z + f k) ≤ i ∧ (0 < z → σ * liqReturn P (z + f k) = i) ∧
      1 / (β * deriv f k) - 1 = σ * liqReturn P (z + f k) := by
  have hm := isMaxOn_iff.mp hmax
  have hSm := (tioliSurplus_shape P).monotoneOn_Ici
  have hk0 : 0 < k := by
    rcases hk.lt_or_eq with h | h
    · exact h
    exfalso
    obtain ⟨y, hy, hlt⟩ := hf.exists_lt_mul hβ
    have h1 := hm (z, y) ⟨hz, hy.le⟩
    simp only [obj1014] at h1
    rw [← h, hf.map_zero, add_zero] at h1
    have h2 := hSm (Set.mem_Ici.mpr hz) (Set.mem_Ici.mpr (by linarith [hf.nonneg hy.le]))
      (by linarith [hf.nonneg hy.le] : z ≤ z + f y)
    have h3 : (y - β * f y) / β < 0 := div_neg_of_neg_of_pos (by linarith) hβ
    simp only [mul_zero, sub_zero, zero_div] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hσ]
  have hΩ : 0 < z + f k := by linarith [hf.pos hk0]
  have hSd := hasDerivAt_tioliSurplus hS hΩ
  set L := liqReturn P (z + f k) with hL
  -- the capital condition (10.16)
  have hfk := hf.hasDerivAt hk0
  have hc := hSd.comp k ((hasDerivAt_const k z).add hfk)
  have hg' := ((hasDerivAt_const k (-(i * z))).sub (((hasDerivAt_id k).sub
      (hfk.const_mul β)).div_const β)).add (hc.const_mul σ)
  have hg : HasDerivAt (fun k' => obj1014 P f β σ i z k')
      (0 - (1 - β * deriv f k) / β + σ * (L * (0 + deriv f k))) k := hg'
  have hgmax : IsMaxOn (fun k' => obj1014 P f β σ i z k') (Set.Ici 0) k :=
    isMaxOn_iff.mpr fun y (hy : 0 ≤ y) => hm (z, y) ⟨hz, hy⟩
  have h0 := (hgmax.isLocalMax (Ici_mem_nhds hk0)).hasDerivAt_eq_zero hg
  have hF := hf.deriv_pos k hk0
  have h16 : 1 / (β * deriv f k) - 1 = σ * L := by
    have e1 : (1 - β * deriv f k) / β = σ * (L * deriv f k) := by linarith
    rw [div_eq_iff hβ.ne'] at e1
    rw [div_sub_one (mul_pos hβ hF).ne', div_eq_iff (mul_pos hβ hF).ne']
    linear_combination e1
  -- the money condition (10.15)
  have hred : IsMaxOn (reduced i σ fun z' => tioliSurplus P (z' + f k)) (Set.Ici 0) z := by
    refine isMaxOn_iff.mpr fun y (hy : 0 ≤ y) => ?_
    have h1 := hm (y, k) ⟨hy, hk⟩
    simp only [obj1014] at h1
    simp only [reduced]
    linarith
  have hd : HasDerivAt (fun z' => tioliSurplus P (z' + f k)) L z := by
    have := hSd.comp z ((hasDerivAt_id z).add_const (f k))
    rw [mul_one] at this
    exact this
  refine ⟨hk0, mul_rightDeriv_le_of_isMaxOn hz hred hd.hasDerivWithinAt, fun hz0 => ?_, h16⟩
  exact le_antisymm (mul_rightDeriv_le_of_isMaxOn hz hred hd.hasDerivWithinAt)
    (le_mul_leftDeriv_of_isMaxOn hz0 hred hd.hasDerivWithinAt)

/-- Nosal and Rocheteau (2011), (10.15)–(10.16) p. 261 (sufficiency; "first-order conditions"):
under `DMPrefs.Smooth`, `β > 0`, `σ ≥ 0`, if `z ≥ 0`, `k > 0`, `σL ≤ i` with equality when
`z > 0`, and `1/(βf'(k)) − 1 = σL` (`L` the liquidity return at `z + f(k)`), then `(z, k)`
solves (10.14). -/
theorem isMaxOn_1014_of_foc (hS : P.Smooth) (hf : StorageTech f) {β σ i z k : ℝ} (hβ : 0 < β)
    (hσ : 0 ≤ σ) (hz : 0 ≤ z) (hk : 0 < k) (h15 : σ * liqReturn P (z + f k) ≤ i)
    (h15' : 0 < z → σ * liqReturn P (z + f k) = i)
    (h16 : 1 / (β * deriv f k) - 1 = σ * liqReturn P (z + f k)) :
    IsMaxOn (fun p : ℝ × ℝ => obj1014 P f β σ i p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} (z, k) := by
  have hΩ : 0 < z + f k := by linarith [hf.pos hk]
  set L := liqReturn P (z + f k) with hL
  have hL0 : 0 ≤ L := liqReturn_nonneg hS hΩ
  have hF := hf.deriv_pos k hk
  have hcs : (i - σ * L) * z = 0 := by
    rcases hz.lt_or_eq with h | h
    · rw [h15' h, sub_self, zero_mul]
    · rw [← h, mul_zero]
  have h16' : (1 + σ * L) * deriv f k = 1 / β := by
    rw [sub_eq_iff_eq_add, div_eq_iff (mul_pos hβ hF).ne'] at h16
    field_simp
    linear_combination -h16
  refine isMaxOn_iff.mpr fun p hp => ?_
  obtain ⟨hz', hk'⟩ := hp
  have hΩ' : 0 ≤ p.1 + f p.2 := by linarith [hf.nonneg hk']
  have t1 := concave_le_tangent (tioliSurplus_shape P).concaveOn_Ici hΩ.le hΩ'
    (hasDerivAt_tioliSurplus hS hΩ)
  have t2 := concave_le_tangent hf.strictConcaveOn.concaveOn hk.le hk' (hf.hasDerivAt hk)
  have hpos : 0 ≤ 1 + σ * L := by positivity
  have e1 : ∀ x : ℝ, (x - β * f x) / β = x / β - f x := fun x => by field_simp
  have h3 : (1 + σ * L) * (deriv f k * (p.2 - k)) = p.2 / β - k / β := by
    rw [← mul_assoc, h16']; ring
  simp only [obj1014, e1]
  nlinarith [mul_le_mul_of_nonneg_left t1 hσ, mul_le_mul_of_nonneg_left t2 hpos,
    mul_nonneg (sub_nonneg.mpr h15) hz']

/-- Nosal and Rocheteau (2011), (10.17) p. 261: `f'(k^m) = γ⁻¹` makes the right side of (10.16)
`1/(βf'(k^m)) − 1 = (γ − β)/β = i`. -/
theorem lhs_km (hf : StorageTech f) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    1 / (β * deriv f (kOpt f γ)) - 1 = (γ - β) / β := by
  rw [deriv_kOpt hf hγ]; field_simp

/-- Nosal and Rocheteau (2011), pp. 259–261 (monetary equilibrium): under `DMPrefs.Smooth`,
`0 < β < γ`, `σ > 0`, `i = (γ − β)/β`, a portfolio `(z, k)` with valued money `z > 0` and `k ≥ 0`
solves (10.14) iff `k = k^m` (`f'(k^m) = γ⁻¹`, (10.17)) and `z + f(k^m) = c(q)` with `q` the root of
`u'(q)/c'(q) = 1 + i/σ`. -/
theorem isMaxOn_monetary_iff (hS : P.Smooth) (hf : StorageTech f) {β σ γ z k : ℝ} (hβ : 0 < β)
    (hβγ : β < γ) (hσ : 0 < σ) (hz : 0 < z) (hk : 0 ≤ k) :
    IsMaxOn (fun p : ℝ × ℝ => obj1014 P f β σ ((γ - β) / β) p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
        (z, k) ↔ k = kOpt f γ ∧ z + f k = P.c (qD P σ ((γ - β) / β)) := by
  have hγ : 0 < γ := hβ.trans hβγ
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  constructor
  · intro hmax
    obtain ⟨hk0, -, h15', h16⟩ := foc_of_isMaxOn_1014 hS hf hβ hσ.le hz.le hk hmax
    have h15 := h15' hz
    have hΩ : 0 < z + f k := by linarith [hf.pos hk0]
    refine ⟨?_, ?_⟩
    · refine (eq_kOpt_iff hf hγ hk0).mp ?_
      rw [h15] at h16
      have hF := hf.deriv_pos k hk0
      rw [sub_eq_iff_eq_add, div_eq_iff (mul_pos hβ hF).ne'] at h16
      field_simp at h16 ⊢
      linarith
    · have hLpos : 0 < liqReturn P (z + f k) := by
        by_contra h
        have : liqReturn P (z + f k) = 0 :=
          le_antisymm (not_lt.mp h) (liqReturn_nonneg hS hΩ)
        rw [this, mul_zero] at h15
        linarith
      have hlt := (liqReturn_pos_iff hS hΩ).mp hLpos
      have hr : ratio P (P.cinv (z + f k)) = 1 + (γ - β) / β / σ := by
        rw [liqReturn, tq_of_lt hlt] at h15
        field_simp at h15 ⊢
        linarith
      have := (eq_qD_iff hS hσ hi (P.cinv_pos hΩ)).mp hr
      rw [← this, P.c_cinv hΩ.le]
  · rintro ⟨rfl, he⟩
    have hk0 := (kOpt_spec hf hγ).1
    have hΩ : 0 < z + f (kOpt f γ) := by linarith [hf.pos hk0]
    have hL : σ * liqReturn P (z + f (kOpt f γ)) = (γ - β) / β := by
      rw [he, liqReturn, tq_c_qD hS hσ hi, ratio_qD hS hσ hi]
      field_simp
      ring
    exact isMaxOn_1014_of_foc hS hf hβ hσ.le hz.le hk0 hL.le (fun _ => hL)
      (by rw [hL, lhs_km hf hβ hγ])

/-- Nosal and Rocheteau (2011), (10.12) p. 259 (with `r` replaced by `i`, p. 262): the condition
`u'(c⁻¹(f(k^m)))/c'(c⁻¹(f(k^m))) > 1 + i/σ`. -/
def Cond1012 (P : DMPrefs) (f : ℝ → ℝ) (β σ γ : ℝ) : Prop :=
  1 + (γ - β) / β / σ < ratio P (P.cinv (f (kOpt f γ)))

/-- Nosal and Rocheteau (2011), (10.12) p. 259 and p. 262 ("A monetary equilibrium exists if
`φ_t M_t = c(q) − f(k^m) > 0` or, equivalently, if equation (10.12) holds"): under
`DMPrefs.Smooth`, `0 < β < γ`, `σ > 0`, (10.14) has a solution with valued money iff (10.12). -/
theorem exists_monetary_iff_1012 (hS : P.Smooth) (hf : StorageTech f) {β σ γ : ℝ} (hβ : 0 < β)
    (hβγ : β < γ) (hσ : 0 < σ) :
    (∃ z k, 0 < z ∧ 0 ≤ k ∧ IsMaxOn (fun p : ℝ × ℝ => obj1014 P f β σ ((γ - β) / β) p.1 p.2)
        {p | 0 ≤ p.1 ∧ 0 ≤ p.2} (z, k)) ↔ Cond1012 P f β σ γ := by
  have hγ : 0 < γ := hβ.trans hβγ
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  have hk0 := (kOpt_spec hf hγ).1
  have hfk := hf.pos hk0
  have hq := qD_mem hS hσ hi
  have key : f (kOpt f γ) < P.c (qD P σ ((γ - β) / β)) ↔ Cond1012 P f β σ γ := by
    unfold Cond1012
    rw [← ratio_qD hS hσ hi]
    constructor
    · intro h
      have hlt : P.cinv (f (kOpt f γ)) < qD P σ ((γ - β) / β) :=
        (P.cinv_lt_iff hfk.le hq.1.1.le).mpr h
      exact ratio_strictAntiOn hS (P.cinv_pos hfk) hq.1.1 hlt
    · intro h
      by_contra hle
      push Not at hle
      have h1 : qD P σ ((γ - β) / β) ≤ P.cinv (f (kOpt f γ)) := by
        rw [← P.cinv_c hq.1.1.le]
        exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg hq.1.1.le))
          (Set.mem_Ici.mpr hfk.le) hle
      have := (ratio_strictAntiOn hS).antitoneOn hq.1.1 (P.cinv_pos hfk) h1
      linarith
  rw [← key]
  constructor
  · rintro ⟨z, k, hz, hk, hmax⟩
    obtain ⟨rfl, he⟩ := (isMaxOn_monetary_iff hS hf hβ hβγ hσ hz hk).mp hmax
    linarith
  · intro h
    refine ⟨P.c (qD P σ ((γ - β) / β)) - f (kOpt f γ), kOpt f γ, by linarith, hk0.le, ?_⟩
    exact (isMaxOn_monetary_iff hS hf hβ hβγ hσ (by linarith) hk0.le).mpr ⟨rfl, by ring⟩

/-- Nosal and Rocheteau (2011), (10.12)–(10.13) p. 259: (10.12) is equivalent to (10.13),
`σ[u'(q)/c'(q) − 1] > 1/(βf'(k^m)) − 1` at `q = c⁻¹(f(k^m))` (with `i = (γ − β)/β`). -/
theorem iff_1012_1013 (hf : StorageTech f) {β σ γ : ℝ} (hβ : 0 < β) (hβγ : β < γ)
    (hσ : 0 < σ) :
    Cond1012 P f β σ γ ↔
      1 / (β * deriv f (kOpt f γ)) - 1 < σ * (ratio P (P.cinv (f (kOpt f γ))) - 1) := by
  rw [lhs_km hf hβ (hβ.trans hβγ), Cond1012]
  constructor
  · intro h
    have := mul_lt_mul_of_pos_left h hσ
    rw [mul_add, mul_one, mul_div_cancel₀ _ hσ.ne'] at this
    linarith
  · intro h
    have h' : (γ - β) / β / σ < ratio P (P.cinv (f (kOpt f γ))) - 1 := by
      rw [div_lt_iff₀ hσ]; linarith
    linarith

/-- Nosal and Rocheteau (2011), p. 259–260 ("A comparison of (10.13) with (10.11) reveals that the
capital stock in a monetary equilibrium, `k^m`, is less than that in a nonmonetary equilibrium,
`k^n`") and p. 262 ("this requires that `k^n` be greater than `k^m`"): (10.12) iff `k^m < k^n`. -/
theorem iff_1012_kn (hS : P.Smooth) (hf : StorageTech f) {β σ γ : ℝ} (hβ : 0 < β)
    (hβγ : β < γ) (hσ : 0 < σ) : Cond1012 P f β σ γ ↔ kOpt f γ < kn P f β σ := by
  have hγ : 0 < γ := hβ.trans hβγ
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  have hm := (kOpt_spec hf hγ).1
  have hn := (kn_spec (P := P) hf hβ hσ.le).1
  -- `H(k) = σL(f(k)) − lhs(k)` is strictly decreasing and vanishes at `k^n`
  have hH : StrictAntiOn (fun k => rhs1011 P f σ k - lhs1011 f β k) (Set.Ioi 0) := by
    intro x hx y hy hxy
    have := rhs1011_antitoneOn hS hf hσ.le hx hy hxy.le
    have := lhs1011_strictMonoOn hf hβ hx hy hxy
    simp only
    linarith
  have hHn : rhs1011 P f σ (kn P f β σ) - lhs1011 f β (kn P f β σ) = 0 := by
    rw [rhs1011, lhs1011, kn_1011 hS hf hβ hσ.le, sub_self]
  rw [iff_1012_1013 hf hβ hβγ hσ]
  have hlm : lhs1011 f β (kOpt f γ) = (γ - β) / β := lhs_km hf hβ hγ
  constructor
  · intro h
    have hLpos : 0 < ratio P (P.cinv (f (kOpt f γ))) - 1 := by
      rw [lhs_km hf hβ hγ] at h
      by_contra h'
      push Not at h'
      nlinarith [mul_le_mul_of_nonneg_left h' hσ.le]
    have hlt : f (kOpt f γ) < P.c P.qstar := by
      by_contra hle
      push Not at hle
      have hq : P.qstar ≤ P.cinv (f (kOpt f γ)) :=
        not_lt.mp fun h' => absurd ((P.cinv_lt_iff (hf.pos hm).le P.qstar_pos.le).mp h')
          (not_lt.mpr hle)
      linarith [ratio_le_one hS hq]
    have hHm : 0 < rhs1011 P f σ (kOpt f γ) - lhs1011 f β (kOpt f γ) := by
      rw [rhs1011, lhs1011, liqReturn, tq_of_lt hlt]
      unfold lhs1011 at hlm
      linarith
    by_contra hle
    push Not at hle
    have := hH.antitoneOn hn hm hle
    linarith
  · intro hlt
    have := hH hm hn hlt
    beta_reduce at this
    rw [hHn] at this
    have hLpos : 0 < liqReturn P (f (kOpt f γ)) := by
      unfold rhs1011 at this
      rw [hlm] at this
      by_contra h'
      push Not at h'
      nlinarith [mul_le_mul_of_nonneg_left h' hσ.le]
    have hlt' := (liqReturn_pos_iff hS (hf.pos hm)).mp hLpos
    unfold rhs1011 lhs1011 at this
    rw [liqReturn, tq_of_lt hlt'] at this
    linarith

/-- Nosal and Rocheteau (2011), p. 260 ("if condition (10.12) ... holds, then the (gross) rate of
return of capital at the nonmonetary equilibrium is less than one"; with inflation, less than
the return `γ⁻¹` of money): (10.12) implies `f'(k^n) < γ⁻¹`. -/
theorem deriv_kn_lt (hS : P.Smooth) (hf : StorageTech f) {β σ γ : ℝ} (hβ : 0 < β)
    (hβγ : β < γ) (hσ : 0 < σ) (h : Cond1012 P f β σ γ) : deriv f (kn P f β σ) < γ⁻¹ := by
  have hγ : 0 < γ := hβ.trans hβγ
  have hlt := (iff_1012_kn hS hf hβ hβγ hσ).mp h
  have := hf.deriv_strictAntiOn (kOpt_spec hf hγ).1 (kn_spec (P := P) hf hβ hσ.le).1 hlt
  rwa [deriv_kOpt hf hγ, one_div] at this

/-- Nosal and Rocheteau (2011), p. 260 ("A necessary condition for a monetary equilibrium is that
... `k^n` is greater than ... `k*`"): (10.12) implies `k* < k^n`. -/
theorem kstar_lt_kn_of_1012 (hS : P.Smooth) (hf : StorageTech f) {β σ γ : ℝ} (hβ : 0 < β)
    (hβγ : β < γ) (hσ : 0 < σ) (h : Cond1012 P f β σ γ) : kOpt f β < kn P f β σ :=
  (kOpt_strictMonoOn hf hβ (hβ.trans hβγ) hβγ).trans ((iff_1012_kn hS hf hβ hβγ hσ).mp h)

/-! ### Tobin effect and the Friedman rule -/

/-- Nosal and Rocheteau (2011), (10.17) p. 261 (Tobin effect): `k^m(γ) = kOpt f γ` is strictly
increasing in `γ`. -/
theorem km_strictMonoOn (hf : StorageTech f) : StrictMonoOn (fun γ => kOpt f γ) (Set.Ioi 0) :=
  kOpt_strictMonoOn hf

/-- Nosal and Rocheteau (2011), p. 261 ("Monetary policy can also affect the level of output"):
`q^m(γ)`, the root of `u'/c' = 1 + i/σ` with `i = (γ − β)/β`, is strictly decreasing in `γ > β`. -/
theorem qm_strictAntiOn (hS : P.Smooth) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    StrictAntiOn (fun γ => qD P σ ((γ - β) / β)) (Set.Ioi β) := by
  intro γ₁ (h₁ : β < γ₁) γ₂ (h₂ : β < γ₂) hlt
  exact qD_strictAntiOn hS hσ (div_pos (by linarith) hβ) (div_pos (by linarith) hβ)
    (div_lt_div_of_pos_right (by linarith) hβ)

/-- Nosal and Rocheteau (2011), p. 262 ("As `γ` approaches `β`, `k^m` tends to `k*`"). -/
theorem tendsto_km (hf : StorageTech f) {β : ℝ} (hβ : 0 < β) :
    Tendsto (kOpt f) (𝓝[>] β) (𝓝 (kOpt f β)) :=
  (kOpt_continuousAt hf hβ).tendsto.mono_left nhdsWithin_le_nhds

/-- Nosal and Rocheteau (2011), p. 260 ("when `β` approaches one, `k*` tends to `k^m`"). -/
theorem tendsto_kstar_one (hf : StorageTech f) :
    Tendsto (kOpt f) (𝓝[<] 1) (𝓝 (kOpt f 1)) :=
  (kOpt_continuousAt hf one_pos).tendsto.mono_left nhdsWithin_le_nhds

/-- Nosal and Rocheteau (2011), p. 262 ("at the Friedman rule, `q^m = q*`"): `q^m(γ) → q*` as
`γ → β⁺`. -/
theorem tendsto_qm (hS : P.Smooth) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    Tendsto (fun γ => qD P σ ((γ - β) / β)) (𝓝[>] β) (𝓝 P.qstar) := by
  have h : Tendsto (fun γ => (γ - β) / β) (𝓝[>] β) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun γ => (γ - β) / β) (𝓝 β) (𝓝 ((β - β) / β)) :=
        ((continuous_id.sub continuous_const).div_const β).tendsto β
      rw [sub_self, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with γ (hγ : β < γ)
      exact div_pos (by linarith) hβ
  exact (tendsto_qD hS hσ).comp h

/-- Nosal and Rocheteau (2011), p. 262 ("at the Friedman rule, `q^m = q*` and `k^m = k*`"),
sufficiency: at `γ = β` (`i = 0`), any `z ≥ 0` with `z + f(k*) ≥ c(q*)` together with `k = k*`
solves (10.14), and the buyer trades `q*`. -/
theorem friedman_isMaxOn (hS : P.Smooth) (hf : StorageTech f) {β σ z : ℝ} (hβ : 0 < β)
    (hσ : 0 ≤ σ) (hz : 0 ≤ z) (hsat : P.c P.qstar ≤ z + f (kOpt f β)) :
    IsMaxOn (fun p : ℝ × ℝ => obj1014 P f β σ 0 p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
        (z, kOpt f β) ∧ tq P (z + f (kOpt f β)) = P.qstar := by
  have hk0 := (kOpt_spec hf hβ).1
  have hΩ : 0 < z + f (kOpt f β) := by linarith [hf.pos hk0]
  have hL : liqReturn P (z + f (kOpt f β)) = 0 := by
    rw [liqReturn, tq_of_le hsat, ratio_qstar hS, sub_self]
  refine ⟨isMaxOn_1014_of_foc hS hf hβ hσ hz hk0 (by rw [hL, mul_zero]) (fun _ => by
    rw [hL, mul_zero]) (by rw [hL, mul_zero, lhs_kstar hf hβ]), tq_of_le hsat⟩

/-- Nosal and Rocheteau (2011), p. 262, necessity: at `γ = β` (`i = 0`), with `σ > 0`, every
solution `(z, k) ≥ 0` of (10.14) has `k = k*` and trades `q = q*`. -/
theorem friedman_foc (hS : P.Smooth) (hf : StorageTech f) {β σ z k : ℝ} (hβ : 0 < β)
    (hσ : 0 < σ) (hz : 0 ≤ z) (hk : 0 ≤ k)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj1014 P f β σ 0 p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
      (z, k)) : k = kOpt f β ∧ tq P (z + f k) = P.qstar := by
  obtain ⟨hk0, h15, -, h16⟩ := foc_of_isMaxOn_1014 hS hf hβ hσ.le hz hk hmax
  have hΩ : 0 < z + f k := by linarith [hf.pos hk0]
  have hL : liqReturn P (z + f k) = 0 := by
    have := liqReturn_nonneg hS hΩ
    have h' : liqReturn P (z + f k) ≤ 0 := by
      by_contra h''; push Not at h''; nlinarith [mul_pos hσ h'']
    linarith
  have hsat : P.c P.qstar ≤ z + f k := by
    by_contra h'
    push Not at h'
    have := (liqReturn_pos_iff hS hΩ).mpr h'
    linarith
  refine ⟨(eq_kOpt_iff hf hβ hk0).mp ?_, tq_of_le hsat⟩
  rw [hL, mul_zero] at h16
  have hF := hf.deriv_pos k hk0
  rw [sub_eq_zero, div_eq_one_iff_eq (mul_pos hβ hF).ne'] at h16
  field_simp
  linarith

/-- Nosal and Rocheteau (2011), p. 262 ("society's welfare is at a maximum if ... the Friedman
rule ... is implemented"): `(q*, k*)` maximises `σ[u(q) − c(q)] + (−k + βf(k))` over
`q, k ≥ 0`. -/
theorem planner_isMaxOn (hf : StorageTech f) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) :
    IsMaxOn (fun p : ℝ × ℝ => σ * P.surplus p.1 + (-p.2 + β * f p.2)) {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
      (P.qstar, kOpt f β) := by
  refine isMaxOn_iff.mpr fun p hp => ?_
  have h1 : P.surplus p.1 ≤ P.surplus P.qstar := P.qstar_isMaxOn (Set.mem_Ici.mpr hp.1)
  have h2 := (isMaxOn_iff.mp (kOpt_spec hf hβ).2) p.2 (Set.mem_Ici.mpr hp.2)
  simp only at h2 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 hσ]

/-! ### Instance `f(k) = 2√k` -/

/-- Nosal and Rocheteau (2011), p. 257, instance: `f(k) = 2√k` has `f'(k) = 1/√k` for `k > 0`. -/
theorem hasDerivAt_sqrtTech {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun k => 2 * Real.sqrt k) (1 / Real.sqrt k) k := by
  have h := (Real.hasDerivAt_sqrt hk.ne').const_mul 2
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  convert h using 1
  field_simp

/-- Nosal and Rocheteau (2011), p. 257, instance (non-vacuity of `StorageTech`): `f(k) = 2√k`
satisfies every assumption. -/
theorem sqrtTech : StorageTech fun k => 2 * Real.sqrt k where
  map_zero := by simp
  continuousOn := (continuous_const.mul Real.continuous_sqrt).continuousOn
  strictConcaveOn := strictConcaveOn_const_mul two_pos Real.strictConcaveOn_sqrt
  differentiableAt k hk := (hasDerivAt_sqrtTech hk).differentiableAt
  deriv_pos k hk := by
    rw [(hasDerivAt_sqrtTech hk).deriv]; exact one_div_pos.mpr (Real.sqrt_pos.mpr hk)
  inada_zero := by
    refine (tendsto_inv_nhdsGT_zero.comp tendsto_sqrt_nhdsGT).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    rw [(hasDerivAt_sqrtTech hk).deriv, one_div]; rfl
  inada_top := by
    refine (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [(hasDerivAt_sqrtTech hk).deriv, one_div]; rfl

/-- Nosal and Rocheteau (2011), p. 257 and (10.17), instance `f = 2√k`: `kOpt f a = a²`, so
`k* = β²` and `k^m = γ²`. -/
theorem sqrt_kOpt {a : ℝ} (ha : 0 < a) : kOpt (fun k => 2 * Real.sqrt k) a = a ^ 2 := by
  refine ((eq_kOpt_iff sqrtTech ha (by positivity)).mp ?_).symm
  rw [(hasDerivAt_sqrtTech (by positivity)).deriv, Real.sqrt_sq ha.le]

/-- Nosal and Rocheteau (2011), pp. 259–262, instance (non-vacuity of the monetary equilibrium):
with `u = 2√q`, `c = q`, `f = 2√k`, `β = 1/4`, `γ = 3/10` (`i = 1/5`), `σ = 1`: `q^m = 25/36`,
`k^m = 9/100`, and the portfolio `z = φM = 17/180`, `k = 9/100` solves (10.14); (10.12) holds. -/
theorem sqrt_monetary_instance :
    IsMaxOn (fun p : ℝ × ℝ => obj1014 sqrtLinear (fun k => 2 * Real.sqrt k) (1 / 4) 1
        ((3 / 10 - 1 / 4) / (1 / 4)) p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} (17 / 180, 9 / 100) ∧
      Cond1012 sqrtLinear (fun k => 2 * Real.sqrt k) (1 / 4) 1 (3 / 10) := by
  have hi : ((3 : ℝ) / 10 - 1 / 4) / (1 / 4) = 1 / 5 := by norm_num
  have hq : qD sqrtLinear 1 ((3 / 10 - 1 / 4) / (1 / 4)) = 25 / 36 := by
    rw [hi, sqrtLinear_qD one_pos (by norm_num)]; norm_num
  have hk : kOpt (fun k => 2 * Real.sqrt k) (3 / 10) = 9 / 100 := by
    rw [sqrt_kOpt (by norm_num)]; norm_num
  have hs : Real.sqrt (9 / 100) = 3 / 10 := by
    rw [show (9 / 100 : ℝ) = (3 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmax := (isMaxOn_monetary_iff (P := sqrtLinear) sqrtLinear_smooth sqrtTech
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 10) one_pos
    (by norm_num : (0 : ℝ) < 17 / 180) (by norm_num : (0 : ℝ) ≤ 9 / 100)).mpr
    ⟨hk.symm, by rw [hq, hs]; change (17 / 180 : ℝ) + 2 * (3 / 10) = 25 / 36; norm_num⟩
  refine ⟨hmax, (exists_monetary_iff_1012 sqrtLinear_smooth sqrtTech (by norm_num)
    (by norm_num) one_pos).mp ⟨_, _, by norm_num, by norm_num, hmax⟩⟩

end NosalRocheteau.CompetingMedia.ConcaveStorage

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Money and nominal bonds: the rate-of-return dominance puzzle and illiquid bonds

Nosal and Rocheteau (2011), Chapter 10, Section 10.3 "Money and Nominal Bonds", pp. 270–274,
eqs. (10.31)–(10.41).

Buyers carry money (price `φ`) and one-period nominal bonds (issue price `ω`, real rate
`r_b = φ/ω − 1`, supply `B`) from the CM into the DM, where they make take-it-or-leave-it offers
and can spend all their money and a fraction `g ∈ [0, 1]` of their bonds; money is constant
(`γ = 1`) and `r = (1 − β)/β` (`NosalRocheteau.Environment.Env.rate`).

* **The portfolio problem.** With `W` linear, the buyer's CM problem (10.32) is `β` times the
  core portfolio objective with costs `(r, (r − r_b)/(1 + r_b))` and liquidity `(1, g)`
  (`cmObj_eq`), and the cost of bonds `(ω − βφ)/(βφ)` equals `(r − r_b)/(1 + r_b)`
  (`bondCost_rate`), (10.33) and (10.38). An equilibrium (`IsBondEq`) is exactly a core optimum
  at the market-clearing real portfolio `(φM, φB)` (`isBondEq_iff_isOptimal`).
* **First-order conditions.** (10.34)–(10.35) and (10.39)–(10.40) in Kuhn–Tucker form under the
  `Smooth` mixin (`kkt_tioli`, `IsBondEq.foc`): `u'(q)/c'(q) = 1 + r/σ`, (10.36).
* **The puzzle (§10.3.1).** If bonds are as liquid as money, `r_b > 0` means money is not held
  (`money_zero_of_discount`), so in every equilibrium `r_b = 0` and `ω = φ`
  (`IsBondEq.bondRate_eq_zero`); `φ = c(q)/(M + B)` (10.37) (`isBondEq_liquid_iff`), the
  economy is the pure monetary economy with money stock `M + B` (`isBondEq_liquid_iff_pureMoney`)
  and open-market operations are irrelevant (`omo_irrelevant`).
* **Illiquid bonds (§10.3.2).** Every equilibrium has `r_b = r(1 − g)/(1 + gr)` (10.41) and
  `φ = c(q)/(M + gB)`, and conversely; the equilibrium exists and is unique
  (`isBondEq_iff`, `existsUnique_isBondEq`). The rate is `0` at `g = 1`, `r` at `g = 0`, positive
  iff `g < 1` and strictly decreasing in `g` (`illiquidRate_one`, `illiquidRate_zero`,
  `illiquidRate_pos_iff`, `illiquidRate_strictAntiOn`); the composition `B/M` does not affect
  `r_b` or `q` but does affect `φ` when `g < 1` (`phi_strictMonoOn_bonds`).
* **Instances** with `u = 2√q`, `c = q`, `β = 1/2`, `σ = 1`: `liquid_instance`,
  `illiquid_instance`.
-/

namespace NosalRocheteau.CompetingMedia.Bonds

open Filter Topology
open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.Environment.Env
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioLemma
open NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries
open NosalRocheteau.MoneyInEquilibrium.PortfolioExamples
open NosalRocheteau.MoneyInEquilibrium.PortfolioLink
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt

/-- Nosal and Rocheteau (2011), p. 271: the one-period real rate of return on newly issued bonds,
`r_b = φ/ω − 1`. -/
noncomputable def bondRate (φ ω : ℝ) : ℝ := φ / ω - 1

/-- Nosal and Rocheteau (2011), (10.33) p. 271: the cost of holding nominal bonds,
`(r − r_b)/(1 + r_b)`. -/
noncomputable def bondCost (r rb : ℝ) : ℝ := (r - rb) / (1 + rb)

/-- Nosal and Rocheteau (2011), (10.41) p. 273: the real rate on partially liquid bonds,
`r(1 − g)/(1 + gr)`. -/
noncomputable def illiquidRate (r g : ℝ) : ℝ := r * (1 - g) / (1 + g * r)

/-- Nosal and Rocheteau (2011), (10.32) p. 271 (with (10.31) and `W` linear): the buyer's CM
objective when choosing `(m, b)`, `−φm − ωb + β[σ S(φ(m + gb)) + φ(m + b)]`, where `S` is the DM
surplus of liquid wealth (`g = 1` in §10.3.1, `g ∈ [0, 1]` in §10.3.2). -/
def cmObj (β σ g φ ω : ℝ) (S : ℝ → ℝ) (m b : ℝ) : ℝ :=
  -(φ * m) - ω * b + β * (σ * S (φ * (m + g * b)) + φ * (m + b))

/-- Nosal and Rocheteau (2011), (10.32), (10.52)–(10.53) and pp. 271–273: a steady-state
equilibrium with money and bonds: positive prices `φ`, `ω`, and the market-clearing portfolio
`(M, B)` solves the buyer's CM problem over `m, b ≥ 0`. -/
def IsBondEq (β σ g : ℝ) (S : ℝ → ℝ) (M B φ ω : ℝ) : Prop :=
  0 < φ ∧ 0 < ω ∧ ∀ m b : ℝ, 0 ≤ m → 0 ≤ b → cmObj β σ g φ ω S m b ≤ cmObj β σ g φ ω S M B

/-- Nosal and Rocheteau (2011), p. 271: bonds are sold at a discount, `r_b > 0`, iff `ω < φ`. -/
theorem bondRate_pos_iff {φ ω : ℝ} (hω : 0 < ω) : 0 < bondRate φ ω ↔ ω < φ := by
  rw [bondRate, sub_pos, one_lt_div hω]

/-- Nosal and Rocheteau (2011), p. 271: `r_b = 0` iff `ω = φ`. -/
theorem bondRate_eq_zero_iff {φ ω : ℝ} (hω : 0 < ω) : bondRate φ ω = 0 ↔ ω = φ := by
  rw [bondRate, sub_eq_zero, div_eq_one_iff_eq hω.ne']
  exact eq_comm

/-- Nosal and Rocheteau (2011), p. 271: `r_b > −1` at positive prices. -/
theorem bondRate_gt {φ ω : ℝ} (hφ : 0 < φ) (hω : 0 < ω) : -1 < bondRate φ ω := by
  rw [bondRate]; have := div_pos hφ hω; linarith

/-- Nosal and Rocheteau (2011), p. 271: the lump-sum tax that finances interest payments,
`(φ − ω)B = r_b ωB`. -/
theorem tax_eq {φ ω B : ℝ} (hω : 0 < ω) : (φ - ω) * B = bondRate φ ω * ω * B := by
  rw [bondRate]; field_simp

/-- Nosal and Rocheteau (2011), p. 272: the cost of holding bonds, `(ω − βφ)/(βφ)`, equals
`(r − r_b)/(1 + r_b)` with `r = (1 − β)/β` and `r_b = φ/ω − 1`. -/
theorem bondCost_rate {β φ ω : ℝ} (hβ : 0 < β) (hφ : 0 < φ) (hω : 0 < ω) :
    bondCost (rate β) (bondRate φ ω) = (ω - β * φ) / (β * φ) := by
  unfold bondCost bondRate rate
  rw [show 1 + (φ / ω - 1) = φ / ω by ring, show β⁻¹ - 1 - (φ / ω - 1) = β⁻¹ - φ / ω by ring]
  field_simp

/-- Nosal and Rocheteau (2011), p. 272: with `r > −1`, bonds are cheaper to hold than money,
`(r − r_b)/(1 + r_b) < r`, iff `r_b > 0`. -/
theorem bondCost_lt_iff {r rb : ℝ} (hr : -1 < r) (hrb : -1 < rb) :
    bondCost r rb < r ↔ 0 < rb := by
  have h1 : 0 < 1 + rb := by linarith
  rw [bondCost, div_lt_iff₀ h1]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Nosal and Rocheteau (2011), p. 272: with `r > −1`, bonds cost at most as much as money,
`(r − r_b)/(1 + r_b) ≤ r`, iff `r_b ≥ 0`. -/
theorem bondCost_le_iff {r rb : ℝ} (hr : -1 < r) (hrb : -1 < rb) :
    bondCost r rb ≤ r ↔ 0 ≤ rb := by
  have h1 : 0 < 1 + rb := by linarith
  rw [bondCost, div_le_iff₀ h1]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Nosal and Rocheteau (2011), (10.31) p. 271: the DM surplus of a buyer with liquid wealth
`Ω = φ(m + b) ≥ 0`, `u(q) − c(q)` at `q = min(q*, c⁻¹(Ω))`, is the take-it-or-leave-it surplus
`tioliSurplus`. -/
theorem dmSurplus_eq (P : DMPrefs) {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    P.u (tq P Ω) - P.c (tq P Ω) = tioliSurplus P Ω := by
  rw [← tS_eq_tioliSurplus hΩ, tS_eq_surplus]
  rfl

/-- Nosal and Rocheteau (2011), (10.32)–(10.33) p. 271 and (10.38) p. 273: the CM objective is `β`
times the core portfolio objective with costs `(r, (r − r_b)/(1 + r_b))` and liquidity `(1, g)`
at the real portfolio `(φm, φb)`. -/
theorem cmObj_eq {β σ g φ ω : ℝ} {S : ℝ → ℝ} (hβ : 0 < β) (hφ : 0 < φ) (hω : 0 < ω)
    (m b : ℝ) : cmObj β σ g φ ω S m b =
      β * objective ![rate β, bondCost (rate β) (bondRate φ ω)] ![1, g] σ S ![φ * m, φ * b] := by
  have hagg : aggregate ![1, g] ![φ * m, φ * b] = φ * (m + g * b) := by
    simp only [aggregate, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  rw [objective, hagg, bondCost_rate hβ hφ hω]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold cmObj rate
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (10.32)–(10.33) and (10.52)–(10.53): an equilibrium is exactly a
pair of positive prices at which the market-clearing real portfolio `(φM, φB)` solves the core
portfolio problem (10.33)/(10.38). -/
theorem isBondEq_iff_isOptimal {β σ g M B φ ω : ℝ} {S : ℝ → ℝ} (hβ : 0 < β) (hM : 0 ≤ M)
    (hB : 0 ≤ B) : IsBondEq β σ g S M B φ ω ↔ 0 < φ ∧ 0 < ω ∧
      IsOptimal ![rate β, bondCost (rate β) (bondRate φ ω)] ![1, g] σ S ![φ * M, φ * B] := by
  constructor
  · rintro ⟨hφ, hω, h⟩
    refine ⟨hφ, hω, ⟨fun k => ?_, fun y hy => ?_⟩⟩
    · fin_cases k
      · simpa using mul_nonneg hφ.le hM
      · simpa using mul_nonneg hφ.le hB
    · have hyv : (![φ * (y 0 / φ), φ * (y 1 / φ)] : Fin 2 → ℝ) = y := by
        ext k; fin_cases k <;> simp <;> field_simp
      have := h (y 0 / φ) (y 1 / φ) (div_nonneg (hy 0) hφ.le) (div_nonneg (hy 1) hφ.le)
      rw [cmObj_eq hβ hφ hω, cmObj_eq hβ hφ hω, hyv] at this
      exact le_of_mul_le_mul_left this hβ
  · rintro ⟨hφ, hω, hx⟩
    refine ⟨hφ, hω, fun m b hm hb => ?_⟩
    rw [cmObj_eq hβ hφ hω, cmObj_eq hβ hφ hω]
    refine mul_le_mul_of_nonneg_left (hx.2 _ fun k => ?_) hβ.le
    fin_cases k
    · simpa using mul_nonneg hφ.le hm
    · simpa using mul_nonneg hφ.le hb

/-- Nosal and Rocheteau (2011), (10.36) p. 272 (derivative of the take-it-or-leave-it surplus):
under `DMPrefs.Smooth`, for `0 < Ω < c(q*)` the surplus has derivative `u'(q)/c'(q) − 1` at
`Ω`, with `q = c⁻¹(Ω)`. -/
theorem hasDerivAt_tioliSurplus {P : DMPrefs} (hS : P.Smooth) {Ω : ℝ} (hΩ : 0 < Ω)
    (hlt : Ω < P.c P.qstar) :
    HasDerivAt (tioliSurplus P) (ratio P (P.cinv Ω) - 1) Ω := by
  have hd := HasDerivAt.sub (hS.hasDerivAt_u_cinv hΩ) (hasDerivAt_id Ω)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hlt] with z (hz : z < P.c P.qstar)
  simp only [tioliSurplus, min_eq_left hz.le, Pi.sub_apply, id]

/-- Nosal and Rocheteau (2011), (10.34)–(10.35) p. 272 and (10.39)–(10.40) p. 273, the
Kuhn–Tucker conditions: under `DMPrefs.Smooth`, if `x` is optimal with take-it-or-leave-it
offers, best ratio `ρ > 0`, `σ > 0` and positive liquid wealth `Ω`, then `σ(u'/c' − 1) = ρ` at
`q = c⁻¹(Ω)`, every asset satisfies `−c_k + σ g_k (u'/c' − 1) ≤ 0`, with equality if held. -/
theorem kkt_tioli {ι : Type*} [Fintype ι] {P : DMPrefs} (hS : P.Smooth) {c g x : ι → ℝ}
    {ρ σ : ℝ} (hx : IsOptimal c g σ (tioliSurplus P) x) (hρ : IsBestRatio c g ρ)
    (hρ0 : 0 < ρ) (hσ : 0 < σ) (hg : ∀ k, 0 ≤ g k) (hΩ : 0 < aggregate g x) :
    σ * (ratio P (P.cinv (aggregate g x)) - 1) = ρ ∧
      (∀ k, -c k + σ * (g k * (ratio P (P.cinv (aggregate g x)) - 1)) ≤ 0) ∧
      ∀ k, 0 < x k → -c k + σ * (g k * (ratio P (P.cinv (aggregate g x)) - 1)) = 0 := by
  have hmax := hx.isMaxOn_aggregate hρ hg
  have hlt := lt_sat_of_isMaxOn (tioliSurplus_shape P) (tioliSurplus_hasDerivWithinAt_sat hS)
    hρ0 hmax
  have hD := hasDerivAt_tioliSurplus hS hΩ hlt
  have hfoc := (isMaxOn_reduced_iff_deriv (tioliSurplus_shape P).concaveOn_Ici hσ.le hΩ hD).mp
    hmax
  refine ⟨hfoc, fun k => ?_, fun k hk => ?_⟩
  · have h1 := hρ.1 k
    have h2 : σ * (g k * (ratio P (P.cinv (aggregate g x)) - 1)) = ρ * g k := by
      rw [← hfoc]; ring
    linarith
  · have h1 := hx.holdsOnlyBest hρ hg k hk
    have h2 : σ * (g k * (ratio P (P.cinv (aggregate g x)) - 1)) = ρ * g k := by
      rw [← hfoc]; ring
    linarith

/-- Nosal and Rocheteau (2011), p. 272 ("buyers would only hold bonds, and fiat money would not
be valued"): with fully liquid bonds sold at a discount (`ω < φ`), no solution of the CM problem
(10.32) holds money. -/
theorem money_zero_of_discount {β σ φ ω m b : ℝ} {S : ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hφ : 0 < φ) (hω : 0 < ω) (hdisc : ω < φ) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hopt : ∀ m' b' : ℝ, 0 ≤ m' → 0 ≤ b' → cmObj β σ 1 φ ω S m' b' ≤ cmObj β σ 1 φ ω S m b) :
    m = 0 := by
  have hx : IsBondEq β σ 1 S m b φ ω := ⟨hφ, hω, hopt⟩
  obtain ⟨-, -, hx⟩ := (isBondEq_iff_isOptimal hβ0 hm hb).mp hx
  have h0 := money_zero_of_bond_rate_pos (rate_pos hβ0 hβ1).le ((bondRate_pos_iff hω).mpr hdisc)
    hx
  simp only [Fin.isValue, Matrix.cons_val_zero] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h hφ.ne'
  · exact h

/-- Nosal and Rocheteau (2011), p. 272 (the rate-of-return dominance puzzle): with fully liquid
bonds and money and bonds in positive supply, every equilibrium has `r_b = 0`, i.e. `ω = φ`. No
assumption on the surplus `S`. -/
theorem IsBondEq.bondRate_eq_zero {β σ M B φ ω : ℝ} {S : ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hM : 0 < M) (hB : 0 < B) (he : IsBondEq β σ 1 S M B φ ω) :
    bondRate φ ω = 0 ∧ ω = φ := by
  obtain ⟨hφ, hω, hx⟩ := (isBondEq_iff_isOptimal hβ0 hM.le hB.le).mp he
  have hr := rate_pos hβ0 hβ1
  have hrb := bondRate_gt hφ hω
  have h0 : 0 < (![φ * M, φ * B] : Fin 2 → ℝ) 0 := by simpa using mul_pos hφ hM
  have h1 : 0 < (![φ * M, φ * B] : Fin 2 → ℝ) 1 := by simpa using mul_pos hφ hB
  have hle := bond_rate_nonpos hr.le hrb hx h0
  have hge := hx.cost_mul_le (j := 1) (k := 0) h1 (by simp) (by simp)
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hge
  have hz : bondRate φ ω = 0 := le_antisymm hle ((bondCost_le_iff (by linarith) hrb).mp hge)
  exact ⟨hz, (bondRate_eq_zero_iff hω).mp hz⟩

/-- Nosal and Rocheteau (2011), (10.41) p. 273: at the rate `r(1 − g)/(1 + gr)` the relative
price of bonds is `ω/φ = 1/(1 + r_b) = (1 + gr)/(1 + r)`. -/
theorem one_add_illiquidRate {r g : ℝ} (hr : 0 ≤ r) (hg : 0 ≤ g) :
    1 + illiquidRate r g = (1 + r) / (1 + g * r) := by
  have h1 : 0 < 1 + g * r := by positivity
  unfold illiquidRate
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (10.41) p. 273: at the rate `r(1 − g)/(1 + gr)` money and bonds
tie, `(r − r_b)/(1 + r_b) = rg`. -/
theorem bondCost_illiquidRate {r g : ℝ} (hr : 0 ≤ r) (hg : 0 ≤ g) :
    bondCost r (illiquidRate r g) = r * g := by
  have h1 : 0 < 1 + g * r := by positivity
  have h2 : 0 < 1 + r := by linarith
  have e2 : r - illiquidRate r g = r * g * (1 + r) / (1 + g * r) := by
    unfold illiquidRate; field_simp; ring
  rw [bondCost, one_add_illiquidRate hr hg, e2]
  field_simp


/-- Nosal and Rocheteau (2011), (10.38)–(10.41) p. 273 and (10.37) p. 272, the equilibrium with
partially liquid bonds: for a `SurplusShape`, `β ∈ (0, 1)`, `σ > 0`, `g ≥ 0`, `M, B > 0` and the
optimal liquid wealth `Ω > 0` of the reduced problem at cost `r`, `(φ, ω)` is an equilibrium iff
`r_b = r(1 − g)/(1 + gr)` and `φ = Ω/(M + gB)`. -/
theorem isBondEq_iff {β σ g Ωs Ω M B φ ω : ℝ} {S : ℝ → ℝ} (hS : SurplusShape S Ωs)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) (hg : 0 ≤ g) (hΩ : 0 < Ω)
    (hmax : IsMaxOn (reduced (rate β) σ S) (Set.Ici 0) Ω) (hM : 0 < M) (hB : 0 < B) :
    IsBondEq β σ g S M B φ ω ↔
      bondRate φ ω = illiquidRate (rate β) g ∧ φ = Ω / (M + g * B) := by
  have hr := rate_pos hβ0 hβ1
  rw [isBondEq_iff_isOptimal hβ0 hM.le hB.le]
  constructor
  · rintro ⟨hφ, hω, hx⟩
    have h0 : 0 < (![φ * M, φ * B] : Fin 2 → ℝ) 0 := by simpa using mul_pos hφ hM
    have h1 : 0 < (![φ * M, φ * B] : Fin 2 → ℝ) 1 := by simpa using mul_pos hφ hB
    have hrb := illiquidBond_rate hr.le (bondRate_gt hφ hω) hg hx h0 h1
    refine ⟨hrb, ?_⟩
    have htie : bondCost (rate β) (bondRate φ ω) = rate β * g := by
      rw [hrb]; exact bondCost_illiquidRate hr.le hg
    exact (bonds_isOptimal_iff hS hσ hr hg htie hΩ.le hmax hM hB.le).mp hx
  · rintro ⟨hrb, hφe⟩
    have hpos : 0 < M + g * B := by positivity
    have hφ : 0 < φ := by rw [hφe]; exact div_pos hΩ hpos
    have hω : 0 < ω := by
      have h1 : 0 < 1 + illiquidRate (rate β) g := by
        rw [one_add_illiquidRate hr.le hg]; positivity
      rw [← hrb, bondRate] at h1
      have h2 : 0 < φ / ω := by linarith
      rcases lt_trichotomy ω 0 with h | h | h
      · exact absurd h2 (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hφ.le h.le))
      · rw [h, div_zero] at h2; exact absurd h2 (lt_irrefl 0)
      · exact h
    have htie : bondCost (rate β) (bondRate φ ω) = rate β * g := by
      rw [hrb]; exact bondCost_illiquidRate hr.le hg
    exact ⟨hφ, hω, (bonds_isOptimal_iff hS hσ hr hg htie hΩ.le hmax hM hB.le).mpr hφe⟩

/-- Nosal and Rocheteau (2011), (10.41) p. 273: in equilibrium the price of bonds is
`ω = φ(1 + gr)/(1 + r)`. -/
theorem omega_eq {r g φ ω : ℝ} (hr : 0 ≤ r) (hg : 0 ≤ g) (hω : 0 < ω)
    (h : bondRate φ ω = illiquidRate r g) : ω = φ * (1 + g * r) / (1 + r) := by
  have h1 : 0 < 1 + g * r := by positivity
  have h2 : 0 < 1 + r := by linarith
  have e := one_add_illiquidRate hr hg
  rw [← h, bondRate] at e
  field_simp at e
  rw [eq_div_iff h2.ne']
  linarith

/-- Nosal and Rocheteau (2011), pp. 273–274: for every take-it-or-leave-it economy
(`DMPrefs`), `β ∈ (0, 1)`, `σ > 0`, `g ≥ 0` and `M, B > 0`, the equilibrium prices `(φ, ω)` exist
and are unique. -/
theorem existsUnique_isBondEq (P : DMPrefs) {β σ g M B : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hσ : 0 < σ) (hg : 0 ≤ g) (hM : 0 < M) (hB : 0 < B) :
    ∃! p : ℝ × ℝ, IsBondEq β σ g (tioliSurplus P) M B p.1 p.2 := by
  have hr := rate_pos hβ0 hβ1
  set Ω := zD (tS P) σ (rate β) with hΩdef
  have hspec := zD_spec (σ := σ) (tS_demandShape (P := P)) hr
  have hΩ : 0 < Ω := pos_of_isMaxOn (tS_demandShape (P := P)) hσ hspec.2 hspec.1
  have hmax : IsMaxOn (reduced (rate β) σ (tioliSurplus P)) (Set.Ici 0) Ω :=
    zD_isMaxOn_reduced hr
  have hiff := fun φ ω => isBondEq_iff (φ := φ) (ω := ω) (tioliSurplus_shape P) hβ0 hβ1 hσ hg
    hΩ hmax hM hB
  have hpos : 0 < M + g * B := by positivity
  set φ₀ := Ω / (M + g * B) with hφ₀
  have hφ₀pos : 0 < φ₀ := div_pos hΩ hpos
  have h1 : 0 < 1 + g * rate β := by positivity
  have h2 : 0 < 1 + rate β := by linarith
  refine ⟨(φ₀, φ₀ * (1 + g * rate β) / (1 + rate β)), (hiff _ _).mpr ⟨?_, rfl⟩, ?_⟩
  · rw [bondRate, illiquidRate]
    field_simp
    ring
  · rintro ⟨φ, ω⟩ hp
    obtain ⟨hrb, hφe⟩ := (hiff φ ω).mp hp
    have hω : 0 < ω := hp.2.1
    have hωe := omega_eq hr.le hg hω hrb
    rw [hωe, hφe]

/-- Nosal and Rocheteau (2011), (10.37) p. 272: with fully liquid bonds (`g = 1`) the
equilibrium is `ω = φ` and `φ = Ω/(M + B)`, where `Ω = c(q)`. -/
theorem isBondEq_liquid_iff {β σ Ωs Ω M B φ ω : ℝ} {S : ℝ → ℝ} (hS : SurplusShape S Ωs)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) (hΩ : 0 < Ω)
    (hmax : IsMaxOn (reduced (rate β) σ S) (Set.Ici 0) Ω) (hM : 0 < M) (hB : 0 < B) :
    IsBondEq β σ 1 S M B φ ω ↔ ω = φ ∧ φ = Ω / (M + B) := by
  rw [isBondEq_iff hS hβ0 hβ1 hσ zero_le_one hΩ hmax hM hB, one_mul]
  have h0 : illiquidRate (rate β) 1 = 0 := by simp [illiquidRate]
  rw [h0]
  constructor
  · rintro ⟨hrb, hφe⟩
    refine ⟨?_, hφe⟩
    have hφ : 0 < φ := by rw [hφe]; positivity
    rw [bondRate, sub_eq_zero] at hrb
    rcases eq_or_ne ω 0 with h | h
    · rw [h, div_zero] at hrb; exact absurd hrb zero_ne_one
    · rw [div_eq_one_iff_eq h] at hrb; exact hrb.symm
  · rintro ⟨hωφ, hφe⟩
    have hφ : 0 < φ := by rw [hφe]; positivity
    refine ⟨?_, hφe⟩
    rw [hωφ, bondRate, div_self hφ.ne', sub_self]

/-- Nosal and Rocheteau (2011), p. 272 ("identical to the ones in a pure monetary economy, where
the stock of money ... is equal to `M + B`"): for a `SurplusShape`, `σ > 0`, cost `r > 0` and
the optimal aggregate `Ω`, money balances `φ(M + B)` are optimal in the one-asset economy iff
`φ = Ω/(M + B)`. -/
theorem pureMoney_isOptimal_iff {r σ Ωs Ω M B φ : ℝ} {S : ℝ → ℝ} (hS : SurplusShape S Ωs)
    (hσ : 0 < σ) (hr : 0 < r) (hΩ : 0 ≤ Ω) (hmax : IsMaxOn (reduced r σ S) (Set.Ici 0) Ω)
    (hMB : 0 < M + B) :
    IsOptimal (fun _ : Fin 1 => r) (fun _ => 1) σ S (fun _ => φ * (M + B)) ↔
      φ = Ω / (M + B) := by
  have hρ : IsBestRatio (fun _ : Fin 1 => r) (fun _ => 1) r :=
    ⟨fun _ => by simp, ⟨0, one_pos, by simp⟩⟩
  have hagg : aggregate (fun _ : Fin 1 => (1 : ℝ)) (fun _ => φ * (M + B)) = φ * (M + B) := by
    simp [aggregate]
  rw [isOptimal_iff hρ fun _ => zero_le_one, hagg, eq_div_iff hMB.ne']
  constructor
  · rintro ⟨hx, -, hm⟩
    exact isMaxOn_reduced_unique hS hr hσ (hx 0) hΩ hm hmax
  · intro h
    refine ⟨fun _ => ?_, fun _ _ => by simp, ?_⟩
    · rw [h]; exact hΩ
    · rw [h]; exact hmax

/-- Nosal and Rocheteau (2011), (10.37) p. 272: with fully liquid bonds, `(φ, ω)` is an
equilibrium iff `ω = φ` and `φ` is an equilibrium value of money in the pure monetary economy
with money stock `M + B`. -/
theorem isBondEq_liquid_iff_pureMoney {β σ Ωs Ω M B φ ω : ℝ} {S : ℝ → ℝ}
    (hS : SurplusShape S Ωs) (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) (hΩ : 0 < Ω)
    (hmax : IsMaxOn (reduced (rate β) σ S) (Set.Ici 0) Ω) (hM : 0 < M) (hB : 0 < B) :
    IsBondEq β σ 1 S M B φ ω ↔ ω = φ ∧
      IsOptimal (fun _ : Fin 1 => rate β) (fun _ => 1) σ S (fun _ => φ * (M + B)) := by
  rw [isBondEq_liquid_iff hS hβ0 hβ1 hσ hΩ hmax hM hB,
    pureMoney_isOptimal_iff hS hσ (rate_pos hβ0 hβ1) hΩ.le hmax (by positivity)]

/-- Nosal and Rocheteau (2011), p. 272 ("open-market operations ... are irrelevant"): with fully
liquid bonds, two economies with the same total `M + B` have the same equilibria. -/
theorem omo_irrelevant {β σ Ωs Ω M B M' B' φ ω : ℝ} {S : ℝ → ℝ} (hS : SurplusShape S Ωs)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) (hΩ : 0 < Ω)
    (hmax : IsMaxOn (reduced (rate β) σ S) (Set.Ici 0) Ω) (hM : 0 < M) (hB : 0 < B)
    (hM' : 0 < M') (hB' : 0 < B') (hsum : M + B = M' + B') :
    IsBondEq β σ 1 S M B φ ω ↔ IsBondEq β σ 1 S M' B' φ ω := by
  rw [isBondEq_liquid_iff hS hβ0 hβ1 hσ hΩ hmax hM hB,
    isBondEq_liquid_iff hS hβ0 hβ1 hσ hΩ hmax hM' hB', hsum]

/-- Nosal and Rocheteau (2011), (10.36)–(10.37) and (10.39)–(10.40), pp. 272–273, the
first-order conditions in equilibrium: under `DMPrefs.Smooth`, with `β ∈ (0, 1)`, `σ > 0`,
`g ≥ 0` and `M, B > 0`, the DM output `q = c⁻¹(φ(M + gB))` satisfies
`u'(q)/c'(q) = 1 + r/σ` (10.40), it is the money-demand quantity `qD P σ r` (so it does not
depend on `g`, `M` or `B`), and for `g > 0` also `u'(q)/c'(q) = 1 + (r − r_b)/(σg(1 + r_b))`
(10.39). -/
theorem IsBondEq.foc {P : DMPrefs} (hS : P.Smooth) {β σ g M B φ ω : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hσ : 0 < σ) (hg : 0 ≤ g) (hM : 0 < M) (hB : 0 < B)
    (he : IsBondEq β σ g (tioliSurplus P) M B φ ω) :
    ratio P (P.cinv (φ * (M + g * B))) = 1 + rate β / σ ∧
      P.cinv (φ * (M + g * B)) = qD P σ (rate β) ∧
      (0 < g → ratio P (P.cinv (φ * (M + g * B))) =
        1 + bondCost (rate β) (bondRate φ ω) / (σ * g)) := by
  have hr := rate_pos hβ0 hβ1
  obtain ⟨hφ, hω, hx⟩ := (isBondEq_iff_isOptimal hβ0 hM.le hB.le).mp he
  have h0 : 0 < (![φ * M, φ * B] : Fin 2 → ℝ) 0 := by simpa using mul_pos hφ hM
  have h1 : 0 < (![φ * M, φ * B] : Fin 2 → ℝ) 1 := by simpa using mul_pos hφ hB
  have hrb := illiquidBond_rate hr.le (bondRate_gt hφ hω) hg hx h0 h1
  have htie : bondCost (rate β) (bondRate φ ω) = rate β * g := by
    rw [hrb]; exact bondCost_illiquidRate hr.le hg
  have hρ : IsBestRatio ![rate β, bondCost (rate β) (bondRate φ ω)] ![1, g] (rate β) := by
    refine ⟨fun k => ?_, ⟨0, by simp, by simp⟩⟩
    fin_cases k
    · simp
    · simp [htie, mul_comm]
  have hgv : ∀ k, 0 ≤ (![1, g] : Fin 2 → ℝ) k := by
    intro k; fin_cases k
    · simp
    · simpa using hg
  have hagg : aggregate ![1, g] ![φ * M, φ * B] = φ * (M + g * B) := by
    simp only [aggregate, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hpos : 0 < φ * (M + g * B) := by positivity
  obtain ⟨-, -, hheld⟩ := kkt_tioli hS hx hρ hr hσ hgv (by rw [hagg]; exact hpos)
  rw [hagg] at hheld
  have e0 := hheld 0 h0
  have e1 := hheld 1 h1
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at e0 e1
  have hrat : ratio P (P.cinv (φ * (M + g * B))) = 1 + rate β / σ := by
    field_simp; linarith
  refine ⟨hrat, (eq_qD_iff hS hσ hr (P.cinv_pos hpos)).mp hrat, fun hg0 => ?_⟩
  field_simp
  linarith

/-- Nosal and Rocheteau (2011), p. 273: `r_b = 0` for perfectly liquid bonds (`g = 1`). -/
theorem illiquidRate_one (r : ℝ) : illiquidRate r 1 = 0 := by simp [illiquidRate]

/-- Nosal and Rocheteau (2011), p. 273: `r_b = r` for illiquid bonds (`g = 0`). -/
theorem illiquidRate_zero (r : ℝ) : illiquidRate r 0 = r := by simp [illiquidRate]

/-- Nosal and Rocheteau (2011), p. 273 ("if `g < 1`, then `r_b > 0`"): for `r > 0` and `g ≥ 0`,
bonds dominate money in rate of return iff they are partially illiquid, `g < 1`. -/
theorem illiquidRate_pos_iff {r g : ℝ} (hr : 0 < r) (hg : 0 ≤ g) :
    0 < illiquidRate r g ↔ g < 1 := by
  have h1 : 0 < 1 + g * r := by positivity
  rw [illiquidRate, div_pos_iff_of_pos_right h1]
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

/-- Nosal and Rocheteau (2011), p. 273: for `r > 0` the rate of return on bonds is strictly
decreasing in their liquidity `g ≥ 0`. -/
theorem illiquidRate_strictAntiOn {r : ℝ} (hr : 0 < r) :
    StrictAntiOn (illiquidRate r) (Set.Ici 0) := by
  intro g₁ (h₁ : 0 ≤ g₁) g₂ (h₂ : 0 ≤ g₂) hlt
  have a1 : 0 < 1 + g₁ * r := by positivity
  have a2 : 0 < 1 + g₂ * r := by positivity
  rw [illiquidRate, illiquidRate, div_lt_div_iff₀ a2 a1]
  nlinarith [mul_pos (mul_pos hr (by linarith : (0 : ℝ) < 1 + r)) (sub_pos.mpr hlt)]

/-- Nosal and Rocheteau (2011), p. 273: for `r ≥ 0` and `g ∈ [0, 1]`, `0 ≤ r_b ≤ r`. -/
theorem illiquidRate_mem {r g : ℝ} (hr : 0 ≤ r) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    illiquidRate r g ∈ Set.Icc 0 r := by
  have h1 : 0 < 1 + g * r := by positivity
  refine ⟨div_nonneg (mul_nonneg hr (by linarith)) h1.le, ?_⟩
  rw [illiquidRate, div_le_iff₀ h1]
  nlinarith [mul_nonneg hr (mul_nonneg hg0 hr)]

/-- Nosal and Rocheteau (2011), p. 274 ("it does affect the value of money, since
`φ = c(q)/(M + gB)`"): for `Ω > 0` and `g ∈ [0, 1)`, holding `M + B = T` fixed, the value of
money `Ω/((T − B) + gB)` is strictly increasing in the bond supply `B ∈ [0, T)`; open-market
operations matter when bonds are partially illiquid. -/
theorem phi_strictMonoOn_bonds {Ω g T : ℝ} (hΩ : 0 < Ω) (hg0 : 0 ≤ g) (hg1 : g < 1) :
    StrictMonoOn (fun B => Ω / ((T - B) + g * B)) (Set.Ico 0 T) := by
  intro B₁ h₁ B₂ h₂ hlt
  have a1 : 0 < (T - B₁) + g * B₁ := by nlinarith [h₁.1, h₁.2]
  have a2 : 0 < (T - B₂) + g * B₂ := by nlinarith [h₂.1, h₂.2]
  simp only
  rw [div_lt_div_iff_of_pos_left hΩ a1 a2]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 274: for `Ω > 0`, `M > 0`, `B > 0`, the value of money
`φ = Ω/(M + gB)` is strictly decreasing in the liquidity `g ≥ 0` of bonds. -/
theorem phi_strictAntiOn_liquidity {Ω M B : ℝ} (hΩ : 0 < Ω) (hM : 0 < M) (hB : 0 < B) :
    StrictAntiOn (fun g => Ω / (M + g * B)) (Set.Ici 0) := by
  intro g₁ (h₁ : 0 ≤ g₁) g₂ (h₂ : 0 ≤ g₂) hlt
  have a1 : 0 < M + g₁ * B := by positivity
  have a2 : 0 < M + g₂ * B := by positivity
  simp only
  rw [div_lt_div_iff_of_pos_left hΩ a2 a1]
  nlinarith

/-- Nosal and Rocheteau (2011), (4.14) with `u = 2√q`, `c = q`, `β = 1/2` (`r = 1`), `σ = 1`:
the optimal liquid wealth is `Ω = 1/4`. -/
theorem sqrt_isMaxOn_rate :
    IsMaxOn (reduced (rate (1 / 2)) 1 (tioliSurplus sqrtLinear)) (Set.Ici 0) (1 / 4) := by
  have h : rate (1 / 2 : ℝ) = 1 := by norm_num [rate]
  rw [h]
  exact sqrt_isMaxOn_quarter

/-- Nosal and Rocheteau (2011), (10.37) p. 272, non-vacuity: with `u = 2√q`, `c = q`, `β = 1/2`,
`σ = 1`, fully liquid bonds, `M = 1`, `B = 2`, the prices `φ = ω = 1/12` are an equilibrium. -/
theorem liquid_instance :
    IsBondEq (1 / 2) 1 1 (tioliSurplus sqrtLinear) 1 2 (1 / 12) (1 / 12) :=
  (isBondEq_liquid_iff (tioliSurplus_shape sqrtLinear) (by norm_num) (by norm_num) one_pos
    (by norm_num) sqrt_isMaxOn_rate one_pos two_pos).mpr ⟨rfl, by norm_num⟩

/-- Nosal and Rocheteau (2011), (10.41) p. 273, non-vacuity: with `u = 2√q`, `c = q`, `β = 1/2`
(`r = 1`), `σ = 1`, `g = 1/2`, `M = 1`, `B = 2`, the prices `φ = 1/8`, `ω = 3/32`
(`r_b = 1/3 = r(1 − g)/(1 + gr)`) are an equilibrium. -/
theorem illiquid_instance :
    IsBondEq (1 / 2) 1 (1 / 2) (tioliSurplus sqrtLinear) 1 2 (1 / 8) (3 / 32) :=
  (isBondEq_iff (tioliSurplus_shape sqrtLinear) (by norm_num) (by norm_num) one_pos
    (by norm_num) (by norm_num) sqrt_isMaxOn_rate one_pos two_pos).mpr
    ⟨by norm_num [bondRate, illiquidRate, rate], by norm_num⟩

/-- Nosal and Rocheteau (2011), p. 273, non-vacuity of `IsBondEq.foc`: the `Smooth` mixin holds
for `u = 2√q`, `c = q`, and in `illiquid_instance` the DM output is `q = 1/4` with
`u'(q)/c'(q) = 2 = 1 + r/σ`. -/
theorem illiquid_instance_foc :
    ratio sqrtLinear (sqrtLinear.cinv (1 / 8 * (1 + 1 / 2 * 2))) = 1 + rate (1 / 2) / 1 :=
  (illiquid_instance.foc sqrtLinear_smooth (by norm_num) (by norm_num) one_pos (by norm_num)
    one_pos two_pos).1

end NosalRocheteau.CompetingMedia.Bonds

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Recognizability and rate-of-return dominance

Nosal and Rocheteau (2011), Chapter 10, Section 10.4 "Recognizability and Rate-of-Return
Dominance", pp. 274–280, eqs. (10.42)–(10.59) and Figure 10.5.

Bonds can be counterfeited in the CM at a fixed utility cost `κ`, money cannot; there are no
search frictions (`σ = 1`) and buyers make take-it-or-leave-it offers `(q, d_m, d_b)`. The
no-counterfeiting constraint (10.42) is `ω d_b ≤ κ` (10.43) (`noCounterfeit_iff`). The buyer
chooses a plan `(q, d_m, d_b, b)` (`Plan`) to maximise (10.44) (`obj`) subject to (10.45)–(10.46)
(`Feasible`); an equilibrium (`IsCfEq`) has `d_m = M`, `b = B` (10.52)–(10.53).

Throughout, `Ω₀` is the optimal liquid wealth of the reduced problem `−rΩ + S(Ω)` with the
take-it-or-leave-it surplus `S`, i.e. `c(q)` for the `q` of (10.47) (`ratio_eq_of_isMaxOn`); it
exists and is positive for every `DMPrefs` (`zD`).

* **Characterisation.** In every equilibrium `q = c⁻¹(Ω₀)`, `φ(M + d_b) = Ω₀`, and exactly one
  of the three regimes of pp. 277–279 holds: `ω = φ`, `d_b = B` (case 1); `βφ < ω < φ`,
  `d_b = B`, `ωB = κ` (case 3); `ω = βφ`, `ω d_b = κ ≤ ωB` (case 2) (`IsCfEq.cases`), and
  conversely (`isCfEq_of_cases`). No differentiability is needed: the proof uses deviations only.
* **The three regimes with exact thresholds** (`isCfEq_iff_regime1`, (10.54);
  `isCfEq_iff_regime2`, (10.55)–(10.56); `isCfEq_iff_regime3`, (10.57)–(10.59)); the equilibrium
  exists and is unique (`existsUnique_isCfEq`).
* **Kuhn–Tucker conditions** (10.47)–(10.51) with `λ = (1 − ω/φ)/β`, `μ = (ω/φ − β)/β`
  (`lam`, `mu`): `λ + μ = r`, both nonnegative, complementary slackness, `u'/c' = 1 + r`
  (`IsCfEq.kkt`); not both multipliers vanish (`not_lam_mu_zero`).
* **Figure 10.5.** `ω/φ` is the piecewise function `relPrice` of `B/(M + B)` (`IsCfEq.relPrice_eq`):
  `1` up to `κ/c(q)`, `κ/(c(q)s)` in between, `β` from `κ/(βc(q))` on; it is continuous and
  antitone, strictly decreasing in the middle (`relPrice_continuous`, `relPrice_antitone`,
  `relPrice_strictAntiOn`); bonds pay interest iff `B/(M + B) > κ/c(q)`
  (`IsCfEq.bondRate_pos_iff`), and `r_b = r` in regime 2 (`bondRate_eq_rate`).
* **(10.55).** In regime 2 the value of money falls with `κ` (`IsCfEq.phi_lt_of_kappa_lt`); at
  `κ = 0` it is the pure monetary value `c(q)/M` (`IsCfEq.phi_kappa_zero`).

Correction (p. 276, "It can be checked that `d_b = 0` only if `ω = φ`"): false at `κ = 0`, which
the text allows (p. 278): there `d_b = 0` and `ω = βφ < φ` (`printed_db_zero_false`); for `κ > 0`
and `B > 0`, `d_b = 0` never occurs in equilibrium (`IsCfEq.db_pos`), so the claim is vacuous.
-/

namespace NosalRocheteau.CompetingMedia.CounterfeitBonds

open Filter Topology
open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.Environment.Env
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioExamples
open NosalRocheteau.MoneyInEquilibrium.PortfolioLink
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.CompetingMedia.Bonds

/-- Nosal and Rocheteau (2011), (10.42)–(10.43) pp. 274–275: the buyer prefers accumulating genuine
bonds, `−ωd_b − φd_m + βu(q) ≥ −κ − φd_m + βu(q)`, iff `ωd_b ≤ κ`. -/
theorem noCounterfeit_iff {φ ω κ β dm db uq : ℝ} :
    -κ - φ * dm + β * uq ≤ -(ω * db) - φ * dm + β * uq ↔ ω * db ≤ κ := by
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), (10.44)–(10.46) p. 275: a plan of the buyer: DM output `q`,
transfers of money `d_m` and bonds `d_b`, and bond holdings `b`. -/
structure Plan where
  q : ℝ
  dm : ℝ
  db : ℝ
  b : ℝ

/-- Nosal and Rocheteau (2011), (10.45)–(10.46) p. 275: the plan is feasible: nonnegative, the
seller accepts, `c(q) ≤ φ(d_m + d_b)`, no counterfeiting, `ωd_b ≤ κ`, and `d_b ≤ b`. -/
def Feasible (P : DMPrefs) (κ φ ω : ℝ) (t : Plan) : Prop :=
  0 ≤ t.q ∧ 0 ≤ t.dm ∧ 0 ≤ t.db ∧ t.db ≤ t.b ∧ P.c t.q ≤ φ * (t.dm + t.db) ∧ ω * t.db ≤ κ

/-- Nosal and Rocheteau (2011), (10.44) p. 275: the buyer's objective
`−rφd_m − [(ω/φ − β)/β]φb + u(q) − φ(d_m + d_b)`, `r = (1 − β)/β`. -/
noncomputable def obj (P : DMPrefs) (β φ ω : ℝ) (t : Plan) : ℝ :=
  -(rate β * φ * t.dm) - (ω / φ - β) / β * φ * t.b + P.u t.q - φ * (t.dm + t.db)

/-- Nosal and Rocheteau (2011), (10.44)–(10.46) and (10.52)–(10.53) pp. 275–277: a symmetric
equilibrium: positive prices, the plan `t` solves the buyer's problem, and markets clear,
`d_m = M`, `b = B`. -/
def IsCfEq (P : DMPrefs) (β κ M B φ ω : ℝ) (t : Plan) : Prop :=
  0 < φ ∧ 0 < ω ∧ t.dm = M ∧ t.b = B ∧ Feasible P κ φ ω t ∧
    ∀ t' : Plan, Feasible P κ φ ω t' → obj P β φ ω t' ≤ obj P β φ ω t

/-- Nosal and Rocheteau (2011), p. 276: the buyer's net value of spending liquid wealth `w` on DM
output when it is all held as money, `u(c⁻¹(w)) − (1 + r)w`. -/
noncomputable def netValue (P : DMPrefs) (r w : ℝ) : ℝ := P.u (P.cinv w) - (1 + r) * w

/-- Nosal and Rocheteau (2011), (10.51) p. 276: the multiplier of the no-counterfeiting constraint,
`λ = (1 − ω/φ)/β`. -/
noncomputable def lam (β φ ω : ℝ) : ℝ := (1 - ω / φ) / β

/-- Nosal and Rocheteau (2011), (10.50) p. 276: the multiplier of `d_b ≤ b`,
`μ = (ω/φ − β)/β`. -/
noncomputable def mu (β φ ω : ℝ) : ℝ := (ω / φ - β) / β

/-- Nosal and Rocheteau (2011), Figure 10.5 p. 278: the relative price of bonds `ω/φ` as a function
of the relative supply `s = B/(M + B)`: `1` if `s c(q) ≤ κ`, `κ/(c(q)s)` if `κ < s c(q) < κ/β`,
and `β` otherwise (here `Ω = c(q)`). -/
noncomputable def relPrice (β κ Ω s : ℝ) : ℝ :=
  if s * Ω ≤ κ then 1 else if s * Ω < κ / β then κ / (Ω * s) else β

variable {P : DMPrefs} {β κ M B φ ω Ω₀ : ℝ} {t : Plan}

/-- Nosal and Rocheteau (2011), (10.44) p. 275: the objective with the bond cost written as
`(ω − βφ)/β` per unit of bonds. -/
theorem obj_eq (hφ : φ ≠ 0) (t : Plan) : obj P β φ ω t =
    -(rate β * φ * t.dm) - (ω - β * φ) / β * t.b + P.u t.q - φ * (t.dm + t.db) := by
  have h : (ω / φ - β) / β * φ = (ω - β * φ) / β := by field_simp
  unfold obj
  rw [h]

/-- Nosal and Rocheteau (2011), p. 275: if `c(q) ≤ w`, then `u(q) ≤ u(c⁻¹(w))`. -/
theorem u_le_u_cinv {q w : ℝ} (hq : 0 ≤ q) (hw : P.c q ≤ w) : P.u q ≤ P.u (P.cinv w) := by
  have hw0 : 0 ≤ w := (P.c_nonneg hq).trans hw
  have h1 : q ≤ P.cinv w := by
    rw [← P.cinv_c hq]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg hq)) (Set.mem_Ici.mpr hw0)
      hw
  exact P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr (hq.trans h1)) h1

/-- Nosal and Rocheteau (2011), (10.44)–(10.45) p. 275: every feasible plan is worth at most
`u(c⁻¹(Ω')) − (1 + r)Ω' + rφd_b − [(ω − βφ)/β]b` with `Ω' = φ(d_m + d_b)`. -/
theorem obj_le_bound (hφ : 0 < φ) (hF : Feasible P κ φ ω t) :
    obj P β φ ω t ≤ netValue P (rate β) (φ * (t.dm + t.db)) + rate β * φ * t.db -
      (ω - β * φ) / β * t.b := by
  have hu := u_le_u_cinv hF.1 hF.2.2.2.2.1
  rw [obj_eq hφ.ne', netValue]
  have e : -(rate β * φ * t.dm) - (ω - β * φ) / β * t.b + P.u t.q - φ * (t.dm + t.db) =
      P.u t.q - (1 + rate β) * (φ * (t.dm + t.db)) + rate β * φ * t.db -
        (ω - β * φ) / β * t.b := by ring
  rw [e]
  linarith

/-- Nosal and Rocheteau (2011), (10.45) at equality, p. 277: if the seller's participation
constraint binds, the objective equals `u(c⁻¹(Ω)) − (1 + r)Ω + rφd_b − [(ω − βφ)/β]b`. -/
theorem obj_eq_of_pay (hφ : φ ≠ 0) (hq : 0 ≤ t.q) (hpay : P.c t.q = φ * (t.dm + t.db)) :
    obj P β φ ω t = netValue P (rate β) (φ * (t.dm + t.db)) + rate β * φ * t.db -
      (ω - β * φ) / β * t.b := by
  rw [obj_eq hφ, netValue, ← hpay, P.cinv_c hq, hpay]
  ring

/-- Nosal and Rocheteau (2011), p. 276: `w ↦ u(c⁻¹(w)) − (1 + r)w` is concave on `[0, ∞)` for
`r ≥ −1`. -/
theorem netValue_concaveOn {r : ℝ} (hr : -1 ≤ r) : ConcaveOn ℝ (Set.Ici 0) (netValue P r) := by
  have hg : ConvexOn ℝ (Set.Ici 0) (fun w : ℝ => (1 + r) * w) :=
    (convexOn_id (convex_Ici (0 : ℝ))).smul (by linarith : (0 : ℝ) ≤ 1 + r)
  exact P.u_cinv_strictConcaveOn.concaveOn.sub hg

/-- Nosal and Rocheteau (2011), (10.47) p. 276 and p. 255: on `[0, ∞)` the net value is at most the
reduced objective `−rw + S(w)` with the take-it-or-leave-it surplus (with equality up to
`c(q*)`). -/
theorem netValue_le_reduced {r w : ℝ} (hw : 0 ≤ w) :
    netValue P r w ≤ reduced r 1 (tioliSurplus P) w := by
  unfold netValue reduced tioliSurplus
  rcases le_total w (P.c P.qstar) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h, P.cinv_c P.qstar_pos.le]
    have hs := P.qstar_isMaxOn (Set.mem_Ici.mpr (P.cinv_nonneg w))
    simp only [Set.mem_ofPred_eq, DMPrefs.surplus, P.c_cinv hw] at hs
    linarith

/-- Nosal and Rocheteau (2011), p. 276: up to `c(q*)` the net value equals the reduced
objective. -/
theorem netValue_eq_reduced {r w : ℝ} (hw : w ≤ P.c P.qstar) :
    netValue P r w = reduced r 1 (tioliSurplus P) w := by
  unfold netValue reduced tioliSurplus
  rw [min_eq_left hw]; ring

/-- Nosal and Rocheteau (2011), (10.47) p. 276: if `Ω₀ ≥ 0` solves the reduced problem with cost
`r > 0`, it maximises the net value on `[0, ∞)`. -/
theorem netValue_le_of_isMaxOn {r : ℝ} (hr : 0 < r)
    (hmax : IsMaxOn (reduced r 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) {w : ℝ} (hw : 0 ≤ w) :
    netValue P r w ≤ netValue P r Ω₀ := by
  rw [netValue_eq_reduced (le_sat_of_isMaxOn (tioliSurplus_shape P) hr hmax)]
  exact (netValue_le_reduced hw).trans (hmax (Set.mem_Ici.mpr hw))

/-- Nosal and Rocheteau (2011), (10.47) p. 276: the maximiser of the net value on `[0, ∞)` is the
solution `Ω₀` of the reduced problem (unique for `r > 0`). -/
theorem eq_of_netValue_le {r Ω : ℝ} (hr : 0 < r)
    (hmax : IsMaxOn (reduced r 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 ≤ Ω₀) (hΩ : 0 ≤ Ω)
    (h : ∀ w, 0 ≤ w → netValue P r w ≤ netValue P r Ω) : Ω = Ω₀ := by
  have hle : IsMaxOn (reduced r 1 (tioliSurplus P)) (Set.Ici 0) Ω := by
    intro w (hw : 0 ≤ w)
    have h1 := netValue_le_reduced (P := P) (r := r) hΩ
    have h2 := h Ω₀ hΩ₀
    rw [netValue_eq_reduced (le_sat_of_isMaxOn (tioliSurplus_shape P) hr hmax)] at h2
    have h3 := hmax (Set.mem_Ici.mpr hw)
    change reduced r 1 (tioliSurplus P) w ≤ reduced r 1 (tioliSurplus P) Ω
    change reduced r 1 (tioliSurplus P) w ≤ reduced r 1 (tioliSurplus P) Ω₀ at h3
    linarith
  exact isMaxOn_reduced_unique (tioliSurplus_shape P) hr one_pos hΩ hΩ₀ hle hmax

/-- Nosal and Rocheteau (2011), (10.47) p. 276: under `DMPrefs.Smooth`, the solution `Ω > 0` of
the reduced problem with cost `r > 0` and matching probability `σ > 0` satisfies
`u'(q)/c'(q) = 1 + r/σ` at `q = c⁻¹(Ω)` (with `σ = 1`: `u'/c' = 1 + r`). -/
theorem ratio_eq_of_isMaxOn (hS : P.Smooth) {r σ Ω : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hΩ : 0 < Ω)
    (hmax : IsMaxOn (reduced r σ (tioliSurplus P)) (Set.Ici 0) Ω) :
    ratio P (P.cinv Ω) = 1 + r / σ := by
  have hlt := lt_sat_of_isMaxOn (tioliSurplus_shape P) (tioliSurplus_hasDerivWithinAt_sat hS) hr
    hmax
  have hD := hasDerivAt_tioliSurplus hS hΩ hlt
  have hfoc := (isMaxOn_reduced_iff_deriv (tioliSurplus_shape P).concaveOn_Ici hσ.le hΩ hD).mp
    hmax
  field_simp
  linarith

/-- Nosal and Rocheteau (2011), p. 275 (`d_b ≤ b`, buyers can hold more bonds than they spend):
in equilibrium holding bonds is not subsidised, `ω ≥ βφ` (else holding more bonds is always
better). -/
theorem IsCfEq.beta_mul_le (hβ0 : 0 < β) (he : IsCfEq P β κ M B φ ω t) : β * φ ≤ ω := by
  obtain ⟨hφ, -, -, -, ⟨hq, hdm0, hdb0, hdbb, hpay, hcf⟩, hopt⟩ := he
  have h1 := hopt ⟨t.q, t.dm, t.db, t.b + 1⟩ ⟨hq, hdm0, hdb0, by dsimp only; linarith, hpay, hcf⟩
  rw [obj_eq hφ.ne', obj_eq hφ.ne'] at h1
  dsimp only at h1
  set cb := (ω - β * φ) / β with hcb
  have hcbβ : cb * β = ω - β * φ := by rw [hcb]; field_simp
  have h2 : 0 ≤ cb := by linarith
  nlinarith [mul_nonneg h2 hβ0.le]

/-- Nosal and Rocheteau (2011), (10.45) at equality, p. 277: in equilibrium the seller's
participation constraint binds, `c(q) = φ(M + d_b)`. -/
theorem IsCfEq.pay_eq (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (he : IsCfEq P β κ M B φ ω t) :
    P.c t.q = φ * (M + t.db) := by
  obtain ⟨hφ, -, hdm, -, ⟨hq, hdm0, hdb0, hdbb, hpay, hcf⟩, hopt⟩ := he
  rw [← hdm]
  by_contra hne
  have hlt : P.c t.q < φ * (t.dm + t.db) := lt_of_le_of_ne hpay hne
  set ε := min t.dm ((φ * (t.dm + t.db) - P.c t.q) / φ) with hε
  have hε0 : 0 < ε := lt_min (hdm ▸ hM) (div_pos (sub_pos.mpr hlt) hφ)
  have hε1 : ε ≤ t.dm := min_le_left _ _
  have hε2 : ε * φ ≤ φ * (t.dm + t.db) - P.c t.q :=
    (le_div_iff₀ hφ).mp (min_le_right _ _)
  have hF : Feasible P κ φ ω ⟨t.q, t.dm - ε, t.db, t.b⟩ := by
    refine ⟨hq, by dsimp only; linarith, hdb0, hdbb, ?_, hcf⟩
    dsimp only
    nlinarith
  have h1 := hopt _ hF
  rw [obj_eq hφ.ne', obj_eq hφ.ne'] at h1
  dsimp only at h1
  nlinarith [mul_pos (mul_pos (rate_pos hβ0 hβ1) hφ) hε0, mul_pos hφ hε0]

/-- Nosal and Rocheteau (2011), p. 275 ("if `ω > βφ` ... buyers will choose to hold the exact
amount they spend in the DM; hence `d_b = b`"): in equilibrium, `βφ < ω` implies `d_b = B`. -/
theorem IsCfEq.db_eq_of_lt (hβ0 : 0 < β) (h : β * φ < ω) (he : IsCfEq P β κ M B φ ω t) :
    t.db = B := by
  obtain ⟨hφ, -, -, hb, ⟨hq, hdm0, hdb0, hdbb, hpay, hcf⟩, hopt⟩ := he
  rw [← hb]
  by_contra hne
  have hlt : t.db < t.b := lt_of_le_of_ne hdbb hne
  have h1 := hopt ⟨t.q, t.dm, t.db, t.db⟩ ⟨hq, hdm0, hdb0, le_rfl, hpay, hcf⟩
  rw [obj_eq hφ.ne', obj_eq hφ.ne'] at h1
  dsimp only at h1
  have hcb : 0 < (ω - β * φ) / β := div_pos (by linarith) hβ0
  nlinarith [mul_pos hcb (sub_pos.mpr hlt)]

/-- Nosal and Rocheteau (2011), (10.47) p. 276 (derivative-free): in equilibrium the liquid wealth
spent, `φ(M + d_b)`, maximises `u(c⁻¹(w)) − (1 + r)w` on `[0, ∞)`. -/
theorem IsCfEq.netValue_le (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M)
    (he : IsCfEq P β κ M B φ ω t) {w : ℝ} (hw : 0 ≤ w) :
    netValue P (rate β) w ≤ netValue P (rate β) (φ * (M + t.db)) := by
  have hpay' := he.pay_eq hβ0 hβ1 hM
  obtain ⟨hφ, -, hdm, -, ⟨hq, hdm0, hdb0, hdbb, hpay, hcf⟩, hopt⟩ := he
  have hr := rate_pos hβ0 hβ1
  have hloc : ∀ v, φ * t.db ≤ v →
      netValue P (rate β) v ≤ netValue P (rate β) (φ * (M + t.db)) := by
    intro v hv
    have hv0 : 0 ≤ v := (mul_nonneg hφ.le hdb0).trans hv
    have hsum : φ * ((v - φ * t.db) / φ + t.db) = v := by field_simp; ring
    have hF : Feasible P κ φ ω ⟨P.cinv v, (v - φ * t.db) / φ, t.db, t.b⟩ := by
      refine ⟨P.cinv_nonneg v, div_nonneg (sub_nonneg.mpr hv) hφ.le, hdb0, hdbb, ?_, hcf⟩
      dsimp only
      rw [hsum, P.c_cinv hv0]
    have h1 := hopt _ hF
    rw [obj_eq_of_pay (t := ⟨P.cinv v, (v - φ * t.db) / φ, t.db, t.b⟩) hφ.ne'
      (P.cinv_nonneg v) (by dsimp only; rw [hsum, P.c_cinv hv0]),
      obj_eq_of_pay hφ.ne' hq (by rw [hdm]; exact hpay')] at h1
    dsimp only at h1
    rw [hsum, hdm] at h1
    linarith
  have hΩy : φ * t.db < φ * (M + t.db) := by nlinarith
  have hΩ0 : 0 ≤ φ * (M + t.db) := by nlinarith
  have hlm : IsLocalMaxOn (netValue P (rate β)) (Set.Ici 0) (φ * (M + t.db)) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hΩy)] with v hv
    exact hloc v (le_of_lt hv)
  exact IsMaxOn.of_isLocalMaxOn_of_concaveOn (Set.mem_Ici.mpr hΩ0) hlm
    (netValue_concaveOn (by linarith)) (Set.mem_Ici.mpr hw)

/-- Nosal and Rocheteau (2011), (10.49)–(10.51) p. 276 (`λ ≥ 0`): in equilibrium, if
`βφ < ω` and `B > 0`, then `ω ≤ φ` (otherwise money would dominate bonds as means of payment). -/
theorem IsCfEq.le_of_lt (hβ0 : 0 < β) (hβ1 : β < 1) (hB : 0 < B) (h : β * φ < ω)
    (he : IsCfEq P β κ M B φ ω t) : ω ≤ φ := by
  have hdbB := he.db_eq_of_lt hβ0 h
  obtain ⟨hφ, hω, -, hb, ⟨hq, hdm0, hdb0, hdbb, hpay, hcf⟩, hopt⟩ := he
  have hκ : 0 ≤ κ := (mul_nonneg hω.le hdb0).trans hcf
  have hF : Feasible P κ φ ω ⟨t.q, t.dm + t.db, 0, 0⟩ := by
    refine ⟨hq, by dsimp only; linarith, le_rfl, le_rfl, ?_, ?_⟩
    · dsimp only; rw [add_zero]; exact hpay
    · dsimp only; rw [mul_zero]; exact hκ
  have h1 := hopt _ hF
  rw [obj_eq hφ.ne', obj_eq hφ.ne'] at h1
  dsimp only at h1
  rw [hb, hdbB] at h1
  set cb := (ω - β * φ) / β with hcb
  have hcbβ : cb * β = ω - β * φ := by rw [hcb]; field_simp
  have hrβ : rate β * β = 1 - β := by unfold rate; field_simp
  have h2 : cb * B ≤ rate β * φ * B := by nlinarith
  have h3 : cb ≤ rate β * φ := le_of_mul_le_mul_right h2 hB
  nlinarith [mul_le_mul_of_nonneg_right h3 hβ0.le]

/-- Nosal and Rocheteau (2011), (10.51) p. 276 (`λ > 0` iff `φ > ω`): in equilibrium, if bonds are
cheaper than money (`ω < φ`) the no-counterfeiting constraint binds, `ωd_b = κ`. -/
theorem IsCfEq.cf_binds (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (h : ω < φ)
    (he : IsCfEq P β κ M B φ ω t) : ω * t.db = κ := by
  obtain ⟨hφ, hω, hdm, -, ⟨hq, hdm0, hdb0, hdbb, hpay, hcf⟩, hopt⟩ := he
  by_contra hne
  have hlt : ω * t.db < κ := lt_of_le_of_ne hcf hne
  set ε := min t.dm ((κ - ω * t.db) / ω) with hε
  have hε0 : 0 < ε := lt_min (hdm ▸ hM) (div_pos (sub_pos.mpr hlt) hω)
  have hε1 : ε ≤ t.dm := min_le_left _ _
  have hε2 : ε * ω ≤ κ - ω * t.db := (le_div_iff₀ hω).mp (min_le_right _ _)
  have hF : Feasible P κ φ ω ⟨t.q, t.dm - ε, t.db + ε, t.b + ε⟩ := by
    refine ⟨hq, by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith, ?_, ?_⟩
    · dsimp only
      have : φ * (t.dm - ε + (t.db + ε)) = φ * (t.dm + t.db) := by ring
      rw [this]; exact hpay
    · dsimp only; nlinarith
  have h1 := hopt _ hF
  rw [obj_eq hφ.ne', obj_eq hφ.ne'] at h1
  dsimp only at h1
  set cb := (ω - β * φ) / β with hcb
  have hcbβ : cb * β = ω - β * φ := by rw [hcb]; field_simp
  have hrβ : rate β * β = 1 - β := by unfold rate; field_simp
  have h2 : cb < rate β * φ := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_right hc hβ0.le]
  nlinarith [mul_pos (sub_pos.mpr h2) hε0]

/-- Nosal and Rocheteau (2011), (10.47)–(10.59) pp. 276–279, the equilibrium characterisation
(necessity): with `β ∈ (0, 1)`, `M, B > 0` and `Ω₀ ≥ 0` solving the reduced problem with cost
`r`, every equilibrium has `q = c⁻¹(Ω₀)`, `φ(M + d_b) = Ω₀`, and one of: (case 1) `ω = φ`,
`d_b = B`, `φB ≤ κ`; (case 3) `βφ < ω < φ`, `d_b = B`, `ωB = κ`; (case 2) `ω = βφ`,
`ωd_b = κ`, `d_b ≤ B`. -/
theorem IsCfEq.cases (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 ≤ Ω₀)
    (he : IsCfEq P β κ M B φ ω t) :
    t.q = P.cinv Ω₀ ∧ φ * (M + t.db) = Ω₀ ∧
      ((ω = φ ∧ t.db = B ∧ φ * B ≤ κ) ∨ (β * φ < ω ∧ ω < φ ∧ t.db = B ∧ ω * B = κ) ∨
        (ω = β * φ ∧ ω * t.db = κ ∧ t.db ≤ B)) := by
  have hr := rate_pos hβ0 hβ1
  have hpay := he.pay_eq hβ0 hβ1 hM
  have hφ := he.1
  have hdb0 := he.2.2.2.2.1.2.2.1
  have hΩ : φ * (M + t.db) = Ω₀ :=
    eq_of_netValue_le hr hmax hΩ₀ (by nlinarith) fun w hw => he.netValue_le hβ0 hβ1 hM hw
  have hq : t.q = P.cinv Ω₀ := by rw [← hΩ, ← hpay, P.cinv_c he.2.2.2.2.1.1]
  refine ⟨hq, hΩ, ?_⟩
  rcases (he.beta_mul_le hβ0).lt_or_eq with hlt | heq
  · have hdbB := he.db_eq_of_lt hβ0 hlt
    rcases (he.le_of_lt hβ0 hβ1 hB hlt).lt_or_eq with hlt' | heq'
    · right; left
      exact ⟨hlt, hlt', hdbB, by rw [← hdbB]; exact he.cf_binds hβ0 hβ1 hM hlt'⟩
    · left
      refine ⟨heq', hdbB, ?_⟩
      have := he.2.2.2.2.1.2.2.2.2.2
      rw [heq', hdbB] at this
      exact this
  · right; right
    have hlt' : ω < φ := by rw [← heq]; nlinarith
    have hdbb := he.2.2.2.2.1.2.2.2.1
    rw [he.2.2.2.1] at hdbb
    exact ⟨heq.symm, he.cf_binds hβ0 hβ1 hM hlt', hdbb⟩

/-- Nosal and Rocheteau (2011), pp. 277–279, the equilibrium characterisation (sufficiency): with
`β ∈ (0, 1)`, `M ≥ 0` and `Ω₀ ≥ 0` solving the reduced problem with cost `r`, a plan with
`d_m = M`, `b = B`, `q = c⁻¹(Ω₀)`, `φ(M + d_b) = Ω₀`, `d_b ≥ 0` in one of the three cases is an
equilibrium. -/
theorem isCfEq_of_cases (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 ≤ M)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 ≤ Ω₀)
    (hφ : 0 < φ) (hω : 0 < ω) (hdm : t.dm = M) (hb : t.b = B) (hq : t.q = P.cinv Ω₀)
    (hpay : φ * (M + t.db) = Ω₀) (hdb : 0 ≤ t.db)
    (hc : (ω = φ ∧ t.db = B ∧ φ * B ≤ κ) ∨ (β * φ < ω ∧ ω < φ ∧ t.db = B ∧ ω * B = κ) ∨
        (ω = β * φ ∧ ω * t.db = κ ∧ t.db ≤ B)) :
    IsCfEq P β κ M B φ ω t := by
  have hr := rate_pos hβ0 hβ1
  have hpay' : P.c t.q = φ * (t.dm + t.db) := by rw [hq, P.c_cinv hΩ₀, hdm, hpay]
  have hdbb : t.db ≤ t.b := by
    rw [hb]
    rcases hc with h | h | h
    · exact h.2.1.le
    · exact h.2.2.1.le
    · exact h.2.2
  have hcf : ω * t.db ≤ κ := by
    rcases hc with h | h | h
    · rw [h.1, h.2.1]; exact h.2.2
    · rw [h.2.2.1]; exact h.2.2.2.le
    · exact h.2.1.le
  have hq0 : 0 ≤ t.q := by rw [hq]; exact P.cinv_nonneg _
  refine ⟨hφ, hω, hdm, hb, ⟨hq0, hdm ▸ hM, hdb, hdbb, hpay'.le, hcf⟩, fun t' hF' => ?_⟩
  have b1 := obj_le_bound (β := β) hφ hF'
  have b2 := netValue_le_of_isMaxOn hr hmax (w := φ * (t'.dm + t'.db))
    (by have := hF'.2.1; have := hF'.2.2.1; positivity)
  rw [obj_eq_of_pay hφ.ne' hq0 hpay', hdm, hpay, hb]
  obtain ⟨-, -, hdb0', hdbb', -, hcf'⟩ := hF'
  set cb := (ω - β * φ) / β with hcb
  have hcbβ : cb * β = ω - β * φ := by rw [hcb]; field_simp
  have hrβ : rate β * β = 1 - β := by unfold rate; field_simp
  rcases hc with ⟨hωφ, hdbB, -⟩ | ⟨hlt1, hlt2, hdbB, hωB⟩ | ⟨hωβ, hωdb, -⟩
  · have hcbr : cb = rate β * φ := by
      have : cb * β = rate β * φ * β := by rw [hcbβ, hωφ]; nlinarith
      exact mul_right_cancel₀ hβ0.ne' this
    rw [hdbB]
    nlinarith [mul_le_mul_of_nonneg_left hdbb' (mul_pos hr hφ).le]
  · have hcb0 : 0 ≤ cb := by nlinarith
    have hcbr : cb ≤ rate β * φ := by
      by_contra hc'
      push Not at hc'
      nlinarith [mul_lt_mul_of_pos_right hc' hβ0]
    have hdbB' : t'.db ≤ B := by
      by_contra hc'
      push Not at hc'
      nlinarith [mul_lt_mul_of_pos_left hc' hω]
    rw [hdbB]
    nlinarith [mul_le_mul_of_nonneg_left hdbb' hcb0,
      mul_le_mul_of_nonneg_left hdbB' (sub_nonneg.mpr hcbr)]
  · have hcb0 : cb = 0 := by
      have : cb * β = 0 := by rw [hcbβ, hωβ]; ring
      exact (mul_eq_zero.mp this).resolve_right hβ0.ne'
    have hdb' : t'.db ≤ t.db := by
      by_contra hc'
      push Not at hc'
      nlinarith [mul_lt_mul_of_pos_left hc' hω]
    rw [hcb0]
    nlinarith [mul_le_mul_of_nonneg_left hdb' (mul_pos hr hφ).le]

/-- Nosal and Rocheteau (2011), p. 276 (`d_b = 0` never happens for `κ > 0`): with `κ > 0`,
`B > 0`, every equilibrium has `d_b > 0`, so the printed claim "`d_b = 0` only if `ω = φ`" is
vacuous there. -/
theorem IsCfEq.db_pos (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B) (hκ : 0 < κ)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 ≤ Ω₀)
    (he : IsCfEq P β κ M B φ ω t) : 0 < t.db := by
  obtain ⟨-, -, hc⟩ := he.cases hβ0 hβ1 hM hB hmax hΩ₀
  rcases hc with h | h | h
  · rw [h.2.1]; exact hB
  · rw [h.2.2.1]; exact hB
  · by_contra h0
    have : t.db = 0 := le_antisymm (not_lt.mp h0) he.2.2.2.2.1.2.2.1
    rw [this, mul_zero] at h
    linarith [h.2.1]

/-- Nosal and Rocheteau (2011), (10.54) p. 277, regime 1 (the no-counterfeiting constraint does not
bind): if `(B/(M + B))c(q) ≤ κ`, the unique equilibrium is `ω = φ = c(q)/(M + B)`, `d_b = B`. -/
theorem isCfEq_iff_regime1 (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 < Ω₀)
    (hs : B / (M + B) * Ω₀ ≤ κ) :
    IsCfEq P β κ M B φ ω t ↔ t = ⟨P.cinv Ω₀, M, B, B⟩ ∧ φ = Ω₀ / (M + B) ∧ ω = φ := by
  have hMB : 0 < M + B := by linarith
  have hs' : B * Ω₀ ≤ κ * (M + B) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hMB] at hs; exact hs
  constructor
  · intro he
    have hφ := he.1
    have hω := he.2.1
    obtain ⟨hq, hpay, hc⟩ := he.cases hβ0 hβ1 hM hB hmax hΩ₀.le
    rcases hc with ⟨hωφ, hdbB, -⟩ | ⟨-, hlt2, hdbB, hωB⟩ | ⟨hωβ, hωdb, hdbB⟩
    · refine ⟨?_, ?_, hωφ⟩
      · obtain ⟨q, dm, db, b⟩ := t
        simp only [Plan.mk.injEq]
        exact ⟨hq, he.2.2.1, hdbB, he.2.2.2.1⟩
      · rw [eq_div_iff hMB.ne', ← hpay, hdbB]
    · exfalso
      rw [hdbB] at hpay
      have : κ * (M + B) < B * Ω₀ := by rw [← hpay, ← hωB]; nlinarith [mul_pos hB hMB]
      linarith
    · exfalso
      have hdb0 := he.2.2.2.2.1.2.2.1
      have key : B * Ω₀ - κ * (M + B) = φ * (M * (B - β * t.db) + (1 - β) * B * t.db) := by
        rw [← hpay, ← hωdb, hωβ]; ring
      have h1 : 0 < M * (B - β * t.db) := mul_pos hM (by nlinarith)
      have h2 : 0 ≤ (1 - β) * B * t.db := by
        have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - β) hB.le) hdb0; exact this
      have : 0 < φ * (M * (B - β * t.db) + (1 - β) * B * t.db) := mul_pos hφ (by linarith)
      linarith
  · rintro ⟨rfl, hφe, hωφ⟩
    have hφ : 0 < φ := by rw [hφe]; exact div_pos hΩ₀ hMB
    have hpay : φ * (M + B) = Ω₀ := by rw [hφe]; field_simp
    refine isCfEq_of_cases hβ0 hβ1 hM.le hmax hΩ₀.le hφ (hωφ ▸ hφ) rfl rfl rfl hpay hB.le
      (Or.inl ⟨hωφ, rfl, ?_⟩)
    have : φ * B * (M + B) ≤ κ * (M + B) := by nlinarith
    exact le_of_mul_le_mul_right this hMB

/-- Nosal and Rocheteau (2011), (10.55)–(10.56) pp. 277–278, regime 2 (only the no-counterfeiting
constraint binds): if `κ ≥ 0` and `κ/β ≤ (B/(M + B))c(q)`, the unique equilibrium is
`φ = (c(q) − κ/β)/M`, `ω = βφ` (`r_b = r`), `d_b = κ/ω`. -/
theorem isCfEq_iff_regime2 (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 < Ω₀)
    (hκ : 0 ≤ κ) (hs : κ / β ≤ B / (M + B) * Ω₀) :
    IsCfEq P β κ M B φ ω t ↔
      t = ⟨P.cinv Ω₀, M, κ / ω, B⟩ ∧ φ = (Ω₀ - κ / β) / M ∧ ω = β * φ := by
  have hMB : 0 < M + B := by linarith
  have hs' : κ * (M + B) ≤ B * Ω₀ * β := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hβ0 hMB] at hs; exact hs
  constructor
  · intro he
    have hφ := he.1
    have hω := he.2.1
    obtain ⟨hq, hpay, hc⟩ := he.cases hβ0 hβ1 hM hB hmax hΩ₀.le
    rcases hc with ⟨hωφ, hdbB, hφB⟩ | ⟨hlt1, -, hdbB, hωB⟩ | ⟨hωβ, hωdb, hdbB⟩
    · exfalso
      rw [hdbB] at hpay
      rw [← hpay] at hs'
      nlinarith [mul_pos (mul_pos hφ hB) hMB, mul_le_mul_of_nonneg_right hφB hMB.le]
    · exfalso
      rw [hdbB] at hpay
      rw [← hpay, ← hωB] at hs'
      nlinarith [mul_lt_mul_of_pos_right hlt1 (mul_pos hB hMB)]
    · have hdb : t.db = κ / ω := by rw [eq_div_iff hω.ne', mul_comm]; exact hωdb
      refine ⟨?_, ?_, hωβ⟩
      · obtain ⟨q, dm, db, b⟩ := t
        simp only [Plan.mk.injEq]
        exact ⟨hq, he.2.2.1, hdb, he.2.2.2.1⟩
      · rw [eq_div_iff hM.ne']
        have : φ * t.db = κ / β := by
          rw [eq_div_iff hβ0.ne', ← hωdb, hωβ]; ring
        linarith
  · rintro ⟨rfl, hφe, hωβ⟩
    have hlt : κ / β < Ω₀ := by
      have h1 : κ * (M + B) < Ω₀ * β * (M + B) := by nlinarith [mul_pos (mul_pos hΩ₀ hβ0) hM]
      rw [div_lt_iff₀ hβ0]
      exact lt_of_mul_lt_mul_right h1 hMB.le
    have hφ : 0 < φ := by rw [hφe]; exact div_pos (by linarith) hM
    have hω : 0 < ω := by rw [hωβ]; positivity
    have hφκ : φ * (κ / ω) = κ / β := by rw [hωβ]; field_simp
    have hpay : φ * (M + κ / ω) = Ω₀ := by
      rw [mul_add, hφκ, hφe]; field_simp; ring
    refine isCfEq_of_cases hβ0 hβ1 hM.le hmax hΩ₀.le hφ hω rfl rfl rfl hpay
      (div_nonneg hκ hω.le) (Or.inr (Or.inr ⟨hωβ, by field_simp, ?_⟩))
    dsimp only
    rw [div_le_iff₀ hω, hωβ, hφe]
    have e : B * (β * ((Ω₀ - κ / β) / M)) = (B * Ω₀ * β - κ * B) / M := by field_simp
    rw [e, le_div_iff₀ hM]
    linarith

/-- Nosal and Rocheteau (2011), (10.57)–(10.59) p. 279, regime 3 (both constraints bind): if
`κ/c(q) < B/(M + B) < κ/(βc(q))`, the unique equilibrium is `φ = c(q)/(M + B)` (10.58),
`ω = κ/B`, `d_b = B`. -/
theorem isCfEq_iff_regime3 (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 < Ω₀)
    (hs1 : κ < B / (M + B) * Ω₀) (hs2 : B / (M + B) * Ω₀ < κ / β) :
    IsCfEq P β κ M B φ ω t ↔ t = ⟨P.cinv Ω₀, M, B, B⟩ ∧ φ = Ω₀ / (M + B) ∧ ω = κ / B := by
  have hMB : 0 < M + B := by linarith
  have hs1' : κ * (M + B) < B * Ω₀ := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hMB] at hs1; exact hs1
  have hs2' : B * Ω₀ * β < κ * (M + B) := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hMB hβ0] at hs2; exact hs2
  constructor
  · intro he
    have hφ := he.1
    have hω := he.2.1
    obtain ⟨hq, hpay, hc⟩ := he.cases hβ0 hβ1 hM hB hmax hΩ₀.le
    rcases hc with ⟨hωφ, hdbB, hφB⟩ | ⟨-, -, hdbB, hωB⟩ | ⟨hωβ, hωdb, hdbB⟩
    · exfalso
      rw [hdbB] at hpay
      rw [← hpay] at hs1'
      nlinarith [mul_le_mul_of_nonneg_right hφB hMB.le]
    · refine ⟨?_, ?_, ?_⟩
      · obtain ⟨q, dm, db, b⟩ := t
        simp only [Plan.mk.injEq]
        exact ⟨hq, he.2.2.1, hdbB, he.2.2.2.1⟩
      · rw [eq_div_iff hMB.ne', ← hpay, hdbB]
      · rw [eq_div_iff hB.ne', hωB]
    · exfalso
      have hdb0 := he.2.2.2.2.1.2.2.1
      have key : B * Ω₀ * β - κ * (M + B) = β * φ * M * (B - t.db) := by
        rw [← hpay, ← hωdb, hωβ]; ring
      have : 0 ≤ β * φ * M * (B - t.db) :=
        mul_nonneg (mul_nonneg (mul_nonneg hβ0.le hφ.le) hM.le) (sub_nonneg.mpr hdbB)
      linarith
  · rintro ⟨rfl, hφe, hωe⟩
    have hφ : 0 < φ := by rw [hφe]; exact div_pos hΩ₀ hMB
    have hκ : 0 < κ := by
      by_contra h
      push Not at h
      nlinarith [mul_pos (mul_pos hB hΩ₀) hβ0]
    have hω : 0 < ω := by rw [hωe]; exact div_pos hκ hB
    have hpay : φ * (M + B) = Ω₀ := by rw [hφe]; field_simp
    refine isCfEq_of_cases hβ0 hβ1 hM.le hmax hΩ₀.le hφ hω rfl rfl rfl hpay hB.le
      (Or.inr (Or.inl ⟨?_, ?_, rfl, by rw [hωe]; field_simp⟩))
    · rw [hωe, hφe, lt_div_iff₀ hB]
      rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ hMB]
      linarith
    · rw [hωe, hφe, div_lt_div_iff₀ hB hMB]
      linarith

/-- Nosal and Rocheteau (2011), (10.57) p. 279: in regime 3 the relative price of bonds is
`ω/φ = (κ/c(q))(M + B)/B`. -/
theorem relPrice_regime3 {Ω₀ M B κ : ℝ} (hΩ₀ : 0 < Ω₀) (hMB : 0 < M + B) :
    (κ / B) / (Ω₀ / (M + B)) = κ / Ω₀ * ((M + B) / B) := by
  field_simp

/-- Nosal and Rocheteau (2011), pp. 277–279: for every `DMPrefs`, `β ∈ (0, 1)`, `κ > 0` and
`M, B > 0`, the equilibrium `(φ, ω, (q, d_m, d_b, b))` exists and is unique. -/
theorem existsUnique_isCfEq (P : DMPrefs) {β κ M B : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hκ : 0 < κ) (hM : 0 < M) (hB : 0 < B) :
    ∃! x : ℝ × ℝ × Plan, IsCfEq P β κ M B x.1 x.2.1 x.2.2 := by
  have hr := rate_pos hβ0 hβ1
  set Ω₀ := zD (tS P) 1 (rate β) with hΩdef
  have hspec := zD_spec (σ := 1) (tS_demandShape (P := P)) hr
  have hΩ₀ : 0 < Ω₀ := pos_of_isMaxOn (tS_demandShape (P := P)) one_pos hspec.2 hspec.1
  have hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀ :=
    zD_isMaxOn_reduced hr
  by_cases h1 : B / (M + B) * Ω₀ ≤ κ
  · have hiff := fun φ ω t => isCfEq_iff_regime1 (P := P) (φ := φ) (ω := ω) (t := t) hβ0 hβ1
      hM hB hmax hΩ₀ h1
    refine ⟨(Ω₀ / (M + B), Ω₀ / (M + B), ⟨P.cinv Ω₀, M, B, B⟩), (hiff _ _ _).mpr
      ⟨rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨φ, ω, t⟩ hx
    obtain ⟨ht, hφ, hω⟩ := (hiff φ ω t).mp hx
    simp only [Prod.mk.injEq]
    exact ⟨hφ, hω.trans hφ, ht⟩
  · by_cases h2 : κ / β ≤ B / (M + B) * Ω₀
    · have hiff := fun φ ω t => isCfEq_iff_regime2 (P := P) (φ := φ) (ω := ω) (t := t) hβ0 hβ1
        hM hB hmax hΩ₀ hκ.le h2
      refine ⟨((Ω₀ - κ / β) / M, β * ((Ω₀ - κ / β) / M),
        ⟨P.cinv Ω₀, M, κ / (β * ((Ω₀ - κ / β) / M)), B⟩), (hiff _ _ _).mpr ⟨rfl, rfl, rfl⟩, ?_⟩
      rintro ⟨φ, ω, t⟩ hx
      obtain ⟨ht, hφ, hω⟩ := (hiff φ ω t).mp hx
      simp only [Prod.mk.injEq]
      refine ⟨hφ, by rw [hω, hφ], ?_⟩
      rw [ht, hω, hφ]
    · push Not at h1 h2
      have hiff := fun φ ω t => isCfEq_iff_regime3 (P := P) (φ := φ) (ω := ω) (t := t) hβ0 hβ1
        hM hB hmax hΩ₀ h1 h2
      refine ⟨(Ω₀ / (M + B), κ / B, ⟨P.cinv Ω₀, M, B, B⟩), (hiff _ _ _).mpr ⟨rfl, rfl, rfl⟩, ?_⟩
      rintro ⟨φ, ω, t⟩ hx
      obtain ⟨ht, hφ, hω⟩ := (hiff φ ω t).mp hx
      simp only [Prod.mk.injEq]
      exact ⟨hφ, hω, ht⟩

/-- Nosal and Rocheteau (2011), (10.49) p. 276: `λ + μ = r`. -/
theorem lam_add_mu {β φ ω : ℝ} (hβ : 0 < β) : lam β φ ω + mu β φ ω = rate β := by
  unfold lam mu rate
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (10.47)–(10.51) p. 276, the Kuhn–Tucker conditions in
equilibrium: under `DMPrefs.Smooth`, `u'(q)/c'(q) = 1 + r` (10.47), `λ + μ = r` (10.49), the
first-order condition (10.48) holds at equality, `λ, μ ≥ 0`, and complementary slackness
`λ(κ − ωd_b) = 0`, `μ(B − d_b) = 0`. -/
theorem IsCfEq.kkt (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 < Ω₀)
    (he : IsCfEq P β κ M B φ ω t) :
    ratio P t.q = 1 + rate β ∧ lam β φ ω + mu β φ ω = rate β ∧
      ratio P t.q - 1 - lam β φ ω - mu β φ ω = 0 ∧ 0 ≤ lam β φ ω ∧ 0 ≤ mu β φ ω ∧
      lam β φ ω * (κ - ω * t.db) = 0 ∧ mu β φ ω * (B - t.db) = 0 := by
  have hr := rate_pos hβ0 hβ1
  have hφ := he.1
  obtain ⟨hq, -, hc⟩ := he.cases hβ0 hβ1 hM hB hmax hΩ₀.le
  have hrat : ratio P t.q = 1 + rate β := by
    rw [hq, ratio_eq_of_isMaxOn hS hr one_pos hΩ₀ hmax, div_one]
  have hsum := lam_add_mu (φ := φ) (ω := ω) hβ0
  have hlam0 : 0 ≤ lam β φ ω ↔ ω ≤ φ := by
    rw [lam, div_nonneg_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · rwa [sub_nonneg, div_le_one hφ] at h
      · linarith
    · intro h; left; exact ⟨by rwa [sub_nonneg, div_le_one hφ], hβ0.le⟩
  have hmu0 : 0 ≤ mu β φ ω ↔ β * φ ≤ ω := by
    rw [mu, div_nonneg_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · rwa [sub_nonneg, le_div_iff₀ hφ] at h
      · linarith
    · intro h; left; exact ⟨by rwa [sub_nonneg, le_div_iff₀ hφ], hβ0.le⟩
  refine ⟨hrat, hsum, by rw [hrat]; linarith, ?_⟩
  rcases hc with ⟨hωφ, hdbB, -⟩ | ⟨hlt1, hlt2, hdbB, hωB⟩ | ⟨hωβ, hωdb, -⟩
  · have hl : lam β φ ω = 0 := by rw [lam, hωφ, div_self hφ.ne', sub_self, zero_div]
    refine ⟨hl.ge, hmu0.mpr (by rw [hωφ]; nlinarith), by rw [hl, zero_mul], ?_⟩
    rw [hdbB, sub_self, mul_zero]
  · refine ⟨hlam0.mpr hlt2.le, hmu0.mpr hlt1.le, ?_, ?_⟩
    · rw [hdbB, hωB, sub_self, mul_zero]
    · rw [hdbB, sub_self, mul_zero]
  · have hm : mu β φ ω = 0 := by
      rw [mu, hωβ, mul_div_assoc, div_self hφ.ne', mul_one, sub_self, zero_div]
    refine ⟨hlam0.mpr (by rw [hωβ]; nlinarith), hm.ge, ?_, by rw [hm, zero_mul]⟩
    rw [hωdb, sub_self, mul_zero]

/-- Nosal and Rocheteau (2011), p. 276 ("`λ = μ = 0` cannot occur in equilibrium"): `λ + μ = r > 0`.
-/
theorem not_lam_mu_zero {β φ ω : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ (lam β φ ω = 0 ∧ mu β φ ω = 0) := by
  rintro ⟨h1, h2⟩
  have := lam_add_mu (φ := φ) (ω := ω) hβ0
  rw [h1, h2, add_zero] at this
  exact absurd this (rate_pos hβ0 hβ1).ne

/-- Nosal and Rocheteau (2011), Figure 10.5 p. 278: for `β ∈ (0, 1)`, `κ > 0` and `Ω > 0`,
`relPrice β κ Ω s = max β (κ/(Ω max(s, κ/Ω)))`. -/
theorem relPrice_eq_max {β κ Ω : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ) (hΩ : 0 < Ω)
    (s : ℝ) : relPrice β κ Ω s = max β (κ / (Ω * max s (κ / Ω))) := by
  unfold relPrice
  split_ifs with h1 h2
  · have hs : s ≤ κ / Ω := by rw [le_div_iff₀ hΩ]; exact h1
    rw [max_eq_right hs, mul_div_cancel₀ _ hΩ.ne', div_self hκ.ne', max_eq_right hβ1.le]
  · have hs : κ / Ω ≤ s := by
      rw [div_le_iff₀ hΩ]; push Not at h1; exact h1.le
    rw [max_eq_left hs]
    have hpos : 0 < Ω * s := by push Not at h1; nlinarith
    refine (max_eq_right ?_).symm
    rw [le_div_iff₀ hpos]
    rw [lt_div_iff₀ hβ0] at h2
    nlinarith
  · have hs : κ / Ω ≤ s := by
      rw [div_le_iff₀ hΩ]; push Not at h1; exact h1.le
    rw [max_eq_left hs]
    have hpos : 0 < Ω * s := by push Not at h1; nlinarith
    refine (max_eq_left ?_).symm
    rw [div_le_iff₀ hpos]
    push Not at h2
    rw [div_le_iff₀ hβ0] at h2
    nlinarith

/-- Nosal and Rocheteau (2011), Figure 10.5 p. 278: the price of bonds is a continuous function of
the relative supply of bonds. -/
theorem relPrice_continuous {β κ Ω : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ) (hΩ : 0 < Ω) :
    Continuous (relPrice β κ Ω) := by
  have he : relPrice β κ Ω = fun s => max β (κ / (Ω * max s (κ / Ω))) :=
    funext (relPrice_eq_max hβ0 hβ1 hκ hΩ)
  rw [he]
  refine continuous_const.max (continuous_const.div
    (continuous_const.mul (continuous_id.max continuous_const)) fun s => ?_)
  have : κ / Ω ≤ max s (κ / Ω) := le_max_right _ _
  have : 0 < κ / Ω := div_pos hκ hΩ
  positivity

/-- Nosal and Rocheteau (2011), Figure 10.5 p. 278 and p. 279 ("As the relative supply of bonds
increases, the relative price of newly issued bonds decreases"): `relPrice` is antitone. -/
theorem relPrice_antitone {β κ Ω : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ) (hΩ : 0 < Ω) :
    Antitone (relPrice β κ Ω) := by
  intro s₁ s₂ hs
  rw [relPrice_eq_max hβ0 hβ1 hκ hΩ, relPrice_eq_max hβ0 hβ1 hκ hΩ]
  refine max_le_max le_rfl ?_
  have h1 : 0 < Ω * max s₁ (κ / Ω) :=
    mul_pos hΩ ((div_pos hκ hΩ).trans_le (le_max_right _ _))
  exact div_le_div_of_nonneg_left hκ.le h1
    (mul_le_mul_of_nonneg_left (max_le_max hs le_rfl) hΩ.le)

/-- Nosal and Rocheteau (2011), (10.57) p. 279 and Figure 10.5: on `[κ/Ω, κ/(βΩ)]` the relative
price `κ/(Ωs)` is strictly decreasing. -/
theorem relPrice_strictAntiOn {β κ Ω : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ)
    (hΩ : 0 < Ω) : StrictAntiOn (relPrice β κ Ω) (Set.Icc (κ / Ω) (κ / (β * Ω))) := by
  have hval : ∀ s ∈ Set.Icc (κ / Ω) (κ / (β * Ω)), relPrice β κ Ω s = κ / (Ω * s) := by
    intro s hs
    rw [relPrice_eq_max hβ0 hβ1 hκ hΩ, max_eq_left hs.1]
    have hpos : 0 < Ω * s := mul_pos hΩ ((div_pos hκ hΩ).trans_le hs.1)
    refine max_eq_right ?_
    rw [le_div_iff₀ hpos]
    have := hs.2
    rw [le_div_iff₀ (mul_pos hβ0 hΩ)] at this
    nlinarith
  intro s₁ h₁ s₂ h₂ hlt
  rw [hval s₁ h₁, hval s₂ h₂]
  have hp : 0 < Ω * s₁ := mul_pos hΩ ((div_pos hκ hΩ).trans_le h₁.1)
  exact div_lt_div_of_pos_left hκ hp (mul_lt_mul_of_pos_left hlt hΩ)

/-- Nosal and Rocheteau (2011), Figure 10.5 p. 278: for `β < 1` and `κ ≥ 0`, the relative price
is below one iff `κ < sΩ`. -/
theorem relPrice_lt_one_iff {β κ Ω s : ℝ} (hβ1 : β < 1) (hκ : 0 ≤ κ) :
    relPrice β κ Ω s < 1 ↔ κ < s * Ω := by
  unfold relPrice
  split_ifs with h1 h2
  · exact ⟨fun h => absurd h (lt_irrefl 1), fun h => absurd h1 (not_le.mpr h)⟩
  · push Not at h1
    refine ⟨fun _ => h1, fun _ => ?_⟩
    have hpos : 0 < Ω * s := by nlinarith
    rw [div_lt_one hpos]; linarith
  · push Not at h1
    exact ⟨fun _ => h1, fun _ => hβ1⟩

/-- Nosal and Rocheteau (2011), Figure 10.5 p. 278 and pp. 277–279: in every equilibrium the
relative price of bonds is `ω/φ = relPrice β κ c(q) (B/(M + B))`. -/
theorem IsCfEq.relPrice_eq (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 ≤ Ω₀)
    (he : IsCfEq P β κ M B φ ω t) : ω / φ = relPrice β κ Ω₀ (B / (M + B)) := by
  have hφ := he.1
  have hω := he.2.1
  have hMB : 0 < M + B := by linarith
  obtain ⟨-, hpay, hc⟩ := he.cases hβ0 hβ1 hM hB hmax hΩ₀
  unfold relPrice
  rcases hc with ⟨hωφ, hdbB, hφB⟩ | ⟨hlt1, hlt2, hdbB, hωB⟩ | ⟨hωβ, hωdb, hdbB⟩
  · rw [hdbB] at hpay
    have hs : B / (M + B) * Ω₀ = φ * B := by rw [← hpay]; field_simp
    rw [hs, hωφ, div_self hφ.ne']
    simp only [hφB, ↓reduceIte]
  · rw [hdbB] at hpay
    have hs : B / (M + B) * Ω₀ = φ * B := by rw [← hpay]; field_simp
    have h1 : ¬ φ * B ≤ κ := by rw [← hωB]; push Not; nlinarith
    have h2 : φ * B < κ / β := by rw [lt_div_iff₀ hβ0, ← hωB]; nlinarith
    rw [hs]
    simp only [h1, h2, ↓reduceIte]
    rw [← hωB]
    have : Ω₀ * (B / (M + B)) = φ * B := by rw [mul_comm]; exact hs
    rw [this]
    field_simp
  · have hdb0 := he.2.2.2.2.1.2.2.1
    have hκ : 0 ≤ κ := by rw [← hωdb]; positivity
    have key : B * Ω₀ * β - κ * (M + B) = β * φ * M * (B - t.db) := by
      rw [← hpay, ← hωdb, hωβ]; ring
    have hge : κ / β ≤ B / (M + B) * Ω₀ := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hβ0 hMB]
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hβ0.le hφ.le) hM.le) (sub_nonneg.mpr hdbB)]
    have h1 : ¬ B / (M + B) * Ω₀ ≤ κ := by
      intro h
      have hpos : 0 < B / (M + B) * Ω₀ := by
        rw [← hpay]; have := div_pos hB hMB; positivity
      have : κ / β ≤ κ := hge.trans h
      rw [div_le_iff₀ hβ0] at this
      nlinarith
    simp only [h1, not_lt.mpr hge, ↓reduceIte]
    rw [hωβ, mul_div_assoc, div_self hφ.ne', mul_one]

/-- Nosal and Rocheteau (2011), p. 279 ("bonds will pay interest provided ... `B/(M + B) >
κ/c(q)`"): in equilibrium `r_b > 0` iff `κ < (B/(M + B))c(q)`. -/
theorem IsCfEq.bondRate_pos_iff (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 < Ω₀)
    (he : IsCfEq P β κ M B φ ω t) : 0 < bondRate φ ω ↔ κ < B / (M + B) * Ω₀ := by
  have hφ := he.1
  have hω := he.2.1
  have hκ : 0 ≤ κ := (mul_nonneg hω.le he.2.2.2.2.1.2.2.1).trans he.2.2.2.2.1.2.2.2.2.2
  rw [Bonds.bondRate_pos_iff hω, ← relPrice_lt_one_iff hβ1 hκ,
    ← he.relPrice_eq hβ0 hβ1 hM hB hmax hΩ₀.le, div_lt_one hφ]

/-- Nosal and Rocheteau (2011), p. 277 ("the interest rate paid by bonds is `r_b = r`"): if
`ω = βφ`, then `r_b = r`. -/
theorem bondRate_eq_rate (hβ0 : 0 < β) (hφ : 0 < φ) (h : ω = β * φ) :
    bondRate φ ω = rate β := by
  rw [bondRate, rate, h]
  field_simp

/-- Nosal and Rocheteau (2011), (10.55) p. 277 and p. 278 ("The value of money decreases with the
cost of producing counterfeits"): for equilibria in regime 2 at `κ₁ < κ₂`, `φ₂ < φ₁`. -/
theorem IsCfEq.phi_lt_of_kappa_lt {κ₁ κ₂ φ₁ φ₂ ω₁ ω₂ : ℝ} {t₁ t₂ : Plan} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 < Ω₀)
    (hκ₁ : 0 ≤ κ₁) (hs₂ : κ₂ / β ≤ B / (M + B) * Ω₀) (hκ : κ₁ < κ₂)
    (he₁ : IsCfEq P β κ₁ M B φ₁ ω₁ t₁) (he₂ : IsCfEq P β κ₂ M B φ₂ ω₂ t₂) : φ₂ < φ₁ := by
  have hs₁ : κ₁ / β ≤ B / (M + B) * Ω₀ :=
    le_trans (div_le_div_of_nonneg_right hκ.le hβ0.le) hs₂
  have e₁ := ((isCfEq_iff_regime2 hβ0 hβ1 hM hB hmax hΩ₀ hκ₁ hs₁).mp he₁).2.1
  have e₂ := ((isCfEq_iff_regime2 hβ0 hβ1 hM hB hmax hΩ₀ (hκ₁.trans hκ.le) hs₂).mp he₂).2.1
  rw [e₁, e₂]
  exact div_lt_div_of_pos_right (by linarith [div_lt_div_of_pos_right hκ hβ0]) hM

/-- Nosal and Rocheteau (2011), p. 278 ("If counterfeited bonds can be produced at no cost,
`κ = 0`, ... the value of money is the one that prevails in a pure monetary economy"): at
`κ = 0` the equilibrium has `φ = c(q)/M`, `ω = βφ`, and no bonds are spent. -/
theorem IsCfEq.phi_kappa_zero (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 < Ω₀)
    (he : IsCfEq P β 0 M B φ ω t) : φ = Ω₀ / M ∧ ω = β * φ ∧ t.db = 0 := by
  have hs : 0 / β ≤ B / (M + B) * Ω₀ := by
    rw [zero_div]; have := div_pos hB (by linarith : 0 < M + B); positivity
  obtain ⟨ht, hφ, hω⟩ := (isCfEq_iff_regime2 hβ0 hβ1 hM hB hmax hΩ₀ le_rfl hs).mp he
  refine ⟨by rw [hφ, zero_div, sub_zero], hω, by rw [ht, zero_div]⟩

/-- Nosal and Rocheteau (2011), p. 276, correction: the printed claim "`d_b = 0` only if `ω = φ`"
is false at `κ = 0` (allowed on p. 278): with `u = 2√q`, `c = q`, `β = 1/2`, `M = B = 1`, the
equilibrium has `d_b = 0` and `ω = 1/8 ≠ 1/4 = φ`. -/
theorem printed_db_zero_false :
    ∃ (φ ω : ℝ) (t : Plan), IsCfEq sqrtLinear (1 / 2) 0 1 1 φ ω t ∧ t.db = 0 ∧ ω ≠ φ := by
  refine ⟨1 / 4, 1 / 8, ⟨sqrtLinear.cinv (1 / 4), 1, 0, 1⟩, ?_, rfl, by norm_num⟩
  refine (isCfEq_iff_regime2 (by norm_num) (by norm_num) one_pos one_pos sqrt_isMaxOn_rate
    (by norm_num) le_rfl (by norm_num)).mpr ⟨?_, by norm_num, by norm_num⟩
  simp only [zero_div]

/-- Nosal and Rocheteau (2011), (10.54) p. 277, non-vacuity of regime 1: with `u = 2√q`, `c = q`,
`β = 1/2` (`c(q) = 1/4`), `M = B = 1` and `κ = 1/4`, `φ = ω = 1/8`, `d_b = 1`. -/
theorem regime1_instance :
    IsCfEq sqrtLinear (1 / 2) (1 / 4) 1 1 (1 / 8) (1 / 8) ⟨sqrtLinear.cinv (1 / 4), 1, 1, 1⟩ :=
  (isCfEq_iff_regime1 (by norm_num) (by norm_num) one_pos one_pos sqrt_isMaxOn_rate
    (by norm_num) (by norm_num)).mpr ⟨rfl, by norm_num, rfl⟩

/-- Nosal and Rocheteau (2011), (10.55)–(10.56) pp. 277–278, non-vacuity of regime 2: with
`u = 2√q`, `c = q`, `β = 1/2`, `M = B = 1` and `κ = 1/32`, `φ = 3/16`, `ω = 3/32`,
`d_b = 1/3`. -/
theorem regime2_instance :
    IsCfEq sqrtLinear (1 / 2) (1 / 32) 1 1 (3 / 16) (3 / 32)
      ⟨sqrtLinear.cinv (1 / 4), 1, 1 / 3, 1⟩ :=
  (isCfEq_iff_regime2 (by norm_num) (by norm_num) one_pos one_pos sqrt_isMaxOn_rate
    (by norm_num) (by norm_num) (by norm_num)).mpr ⟨by norm_num, by norm_num, by norm_num⟩

/-- Nosal and Rocheteau (2011), (10.57)–(10.59) p. 279, non-vacuity of regime 3: with `u = 2√q`,
`c = q`, `β = 1/2`, `M = B = 1` and `κ = 1/10`, `φ = 1/8`, `ω = 1/10` (`ω/φ = 4/5`),
`d_b = 1`. -/
theorem regime3_instance :
    IsCfEq sqrtLinear (1 / 2) (1 / 10) 1 1 (1 / 8) (1 / 10)
      ⟨sqrtLinear.cinv (1 / 4), 1, 1, 1⟩ :=
  (isCfEq_iff_regime3 (by norm_num) (by norm_num) one_pos one_pos sqrt_isMaxOn_rate
    (by norm_num) (by norm_num) (by norm_num)).mpr ⟨rfl, by norm_num, by norm_num⟩

end NosalRocheteau.CompetingMedia.CounterfeitBonds

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Pairwise trade and rate-of-return dominance

Nosal and Rocheteau (2011), Chapter 10, Section 10.5 "Pairwise Trade and Rate-of-Return
Dominance", pp. 280–282, eqs. (10.60)–(10.71).

Money and bonds are equally divisible and recognizable, and bonds can be spent without
restriction; a two-step trading mechanism makes them differ in liquidity.

* **Step 1** (10.60)–(10.62): the buyer's surplus `U^b(m, b)` is the value of a
  take-it-or-leave-it offer in which at most a fraction `g` of bonds can be spent (`values1`,
  `Ub`). It is attained and equals the closed form (10.63)
  `U^b = S(φ(m + gb))` (`isGreatest_values1`, `Ub_eq`, `Ub_eq_piecewise`); the offer of step 1 is
  unique (`step1_unique`).
* **Step 2** (10.64)–(10.66): the terms of trade maximise the seller's surplus subject to the
  buyer getting `U^b`, with unrestricted use of bonds (`IsStep2Opt`). If
  `φ(m + b) ≥ u(q*) − U^b`, the solutions are exactly `q = q*`, `φ(d_m + d_b) = u(q*) − U^b`
  (10.67)–(10.68) (`isStep2Opt_iff_case1`), and the composition is not unique when the inequality
  is strict (`step2_composition_not_unique`); otherwise the unique solution is `u(q) = φ(m + b) +
  U^b`, `(d_m, d_b) = (m, b)` (10.69)–(10.70) (`isStep2Opt_iff_case2`, with `u⁻¹` from
  `exists_u_eq`). The seller's surplus is nonnegative (`Us_nonneg`), the buyer gets exactly
  `U^b` (`IsStep2Opt.buyer_eq`), and the allocation is pairwise Pareto efficient
  (`IsStep2Opt.pareto`).
* **The portfolio problem** (10.71): the buyer's CM objective is the one of the illiquid-bond
  economy (10.38) (`pairwiseObj_eq`, `pairwiseObj_eq_objective`), so the equilibria coincide
  (`isPairwiseEq_iff_isBondEq`) and the rate of return on bonds is (10.41)
  (`isPairwiseEq_iff`, `existsUnique_isPairwiseEq`).
* **Marginal values** (p. 282): an extra unit of money raises `U^b` by `φ(u'/c' − 1)`, an extra
  bond by `φg(u'/c' − 1)` (`hasDerivAt_Ub_money`, `hasDerivAt_Ub_bonds`).
* **Instances** with `u = 2√q`, `c = q`: `Ub_sqrt_instance`, `step2_case2_instance`,
  `step2_case1_instance`, `pairwise_instance`.
-/

namespace NosalRocheteau.CompetingMedia.PairwiseTrade

open Filter Topology
open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.Environment.Env
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioLemma
open NosalRocheteau.MoneyInEquilibrium.PortfolioExamples
open NosalRocheteau.MoneyInEquilibrium.PortfolioLink
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.CompetingMedia.Bonds

/-- Nosal and Rocheteau (2011), (10.60)–(10.70) pp. 280–281: terms of trade in a bilateral match:
output `q` and transfers of money `d_m` and bonds `d_b`. -/
structure Terms where
  q : ℝ
  dm : ℝ
  db : ℝ

/-- Nosal and Rocheteau (2011), (10.61)–(10.62) p. 280: feasible offers of step 1: the seller
accepts, `c(q) ≤ φ(d_m + d_b)`, `d_m ∈ [0, m]` and `d_b ∈ [0, gb]`. -/
def Feasible1 (P : DMPrefs) (φ g m b : ℝ) (x : Terms) : Prop :=
  0 ≤ x.q ∧ P.c x.q ≤ φ * (x.dm + x.db) ∧ 0 ≤ x.dm ∧ x.dm ≤ m ∧ 0 ≤ x.db ∧ x.db ≤ g * b

/-- Nosal and Rocheteau (2011), (10.60) p. 280: the buyer's surpluses `u(q) − φ(d_m + d_b)` over
the feasible offers of step 1. -/
def values1 (P : DMPrefs) (φ g m b : ℝ) : Set ℝ :=
  {v | ∃ x : Terms, Feasible1 P φ g m b x ∧ v = P.u x.q - φ * (x.dm + x.db)}

/-- Nosal and Rocheteau (2011), (10.60) p. 280: the buyer's surplus of step 1, `U^b(m, b)`. -/
noncomputable def Ub (P : DMPrefs) (φ g m b : ℝ) : ℝ := sSup (values1 P φ g m b)

/-- Nosal and Rocheteau (2011), (10.65)–(10.66) p. 281: feasible terms of step 2: the buyer gets at
least `U`, `u(q) − φ(d_m + d_b) ≥ U`, and `d_m ∈ [0, m]`, `d_b ∈ [0, b]` (bonds unrestricted). -/
def Feasible2 (P : DMPrefs) (φ U m b : ℝ) (x : Terms) : Prop :=
  0 ≤ x.q ∧ U ≤ P.u x.q - φ * (x.dm + x.db) ∧ 0 ≤ x.dm ∧ x.dm ≤ m ∧ 0 ≤ x.db ∧ x.db ≤ b

/-- Nosal and Rocheteau (2011), (10.64) p. 281: the seller's surpluses `−c(q) + φ(d_m + d_b)` over
the feasible terms of step 2. -/
def values2 (P : DMPrefs) (φ U m b : ℝ) : Set ℝ :=
  {v | ∃ x : Terms, Feasible2 P φ U m b x ∧ v = -P.c x.q + φ * (x.dm + x.db)}

/-- Nosal and Rocheteau (2011), (10.64) p. 281: the seller's surplus `U^s(m, b)` given the buyer's
step-1 surplus `U^b(m, b)`. -/
noncomputable def Us (P : DMPrefs) (φ g m b : ℝ) : ℝ := sSup (values2 P φ (Ub P φ g m b) m b)

/-- Nosal and Rocheteau (2011), (10.64)–(10.66) p. 281: `x` solves the problem of step 2. -/
def IsStep2Opt (P : DMPrefs) (φ U m b : ℝ) (x : Terms) : Prop :=
  Feasible2 P φ U m b x ∧
    ∀ x', Feasible2 P φ U m b x' → -P.c x'.q + φ * (x'.dm + x'.db) ≤ -P.c x.q + φ * (x.dm + x.db)

variable {P : DMPrefs} {φ g m b U : ℝ} {x : Terms}

/-- Nosal and Rocheteau (2011), pp. 280–281: any real payment `y ∈ [0, φ(m + b)]` can be made with
transfers `d_m ∈ [0, m]`, `d_b ∈ [0, b]` (proportional split). -/
theorem exists_split (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ φ * (m + b)) :
    ∃ dm db : ℝ, 0 ≤ dm ∧ dm ≤ m ∧ 0 ≤ db ∧ db ≤ b ∧ φ * (dm + db) = y := by
  have hW : 0 ≤ φ * (m + b) := by positivity
  set θ := y / (φ * (m + b)) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg hy0 hW
  have hθ1 : θ ≤ 1 := div_le_one_of_le₀ hy hW
  refine ⟨θ * m, θ * b, mul_nonneg hθ0 hm, by nlinarith, mul_nonneg hθ0 hb, by nlinarith, ?_⟩
  rcases hW.lt_or_eq with h | h
  · have hmb : m + b ≠ 0 := by intro h0; rw [h0, mul_zero] at h; exact lt_irrefl 0 h
    rw [hθ]; field_simp
  · have : y = 0 := le_antisymm (h ▸ hy) hy0
    rw [hθ, this, zero_div]; ring

/-- Nosal and Rocheteau (2011), p. 281: the take-it-or-leave-it surplus is nonnegative on
`[0, ∞)`. -/
theorem tioliSurplus_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ tioliSurplus P w := by
  have h := (tioliSurplus_shape P).monotoneOn_Ici (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
  have h0 : tioliSurplus P 0 = 0 := by
    simp [tioliSurplus, min_eq_left (P.c_nonneg P.qstar_pos.le), P.cinv_zero, P.u_zero]
  linarith

/-- Nosal and Rocheteau (2011), p. 281: the take-it-or-leave-it surplus is at most the efficient
surplus `u(q*) − c(q*)`. -/
theorem tioliSurplus_le {w : ℝ} (hw : 0 ≤ w) : tioliSurplus P w ≤ P.surplus P.qstar := by
  have h := (tioliSurplus_shape P).le_sat hw
  have hs : tioliSurplus P (P.c P.qstar) = P.surplus P.qstar := by
    simp only [tioliSurplus, min_self, P.cinv_c P.qstar_pos.le, DMPrefs.surplus]
  linarith

/-- Nosal and Rocheteau (2011), (10.60)–(10.63) pp. 280–281: for `φ > 0`, `m, b, g ≥ 0`, the
buyer's surplus of step 1 is attained and equals `S(φ(m + gb))`, the take-it-or-leave-it surplus
of liquid wealth `φ(m + gb)`. -/
theorem isGreatest_values1 (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hg : 0 ≤ g) :
    IsGreatest (values1 P φ g m b) (tioliSurplus P (φ * (m + g * b))) := by
  set w := φ * (m + g * b) with hw
  have hw0 : 0 ≤ w := by positivity
  have hval : P.u (tq P w) - P.c (tq P w) = tioliSurplus P w := dmSurplus_eq P hw0
  have hmax := (tioli_isMaxOn (P := P) hw0).2
  refine ⟨?_, ?_⟩
  · obtain ⟨dm, db, h1, h2, h3, h4, h5⟩ := exists_split hφ hm (mul_nonneg hg hb)
      (P.c_nonneg (tq_nonneg w)) (c_tq_le hw0)
    refine ⟨⟨tq P w, dm, db⟩, ⟨tq_nonneg w, ?_, h1, h2, h3, h4⟩, ?_⟩
    · dsimp only; rw [h5]
    · dsimp only; rw [h5, hval]
  · rintro v ⟨x, ⟨hq, hpay, hdm0, hdm, hdb0, hdb⟩, rfl⟩
    have hF : Feasible (P := P) w (x.q, φ * (x.dm + x.db)) :=
      ⟨hq, hpay, by rw [hw]; nlinarith⟩
    have h := hmax hF
    simp only [Set.mem_ofPred_eq] at h
    rw [← hval]
    exact h

/-- Nosal and Rocheteau (2011), (10.63) p. 281: `U^b(m, b) = S(φ(m + gb))`. -/
theorem Ub_eq (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hg : 0 ≤ g) :
    Ub P φ g m b = tioliSurplus P (φ * (m + g * b)) :=
  (isGreatest_values1 hφ hm hb hg).csSup_eq

/-- Nosal and Rocheteau (2011), (10.63) p. 281, as printed: `U^b = u(q*) − c(q*)` if
`φ(m + gb) ≥ c(q*)`, and `U^b = u∘c⁻¹[φ(m + gb)] − φ(m + gb)` otherwise. -/
theorem Ub_eq_piecewise (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hg : 0 ≤ g) :
    Ub P φ g m b = if P.c P.qstar ≤ φ * (m + g * b) then P.u P.qstar - P.c P.qstar
      else P.u (P.cinv (φ * (m + g * b))) - φ * (m + g * b) := by
  rw [Ub_eq hφ hm hb hg, tioliSurplus]
  split_ifs with h
  · rw [min_eq_right h, P.cinv_c P.qstar_pos.le]
  · rw [min_eq_left (le_of_lt (not_le.mp h))]

/-- Nosal and Rocheteau (2011), (10.60)–(10.63) p. 281 ("The buyer's payoff is uniquely
determined"): an offer of step 1 that attains `U^b` has `q = min(q*, c⁻¹(φ(m + gb)))` and real
payment `c(q)`. -/
theorem step1_unique (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hF : Feasible1 P φ g m b x) (hv : P.u x.q - φ * (x.dm + x.db) = Ub P φ g m b) :
    x.q = tq P (φ * (m + g * b)) ∧ φ * (x.dm + x.db) = P.c (tq P (φ * (m + g * b))) := by
  have hw0 : 0 ≤ φ * (m + g * b) := by have := mul_nonneg hg hb; positivity
  obtain ⟨hq, hpay, -, hdm, -, hdb⟩ := hF
  rw [Ub_eq hφ hm hb hg, ← dmSurplus_eq P hw0] at hv
  have h := tioli_unique (P := P) hw0 (p := (x.q, φ * (x.dm + x.db)))
    ⟨hq, hpay, by nlinarith⟩ hv.ge
  simp only [Prod.mk.injEq] at h
  exact h

/-- Nosal and Rocheteau (2011), (10.69) p. 281 (`u⁻¹`): for `0 ≤ v < u(q*)` there is
`q ∈ [0, q*)` with `u(q) = v`. -/
theorem exists_u_eq {v : ℝ} (hv0 : 0 ≤ v) (hv : v < P.u P.qstar) :
    ∃ q, 0 ≤ q ∧ q < P.qstar ∧ P.u q = v := by
  have hivt := intermediate_value_Icc P.qstar_pos.le
    (P.u_continuousOn.mono Set.Icc_subset_Ici_self)
  obtain ⟨q, hq, hu⟩ := hivt ⟨by rw [P.u_zero]; exact hv0, hv.le⟩
  refine ⟨q, hq.1, lt_of_le_of_ne hq.2 fun h => ?_, hu⟩
  rw [h] at hu
  exact absurd hu hv.ne'

/-- Nosal and Rocheteau (2011), (10.69) p. 281: `u⁻¹` is well defined: `u(q₁) = u(q₂)` with
`q₁, q₂ ≥ 0` implies `q₁ = q₂`. -/
theorem u_injOn {q₁ q₂ : ℝ} (h₁ : 0 ≤ q₁) (h₂ : 0 ≤ q₂) (h : P.u q₁ = P.u q₂) : q₁ = q₂ :=
  P.u_strictMonoOn.injOn h₁ h₂ h

/-- Nosal and Rocheteau (2011), (10.64)–(10.68) p. 281: on step-2 feasible terms the seller gets at
most `u(q*) − c(q*) − U`, with equality only at `q = q*`, `φ(d_m + d_b) = u(q*) − U`. -/
theorem seller_le_case1 (hF : Feasible2 P φ U m b x) :
    -P.c x.q + φ * (x.dm + x.db) ≤ P.surplus P.qstar - U ∧
      (-P.c x.q + φ * (x.dm + x.db) = P.surplus P.qstar - U →
        x.q = P.qstar ∧ φ * (x.dm + x.db) = P.u P.qstar - U) := by
  obtain ⟨hq, hU, -⟩ := hF
  have hs : P.surplus x.q ≤ P.surplus P.qstar := P.qstar_isMaxOn (Set.mem_Ici.mpr hq)
  unfold DMPrefs.surplus at hs ⊢
  refine ⟨by linarith, fun he => ?_⟩
  have hq' : x.q = P.qstar := by
    by_contra hne
    have := P.surplus_lt_qstar hq hne
    unfold DMPrefs.surplus at this
    linarith
  refine ⟨hq', ?_⟩
  rw [hq'] at hU he
  linarith

/-- Nosal and Rocheteau (2011), (10.64)–(10.70) p. 281: if `u(q₂) = W + U` with `W = φ(m + b)` and
`0 ≤ q₂ ≤ q*`, the seller gets at most `W − c(q₂)` on step-2 feasible terms, with equality only
at `q = q₂`, `φ(d_m + d_b) = W`. -/
theorem seller_le_case2 (hφ : 0 < φ) (hF : Feasible2 P φ U m b x) {q₂ : ℝ} (hq₂ : 0 ≤ q₂)
    (hq₂s : q₂ ≤ P.qstar) (hu : P.u q₂ = φ * (m + b) + U) :
    -P.c x.q + φ * (x.dm + x.db) ≤ φ * (m + b) - P.c q₂ ∧
      (-P.c x.q + φ * (x.dm + x.db) = φ * (m + b) - P.c q₂ →
        x.q = q₂ ∧ φ * (x.dm + x.db) = φ * (m + b)) := by
  obtain ⟨hq, hU, -, hdm, -, hdb⟩ := hF
  have hy : φ * (x.dm + x.db) ≤ φ * (m + b) := by nlinarith
  rcases lt_or_ge x.q q₂ with hlt | hle
  · have hs := P.surplus_strictMonoOn ⟨hq, hlt.le.trans hq₂s⟩ ⟨hq₂, hq₂s⟩ hlt
    unfold DMPrefs.surplus at hs
    have : -P.c x.q + φ * (x.dm + x.db) < φ * (m + b) - P.c q₂ := by linarith
    exact ⟨this.le, fun he => absurd he this.ne⟩
  · have hc := P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq₂) (Set.mem_Ici.mpr hq) hle
    refine ⟨by linarith, fun he => ?_⟩
    have hy' : φ * (x.dm + x.db) = φ * (m + b) := by linarith
    refine ⟨?_, hy'⟩
    have hcc : P.c x.q = P.c q₂ := by linarith
    exact P.c_strictMonoOn.injOn hq hq₂ hcc

/-- Nosal and Rocheteau (2011), (10.67)–(10.68) p. 281: for `φ > 0`, `m, b ≥ 0`,
`U ≤ u(q*) − c(q*)` and `φ(m + b) ≥ u(q*) − U`, the solutions of step 2 are exactly the
transfers in `[0, m] × [0, b]` with `q = q*` and `φ(d_m + d_b) = u(q*) − U`. -/
theorem isStep2Opt_iff_case1 (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hU : U ≤ P.surplus P.qstar) (hc : P.u P.qstar - U ≤ φ * (m + b)) :
    IsStep2Opt P φ U m b x ↔ (0 ≤ x.dm ∧ x.dm ≤ m ∧ 0 ≤ x.db ∧ x.db ≤ b) ∧ x.q = P.qstar ∧
      φ * (x.dm + x.db) = P.u P.qstar - U := by
  have hy0 : 0 ≤ P.u P.qstar - U := by
    unfold DMPrefs.surplus at hU; have := P.c_nonneg P.qstar_pos.le; linarith
  constructor
  · rintro ⟨hF, hopt⟩
    obtain ⟨dm, db, h1, h2, h3, h4, h5⟩ := exists_split hφ hm hb hy0 hc
    have hF0 : Feasible2 P φ U m b ⟨P.qstar, dm, db⟩ :=
      ⟨P.qstar_pos.le, by dsimp only; rw [h5]; linarith, h1, h2, h3, h4⟩
    have hge := hopt _ hF0
    dsimp only at hge
    rw [h5] at hge
    obtain ⟨hle, heq⟩ := seller_le_case1 hF
    unfold DMPrefs.surplus at hle heq
    obtain ⟨-, -, hdm0, hdm, hdb0, hdb⟩ := hF
    exact ⟨⟨hdm0, hdm, hdb0, hdb⟩, heq (by linarith)⟩
  · rintro ⟨⟨hdm0, hdm, hdb0, hdb⟩, hq, hy⟩
    have hF : Feasible2 P φ U m b x :=
      ⟨by rw [hq]; exact P.qstar_pos.le, by rw [hq, hy]; linarith, hdm0, hdm, hdb0, hdb⟩
    refine ⟨hF, fun x' hF' => ?_⟩
    have := (seller_le_case1 hF').1
    unfold DMPrefs.surplus at this
    rw [hq, hy]
    linarith

/-- Nosal and Rocheteau (2011), (10.69)–(10.70) p. 281: for `φ > 0`, `m, b ≥ 0` and
`φ(m + b) < u(q*) − U`, with `u(q₂) = φ(m + b) + U`, the unique solution of step 2 is
`q = q₂ = u⁻¹[φ(m + b) + U]`, `(d_m, d_b) = (m, b)`. -/
theorem isStep2Opt_iff_case2 (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hc : φ * (m + b) < P.u P.qstar - U) {q₂ : ℝ} (hq₂ : 0 ≤ q₂)
    (hu : P.u q₂ = φ * (m + b) + U) : IsStep2Opt P φ U m b x ↔ x = ⟨q₂, m, b⟩ := by
  have hq₂s : q₂ ≤ P.qstar := by
    by_contra h
    push Not at h
    have := P.u_strictMonoOn (Set.mem_Ici.mpr P.qstar_pos.le) (Set.mem_Ici.mpr hq₂) h
    linarith
  have hF0 : Feasible2 P φ U m b ⟨q₂, m, b⟩ :=
    ⟨hq₂, by dsimp only; rw [hu]; linarith, hm, le_rfl, hb, le_rfl⟩
  constructor
  · rintro ⟨hF, hopt⟩
    have hge := hopt _ hF0
    dsimp only at hge
    obtain ⟨hle, heq⟩ := seller_le_case2 hφ hF hq₂ hq₂s hu
    obtain ⟨hq', hy⟩ := heq (by linarith)
    obtain ⟨-, -, -, hdm, -, hdb⟩ := hF
    have hsum : x.dm + x.db = m + b := mul_left_cancel₀ hφ.ne' hy
    obtain ⟨q, dm, db⟩ := x
    simp only [Terms.mk.injEq]
    dsimp only at hq' hsum hdm hdb
    exact ⟨hq', by linarith, by linarith⟩
  · rintro rfl
    refine ⟨hF0, fun x' hF' => ?_⟩
    have := (seller_le_case2 hφ hF' hq₂ hq₂s hu).1
    dsimp only
    linarith

/-- Nosal and Rocheteau (2011), p. 281 ("there are a continuum of transfers"): if
`φ(m + b) > u(q*) − U` with `m, b > 0`, step 2 has two distinct solutions (same `q = q*` and
payment, different composition). -/
theorem step2_composition_not_unique (hφ : 0 < φ) (hm : 0 < m) (hb : 0 < b)
    (hU : U ≤ P.surplus P.qstar) (hc : P.u P.qstar - U < φ * (m + b)) :
    ∃ x₁ x₂, IsStep2Opt P φ U m b x₁ ∧ IsStep2Opt P φ U m b x₂ ∧ x₁ ≠ x₂ := by
  have hy0 : 0 < P.u P.qstar - U := by
    unfold DMPrefs.surplus at hU; have := P.c_pos P.qstar_pos; linarith
  have hW : 0 < φ * (m + b) := by positivity
  set θ := (P.u P.qstar - U) / (φ * (m + b)) with hθ
  have hθ0 : 0 < θ := div_pos hy0 hW
  have hθ1 : θ < 1 := (div_lt_one hW).mpr hc
  have hθW : φ * (θ * m + θ * b) = P.u P.qstar - U := by rw [hθ]; field_simp
  set ε := min (θ * m) ((1 - θ) * b) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (mul_pos (by linarith) hb)
  have hε1 : ε ≤ θ * m := min_le_left _ _
  have hε2 : ε ≤ (1 - θ) * b := min_le_right _ _
  have hiff := fun x => isStep2Opt_iff_case1 (P := P) (x := x) hφ hm.le hb.le hU hc.le
  refine ⟨⟨P.qstar, θ * m, θ * b⟩, ⟨P.qstar, θ * m - ε, θ * b + ε⟩, (hiff _).mpr
    ⟨⟨by positivity, by nlinarith, by positivity, by nlinarith⟩, rfl, hθW⟩, (hiff _).mpr
    ⟨⟨by linarith, by nlinarith, by positivity, by nlinarith⟩, rfl, ?_⟩, ?_⟩
  · dsimp only; rw [← hθW]; ring
  · intro h
    simp only [Terms.mk.injEq] at h
    linarith [h.2.1]

/-- Nosal and Rocheteau (2011), (10.64)–(10.70) p. 281: for `φ > 0`, `m, b ≥ 0` and
`0 ≤ U ≤ u(q*) − c(q*)`, a solution of step 2 gives the buyer exactly `U`, and any two solutions
have the same output and the same real payment. -/
theorem IsStep2Opt.buyer_eq_and_unique (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hU0 : 0 ≤ U)
    (hU : U ≤ P.surplus P.qstar) (hx : IsStep2Opt P φ U m b x) :
    P.u x.q - φ * (x.dm + x.db) = U ∧ ∀ x', IsStep2Opt P φ U m b x' →
      x'.q = x.q ∧ φ * (x'.dm + x'.db) = φ * (x.dm + x.db) := by
  rcases le_or_gt (P.u P.qstar - U) (φ * (m + b)) with hc | hc
  · have hiff := fun x => isStep2Opt_iff_case1 (P := P) (x := x) hφ hm hb hU hc
    obtain ⟨-, hq, hy⟩ := (hiff x).mp hx
    refine ⟨by rw [hq, hy]; ring, fun x' hx' => ?_⟩
    obtain ⟨-, hq', hy'⟩ := (hiff x').mp hx'
    exact ⟨hq'.trans hq.symm, hy'.trans hy.symm⟩
  · obtain ⟨q₂, hq₂, -, hu⟩ := exists_u_eq (P := P) (v := φ * (m + b) + U)
      (by have := mul_nonneg hφ.le (add_nonneg hm hb); linarith) (by linarith)
    have hiff := fun x => isStep2Opt_iff_case2 (P := P) (x := x) hφ hm hb hc hq₂ hu
    have h1 := (hiff x).mp hx
    refine ⟨by rw [h1]; dsimp only; rw [hu]; ring, fun x' hx' => ?_⟩
    rw [(hiff x').mp hx', h1]
    exact ⟨rfl, rfl⟩

/-- Nosal and Rocheteau (2011), p. 281: a solution of step 2 gives the buyer exactly the surplus
`U` determined in step 1. -/
theorem IsStep2Opt.buyer_eq (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hU0 : 0 ≤ U)
    (hU : U ≤ P.surplus P.qstar) (hx : IsStep2Opt P φ U m b x) :
    P.u x.q - φ * (x.dm + x.db) = U :=
  (hx.buyer_eq_and_unique hφ hm hb hU0 hU).1

/-- Nosal and Rocheteau (2011), p. 281 ("the terms of trade are chosen so that the allocation is
pairwise Pareto efficient"): no terms with transfers in `[0, m] × [0, b]` make one side better
off and the other no worse off than a solution of step 2. -/
theorem IsStep2Opt.pareto (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hU0 : 0 ≤ U)
    (hU : U ≤ P.surplus P.qstar) (hx : IsStep2Opt P φ U m b x) :
    ¬ ∃ x' : Terms, (0 ≤ x'.q ∧ 0 ≤ x'.dm ∧ x'.dm ≤ m ∧ 0 ≤ x'.db ∧ x'.db ≤ b) ∧
      P.u x.q - φ * (x.dm + x.db) ≤ P.u x'.q - φ * (x'.dm + x'.db) ∧
      -P.c x.q + φ * (x.dm + x.db) ≤ -P.c x'.q + φ * (x'.dm + x'.db) ∧
      (P.u x.q - φ * (x.dm + x.db) < P.u x'.q - φ * (x'.dm + x'.db) ∨
        -P.c x.q + φ * (x.dm + x.db) < -P.c x'.q + φ * (x'.dm + x'.db)) := by
  rintro ⟨x', ⟨hq', hdm0, hdm, hdb0, hdb⟩, hbuy, hsell, hstrict⟩
  obtain ⟨hbx, huniq⟩ := hx.buyer_eq_and_unique hφ hm hb hU0 hU
  have hF' : Feasible2 P φ U m b x' := ⟨hq', by linarith, hdm0, hdm, hdb0, hdb⟩
  have hle := hx.2 x' hF'
  have hx' : IsStep2Opt P φ U m b x' := ⟨hF', fun x'' h'' => (hx.2 x'' h'').trans hsell⟩
  obtain ⟨e1, e2⟩ := huniq x' hx'
  rw [e1, e2] at hstrict
  rcases hstrict with h | h <;> exact absurd h (lt_irrefl _)

/-- Nosal and Rocheteau (2011), p. 281 ("`U^s(m, b) ≥ 0` since the allocation determined in the
first step ... is still feasible in the second step"): for `φ > 0`, `m, b ≥ 0`, `g ∈ [0, 1]`. -/
theorem Us_nonneg (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    0 ≤ Us P φ g m b := by
  obtain ⟨⟨x, ⟨hq, hpay, hdm0, hdm, hdb0, hdb⟩, hv⟩, -⟩ := isGreatest_values1 (P := P) hφ hm hb hg0
  have hgb : g * b ≤ b := by nlinarith
  have hF : Feasible2 P φ (Ub P φ g m b) m b x :=
    ⟨hq, by rw [Ub_eq hφ hm hb hg0, hv], hdm0, hdm, hdb0, hdb.trans hgb⟩
  have hbdd : BddAbove (values2 P φ (Ub P φ g m b) m b) := by
    refine ⟨P.surplus P.qstar - Ub P φ g m b, ?_⟩
    rintro v ⟨x', hF', rfl⟩
    exact (seller_le_case1 hF').1
  have hmem : -P.c x.q + φ * (x.dm + x.db) ∈ values2 P φ (Ub P φ g m b) m b := ⟨x, hF, rfl⟩
  have := le_csSup hbdd hmem
  unfold Us
  linarith

/-- Nosal and Rocheteau (2011), (10.71) p. 282 with (10.32): the buyer's CM objective under the
pairwise mechanism, `−φm − ωb + β[σU^b(m, b) + φ(m + b)]`. -/
noncomputable def pairwiseObj (P : DMPrefs) (β σ g φ ω m b : ℝ) : ℝ :=
  -(φ * m) - ω * b + β * (σ * Ub P φ g m b + φ * (m + b))

/-- Nosal and Rocheteau (2011), (10.71) p. 282: an equilibrium of the economy with pairwise trade:
positive prices and `(M, B)` solves the buyer's CM problem over `m, b ≥ 0`. -/
def IsPairwiseEq (P : DMPrefs) (β σ g M B φ ω : ℝ) : Prop :=
  0 < φ ∧ 0 < ω ∧ ∀ m b : ℝ, 0 ≤ m → 0 ≤ b → pairwiseObj P β σ g φ ω m b ≤
    pairwiseObj P β σ g φ ω M B

/-- Nosal and Rocheteau (2011), (10.71) p. 282: for `m, b ≥ 0` the CM objective under pairwise
trade is the CM objective (10.32) of the illiquid-bond economy of §10.3.2. -/
theorem pairwiseObj_eq {β σ ω : ℝ} (hφ : 0 < φ) (hg : 0 ≤ g) (hm : 0 ≤ m) (hb : 0 ≤ b) :
    pairwiseObj P β σ g φ ω m b = cmObj β σ g φ ω (tioliSurplus P) m b := by
  rw [pairwiseObj, cmObj, Ub_eq hφ hm hb hg]

/-- Nosal and Rocheteau (2011), p. 282 ("this portfolio problem is identical to (10.38)"): for
`m, b ≥ 0` the CM objective is `β[−rφm − ((r − r_b)/(1 + r_b))φb + σU^b(m, b)]`, the core
portfolio objective of (10.38). -/
theorem pairwiseObj_eq_objective {β σ ω : ℝ} (hβ : 0 < β) (hφ : 0 < φ) (hω : 0 < ω)
    (hg : 0 ≤ g) (hm : 0 ≤ m) (hb : 0 ≤ b) :
    pairwiseObj P β σ g φ ω m b = β * objective ![rate β, bondCost (rate β) (bondRate φ ω)]
      ![1, g] σ (tioliSurplus P) ![φ * m, φ * b] := by
  rw [pairwiseObj_eq hφ hg hm hb, cmObj_eq hβ hφ hω]

/-- Nosal and Rocheteau (2011), p. 282 ("the buyer's demands for money and bonds are identical to
the ones in the liquidity-constrained economy"): with `M, B ≥ 0`, the equilibria with pairwise
trade are those of §10.3.2. -/
theorem isPairwiseEq_iff_isBondEq {β σ M B ω : ℝ} (hg : 0 ≤ g) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    IsPairwiseEq P β σ g M B φ ω ↔ IsBondEq β σ g (tioliSurplus P) M B φ ω := by
  constructor
  · rintro ⟨hφ, hω, h⟩
    refine ⟨hφ, hω, fun m b hm hb => ?_⟩
    rw [← pairwiseObj_eq hφ hg hm hb, ← pairwiseObj_eq hφ hg hM hB]
    exact h m b hm hb
  · rintro ⟨hφ, hω, h⟩
    refine ⟨hφ, hω, fun m b hm hb => ?_⟩
    rw [pairwiseObj_eq hφ hg hm hb, pairwiseObj_eq hφ hg hM hB]
    exact h m b hm hb

/-- Nosal and Rocheteau (2011), p. 282 ("the rate of return of bonds is given by (10.41)"): with
pairwise trade, `β ∈ (0, 1)`, `σ > 0`, `g ≥ 0`, `M, B > 0` and `Ω > 0` the optimal liquid wealth
at cost `r`, `(φ, ω)` is an equilibrium iff `r_b = r(1 − g)/(1 + gr)` and `φ = Ω/(M + gB)`. -/
theorem isPairwiseEq_iff {β σ Ω M B ω : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ)
    (hg : 0 ≤ g) (hΩ : 0 < Ω) (hmax : IsMaxOn (reduced (rate β) σ (tioliSurplus P)) (Set.Ici 0) Ω)
    (hM : 0 < M) (hB : 0 < B) :
    IsPairwiseEq P β σ g M B φ ω ↔
      bondRate φ ω = illiquidRate (rate β) g ∧ φ = Ω / (M + g * B) := by
  rw [isPairwiseEq_iff_isBondEq hg hM.le hB.le]
  exact isBondEq_iff (tioliSurplus_shape P) hβ0 hβ1 hσ hg hΩ hmax hM hB

/-- Nosal and Rocheteau (2011), pp. 280–282: with pairwise trade, for every `DMPrefs`,
`β ∈ (0, 1)`, `σ > 0`, `g ≥ 0` and `M, B > 0` the equilibrium prices exist and are unique. -/
theorem existsUnique_isPairwiseEq (P : DMPrefs) {β σ g M B : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hσ : 0 < σ) (hg : 0 ≤ g) (hM : 0 < M) (hB : 0 < B) :
    ∃! p : ℝ × ℝ, IsPairwiseEq P β σ g M B p.1 p.2 := by
  simp only [isPairwiseEq_iff_isBondEq (P := P) (β := β) (σ := σ) hg hM.le hB.le]
  exact existsUnique_isBondEq P hβ0 hβ1 hσ hg hM hB

/-- Nosal and Rocheteau (2011), p. 282: under `DMPrefs.Smooth`, if `0 < φ(m + gb) < c(q*)` an
additional unit of money raises the buyer's surplus (10.63) at rate `φ(u'(q)/c'(q) − 1)`. -/
theorem hasDerivAt_Ub_money (hS : P.Smooth) (hw0 : 0 < φ * (m + g * b))
    (hw : φ * (m + g * b) < P.c P.qstar) :
    HasDerivAt (fun m' => tioliSurplus P (φ * (m' + g * b)))
      (φ * (ratio P (P.cinv (φ * (m + g * b))) - 1)) m := by
  have hin : HasDerivAt (fun m' : ℝ => φ * (m' + g * b)) (φ * 1) m :=
    ((hasDerivAt_id m).add_const (g * b)).const_mul φ
  have h := (hasDerivAt_tioliSurplus hS hw0 hw).comp m hin
  have e : (ratio P (P.cinv (φ * (m + g * b))) - 1) * (φ * 1) =
      φ * (ratio P (P.cinv (φ * (m + g * b))) - 1) := by ring
  rw [e] at h
  exact h

/-- Nosal and Rocheteau (2011), p. 282 ("the marginal unit of bond commands a surplus that is `g`
times the surplus that the marginal unit of money generates"): under `DMPrefs.Smooth`, if
`0 < φ(m + gb) < c(q*)`, an additional bond raises the buyer's surplus at rate
`φg(u'(q)/c'(q) − 1)`. -/
theorem hasDerivAt_Ub_bonds (hS : P.Smooth) (hw0 : 0 < φ * (m + g * b))
    (hw : φ * (m + g * b) < P.c P.qstar) :
    HasDerivAt (fun b' => tioliSurplus P (φ * (m + g * b')))
      (φ * g * (ratio P (P.cinv (φ * (m + g * b))) - 1)) b := by
  have hin : HasDerivAt (fun b' : ℝ => φ * (m + g * b')) (φ * (g * 1)) b :=
    (((hasDerivAt_id b).const_mul g).const_add m).const_mul φ
  have h := (hasDerivAt_tioliSurplus hS hw0 hw).comp b hin
  have e : (ratio P (P.cinv (φ * (m + g * b))) - 1) * (φ * (g * 1)) =
      φ * g * (ratio P (P.cinv (φ * (m + g * b))) - 1) := by ring
  rw [e] at h
  exact h

/-- Nosal and Rocheteau (2011), (10.63) p. 281, non-vacuity: with `u = 2√q`, `c = q`, `φ = 1`,
`g = 1/2`, `m = 1/8`, `b = 1/4` the buyer's surplus is `U^b = 2√(1/4) − 1/4 = 3/4`. -/
theorem Ub_sqrt_instance : Ub sqrtLinear 1 (1 / 2) (1 / 8) (1 / 4) = 3 / 4 := by
  rw [Ub_eq one_pos (by norm_num) (by norm_num) (by norm_num)]
  rw [sqrtSurplus_of_le (by norm_num) (by norm_num)]
  have : Real.sqrt (1 * (1 / 8 + 1 / 2 * (1 / 4)) : ℝ) = 1 / 2 := by
    rw [show (1 * (1 / 8 + 1 / 2 * (1 / 4)) : ℝ) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [this]
  norm_num

/-- Nosal and Rocheteau (2011), (10.69)–(10.70) p. 281, non-vacuity: in `Ub_sqrt_instance`
(`U^b = 3/4`, `φ(m + b) = 3/8 < u(q*) − U^b = 5/4`) step 2 gives `q = 81/256`
(`2√q = 9/8`) and `(d_m, d_b) = (1/8, 1/4)`. -/
theorem step2_case2_instance :
    IsStep2Opt sqrtLinear 1 (3 / 4) (1 / 8) (1 / 4) ⟨81 / 256, 1 / 8, 1 / 4⟩ := by
  have hq : sqrtLinear.qstar = 1 := sqrtLinear_qstar
  have hu1 : sqrtLinear.u 1 = 2 := by
    change 2 * Real.sqrt 1 = 2; rw [Real.sqrt_one]; norm_num
  have hu : sqrtLinear.u (81 / 256) = 1 * (1 / 8 + 1 / 4) + 3 / 4 := by
    change 2 * Real.sqrt (81 / 256) = _
    rw [show (81 / 256 : ℝ) = (9 / 16) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine (isStep2Opt_iff_case2 one_pos (by norm_num) (by norm_num) ?_ (by norm_num) hu).mpr rfl
  rw [hq, hu1]; norm_num

/-- Nosal and Rocheteau (2011), (10.67)–(10.68) p. 281, non-vacuity: with `u = 2√q`, `c = q`,
`φ = 1`, `m = b = 2` and `U = 1 = u(q*) − c(q*)`, step 2 gives `q = q* = 1` paid by
`(d_m, d_b) = (1, 0)` (and the composition is not unique). -/
theorem step2_case1_instance :
    IsStep2Opt sqrtLinear 1 1 2 2 ⟨sqrtLinear.qstar, 1, 0⟩ := by
  have hq : sqrtLinear.qstar = 1 := sqrtLinear_qstar
  have hu1 : sqrtLinear.u 1 = 2 := by
    change 2 * Real.sqrt 1 = 2; rw [Real.sqrt_one]; norm_num
  have hs : sqrtLinear.surplus sqrtLinear.qstar = 1 := by
    rw [hq, DMPrefs.surplus, hu1]; change (2 : ℝ) - 1 = 1; norm_num
  refine (isStep2Opt_iff_case1 one_pos (by norm_num) (by norm_num) hs.ge ?_).mpr
    ⟨⟨by norm_num, by norm_num, le_rfl, by norm_num⟩, rfl, ?_⟩
  · rw [hq, hu1]; norm_num
  · dsimp only; rw [hq, hu1]; norm_num

/-- Nosal and Rocheteau (2011), p. 282, non-vacuity of `IsPairwiseEq`: with `u = 2√q`, `c = q`,
`β = 1/2`, `σ = 1`, `g = 1/2`, `M = 1`, `B = 2`, the prices `φ = 1/8`, `ω = 3/32`
(`r_b = 1/3`) are an equilibrium with pairwise trade. -/
theorem pairwise_instance : IsPairwiseEq sqrtLinear (1 / 2) 1 (1 / 2) 1 2 (1 / 8) (3 / 32) :=
  (isPairwiseEq_iff_isBondEq (by norm_num) zero_le_one zero_le_two).mpr illiquid_instance

end NosalRocheteau.CompetingMedia.PairwiseTrade

set_option linter.style.longLine false
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.Feasible103
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.payoff103
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.payoff103_le
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.exists_offer103
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.liqReturn
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.tq_pos
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.hasDerivAt_tioliSurplus
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.liqReturn_eq_max
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.liqReturn_nonneg
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.liqReturn_pos_iff
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.liqReturn_antitoneOn
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.isMaxOn_reduced_tioli_iff
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.tq_c_qD
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.aggregate_pos
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.cost104
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.cost104_zero
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.cost104_one
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.obj104
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.cm_objective_eq
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.obj104_eq_objective
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.isMaxOn_obj104_iff
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.isOptimal_iff_kkt
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.isOptimal_iff_105_106
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.coexist_R_eq_one
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.phi_eq_zero_of_one_lt
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.capital_zero_of_lt_one
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.exists_isOptimal_iff
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.not_isOptimal_of_one_lt
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.qK
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.returnCost_pos
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.ratio_qK
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.eq_qK_iff
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.capital_only_107
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.isOptimal_capital_only
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.qK_strictMonoOn
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.tendsto_qK
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.coexist_isOptimal
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.coexist_phi_mem
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.seller_isMaxOn_iff
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.hasDerivAt_q_m
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.hasDerivAt_q_k
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.sqrtLinear_qK
#print axioms NosalRocheteau.CompetingMedia.LinearStorage.sqrtLinear_qK_value
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.StorageTech
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.StorageTech.mk
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.StorageTech.map_zero
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.StorageTech.continuousOn
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.StorageTech.strictConcaveOn
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.StorageTech.differentiableAt
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.StorageTech.deriv_pos
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.StorageTech.inada_zero
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.StorageTech.inada_top
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.concave_le_tangent
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.StorageTech.strictMonoOn
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.StorageTech.nonneg
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.StorageTech.pos
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.StorageTech.deriv_strictAntiOn
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.StorageTech.hasDerivAt
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.StorageTech.exists_lt_mul
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.StorageTech.exists_bound
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.capObj
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.exists_isMaxOn_capObj
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.pos_of_isMaxOn_capObj
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.isMaxOn_capObj_unique
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.isMaxOn_capObj_iff
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.kOpt
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.kObj_eq_capObj
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.kOpt_spec
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.isMaxOn_kObj_iff_deriv
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.deriv_kOpt
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.eq_kOpt_iff
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.seller_isMaxOn_iff
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.kOpt_strictMonoOn
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.kOpt_continuousAt
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.obj1014
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.tioliSurplus_eq_surplus
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.cm_objective_1014
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.capObj_eq_obj1014
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.kn
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.kn_spec
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.isMaxOn_kn_iff
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.existsUnique_kn
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.foc_iff_1011
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.eq_kn_iff
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.kn_1011
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.lhs_kstar
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.kstar_le_kn
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.kn_eq_kstar_iff
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.kstar_lt_kn_iff
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.lhs1011
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.rhs1011
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.lhs1011_strictMonoOn
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.tendsto_lhs1011_zero
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.tendsto_lhs1011_top
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.lhs1011_kstar
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.rhs1011_antitoneOn
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.rhs1011_eq_zero_iff
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.tendsto_rhs1011_zero
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.foc_of_isMaxOn_1014
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.isMaxOn_1014_of_foc
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.lhs_km
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.isMaxOn_monetary_iff
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.Cond1012
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.exists_monetary_iff_1012
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.iff_1012_1013
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.iff_1012_kn
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.deriv_kn_lt
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.kstar_lt_kn_of_1012
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.km_strictMonoOn
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.qm_strictAntiOn
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.tendsto_km
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.tendsto_kstar_one
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.tendsto_qm
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.friedman_isMaxOn
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.friedman_foc
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.planner_isMaxOn
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.hasDerivAt_sqrtTech
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.sqrtTech
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.sqrt_kOpt
#print axioms NosalRocheteau.CompetingMedia.ConcaveStorage.sqrt_monetary_instance
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.cm_objective_1020
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.obj1020_eq_objective
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.q_unique_1021
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.indeterminate
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.indeterminate_both_valued
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.indeterminate_phi2_zero
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.Stage1Feasible
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.U1b
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.stage1_le
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.stage1_attained
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.U1b_nonneg
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.Stage2Feasible
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.stage2_payment_iff
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.exists_stage2_isMaxOn
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.stage2_binding
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.stage2_pareto
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.stage2_seller_nonneg
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.buyer_payoff_eq_U1b
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.exists_mechanism
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.foreign_marginal_lt_domestic
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.cm_objective_twoCountry
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.objective_twoCountry_eq
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.foreign_not_held
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.domestic_1027
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.isOptimal_domestic
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.exchangeRate_1029
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.twoCountry_equilibrium
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.hasDerivAt_crra_u
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.crra_ratio
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.qCRRA
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.crra_foc_iff
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.qCRRA_pos
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.eps1030
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.exchangeRate_1030
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.exchangeRate_1030_prefs
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.eps1030_strictAntiOn_A1
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.eps1030_strictMonoOn_sigma1
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.eps1030_strictAntiOn_M1
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.nominalRate_pos_iff
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.exchangeRate_growth
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.eps1030_growth
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.powerPrefs_qss
#print axioms NosalRocheteau.CompetingMedia.DualCurrency.eps1030_half
#print axioms NosalRocheteau.CompetingMedia.Bonds.bondRate
#print axioms NosalRocheteau.CompetingMedia.Bonds.bondCost
#print axioms NosalRocheteau.CompetingMedia.Bonds.illiquidRate
#print axioms NosalRocheteau.CompetingMedia.Bonds.cmObj
#print axioms NosalRocheteau.CompetingMedia.Bonds.IsBondEq
#print axioms NosalRocheteau.CompetingMedia.Bonds.bondRate_pos_iff
#print axioms NosalRocheteau.CompetingMedia.Bonds.bondRate_eq_zero_iff
#print axioms NosalRocheteau.CompetingMedia.Bonds.bondRate_gt
#print axioms NosalRocheteau.CompetingMedia.Bonds.tax_eq
#print axioms NosalRocheteau.CompetingMedia.Bonds.bondCost_rate
#print axioms NosalRocheteau.CompetingMedia.Bonds.bondCost_lt_iff
#print axioms NosalRocheteau.CompetingMedia.Bonds.bondCost_le_iff
#print axioms NosalRocheteau.CompetingMedia.Bonds.dmSurplus_eq
#print axioms NosalRocheteau.CompetingMedia.Bonds.cmObj_eq
#print axioms NosalRocheteau.CompetingMedia.Bonds.isBondEq_iff_isOptimal
#print axioms NosalRocheteau.CompetingMedia.Bonds.hasDerivAt_tioliSurplus
#print axioms NosalRocheteau.CompetingMedia.Bonds.kkt_tioli
#print axioms NosalRocheteau.CompetingMedia.Bonds.money_zero_of_discount
#print axioms NosalRocheteau.CompetingMedia.Bonds.IsBondEq.bondRate_eq_zero
#print axioms NosalRocheteau.CompetingMedia.Bonds.one_add_illiquidRate
#print axioms NosalRocheteau.CompetingMedia.Bonds.bondCost_illiquidRate
#print axioms NosalRocheteau.CompetingMedia.Bonds.isBondEq_iff
#print axioms NosalRocheteau.CompetingMedia.Bonds.omega_eq
#print axioms NosalRocheteau.CompetingMedia.Bonds.existsUnique_isBondEq
#print axioms NosalRocheteau.CompetingMedia.Bonds.isBondEq_liquid_iff
#print axioms NosalRocheteau.CompetingMedia.Bonds.pureMoney_isOptimal_iff
#print axioms NosalRocheteau.CompetingMedia.Bonds.isBondEq_liquid_iff_pureMoney
#print axioms NosalRocheteau.CompetingMedia.Bonds.omo_irrelevant
#print axioms NosalRocheteau.CompetingMedia.Bonds.IsBondEq.foc
#print axioms NosalRocheteau.CompetingMedia.Bonds.illiquidRate_one
#print axioms NosalRocheteau.CompetingMedia.Bonds.illiquidRate_zero
#print axioms NosalRocheteau.CompetingMedia.Bonds.illiquidRate_pos_iff
#print axioms NosalRocheteau.CompetingMedia.Bonds.illiquidRate_strictAntiOn
#print axioms NosalRocheteau.CompetingMedia.Bonds.illiquidRate_mem
#print axioms NosalRocheteau.CompetingMedia.Bonds.phi_strictMonoOn_bonds
#print axioms NosalRocheteau.CompetingMedia.Bonds.phi_strictAntiOn_liquidity
#print axioms NosalRocheteau.CompetingMedia.Bonds.sqrt_isMaxOn_rate
#print axioms NosalRocheteau.CompetingMedia.Bonds.liquid_instance
#print axioms NosalRocheteau.CompetingMedia.Bonds.illiquid_instance
#print axioms NosalRocheteau.CompetingMedia.Bonds.illiquid_instance_foc
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.noCounterfeit_iff
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.Plan
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.Plan.mk
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.Plan.q
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.Plan.dm
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.Plan.db
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.Plan.b
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.Feasible
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.obj
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.IsCfEq
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.netValue
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.lam
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.mu
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.relPrice
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.obj_eq
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.u_le_u_cinv
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.obj_le_bound
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.obj_eq_of_pay
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.netValue_concaveOn
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.netValue_le_reduced
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.netValue_eq_reduced
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.netValue_le_of_isMaxOn
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.eq_of_netValue_le
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.ratio_eq_of_isMaxOn
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.IsCfEq.beta_mul_le
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.IsCfEq.pay_eq
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.IsCfEq.db_eq_of_lt
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.IsCfEq.netValue_le
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.IsCfEq.le_of_lt
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.IsCfEq.cf_binds
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.IsCfEq.cases
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.isCfEq_of_cases
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.IsCfEq.db_pos
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.isCfEq_iff_regime1
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.isCfEq_iff_regime2
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.isCfEq_iff_regime3
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.relPrice_regime3
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.existsUnique_isCfEq
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.lam_add_mu
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.IsCfEq.kkt
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.not_lam_mu_zero
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.relPrice_eq_max
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.relPrice_continuous
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.relPrice_antitone
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.relPrice_strictAntiOn
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.relPrice_lt_one_iff
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.IsCfEq.relPrice_eq
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.IsCfEq.bondRate_pos_iff
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.bondRate_eq_rate
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.IsCfEq.phi_lt_of_kappa_lt
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.IsCfEq.phi_kappa_zero
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.printed_db_zero_false
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.regime1_instance
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.regime2_instance
#print axioms NosalRocheteau.CompetingMedia.CounterfeitBonds.regime3_instance
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.Terms
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.Terms.mk
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.Terms.q
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.Terms.dm
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.Terms.db
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.Feasible1
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.values1
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.Ub
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.Feasible2
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.values2
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.Us
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.IsStep2Opt
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.exists_split
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.tioliSurplus_nonneg
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.tioliSurplus_le
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.isGreatest_values1
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.Ub_eq
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.Ub_eq_piecewise
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.step1_unique
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.exists_u_eq
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.u_injOn
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.seller_le_case1
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.seller_le_case2
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.isStep2Opt_iff_case1
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.isStep2Opt_iff_case2
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.step2_composition_not_unique
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.IsStep2Opt.buyer_eq_and_unique
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.IsStep2Opt.buyer_eq
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.IsStep2Opt.pareto
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.Us_nonneg
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.pairwiseObj
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.IsPairwiseEq
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.pairwiseObj_eq
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.pairwiseObj_eq_objective
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.isPairwiseEq_iff_isBondEq
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.isPairwiseEq_iff
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.existsUnique_isPairwiseEq
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.hasDerivAt_Ub_money
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.hasDerivAt_Ub_bonds
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.Ub_sqrt_instance
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.step2_case2_instance
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.step2_case1_instance
#print axioms NosalRocheteau.CompetingMedia.PairwiseTrade.pairwise_instance
