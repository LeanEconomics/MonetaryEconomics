/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.PortfolioLink
import NRMoneyInEquilibrium.SteadyState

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
