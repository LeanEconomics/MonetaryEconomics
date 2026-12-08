/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.PhaseLine
import NRMoneyInEquilibrium.Proportional
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Generalised Nash bargaining with a liquidity constraint

Nosal and Rocheteau (2011), Chapter 4, Section 4.2.2 "The Nash Solution", pp. 79–82,
eqs. (4.26)–(4.28) and (4.33).

**The payment schedule.** For buyer bargaining power `θ` let
`Θ(q) = θ u'(q)/(θ u'(q) + (1 − θ) c'(q))` (`Theta`) and
`z_θ(q) = (1 − Θ(q)) u(q) + Θ(q) c(q)` ((4.33), `zN`), which equals the printed form (4.28)
`[(1 − θ) c' u + θ u' c]/[θ u' + (1 − θ) c']` (`zN_eq_428`). The buyer's surplus is
`u − z_θ = Θ (u − c)` (`u_sub_zN`). Under `DMPrefs.Smooth`: `Θ(q*) = θ` (`Theta_qstar`), so
`z_θ(q*) = θ c(q*) + (1 − θ) u(q*)` is the unconstrained Nash payment `m*` (`zN_qstar`);
`Θ ∈ [0, 1]`, `Θ ≥ θ` on `(0, q*]`, and for `θ ∈ (0, 1)` `Θ` is strictly decreasing
(`Theta_strictAntiOn`; the book's "`Θ' < 0` for all `q`" needs `θ ∈ (0, 1)`: `Θ ≡ 1` for
`θ = 1` and `Θ ≡ 0` for `θ = 0`). `z_θ` is strictly increasing on `[0, q*]`
(`zN_strictMonoOn`, derivative-free). With second derivatives (`PhaseLine.C2Prefs`), `Θ` and
`z_θ` are differentiable with `Θ' = θ(1 − θ)(u''c' − u'c'')/(θu' + (1 − θ)c')² < 0` for
`θ ∈ (0, 1)` (`hasDerivAt_Theta`, `dTheta_eq`, `dTheta_neg`), `z_θ' > 0` on `(0, q*]`
(`dzN_pos`), and `z_θ'(q*) = u'(q*) − Θ'(q*)(u(q*) − c(q*)) > u'(q*)` for `θ < 1`
(`deriv_u_lt_dzN_qstar`): the buyer's surplus `u − z_θ` has negative derivative at `q*` and is
strictly larger just below `q*` than at `q*` (`nashSurplus_locally_decreasing`), and it is
strictly decreasing on `[q*, q̄]` (`nashSurplus_strictAntiOn`).

**The Nash solution with `d ≤ m` (4.26)–(4.28).** For `θ ∈ (0, 1]` the terms of trade
`q(z) = z_θ⁻¹(min(z, z_θ(q*)))`, `y(z) = z_θ(q(z))` form the `TradingProtocol` `nash`
(satiated at `z_θ(q*)`, monotone, continuous). For `θ ∈ (0, 1)` and every `z ≥ 0`, they maximise
the generalised Nash product `(u(q) − y)^θ (y − c(q))^(1−θ)` over the participation set with
`y ≤ z`, uniquely (`nash_isMaxOn`): if `z ≥ z_θ(q*)` the solution is the unconstrained
`(q*, m*)`; otherwise the constraint binds, `y = z`, and `z = z_θ(q)` (`nash_binds`). The proof
is a one-variable concavity argument along segments for the log Nash product (4.27) at the
first-order condition (4.28). For `θ = 1` the protocol is take-it-or-leave-it (`qN_one`,
`nashSb_one`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.NashLiquidity

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.Environment.Bargaining NosalRocheteau.MoneyInEquilibrium.Protocol
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.PhaseLine NosalRocheteau.MoneyInEquilibrium.Proportional
open NosalRocheteau.MoneyInEquilibrium.Proportional.Inverse

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), Ch 4, (4.33), p. 82: the buyer's effective share
`Θ(q) = θ u'(q)/(θ u'(q) + (1 − θ) c'(q))`. -/
noncomputable def Theta (θ q : ℝ) : ℝ :=
  θ * deriv P.u q / (θ * deriv P.u q + (1 - θ) * deriv P.c q)

/-- Nosal and Rocheteau (2011), Ch 4, (4.28) and (4.33), pp. 80–82: the Nash payment schedule
`z_θ(q) = (1 − Θ(q)) u(q) + Θ(q) c(q)`. -/
noncomputable def zN (θ q : ℝ) : ℝ := (1 - Theta P θ q) * P.u q + Theta P θ q * P.c q

variable {P} {θ : ℝ}

/-! ### Algebra of `Θ` and `z_θ` -/

/-- Nosal and Rocheteau (2011), Ch 4, (4.33), p. 82: the buyer's surplus is
`u(q) − z_θ(q) = Θ(q) (u(q) − c(q))`. -/
theorem u_sub_zN (θ q : ℝ) : P.u q - zN P θ q = Theta P θ q * P.surplus q := by
  unfold zN DMPrefs.surplus
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.33), p. 82: the seller's surplus is
`z_θ(q) − c(q) = (1 − Θ(q)) (u(q) − c(q))`. -/
theorem zN_sub_c (θ q : ℝ) : zN P θ q - P.c q = (1 - Theta P θ q) * P.surplus q := by
  unfold zN DMPrefs.surplus
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.28), p. 80: `z_θ(0) = 0`. -/
theorem zN_zero (θ : ℝ) : zN P θ 0 = 0 := by simp [zN, P.u_zero, P.c_zero]

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: with no bargaining power, `Θ = 0`. -/
theorem Theta_theta_zero (q : ℝ) : Theta P 0 q = 0 := by simp [Theta]

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: with no bargaining power, `z_0(q) = u(q)`. -/
theorem zN_theta_zero (q : ℝ) : zN P 0 q = P.u q := by simp [zN, Theta_theta_zero]

/-- Nosal and Rocheteau (2011), Ch 4, (4.28), p. 80: the denominator `θ u' + (1 − θ) c'` is
positive for `θ ∈ [0, 1]` and `q > 0`. -/
theorem Theta_den_pos (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    0 < θ * deriv P.u q + (1 - θ) * deriv P.c q := by
  have hu := hS.deriv_u_pos hq
  have hc := hS.deriv_c_pos hq
  rcases h0.lt_or_eq with h | h
  · have := mul_pos h hu
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ) hc.le
    linarith
  · subst h
    simpa using hc

/-- Nosal and Rocheteau (2011), Ch 4, (4.33), p. 82: `Θ = θR/(θR + 1 − θ)` with
`R = u'/c'`. -/
theorem Theta_eq_ratio (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    Theta P θ q = θ * ratio P q / (θ * ratio P q + (1 - θ)) := by
  have hc := (hS.deriv_c_pos hq).ne'
  unfold Theta ratio
  rw [show θ * (deriv P.u q / deriv P.c q) + (1 - θ) =
      (θ * deriv P.u q + (1 - θ) * deriv P.c q) / deriv P.c q by field_simp,
    mul_div_assoc', div_div_div_cancel_right₀ hc]

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `θR + 1 − θ > 0` for `θ ∈ [0, 1]`, `q > 0`. -/
theorem ratio_den_pos (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    0 < θ * ratio P q + (1 - θ) := by
  have hc := hS.deriv_c_pos hq
  have hd := Theta_den_pos hS h0 h1 hq
  have : θ * ratio P q + (1 - θ) =
      (θ * deriv P.u q + (1 - θ) * deriv P.c q) / deriv P.c q := by
    unfold ratio
    field_simp
  rw [this]
  exact div_pos hd hc

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: "it is easy to check that `Θ(q*) = θ`". -/
theorem Theta_qstar (hS : P.Smooth) : Theta P θ P.qstar = θ := by
  have hu := hS.deriv_u_pos P.qstar_pos
  unfold Theta
  rw [← hS.deriv_u_qstar, show θ * deriv P.u P.qstar + (1 - θ) * deriv P.u P.qstar =
    deriv P.u P.qstar by ring]
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `z_θ(q*) = θ c(q*) + (1 − θ) u(q*)`, the
unconstrained Nash payment `φ m*` of p. 80. -/
theorem zN_qstar (hS : P.Smooth) : zN P θ P.qstar = nashPayment P θ := by
  unfold zN nashPayment
  rw [Theta_qstar hS]

/-- Nosal and Rocheteau (2011), Ch 4, (4.28)–(4.33), pp. 80–82: the printed form (4.28),
`z_θ(q) = [(1 − θ) c'(q) u(q) + θ u'(q) c(q)]/[θ u'(q) + (1 − θ) c'(q)]`. -/
theorem zN_eq_428 (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    zN P θ q = ((1 - θ) * deriv P.c q * P.u q + θ * deriv P.u q * P.c q) /
      (θ * deriv P.u q + (1 - θ) * deriv P.c q) := by
  have hd := (Theta_den_pos hS h0 h1 hq).ne'
  unfold zN Theta
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `0 ≤ Θ ≤ 1` for `θ ∈ [0, 1]`, `q > 0`. -/
theorem Theta_mem (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    0 ≤ Theta P θ q ∧ Theta P θ q ≤ 1 := by
  have hd := Theta_den_pos hS h0 h1 hq
  have hu := hS.deriv_u_pos hq
  have hc := hS.deriv_c_pos hq
  refine ⟨div_nonneg (mul_nonneg h0 hu.le) hd.le, (div_le_one hd).mpr ?_⟩
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ) hc.le
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `Θ > 0` for `θ ∈ (0, 1]`. -/
theorem Theta_pos (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    0 < Theta P θ q :=
  div_pos (mul_pos h0 (hS.deriv_u_pos hq)) (Theta_den_pos hS h0.le h1 hq)

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `Θ < 1` for `θ ∈ [0, 1)`. -/
theorem Theta_lt_one (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ < 1) {q : ℝ} (hq : 0 < q) :
    Theta P θ q < 1 := by
  have hd := Theta_den_pos hS h0 h1.le hq
  refine (div_lt_one hd).mpr ?_
  have := mul_pos (by linarith : (0 : ℝ) < 1 - θ) (hS.deriv_c_pos hq)
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: with all the bargaining power, `Θ = 1`. -/
theorem Theta_theta_one (hS : P.Smooth) {q : ℝ} (hq : 0 < q) : Theta P 1 q = 1 := by
  have hu := (hS.deriv_u_pos hq).ne'
  unfold Theta
  simp only [sub_self, zero_mul, add_zero, one_mul]
  exact div_self hu

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: "if `θ = 1`, then `z_θ(q) = c(q)`" (on `q ≥ 0`). -/
theorem zN_theta_one (hS : P.Smooth) {q : ℝ} (hq : 0 ≤ q) : zN P 1 q = P.c q := by
  rcases hq.lt_or_eq with h | h
  · unfold zN
    rw [Theta_theta_one hS h]
    ring
  · rw [← h, zN_zero, P.c_zero]

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `Θ` is nonincreasing on `(0, ∞)` for
`θ ∈ [0, 1]`. -/
theorem Theta_antitoneOn (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    AntitoneOn (Theta P θ) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [Theta_eq_ratio hS hx, Theta_eq_ratio hS hy,
    div_le_div_iff₀ (ratio_den_pos hS h0 h1 hy) (ratio_den_pos hS h0 h1 hx)]
  have hR : ratio P y ≤ ratio P x := (ratio_strictAntiOn hS).antitoneOn hx hy hxy
  have := mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - θ)
  nlinarith [mul_le_mul_of_nonneg_left hR this]

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: "`Θ' < 0`": for `θ ∈ (0, 1)`, `Θ` is strictly
decreasing on `(0, ∞)`. -/
theorem Theta_strictAntiOn (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) :
    StrictAntiOn (Theta P θ) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [Theta_eq_ratio hS hx, Theta_eq_ratio hS hy,
    div_lt_div_iff₀ (ratio_den_pos hS h0.le h1.le hy) (ratio_den_pos hS h0.le h1.le hx)]
  have hR : ratio P y < ratio P x := ratio_strictAntiOn hS hx hy hxy
  have := mul_pos h0 (by linarith : (0 : ℝ) < 1 - θ)
  nlinarith [mul_lt_mul_of_pos_left hR this]

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `Θ(q) ≥ θ` for `0 < q ≤ q*` (as `u' ≥ c'`
there). -/
theorem theta_le_Theta (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q)
    (hqs : q ≤ P.qstar) : θ ≤ Theta P θ q := by
  have hR : 1 ≤ ratio P q := by
    rcases hqs.lt_or_eq with h | h
    · exact (one_lt_ratio hS hq h).le
    · rw [h, SteadyState.ratio_qstar hS]
  rw [Theta_eq_ratio hS hq, le_div_iff₀ (ratio_den_pos hS h0 h1 hq)]
  have := mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - θ)
  nlinarith [mul_le_mul_of_nonneg_left hR this]

/-- Nosal and Rocheteau (2011), Ch 4, p. 80: on `[0, q*]`, `c(q) ≤ z_θ(q) ≤ u(q)`: both
participate. -/
theorem c_le_zN_le_u (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 ≤ q)
    (hqs : q ≤ P.qstar) : P.c q ≤ zN P θ q ∧ zN P θ q ≤ P.u q := by
  have hS0 : 0 ≤ P.surplus q := by
    unfold DMPrefs.surplus
    linarith [c_le_u_of_le_qstar hq hqs]
  rcases hq.lt_or_eq with h | h
  · have hm := Theta_mem hS h0 h1 h
    constructor
    · have := zN_sub_c θ q (P := P)
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Theta P θ q) hS0]
    · have := u_sub_zN θ q (P := P)
      nlinarith [mul_nonneg hm.1 hS0]
  · rw [← h, zN_zero, P.u_zero, P.c_zero]
    exact ⟨le_rfl, le_rfl⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.28), p. 80: for `θ ∈ (0, 1]`, `z_θ` is strictly
increasing on `[0, q*]` (derivative-free: `z_θ(y) − z_θ(x) = (1 − Θ(x))(u(y) − u(x)) +
Θ(x)(c(y) − c(x)) + (Θ(x) − Θ(y))(u(y) − c(y))`). -/
theorem zN_strictMonoOn (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    StrictMonoOn (zN P θ) (Set.Icc 0 P.qstar) := by
  intro x hx y hy hxy
  have hy0 : 0 < y := hx.1.trans_lt hxy
  have hmy := Theta_mem hS h0.le h1 hy0
  have hpy := Theta_pos hS h0 h1 hy0
  rcases hx.1.lt_or_eq with hx0 | hx0
  · have hmx := Theta_mem hS h0.le h1 hx0
    have hpx := Theta_pos hS h0 h1 hx0
    have hΘ : Theta P θ y ≤ Theta P θ x := Theta_antitoneOn hS h0.le h1 hx0 hy0 hxy.le
    have hu := P.u_strictMonoOn (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) hxy
    have hc := P.c_strictMonoOn (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) hxy
    have hS0 : 0 ≤ P.u y - P.c y := by linarith [c_le_u_of_le_qstar hy.1 hy.2]
    have e : zN P θ y - zN P θ x = (1 - Theta P θ x) * (P.u y - P.u x) +
        Theta P θ x * (P.c y - P.c x) + (Theta P θ x - Theta P θ y) * (P.u y - P.c y) := by
      unfold zN
      ring
    have t1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Theta P θ x)
      (by linarith : (0 : ℝ) ≤ P.u y - P.u x)
    have t2 := mul_pos hpx (by linarith : (0 : ℝ) < P.c y - P.c x)
    have t3 := mul_nonneg (by linarith : (0 : ℝ) ≤ Theta P θ x - Theta P θ y) hS0
    linarith
  · rw [← hx0, zN_zero]
    unfold zN
    have := P.u_pos hy0
    have := P.c_pos hy0
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Theta P θ y) (P.u_pos hy0).le,
      mul_pos hpy (P.c_pos hy0)]

/-! ### Calculus of `Θ` and `z_θ` (second derivatives) -/

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `Θ` is continuous at `q > 0` (second-derivative
mixin `C2Prefs`). -/
theorem Theta_continuousAt (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : 0 < q) : ContinuousAt (Theta P θ) q := by
  have hu := (hC.hasDerivAt_deriv_u q hq).continuousAt
  have hc := (hC.hasDerivAt_deriv_c q hq).continuousAt
  exact (continuousAt_const.mul hu).div
    ((continuousAt_const.mul hu).add (continuousAt_const.mul hc)) (Theta_den_pos hS h0 h1 hq).ne'

/-- Nosal and Rocheteau (2011), Ch 4, (4.28), p. 80: `z_θ` is continuous on `[0, q*]`. -/
theorem zN_continuousOn (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ContinuousOn (zN P θ) (Set.Icc 0 P.qstar) := by
  intro q hq
  rcases hq.1.lt_or_eq with hpos | h0q
  · have hu : ContinuousAt P.u q := P.u_continuousOn.continuousAt (Ici_mem_nhds hpos)
    have hc : ContinuousAt P.c q := P.c_continuousOn.continuousAt (Ici_mem_nhds hpos)
    have hT := Theta_continuousAt hS hC h0 h1 hpos
    exact (((continuousAt_const.sub hT).mul hu).add (hT.mul hc)).continuousWithinAt
  · subst h0q
    have hsub : Set.Icc 0 P.qstar ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
    have hu : Tendsto P.u (𝓝[Set.Icc 0 P.qstar] 0) (𝓝 0) := by
      have := (P.u_continuousOn 0 (Set.mem_Ici.mpr le_rfl)).mono hsub
      rw [ContinuousWithinAt, P.u_zero] at this
      exact this
    have hc : Tendsto P.c (𝓝[Set.Icc 0 P.qstar] 0) (𝓝 0) := by
      have := (P.c_continuousOn 0 (Set.mem_Ici.mpr le_rfl)).mono hsub
      rw [ContinuousWithinAt, P.c_zero] at this
      exact this
    rw [ContinuousWithinAt, zN_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc hu ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (c_le_zN_le_u hS h0 h1 hx.1 hx.2).1
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (c_le_zN_le_u hS h0 h1 hx.1 hx.2).2

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: the derivative of `Θ` (quotient rule). -/
noncomputable def dTheta (P : DMPrefs) (hC : C2Prefs P) (θ q : ℝ) : ℝ :=
  (θ * hC.u2 q * (θ * deriv P.u q + (1 - θ) * deriv P.c q) -
    θ * deriv P.u q * (θ * hC.u2 q + (1 - θ) * hC.c2 q)) /
      (θ * deriv P.u q + (1 - θ) * deriv P.c q) ^ 2

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `Θ` is differentiable at `q > 0` with derivative
`dTheta`. -/
theorem hasDerivAt_Theta (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : 0 < q) : HasDerivAt (Theta P θ) (dTheta P hC θ q) q := by
  have hu := hC.hasDerivAt_deriv_u q hq
  have hc := hC.hasDerivAt_deriv_c q hq
  exact (hu.const_mul θ).div ((hu.const_mul θ).add (hc.const_mul (1 - θ)))
    (Theta_den_pos hS h0 h1 hq).ne'

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `Θ'(q) = θ(1 − θ)(u''c' − u'c'')/(θu' + (1 − θ)c')²`.
-/
theorem dTheta_eq (hC : C2Prefs P) (θ q : ℝ) :
    dTheta P hC θ q = θ * (1 - θ) * (hC.u2 q * deriv P.c q - deriv P.u q * hC.c2 q) /
      (θ * deriv P.u q + (1 - θ) * deriv P.c q) ^ 2 := by
  unfold dTheta
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `Θ' ≤ 0` for `θ ∈ [0, 1]`. -/
theorem dTheta_nonpos (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : 0 < q) : dTheta P hC θ q ≤ 0 := by
  rw [dTheta_eq]
  have hnum : hC.u2 q * deriv P.c q - deriv P.u q * hC.c2 q < 0 := by
    have := mul_neg_of_neg_of_pos (hC.u2_neg q hq) (hS.deriv_c_pos hq)
    have := mul_nonneg (hS.deriv_u_pos hq).le (hC.c2_nonneg hS hq)
    linarith
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h0 (by linarith)) hnum.le

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: "`Θ'(q) < 0` for all `q`", for `θ ∈ (0, 1)`. -/
theorem dTheta_neg (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1) {q : ℝ}
    (hq : 0 < q) : dTheta P hC θ q < 0 := by
  rw [dTheta_eq]
  have hnum : hC.u2 q * deriv P.c q - deriv P.u q * hC.c2 q < 0 := by
    have := mul_neg_of_neg_of_pos (hC.u2_neg q hq) (hS.deriv_c_pos hq)
    have := mul_nonneg (hS.deriv_u_pos hq).le (hC.c2_nonneg hS hq)
    linarith
  have hd := Theta_den_pos hS h0.le h1.le hq
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos h0 (by linarith)) hnum)
    (by positivity)

/-- Nosal and Rocheteau (2011), Ch 4, (4.32)–(4.33), pp. 81–82: the derivative of `z_θ`,
`u' − Θ'(u − c) − Θ(u' − c')`. -/
noncomputable def dzN (P : DMPrefs) (hC : C2Prefs P) (θ q : ℝ) : ℝ :=
  deriv P.u q - (dTheta P hC θ q * P.surplus q + Theta P θ q * (deriv P.u q - deriv P.c q))

/-- Nosal and Rocheteau (2011), Ch 4, (4.32), p. 81: `z_θ` is differentiable at `q > 0` with
derivative `dzN`. -/
theorem hasDerivAt_zN (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : 0 < q) : HasDerivAt (zN P θ) (dzN P hC θ q) q := by
  have hu := (hS.u_differentiableAt q hq).hasDerivAt
  have hc := (hS.c_differentiableAt q hq).hasDerivAt
  have hsur : HasDerivAt P.surplus (deriv P.u q - deriv P.c q) q := hu.sub hc
  have h := hu.sub ((hasDerivAt_Theta hS hC h0 h1 hq).mul hsur)
  have he : zN P θ = fun x => P.u x - Theta P θ x * P.surplus x :=
    funext fun x => by rw [← u_sub_zN]; ring
  rw [he]
  exact h

/-- Nosal and Rocheteau (2011), Ch 4, (4.32), p. 81: `z_θ'(q) > 0` on `(0, q*]` for
`θ ∈ [0, 1]`. -/
theorem dzN_pos (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : 0 < q) (hqs : q ≤ P.qstar) : 0 < dzN P hC θ q := by
  have hm := Theta_mem hS h0 h1 hq
  have hu := hS.deriv_u_pos hq
  have hc := hS.deriv_c_pos hq
  have hd := dTheta_nonpos hS hC h0 h1 hq
  have hS0 : 0 ≤ P.surplus q := by
    unfold DMPrefs.surplus
    linarith [c_le_u_of_le_qstar hq.le hqs]
  unfold dzN
  have t1 := mul_nonpos_of_nonpos_of_nonneg hd hS0
  have t2 : 0 < (1 - Theta P θ q) * deriv P.u q + Theta P θ q * deriv P.c q := by
    rcases hm.1.lt_or_eq with h | h
    · have := mul_pos h hc
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Theta P θ q) hu.le
      linarith
    · rw [← h]
      simpa using hu
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: `z_θ'(q*) = u'(q*) − Θ'(q*)(u(q*) − c(q*))`. -/
theorem dzN_qstar (hS : P.Smooth) (hC : C2Prefs P) (θ : ℝ) :
    dzN P hC θ P.qstar = deriv P.u P.qstar - dTheta P hC θ P.qstar * P.surplus P.qstar := by
  unfold dzN
  rw [hS.deriv_u_qstar]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: "`z_θ'(q*) > u'(q*)`" for `θ ∈ (0, 1)`. -/
theorem deriv_u_lt_dzN_qstar (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1) :
    deriv P.u P.qstar < dzN P hC θ P.qstar := by
  rw [dzN_qstar hS hC]
  have := mul_neg_of_neg_of_pos (dTheta_neg hS hC h0 h1 P.qstar_pos) P.surplus_qstar_pos
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: the buyer's surplus `u − z_θ` has derivative
`Θ'(q*)(u(q*) − c(q*)) < 0` at `q*` (for `θ ∈ (0, 1)`). -/
theorem hasDerivAt_nashSurplus_qstar (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) : HasDerivAt (fun q => P.u q - zN P θ q)
      (dTheta P hC θ P.qstar * P.surplus P.qstar) P.qstar := by
  have h := ((hS.u_differentiableAt _ P.qstar_pos).hasDerivAt).sub
    (hasDerivAt_zN hS hC h0 h1 P.qstar_pos)
  rw [dzN_qstar hS hC] at h
  convert h using 1
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 82 (local sign of a derivative): if `F'(x) = D < 0`,
then for some `ε > 0`, `F(y) > F(x)` on `(x − ε, x)` and `F(y) < F(x)` on `(x, x + ε)`. -/
theorem locally_decreasing_of_hasDerivAt_neg {F : ℝ → ℝ} {D x : ℝ} (hF : HasDerivAt F D x)
    (hD : D < 0) : ∃ ε > 0, (∀ y ∈ Set.Ioo (x - ε) x, F x < F y) ∧
      (∀ y ∈ Set.Ioo x (x + ε), F y < F x) := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hF
  have hev : ∀ᶠ y in 𝓝[≠] x, slope F x y < 0 := ht.eventually (Iio_mem_nhds hD)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, h⟩ := hev
  refine ⟨ε, hε, fun y hy => ?_, fun y hy => ?_⟩
  · have hd : dist y x < ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
    have hs := h hd (show y ∈ ({x} : Set ℝ)ᶜ from fun h' => by
      rw [Set.mem_singleton_iff] at h'; linarith [hy.2])
    rw [slope_def_field] at hs
    have := (div_neg_iff.mp hs)
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · linarith [hy.2]
  · have hd : dist y x < ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
    have hs := h hd (show y ∈ ({x} : Set ℝ)ᶜ from fun h' => by
      rw [Set.mem_singleton_iff] at h'; linarith [hy.1])
    rw [slope_def_field] at hs
    have := (div_neg_iff.mp hs)
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith [hy.1]
    · linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: "as `q` approaches `q*`, the buyer's surplus,
`u(q) − z_θ(q)`, falls": for `θ ∈ (0, 1)` the buyer's surplus is larger just below `q*` and
smaller just above `q*` than at `q*`. -/
theorem nashSurplus_locally_decreasing (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ)
    (h1 : θ < 1) : ∃ ε > 0,
      (∀ q ∈ Set.Ioo (P.qstar - ε) P.qstar,
        P.u P.qstar - zN P θ P.qstar < P.u q - zN P θ q) ∧
      (∀ q ∈ Set.Ioo P.qstar (P.qstar + ε), P.u q - zN P θ q < P.u P.qstar - zN P θ P.qstar) :=
  locally_decreasing_of_hasDerivAt_neg (hasDerivAt_nashSurplus_qstar hS hC h0.le h1.le)
    (mul_neg_of_neg_of_pos (dTheta_neg hS hC h0 h1 P.qstar_pos) P.surplus_qstar_pos)

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: for `θ ∈ (0, 1)` the buyer's Nash surplus
`Θ (u − c)` is strictly decreasing on `[q*, q̄]` (derivative-free). -/
theorem nashSurplus_strictAntiOn (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) :
    StrictAntiOn (fun q => P.u q - zN P θ q) (Set.Icc P.qstar P.qbar) := by
  intro x hx y hy hxy
  simp only [u_sub_zN]
  have hx0 : 0 < x := P.qstar_pos.trans_le hx.1
  have hy0 : 0 < y := hx0.trans hxy
  have hΘ := Theta_strictAntiOn hS h0 h1 hx0 hy0 hxy
  have hpy := Theta_pos hS h0 h1.le hy0
  have hSx : 0 < P.surplus x := P.surplus_pos hx0 (hxy.trans_le hy.2)
  have hSy : 0 ≤ P.surplus y := by
    rcases hy.2.lt_or_eq with h | h
    · exact (P.surplus_pos hy0 h).le
    · rw [h, P.surplus_qbar]
  have hSxy : P.surplus y ≤ P.surplus x :=
    P.surplus_strictAntiOn.antitoneOn hx.1 (hx.1.trans hxy.le) hxy.le
  have := mul_le_mul_of_nonneg_left hSxy hpy.le
  have := mul_lt_mul_of_pos_right hΘ hSx
  linarith

/-! ### The Nash solution as a trading protocol -/

variable (P) in
/-- Nosal and Rocheteau (2011), Ch 4, (4.28), p. 80: the Nash quantity bought with real
balances `z`: `q*` if `z ≥ z_θ(q*)`, `z_θ⁻¹(z)` otherwise. -/
noncomputable def qN (θ z : ℝ) : ℝ := invQ (zN P θ) P.qstar z

variable (P) in
/-- Nosal and Rocheteau (2011), Ch 4, (4.29)–(4.30), p. 81: the buyer's surplus under Nash
bargaining, `u(q(z)) − z_θ(q(z))`. -/
noncomputable def nashSb (θ z : ℝ) : ℝ := P.u (qN P θ z) - zN P θ (qN P θ z)

/-- Nosal and Rocheteau (2011), Ch 4, p. 80: `0 ≤ q(z) ≤ q*`. -/
theorem qN_mem (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) (z : ℝ) :
    qN P θ z ∈ Set.Icc 0 P.qstar :=
  invQ_mem P.qstar_pos (zN_continuousOn hS hC h0.le h1) (zN_zero θ) z

/-- Nosal and Rocheteau (2011), Ch 4, (4.28), p. 80: the payment is
`z_θ(q(z)) = min(z, z_θ(q*))` for `z ≥ 0`. -/
theorem zN_qN (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    zN P θ (qN P θ z) = min z (zN P θ P.qstar) := by
  have hpos : 0 < zN P θ P.qstar := by
    have := zN_strictMonoOn hS h0 h1 ⟨le_rfl, P.qstar_pos.le⟩ ⟨P.qstar_pos.le, le_rfl⟩
      P.qstar_pos
    rwa [zN_zero] at this
  rw [qN, f_invQ P.qstar_pos (zN_strictMonoOn hS h0 h1) (zN_continuousOn hS hC h0.le h1)
    (zN_zero θ), max_eq_right (le_min hz hpos.le)]

/-- Nosal and Rocheteau (2011), Ch 4, p. 80: `q(z) = q*` for `z ≥ z_θ(q*) = φ m*`. -/
theorem qN_of_le (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {z : ℝ}
    (hz : zN P θ P.qstar ≤ z) : qN P θ z = P.qstar :=
  invQ_of_le P.qstar_pos (zN_strictMonoOn hS h0 h1) (zN_zero θ) hz

/-- Nosal and Rocheteau (2011), Ch 4, (4.28), p. 80: `q(z_θ(q)) = q` for `q ∈ [0, q*]`. -/
theorem qN_zN (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : q ∈ Set.Icc 0 P.qstar) : qN P θ (zN P θ q) = q :=
  invQ_f P.qstar_pos (zN_strictMonoOn hS h0 h1) (zN_continuousOn hS hC h0.le h1) (zN_zero θ) hq

/-- Nosal and Rocheteau (2011), Ch 4, p. 80: `q(z)` is nondecreasing and continuous. -/
theorem qN_monotone_continuous (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    Monotone (qN P θ) ∧ Continuous (qN P θ) :=
  ⟨invQ_monotone P.qstar_pos (zN_strictMonoOn hS h0 h1) (zN_continuousOn hS hC h0.le h1)
      (zN_zero θ),
    invQ_continuous P.qstar_pos (zN_strictMonoOn hS h0 h1) (zN_continuousOn hS hC h0.le h1)
      (zN_zero θ)⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 80: `q(z)` is strictly increasing on
`[0, z_θ(q*)]`. -/
theorem qN_strictMonoOn (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    StrictMonoOn (qN P θ) (Set.Icc 0 (zN P θ P.qstar)) :=
  invQ_strictMonoOn P.qstar_pos (zN_strictMonoOn hS h0 h1) (zN_continuousOn hS hC h0.le h1)
    (zN_zero θ)

/-- Nosal and Rocheteau (2011), Ch 4, (4.26)–(4.28), pp. 79–80: generalised Nash bargaining with
the liquidity constraint as a `TradingProtocol`, for every `θ ∈ (0, 1]`. -/
noncomputable def nash (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    TradingProtocol P where
  q := qN P θ
  d z := zN P θ (qN P θ z)
  q_nonneg z _ := (qN_mem hS hC h0 h1 z).1
  d_le _ hz := by rw [zN_qN hS hC h0 h1 hz]; exact min_le_left _ _
  seller_ir z _ := (c_le_zN_le_u hS h0.le h1 (qN_mem hS hC h0 h1 z).1 (qN_mem hS hC h0 h1 z).2).1
  buyer_ir z _ := (c_le_zN_le_u hS h0.le h1 (qN_mem hS hC h0 h1 z).1 (qN_mem hS hC h0 h1 z).2).2

/-- Nosal and Rocheteau (2011), Ch 4, (4.30), p. 81: the buyer's surplus of `nash` is
`nashSb`. -/
theorem nash_Sb (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) (z : ℝ) :
    (nash hS hC h0 h1).Sb z = nashSb P θ z := rfl

/-- Nosal and Rocheteau (2011), Ch 4, (4.33), p. 82: the Nash buyer surplus is
`Θ(q(z)) (u − c)(q(z))`. -/
theorem nashSb_eq (θ z : ℝ) : nashSb P θ z = Theta P θ (qN P θ z) * P.surplus (qN P θ z) :=
  u_sub_zN θ _

/-- Nosal and Rocheteau (2011), Ch 4, p. 80: the Nash protocol is satiated at
`z_θ(q*) = φ m*`. -/
theorem nash_satiates (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    (nash hS hC h0 h1).SatiatesAt (zN P θ P.qstar) := fun z hz => by
  change qN P θ z = P.qstar ∧ zN P θ (qN P θ z) = zN P θ (qN P θ (zN P θ P.qstar))
  rw [qN_of_le hS h0 h1 hz, qN_of_le hS h0 h1 le_rfl]
  exact ⟨rfl, rfl⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 80: the Nash terms of trade are monotone and
continuous in real balances. -/
theorem nash_qMonotone_termsContinuous (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ)
    (h1 : θ ≤ 1) : (nash hS hC h0 h1).QMonotone ∧ (nash hS hC h0 h1).TermsContinuous := by
  obtain ⟨hm, hc⟩ := qN_monotone_continuous hS hC h0 h1
  refine ⟨hm.monotoneOn _, hc.continuousOn, ?_⟩
  exact (zN_continuousOn hS hC h0.le h1).comp hc.continuousOn fun z _ => qN_mem hS hC h0 h1 z

/-- Nosal and Rocheteau (2011), Ch 4, p. 81 and Ch 2, p. 36: for `θ = 1` the Nash quantity is
the take-it-or-leave-it quantity. -/
theorem qN_one (hS : P.Smooth) (hC : C2Prefs P) {z : ℝ} (hz : 0 ≤ z) : qN P 1 z = tq P z := by
  have hm := qN_mem hS hC one_pos le_rfl z
  have hzq : zN P 1 P.qstar = P.c P.qstar := zN_theta_one hS P.qstar_pos.le
  rcases le_or_gt (P.c P.qstar) z with h | h
  · rw [qN_of_le hS one_pos le_rfl (by rw [hzq]; exact h), tq_of_le h]
  · rw [tq_of_lt h]
    have hc := zN_qN hS hC one_pos le_rfl hz
    rw [hzq, min_eq_left h.le, zN_theta_one hS hm.1] at hc
    rw [← P.cinv_c hm.1, hc]

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: for `θ = 1` the Nash surplus is the
take-it-or-leave-it surplus `TakeItOrLeaveIt.tS` on `[0, ∞)`. -/
theorem nashSb_one (hS : P.Smooth) (hC : C2Prefs P) {z : ℝ} (hz : 0 ≤ z) :
    nashSb P 1 z = tS P z := by
  rw [nashSb, qN_one hS hC hz, zN_theta_one hS (tq_nonneg z)]
  rfl

/-! ### The Nash bargaining problem with `d ≤ m` (4.26)–(4.27) -/

variable (P) in
/-- Nosal and Rocheteau (2011), Ch 4, (4.26), p. 79: the constraints of the Nash problem with real
balances `z`: participation of both (`IRFeasible`) and the liquidity constraint `y ≤ z`. -/
def NashFeasible (z q y : ℝ) : Prop := IRFeasible P q y ∧ y ≤ z

variable (P) in
/-- Nosal and Rocheteau (2011), Ch 4, (4.27), p. 80: the log Nash product
`θ ln(u(q) − y) + (1 − θ) ln(y − c(q))`. -/
noncomputable def logNash (θ q y : ℝ) : ℝ :=
  θ * Real.log (P.u q - y) + (1 - θ) * Real.log (y - P.c q)

/-- Nosal and Rocheteau (2011), Ch 4, (4.26)–(4.27), p. 80: where both surpluses are positive the
Nash product is `exp` of the log Nash product. -/
theorem nashProduct_eq_exp {q y : ℝ} (ha : 0 < P.u q - y) (hb : 0 < y - P.c q) :
    nashProduct P θ q y = Real.exp (logNash P θ q y) := by
  unfold nashProduct logNash
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_add]
  ring_nf

/-- Nosal and Rocheteau (2011), Ch 4, (4.27)–(4.28), p. 80: the first-order condition in `q`
of (4.27) holds at `y = z_θ(q)`: `θ u'(q)(z − c(q)) = (1 − θ) c'(q)(u(q) − z)`. -/
theorem foc_428 (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    θ * deriv P.u q * (zN P θ q - P.c q) = (1 - θ) * deriv P.c q * (P.u q - zN P θ q) := by
  rw [u_sub_zN, zN_sub_c]
  have hd := (Theta_den_pos hS h0 h1 hq).ne'
  unfold Theta
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.26)–(4.28), p. 80 (the key step): for `θ ∈ (0, 1)`,
`0 < q₀ < q*` and `z = z_θ(q₀)`, every `(q, y)` with positive surpluses and `y ≤ z` has a log
Nash product at most that of `(q₀, z)`. Proof: along the segment from `(q₀, z)` to `(q, y)` the
log Nash product is above its chord (concavity of `u`, `−c`, `log`), and its derivative at
`(q₀, z)` is `(y − z)((1 − θ)/(z − c) − θ/(u − z)) ≤ 0` by (4.28) and `Θ(q₀) ≥ θ`. -/
theorem logNash_le (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {q₀ : ℝ} (hq₀ : 0 < q₀)
    (hqs : q₀ < P.qstar) {q y : ℝ} (hq : 0 ≤ q) (ha : 0 < P.u q - y) (hb : 0 < y - P.c q)
    (hy : y ≤ zN P θ q₀) : logNash P θ q y ≤ logNash P θ q₀ (zN P θ q₀) := by
  set z := zN P θ q₀ with hz
  have hS0 : 0 < P.surplus q₀ := P.surplus_pos hq₀ (hqs.trans P.qstar_lt_qbar)
  have hΘ0 := Theta_pos hS h0 h1.le hq₀
  have hΘ1 := Theta_lt_one hS h0.le h1 hq₀
  have ha0 : 0 < P.u q₀ - z := by rw [hz, u_sub_zN]; positivity
  have hb0 : 0 < z - P.c q₀ := by
    rw [hz, zN_sub_c]
    exact mul_pos (by linarith) hS0
  set g : ℝ → ℝ := fun t => logNash P θ (q₀ + t * (q - q₀)) (z + t * (y - z)) with hg
  have hg0 : g 0 = logNash P θ q₀ z := by
    change logNash P θ (q₀ + 0 * (q - q₀)) (z + 0 * (y - z)) = _
    simp only [zero_mul, add_zero]
  have hg1 : g 1 = logNash P θ q y := by
    change logNash P θ (q₀ + 1 * (q - q₀)) (z + 1 * (y - z)) = _
    simp only [one_mul, add_sub_cancel]
  -- the chord inequality
  have hchord : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (1 - t) * g 0 + t * g 1 ≤ g t := by
    intro t ht
    have ht0 : 0 ≤ 1 - t := by linarith [ht.2]
    have hqt : q₀ + t * (q - q₀) = (1 - t) * q₀ + t * q := by ring
    have hyt : z + t * (y - z) = (1 - t) * z + t * y := by ring
    have hu := P.u_strictConcaveOn.concaveOn.2 (Set.mem_Ici.mpr hq₀.le) (Set.mem_Ici.mpr hq)
      ht0 ht.1.le (by ring)
    have hc := P.c_convexOn.2 (Set.mem_Ici.mpr hq₀.le) (Set.mem_Ici.mpr hq) ht0 ht.1.le
      (by ring)
    simp only [smul_eq_mul] at hu hc
    have hA : (1 - t) * (P.u q₀ - z) + t * (P.u q - y) ≤
        P.u (q₀ + t * (q - q₀)) - (z + t * (y - z)) := by rw [hqt, hyt]; linarith
    have hB : (1 - t) * (z - P.c q₀) + t * (y - P.c q) ≤
        z + t * (y - z) - P.c (q₀ + t * (q - q₀)) := by rw [hqt, hyt]; linarith
    have hApos : 0 < (1 - t) * (P.u q₀ - z) + t * (P.u q - y) := by
      have := mul_pos ht.1 ha
      have := mul_nonneg ht0 ha0.le
      linarith
    have hBpos : 0 < (1 - t) * (z - P.c q₀) + t * (y - P.c q) := by
      have := mul_pos ht.1 hb
      have := mul_nonneg ht0 hb0.le
      linarith
    have hlA := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr ha0) (Set.mem_Ioi.mpr ha)
      ht0 ht.1.le (by ring)
    have hlB := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hb0) (Set.mem_Ioi.mpr hb)
      ht0 ht.1.le (by ring)
    simp only [smul_eq_mul] at hlA hlB
    have hlA' := hlA.trans (Real.log_le_log hApos hA)
    have hlB' := hlB.trans (Real.log_le_log hBpos hB)
    rw [hg0, hg1]
    change (1 - t) * logNash P θ q₀ z + t * logNash P θ q y ≤
      logNash P θ (q₀ + t * (q - q₀)) (z + t * (y - z))
    unfold logNash
    nlinarith [mul_le_mul_of_nonneg_left hlA' h0.le,
      mul_le_mul_of_nonneg_left hlB' (by linarith : (0 : ℝ) ≤ 1 - θ)]
  -- the derivative at `t = 0`
  have hφ : HasDerivAt (fun t : ℝ => q₀ + t * (q - q₀)) (q - q₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (q - q₀)).const_add q₀
  have hψ : HasDerivAt (fun t : ℝ => z + t * (y - z)) (y - z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - z)).const_add z
  have hu' : HasDerivAt P.u (deriv P.u q₀) ((fun t : ℝ => q₀ + t * (q - q₀)) 0) := by
    simp only [zero_mul, add_zero]
    exact (hS.u_differentiableAt q₀ hq₀).hasDerivAt
  have hc' : HasDerivAt P.c (deriv P.c q₀) ((fun t : ℝ => q₀ + t * (q - q₀)) 0) := by
    simp only [zero_mul, add_zero]
    exact (hS.c_differentiableAt q₀ hq₀).hasDerivAt
  have hA' := (hu'.comp 0 hφ).sub hψ
  have hB' := hψ.sub (hc'.comp 0 hφ)
  have hlA := hA'.log (by
    simp only [Pi.sub_apply, Function.comp_apply, zero_mul, add_zero]; exact ha0.ne')
  have hlB := hB'.log (by
    simp only [Pi.sub_apply, Function.comp_apply, zero_mul, add_zero]; exact hb0.ne')
  have hgd := (hlA.const_mul θ).add (hlB.const_mul (1 - θ))
  simp only [Pi.sub_apply, Function.comp_apply, zero_mul, add_zero] at hgd
  set D := θ * ((deriv P.u q₀ * (q - q₀) - (y - z)) / (P.u q₀ - z)) +
    (1 - θ) * ((y - z - deriv P.c q₀ * (q - q₀)) / (z - P.c q₀)) with hD
  -- the derivative is nonpositive
  have hfoc := foc_428 hS h0.le h1.le hq₀
  rw [← hz] at hfoc
  have hwedge : θ * (z - P.c q₀) ≤ (1 - θ) * (P.u q₀ - z) := by
    rw [hz, u_sub_zN, zN_sub_c]
    have := theta_le_Theta hS h0.le h1.le hq₀ hqs.le
    nlinarith [mul_le_mul_of_nonneg_right this hS0.le]
  have hDle : D ≤ 0 := by
    have e : D = ((q - q₀) * (θ * deriv P.u q₀ * (z - P.c q₀) -
        (1 - θ) * deriv P.c q₀ * (P.u q₀ - z)) +
        (y - z) * ((1 - θ) * (P.u q₀ - z) - θ * (z - P.c q₀))) /
          ((P.u q₀ - z) * (z - P.c q₀)) := by
      rw [hD]
      field_simp
      ring
    rw [e, hfoc, sub_self, mul_zero, zero_add]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_pos ha0 hb0).le
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  -- conclude from the chord inequality and the derivative
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hgd).mono_left
    (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht => ht.ne'))
  have hge : g 1 - g 0 ≤ D := by
    refine ge_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hc := hchord t ⟨ht.1, ht.2.le⟩
    rw [slope_def_field, sub_zero, le_div_iff₀ ht.1]
    change (g 1 - g 0) * t ≤ g t - g 0
    linarith
  rw [← hg1, ← hg0]
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.26)–(4.28), p. 80: strict version of `logNash_le`:
equality only at `(q₀, z_θ(q₀))` (strict concavity of `u` and `log`). -/
theorem logNash_lt (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ < 1) {q₀ : ℝ} (hq₀ : 0 < q₀)
    (hqs : q₀ < P.qstar) {q y : ℝ} (hq : 0 ≤ q) (ha : 0 < P.u q - y) (hb : 0 < y - P.c q)
    (hy : y ≤ zN P θ q₀) (hne : q ≠ q₀ ∨ y ≠ zN P θ q₀) :
    logNash P θ q y < logNash P θ q₀ (zN P θ q₀) := by
  set z := zN P θ q₀ with hz
  have hS0 : 0 < P.surplus q₀ := P.surplus_pos hq₀ (hqs.trans P.qstar_lt_qbar)
  have ha0 : 0 < P.u q₀ - z := by
    rw [hz, u_sub_zN]
    exact mul_pos (Theta_pos hS h0 h1.le hq₀) hS0
  have hb0 : 0 < z - P.c q₀ := by
    rw [hz, zN_sub_c]
    exact mul_pos (by linarith [Theta_lt_one hS h0.le h1 hq₀]) hS0
  have hu := P.u_strictConcaveOn.concaveOn.2 (Set.mem_Ici.mpr hq₀.le) (Set.mem_Ici.mpr hq)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hc := P.c_convexOn.2 (Set.mem_Ici.mpr hq₀.le) (Set.mem_Ici.mpr hq)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hu hc
  have hqm : 0 ≤ (1 / 2 * q₀ + 1 / 2 * q) := by positivity
  have hAm : (1 / 2) * (P.u q₀ - z) + (1 / 2) * (P.u q - y) ≤
      P.u (1 / 2 * q₀ + 1 / 2 * q) - (1 / 2 * z + 1 / 2 * y) := by linarith
  have hBm : (1 / 2) * (z - P.c q₀) + (1 / 2) * (y - P.c q) ≤
      (1 / 2 * z + 1 / 2 * y) - P.c (1 / 2 * q₀ + 1 / 2 * q) := by linarith
  have hAmp : 0 < (1 / 2) * (P.u q₀ - z) + (1 / 2) * (P.u q - y) := by positivity
  have hBmp : 0 < (1 / 2) * (z - P.c q₀) + (1 / 2) * (y - P.c q) := by positivity
  have hweak := logNash_le hS h0 h1 hq₀ hqs hqm (by linarith) (by linarith)
    (by linarith : (1 / 2 * z + 1 / 2 * y) ≤ z)
  rw [← hz] at hweak
  -- the strict midpoint inequality for the `θ ln (u − y)` term
  have hstrict : (1 / 2) * Real.log (P.u q₀ - z) + (1 / 2) * Real.log (P.u q - y) <
      Real.log (P.u (1 / 2 * q₀ + 1 / 2 * q) - (1 / 2 * z + 1 / 2 * y)) := by
    by_cases hqq : q = q₀
    · have hyne : y ≠ z := by
        rcases hne with h | h
        · exact absurd hqq h
        · exact h
      have hane : P.u q₀ - z ≠ P.u q - y := by
        rw [hqq]
        intro h
        exact hyne (by linarith)
      have hl := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr ha0) (Set.mem_Ioi.mpr ha) hane
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hl
      exact hl.trans_le (Real.log_le_log hAmp hAm)
    · have hus := P.u_strictConcaveOn.2 (Set.mem_Ici.mpr hq₀.le) (Set.mem_Ici.mpr hq)
        (Ne.symm hqq) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)
      simp only [smul_eq_mul] at hus
      have hlt : (1 / 2) * (P.u q₀ - z) + (1 / 2) * (P.u q - y) <
          P.u (1 / 2 * q₀ + 1 / 2 * q) - (1 / 2 * z + 1 / 2 * y) := by linarith
      have hl := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr ha0) (Set.mem_Ioi.mpr ha)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hl
      exact hl.trans_lt (Real.log_lt_log hAmp hlt)
  have hlB := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hb0) (Set.mem_Ioi.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlB
  have hlB' := hlB.trans (Real.log_le_log hBmp hBm)
  unfold logNash at hweak ⊢
  nlinarith [mul_lt_mul_of_pos_left hstrict h0,
    mul_le_mul_of_nonneg_left hlB' (by linarith : (0 : ℝ) ≤ 1 - θ)]

/-- Nosal and Rocheteau (2011), Ch 4, (4.26)–(4.28), pp. 79–80 (T4.15): for `θ ∈ (0, 1)` and real
balances `z ≥ 0`, `(q(z), z_θ(q(z)))` is feasible and maximises the generalised Nash product over
the participation set with `y ≤ z`, and it is the unique maximiser. -/
theorem nash_isMaxOn (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1) {z : ℝ}
    (hz : 0 ≤ z) :
    NashFeasible P z (qN P θ z) (zN P θ (qN P θ z)) ∧
      ∀ q y, NashFeasible P z q y →
        nashProduct P θ q y ≤ nashProduct P θ (qN P θ z) (zN P θ (qN P θ z)) ∧
        (nashProduct P θ q y = nashProduct P θ (qN P θ z) (zN P θ (qN P θ z)) →
          q = qN P θ z ∧ y = zN P θ (qN P θ z)) := by
  have hm := qN_mem hS hC h0 h1.le z
  have hcu := c_le_zN_le_u hS h0.le h1.le hm.1 hm.2
  have hfeas : NashFeasible P z (qN P θ z) (zN P θ (qN P θ z)) :=
    ⟨⟨hm.1, hcu.2, hcu.1⟩, by rw [zN_qN hS hC h0 h1.le hz]; exact min_le_left _ _⟩
  refine ⟨hfeas, fun q y hf => ?_⟩
  obtain ⟨⟨hq, hyu, hcy⟩, hyz⟩ := hf
  rcases le_or_gt (zN P θ P.qstar) z with hzb | hzb
  · -- the liquidity constraint is slack: the unconstrained solution `(q*, m*)`
    rw [qN_of_le hS h0 h1.le hzb, zN_qstar hS]
    exact ⟨nashProduct_le P h0.le h1.le ⟨hq, hyu, hcy⟩,
      fun he => (nashProduct_eq_max_iff P h0.le h1.le ⟨hq, hyu, hcy⟩).mp he⟩
  rcases hz.lt_or_eq with hzpos | hz0
  · -- the liquidity constraint binds
    have hzq : zN P θ (qN P θ z) = z := by rw [zN_qN hS hC h0 h1.le hz, min_eq_left hzb.le]
    have hq0 : 0 < qN P θ z := by
      rcases hm.1.lt_or_eq with h | h
      · exact h
      · rw [← h, zN_zero] at hzq
        linarith
    have hqs : qN P θ z < P.qstar := by
      rcases hm.2.lt_or_eq with h | h
      · exact h
      · rw [h] at hzq
        linarith
    rw [hzq]
    have hpos := hzq ▸ (show 0 < P.u (qN P θ z) - zN P θ (qN P θ z) by
      rw [u_sub_zN]
      exact mul_pos (Theta_pos hS h0 h1.le hq0) (P.surplus_pos hq0 (hqs.trans P.qstar_lt_qbar)))
    have hpos' : 0 < z - P.c (qN P θ z) := by
      have e : z - P.c (qN P θ z) = zN P θ (qN P θ z) - P.c (qN P θ z) := by rw [hzq]
      rw [e, zN_sub_c]
      exact mul_pos (by linarith [Theta_lt_one hS h0.le h1 hq0])
        (P.surplus_pos hq0 (hqs.trans P.qstar_lt_qbar))
    rw [nashProduct_eq_exp hpos hpos']
    have hyz' : y ≤ zN P θ (qN P θ z) := by rw [hzq]; exact hyz
    rcases (sub_nonneg.mpr hyu).lt_or_eq with ha | ha
    · rcases (sub_nonneg.mpr hcy).lt_or_eq with hb | hb
      · rw [nashProduct_eq_exp ha hb]
        have hle := logNash_le hS h0 h1 hq0 hqs hq ha hb hyz'
        rw [hzq] at hle
        refine ⟨Real.exp_le_exp.mpr hle, fun he => ?_⟩
        by_contra hne
        have hne' : q ≠ qN P θ z ∨ y ≠ zN P θ (qN P θ z) := by
          rw [hzq]
          by_cases hqq : q = qN P θ z
          · exact Or.inr fun hy' => hne ⟨hqq, hy'⟩
          · exact Or.inl hqq
        have hlt := logNash_lt hS h0 h1 hq0 hqs hq ha hb hyz' hne'
        rw [hzq] at hlt
        exact absurd (Real.exp_injective he) (ne_of_lt hlt)
      · have h0' : nashProduct P θ q y = 0 := by
          unfold nashProduct
          rw [← hb, Real.zero_rpow (by linarith), mul_zero]
        rw [h0']
        exact ⟨(Real.exp_pos _).le, fun he => absurd he.symm (Real.exp_pos _).ne'⟩
    · have h0' : nashProduct P θ q y = 0 := by
        unfold nashProduct
        rw [← ha, Real.zero_rpow h0.ne', zero_mul]
      rw [h0']
      exact ⟨(Real.exp_pos _).le, fun he => absurd he.symm (Real.exp_pos _).ne'⟩
  · -- `z = 0`: the only feasible agreement is no trade
    subst hz0
    have hy0 : y = 0 := le_antisymm hyz ((P.c_nonneg hq).trans hcy)
    have hq0 : q = 0 := by
      by_contra hne
      have := P.c_pos (lt_of_le_of_ne hq (Ne.symm hne))
      linarith
    have hqN : qN P θ 0 = 0 := by simp only [qN, invQ, le_refl, ↓reduceIte]
    rw [hqN, zN_zero, hq0, hy0]
    exact ⟨le_rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 80: "if `m < m*`, then the constraint `d ≤ m` binds,
meaning `d = m`", and then `φ m = z_θ(q)` (4.28); if `m ≥ m*` the solution is `(q*, m*)`. -/
theorem nash_binds (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {z : ℝ}
    (hz : 0 ≤ z) :
    (z < zN P θ P.qstar → zN P θ (qN P θ z) = z) ∧
      (zN P θ P.qstar ≤ z → qN P θ z = P.qstar ∧ zN P θ (qN P θ z) = nashPayment P θ) := by
  refine ⟨fun h => by rw [zN_qN hS hC h0 h1 hz, min_eq_left h.le], fun h => ?_⟩
  rw [qN_of_le hS h0 h1 h, zN_qstar hS]
  exact ⟨rfl, rfl⟩

end NosalRocheteau.MoneyInEquilibrium.NashLiquidity
