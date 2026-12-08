/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NROptimumQuantity.FriedmanRule
import NRMoneyInEquilibrium.NashDemand
import NRMoneyInEquilibrium.Proportional
import NRMoneyInEquilibrium.Walrasian
import NRMoneyInEquilibrium.CompetitivePosting

/-!
# The Friedman rule and the first best under other trading protocols

Nosal and Rocheteau (2011), Chapter 6, Section 6.3 "Friedman Rule and the First Best",
pp. 135–137, eqs. (6.19)–(6.22), Fig. 6.3.

**Generalised Nash bargaining.** The bargaining problem (6.19) is the Ch 4 problem (4.26): its
unique solution has the payment `z_θ(q)` of (6.20) (`zN_eq_620`, `nash_619`). The buyer's
problem (6.21) is the Ch 4 objective `NashDemand.nashObj` at the nominal rate `i`
(`demandObj_eq_621`). The solution set of (6.21) is antitone in `i` (`nash_argmax_antitone`,
by decreasing differences since `z_θ(q)` is increasing). At the Friedman rule every solution is
positive (`nash_fr_pos`) and, for `θ < 1`, below `q*` (`nash_fr_lt_qstar`); every solution at
`i > 0` lies strictly below every solution at `i = 0` (`nash_lt_fr`, by the first-order
condition (4.32)), so welfare is strictly lower (`nash_welfare_lt_fr`): **the Friedman rule is
optimal although it does not attain the first best** (`nash_fr_inefficient`). For `θ = 1` the
Friedman rule gives `q*` (`nash_one_fr_iff`). Instance: `u = 2√q`, `c = q`, `θ = 1/2`
(`sqrtLinear_nash_fr`).

**Proportional bargaining (6.22).** The buyer's surplus is the share `θ` of the match surplus
(`prop_buyer_surplus`), (6.22) is `Proportional.propObj` (`prop_obj_622`). At the Friedman rule
its unique solution is `q*` (`prop_fr_isMaxOn_iff`), and the solutions in real balances are
exactly `z ≥ z_θ(q*)`, all trading `q*` (`prop_fr_demand_iff`, `prop_fr_traded`). For `i > 0`
the solution is strictly decreasing in `i` (`qProp_strictAntiOn_i`), tends to `q*` as `i → 0`
(`prop_tendsto`), and welfare is strictly below the first best (`prop_welfare_lt_fr`): the
Friedman rule is optimal and efficient.

**Walrasian pricing and competitive posting** give the take-it-or-leave-it quantity (6.8) for
`i > 0` (`walras_68`, `walras_ratio_68`, `posting_68`, `posting_eq_68`) and `q*` at the Friedman
rule (`walras_fr_iff`, `posting_fr_iff`).
-/

namespace NosalRocheteau.OptimumQuantity.Protocols

open Filter Topology MeasureTheory NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.PhaseLine
open NosalRocheteau.MoneyInEquilibrium.NashLiquidity NosalRocheteau.MoneyInEquilibrium.NashDemand
open NosalRocheteau.MoneyInEquilibrium.Proportional NosalRocheteau.MoneyInEquilibrium.Walrasian
open NosalRocheteau.MoneyInEquilibrium.CompetitivePosting NosalRocheteau.Environment.Bargaining
open NosalRocheteau.OptimumQuantity.FriedmanRule

variable {P : DMPrefs} {θ σ i : ℝ}

/-! ### Generalised Nash bargaining, (6.19)–(6.21) -/

/-- Nosal and Rocheteau (2011), eq. (6.20), p. 135: for `θ ∈ [0, 1]` and `q > 0`,
`z_θ(q) = [(1 − θ) c'(q) u(q) + θ u'(q) c(q)]/[θ u'(q) + (1 − θ) c'(q)]
= Θ(q) c(q) + [1 − Θ(q)] u(q)`. -/
theorem zN_eq_620 (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    zN P θ q = ((1 - θ) * deriv P.c q * P.u q + θ * deriv P.u q * P.c q) /
      (θ * deriv P.u q + (1 - θ) * deriv P.c q) ∧
    zN P θ q = Theta P θ q * P.c q + (1 - Theta P θ q) * P.u q := by
  refine ⟨zN_eq_428 hS h0 h1 hq, ?_⟩
  unfold zN
  ring

/-- Nosal and Rocheteau (2011), eqs. (6.19)–(6.20), p. 135: for `θ ∈ (0, 1)` and real balances
`0 ≤ z < z_θ(q*)`, the unique solution of (6.19) is `q = q(z)` with the constraint `d ≤ z`
binding, `d = z_θ(q) = z`. -/
theorem nash_619 (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1) {z : ℝ}
    (hz : 0 ≤ z) (hzb : z < zN P θ P.qstar) :
    NashFeasible P z (qN P θ z) (zN P θ (qN P θ z)) ∧ zN P θ (qN P θ z) = z ∧
      ∀ q y, NashFeasible P z q y →
        nashProduct P θ q y ≤ nashProduct P θ (qN P θ z) (zN P θ (qN P θ z)) ∧
        (nashProduct P θ q y = nashProduct P θ (qN P θ z) (zN P θ (qN P θ z)) →
          q = qN P θ z ∧ y = zN P θ (qN P θ z)) :=
  ⟨(nash_isMaxOn hS hC h0 h1 hz).1, (nash_binds hS hC h0 h1.le hz).1 hzb,
    (nash_isMaxOn hS hC h0 h1 hz).2⟩

/-- Nosal and Rocheteau (2011), eq. (6.21), p. 136: for `z ≤ z_θ(q*)`, the money-demand objective
(6.6) with the Nash surplus equals the objective (6.21) `−i z_θ(q) + σ [u(q) − z_θ(q)]` at
`q = q(z)`. -/
theorem demandObj_eq_621 (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {z : ℝ}
    (hz : 0 ≤ z) (hzb : z ≤ zN P θ P.qstar) :
    demandObj (nashSb P θ) σ i z = nashObj P θ σ i (qN P θ z) :=
  demandObj_eq_nashObj hS hC h0 h1 hz hzb

/-- Nosal and Rocheteau (2011), eq. (6.21), p. 136: (6.21) has a solution on `[0, q*]` for every
`θ ∈ [0, 1]` and every `i`. -/
theorem nash_exists (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (σ i : ℝ) :
    ∃ q ∈ Set.Icc 0 P.qstar, IsMaxOn (nashObj P θ σ i) (Set.Icc 0 P.qstar) q :=
  nashObj_exists hS hC h0 h1 σ i

/-- Nosal and Rocheteau (2011), p. 137 ("if `i > 0`, then buyers will choose an even lower amount
of real balances"): for `θ ∈ (0, 1]` and `i < i'`, every solution of (6.21) at `i'` is at most
every solution at `i` (decreasing differences: `z_θ(q)` is strictly increasing on `[0, q*]`). -/
theorem nash_argmax_antitone (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {i' q q' : ℝ}
    (hii : i < i') (hq : q ∈ Set.Icc 0 P.qstar) (hq' : q' ∈ Set.Icc 0 P.qstar)
    (hmax : IsMaxOn (nashObj P θ σ i) (Set.Icc 0 P.qstar) q)
    (hmax' : IsMaxOn (nashObj P θ σ i') (Set.Icc 0 P.qstar) q') : q' ≤ q := by
  by_contra hlt
  push Not at hlt
  have a1 : nashObj P θ σ i q' ≤ nashObj P θ σ i q := hmax hq'
  have a2 : nashObj P θ σ i' q ≤ nashObj P θ σ i' q' := hmax' hq
  have hz := zN_strictMonoOn hS h0 h1 hq hq' hlt
  unfold nashObj at a1 a2
  nlinarith [mul_lt_mul_of_pos_left hz (sub_pos.mpr hii)]

/-- Nosal and Rocheteau (2011), p. 136: at the Friedman rule `i = 0`, with `θ ∈ (0, 1]`, every
solution of (6.21) is positive (the buyer's surplus `Θ(q)(u − c)(q)` is positive on `(0, q*)`). -/
theorem nash_fr_pos (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) (hσ : 0 < σ) {q : ℝ}
    (hq : q ∈ Set.Icc 0 P.qstar) (hmax : IsMaxOn (nashObj P θ σ 0) (Set.Icc 0 P.qstar) q) :
    0 < q := by
  rcases hq.1.lt_or_eq with h | h
  · exact h
  exfalso
  have hy0 : 0 < P.qstar / 2 := half_pos P.qstar_pos
  have hyq : P.qstar / 2 < P.qstar := half_lt_self P.qstar_pos
  have hval : 0 < nashObj P θ σ 0 (P.qstar / 2) := by
    unfold nashObj
    rw [u_sub_zN]
    have := Theta_pos hS h0 h1 hy0
    have := P.surplus_pos hy0 (hyq.trans P.qstar_lt_qbar)
    have : 0 < σ * (Theta P θ (P.qstar / 2) * P.surplus (P.qstar / 2)) := by positivity
    simp only [neg_zero, zero_mul, zero_add]
    exact this
  have h2 : nashObj P θ σ 0 (P.qstar / 2) ≤ nashObj P θ σ 0 q := hmax ⟨hy0.le, hyq.le⟩
  have h3 : nashObj P θ σ 0 0 = 0 := by
    unfold nashObj
    rw [zN_zero, P.u_zero]
    ring
  rw [← h, h3] at h2
  linarith

/-- Nosal and Rocheteau (2011), p. 136: at the Friedman rule, for `θ ∈ (0, 1)`, every solution of
(6.21) is strictly below `q*` (Ch 4: `u(q*) − z_θ(q*)` is decreasing near `q*`). -/
theorem nash_fr_lt_qstar (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1)
    (hσ : 0 < σ) {q : ℝ} (hq : q ∈ Set.Icc 0 P.qstar)
    (hmax : IsMaxOn (nashObj P θ σ 0) (Set.Icc 0 P.qstar) q) : q < P.qstar :=
  isMaxOn_lt_qstar hS hC h0 h1 hσ le_rfl hq hmax

/-- Nosal and Rocheteau (2011), p. 137: for `θ ∈ (0, 1)` and `i > 0`, every solution of (6.21)
at `i` is strictly below every solution at the Friedman rule. -/
theorem nash_lt_fr (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1) (hσ : 0 < σ)
    (hi : 0 < i) {q q0 : ℝ} (hq : q ∈ Set.Icc 0 P.qstar) (hq0 : q0 ∈ Set.Icc 0 P.qstar)
    (hmax : IsMaxOn (nashObj P θ σ i) (Set.Icc 0 P.qstar) q)
    (hmax0 : IsMaxOn (nashObj P θ σ 0) (Set.Icc 0 P.qstar) q0) : q < q0 := by
  have hle := nash_argmax_antitone hS h0 h1.le hi hq0 hq hmax0 hmax
  rcases hle.lt_or_eq with h | h
  · exact h
  exfalso
  subst h
  have hpos := nash_fr_pos hS h0 h1.le hσ hq0 hmax0
  have hlt := nash_fr_lt_qstar hS hC h0 h1 hσ hq0 hmax0
  have f0 := foc_432 hS hC h0.le h1.le hσ hpos hlt hmax0
  have fi := foc_432 hS hC h0.le h1.le hσ hpos hlt hmax
  rw [zero_div] at f0
  have : 0 < i / σ := div_pos hi hσ
  linarith

/-- Nosal and Rocheteau (2011), p. 137: for `θ ∈ (0, 1)` the Friedman rule is optimal: welfare
`σ [u(q) − c(q)]` at any solution for `i > 0` is strictly below welfare at any solution for
`i = 0`. -/
theorem nash_welfare_lt_fr (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1)
    (hσ : 0 < σ) (hi : 0 < i) {q q0 : ℝ} (hq : q ∈ Set.Icc 0 P.qstar)
    (hq0 : q0 ∈ Set.Icc 0 P.qstar) (hmax : IsMaxOn (nashObj P θ σ i) (Set.Icc 0 P.qstar) q)
    (hmax0 : IsMaxOn (nashObj P θ σ 0) (Set.Icc 0 P.qstar) q0) :
    σ * P.surplus q < σ * P.surplus q0 :=
  mul_lt_mul_of_pos_left
    (P.surplus_strictMonoOn hq hq0 (nash_lt_fr hS hC h0 h1 hσ hi hq hq0 hmax hmax0)) hσ

/-- Nosal and Rocheteau (2011), p. 137: for `θ ∈ (0, 1]` and `i < i'`, welfare at any solution
for `i'` is at most welfare at any solution for `i`. -/
theorem nash_welfare_antitone (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) (hσ : 0 < σ)
    {i' q q' : ℝ} (hii : i < i') (hq : q ∈ Set.Icc 0 P.qstar) (hq' : q' ∈ Set.Icc 0 P.qstar)
    (hmax : IsMaxOn (nashObj P θ σ i) (Set.Icc 0 P.qstar) q)
    (hmax' : IsMaxOn (nashObj P θ σ i') (Set.Icc 0 P.qstar) q') :
    σ * P.surplus q' ≤ σ * P.surplus q :=
  mul_le_mul_of_nonneg_left (P.surplus_strictMonoOn.monotoneOn hq' hq
    (nash_argmax_antitone hS h0 h1 hii hq hq' hmax hmax')) hσ.le

/-- Nosal and Rocheteau (2011), p. 136: for `θ ∈ (0, 1)` the Friedman rule does not attain the
first best: welfare at any solution of (6.21) at `i = 0` is strictly below `σ [u(q*) − c(q*)]`. -/
theorem nash_fr_inefficient (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1)
    (hσ : 0 < σ) {q0 : ℝ} (hq0 : q0 ∈ Set.Icc 0 P.qstar)
    (hmax0 : IsMaxOn (nashObj P θ σ 0) (Set.Icc 0 P.qstar) q0) :
    σ * P.surplus q0 < σ * P.surplus P.qstar :=
  mul_lt_mul_of_pos_left (P.surplus_strictMonoOn hq0 ⟨P.qstar_pos.le, le_rfl⟩
    (nash_fr_lt_qstar hS hC h0 h1 hσ hq0 hmax0)) hσ

/-- Nosal and Rocheteau (2011), p. 136, Fig. 6.3 (top curve): for `θ = 1` (buyers take all) the
unique solution of (6.21) at the Friedman rule is `q*`. -/
theorem nash_one_fr_iff (hS : P.Smooth) (hσ : 0 < σ) {q : ℝ} (hq : q ∈ Set.Icc 0 P.qstar) :
    IsMaxOn (nashObj P 1 σ 0) (Set.Icc 0 P.qstar) q ↔ q = P.qstar := by
  have heq : ∀ x ∈ Set.Icc 0 P.qstar, nashObj P 1 σ 0 x = σ * P.surplus x := by
    intro x hx
    unfold nashObj
    rw [zN_theta_one hS hx.1]
    unfold DMPrefs.surplus
    ring
  have hs : P.qstar ∈ Set.Icc 0 P.qstar := ⟨P.qstar_pos.le, le_rfl⟩
  constructor
  · intro hmax
    by_contra hne
    have h1 : nashObj P 1 σ 0 P.qstar ≤ nashObj P 1 σ 0 q := hmax hs
    rw [heq _ hs, heq q hq] at h1
    have := P.surplus_lt_qstar hq.1 hne
    nlinarith
  · rintro rfl x hx
    change nashObj P 1 σ 0 x ≤ nashObj P 1 σ 0 P.qstar
    rw [heq x hx, heq _ hs]
    exact mul_le_mul_of_nonneg_left (P.qstar_isMaxOn (Set.mem_Ici.mpr hx.1)) hσ.le

/-- Nosal and Rocheteau (2011), p. 136, Fig. 6.3 (middle curve), with `u = 2√q`, `c = q`,
`θ = 1/2`: at the Friedman rule (6.21) has a solution, every solution `q₀` has `0 < q₀ < q* = 1`. -/
theorem sqrtLinear_nash_fr (hσ : 0 < σ) :
    ∃ q0 ∈ Set.Icc 0 Examples.sqrtLinear.qstar,
      IsMaxOn (nashObj Examples.sqrtLinear (1 / 2) σ 0) (Set.Icc 0 Examples.sqrtLinear.qstar) q0 ∧
      0 < q0 ∧ q0 < 1 := by
  obtain ⟨q0, hq0, hmax⟩ := nashObj_exists Examples.sqrtLinear_smooth sqrtLinear_C2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) σ 0
  refine ⟨q0, hq0, hmax,
    nash_fr_pos Examples.sqrtLinear_smooth (by norm_num) (by norm_num) hσ hq0 hmax, ?_⟩
  have := nash_fr_lt_qstar Examples.sqrtLinear_smooth sqrtLinear_C2 (by norm_num) (by norm_num)
    hσ hq0 hmax
  rwa [Examples.sqrtLinear_qstar] at this

/-! ### Proportional bargaining, (6.22) -/

/-- Nosal and Rocheteau (2011), p. 137: under proportional bargaining the buyer's surplus is the
share `θ` of the match surplus, `u(q) − z_θ(q) = θ [u(q) − c(q)]`, so it increases with the match
surplus. -/
theorem prop_buyer_surplus (q : ℝ) : P.u q - zP P θ q = θ * P.surplus q :=
  u_sub_zP θ q

/-- Nosal and Rocheteau (2011), eq. (6.22), p. 137: `−i z_θ(q) + σ [u(q) − z_θ(q)]
= −i z_θ(q) + σ θ [u(q) − c(q)]`. -/
theorem prop_obj_622 (q : ℝ) :
    -i * zP P θ q + σ * (P.u q - zP P θ q) = propObj P θ σ i q :=
  propObj_eq_431 θ σ i q

/-- Nosal and Rocheteau (2011), eq. (6.22), p. 137: at the Friedman rule the unique solution of
(6.22) is `q*`. -/
theorem prop_fr_isMaxOn_iff (h0 : 0 < θ) (hσ : 0 < σ) {q : ℝ} (hq : 0 ≤ q) :
    IsMaxOn (propObj P θ σ 0) (Set.Ici 0) q ↔ q = P.qstar := by
  have hk : 0 < σ * θ := mul_pos hσ h0
  rw [isMaxOn_affine_iff (g := P.surplus) (b := 0) hk
    (fun x => by unfold propObj; ring)]
  constructor
  · intro hmax
    by_contra hne
    have h1 : P.surplus P.qstar ≤ P.surplus q := hmax (Set.mem_Ici.mpr P.qstar_pos.le)
    linarith [P.surplus_lt_qstar hq hne]
  · rintro rfl
    exact P.qstar_isMaxOn

/-- Nosal and Rocheteau (2011), p. 137: under proportional bargaining at the Friedman rule the
buyer's money-demand problem (6.6) is solved exactly by `z ≥ z_θ(q*)`. -/
theorem prop_fr_demand_iff (h0 : 0 < θ) (h1 : θ ≤ 1) (hσ : 0 < σ) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj (propSb P θ) σ 0) (Set.Ici 0) z ↔ zP P θ P.qstar ≤ z := by
  have hk : 0 < σ * θ := mul_pos hσ h0
  rw [isMaxOn_affine_iff (g := fun x => P.surplus (qP P θ x)) (b := 0) hk
    (fun x => by unfold demandObj propSb; ring)]
  constructor
  · intro hmax
    have hb : 0 ≤ zP P θ P.qstar := (zP_qstar_pos h0.le h1).le
    have h2 : P.surplus (qP P θ (zP P θ P.qstar)) ≤ P.surplus (qP P θ z) :=
      hmax (Set.mem_Ici.mpr hb)
    rw [qP_of_le h0.le h1 le_rfl] at h2
    have hq : qP P θ z = P.qstar := by
      by_contra hne
      linarith [P.surplus_lt_qstar (qP_mem θ z).1 hne]
    by_contra hlt
    push Not at hlt
    have h3 := zP_qP (P := P) h0.le h1 hz
    rw [hq, min_eq_left hlt.le] at h3
    linarith
  · intro hle x _
    change P.surplus (qP P θ x) ≤ P.surplus (qP P θ z)
    rw [qP_of_le h0.le h1 hle]
    exact P.qstar_isMaxOn (Set.mem_Ici.mpr (qP_mem θ x).1)

/-- Nosal and Rocheteau (2011), p. 137: under proportional bargaining every solution of the
buyer's problem at the Friedman rule trades `q*`: the Friedman rule attains the first best. -/
theorem prop_fr_traded (h0 : 0 < θ) (h1 : θ ≤ 1) (hσ : 0 < σ) {z : ℝ} (hz : 0 ≤ z)
    (hmax : IsMaxOn (demandObj (propSb P θ) σ 0) (Set.Ici 0) z) : qP P θ z = P.qstar :=
  qP_of_le h0.le h1 ((prop_fr_demand_iff h0 h1 hσ hz).mp hmax)

/-- Nosal and Rocheteau (2011), p. 137: the proportional quantity is strictly decreasing in `i`
over the rates at which money is valued (`0 < i`, `σθ − i(1 − θ) > 0`). -/
theorem qProp_strictAntiOn_i (hS : P.Smooth) (h0 : 0 < θ) (hσ : 0 < σ) :
    StrictAntiOn (fun i => qProp P θ σ i) {i | 0 < i ∧ 0 < σ * θ - i * (1 - θ)} := by
  intro i hi j hj hij
  have hgi : 0 < i / (σ * θ - i * (1 - θ)) := div_pos hi.1 hi.2
  have hgj : 0 < j / (σ * θ - j * (1 - θ)) := div_pos hj.1 hj.2
  refine qD_strictAntiOn hS one_pos hgi hgj ?_
  rw [div_lt_div_iff₀ hi.2 hj.2]
  nlinarith [mul_lt_mul_of_pos_right hij (mul_pos hσ h0)]

/-- Nosal and Rocheteau (2011), p. 137: "as `i` tends to `0`, `q` approaches `q*`". -/
theorem prop_tendsto (hS : P.Smooth) (h0 : 0 < θ) (hσ : 0 < σ) :
    Tendsto (fun i => qProp P θ σ i) (𝓝[>] 0) (𝓝 P.qstar) :=
  tendsto_qProp hS h0 hσ

/-- Nosal and Rocheteau (2011), p. 137: under proportional bargaining, for `i > 0` welfare at the
solution of (6.22) is strictly below the first best attained by the Friedman rule. -/
theorem prop_welfare_lt_fr (hS : P.Smooth) (h0 : 0 < θ) (hσ : 0 < σ) (hi : 0 < i) {q : ℝ}
    (hq : 0 ≤ q) (hmax : IsMaxOn (propObj P θ σ i) (Set.Ici 0) q) :
    σ * P.surplus q < σ * P.surplus P.qstar := by
  refine mul_lt_mul_of_pos_left ?_ hσ
  by_cases hA : 0 < σ * θ - i * (1 - θ)
  · rw [propObj_isMaxOn_unique hS h0 hσ hi hA hq hmax]
    have hm := qProp_mem hS hi hA
    exact P.surplus_strictMonoOn ⟨hm.1.le, hm.2.le⟩ ⟨P.qstar_pos.le, le_rfl⟩ hm.2
  · push Not at hA
    rw [(propObj_isMaxOn_zero h0 hσ hi.le hA).2 q hq hmax, P.surplus_zero]
    exact P.surplus_qstar_pos

/-! ### Walrasian pricing and competitive posting -/

/-- Nosal and Rocheteau (2011), p. 137 (Ch 4 Section 4.3): with Walrasian pricing and `i > 0`, the
equilibrium is unique and `q` is the solution `q(i)` of (6.8). -/
theorem walras_68 (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) {M p qb qs φ : ℝ} (hM : 0 < M) :
    IsWalrasEq P σ i M p qb qs φ ↔
      qb = qD P σ i ∧ qs = qD P σ i ∧ p = deriv P.c (qD P σ i) ∧ φ = phiW P σ i M :=
  isWalrasEq_iff hS hσ hi hM

/-- Nosal and Rocheteau (2011), eq. (6.8), p. 137: in a Walrasian equilibrium the traded quantity
satisfies `u'(q)/c'(q) = 1 + i/σ`. -/
theorem walras_ratio_68 (hS : P.Smooth) (hσ : 0 < σ) {M p qb qs φ : ℝ}
    (h : IsWalrasEq P σ i M p qb qs φ) : 0 < qb ∧ ratio P qb = 1 + i / σ :=
  ratio_of_isWalrasEq hS hσ h

/-- Nosal and Rocheteau (2011), p. 137: with Walrasian pricing the Friedman rule implements the
efficient allocation: at `i = 0` the Walrasian equilibrium is unique with `q = q*`,
`p = c'(q*)` and `φ = c'(q*) q*/M`. -/
theorem walras_fr_iff (hS : P.Smooth) (hσ : 0 < σ) {M p qb qs φ : ℝ} (hM : 0 < M) :
    IsWalrasEq P σ 0 M p qb qs φ ↔
      qb = P.qstar ∧ qs = P.qstar ∧ p = deriv P.c P.qstar ∧
        φ = deriv P.c P.qstar * P.qstar / M := by
  constructor
  · intro h
    obtain ⟨hqb0, hr⟩ := ratio_of_isWalrasEq hS hσ h
    rw [zero_div, add_zero] at hr
    have hd : deriv P.u qb = deriv P.c qb := by
      unfold ratio at hr
      rwa [div_eq_one_iff_eq (hS.deriv_c_pos hqb0).ne'] at hr
    have hqb := (hS.deriv_eq_iff hqb0).mp hd
    obtain ⟨_, _, hsup, _, hbs, hmon⟩ := h
    have hqs : qs = P.qstar := by rw [← hbs]; exact hqb
    have hp : p = deriv P.c P.qstar := by
      have hqs0 : 0 < qs := by rw [hqs]; exact P.qstar_pos
      rw [← hqs]
      exact (supply_isMaxOn_iff hS hqs0).mp hsup
    refine ⟨hqb, hqs, hp, ?_⟩
    rw [eq_div_iff hM.ne', ← hp, ← hqb]
    linarith [hmon]
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨P.qstar_pos.le, P.qstar_pos.le, (supply_isMaxOn_iff hS P.qstar_pos).mpr rfl,
      (buyer_isMaxOn_iff hS hσ P.qstar_pos).mpr ?_, rfl, ?_⟩
    · rw [zero_div, add_zero, one_mul, hS.deriv_u_qstar]
    · field_simp

/-- Nosal and Rocheteau (2011), p. 137 (Ch 4 Section 4.4): under competitive posting with `i > 0`
the posted quantity maximises `Ū^b`'s objective `−i c(q) + σ [u(q) − c(q)]` iff `q = q(i)`, the
solution of (6.8). -/
theorem posting_68 (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) {q : ℝ} (hq : 0 ≤ q) :
    IsMaxOn (ubarObj P σ i) (Set.Ici 0) q ↔ q = qD P σ i :=
  ubarObj_isMaxOn_iff hS hσ hi hq

/-- Nosal and Rocheteau (2011), p. 137 (Ch 4 Section 4.4, T4.19): in every competitive-posting
equilibrium with `N > 0` buyers and `i > 0`, every active seller posts `q(i)`, the solution of
(6.8), whatever the buyer/seller ratio. -/
theorem posting_eq_68 {J : Type*} [MeasurableSpace J] {μ : Measure J} [IsProbabilityMeasure μ]
    {N U n0 : ℝ} {q z n : J → ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) (hN : 0 < N)
    (h : IsPostingEq P σ i N U n0 μ q z n) {j : J} (hj : 0 < n j) : q j = qD P σ i := by
  rcases lt_trichotomy N 1 with hN1 | hN1 | hN1
  · exact ((IsPostingEq.of_lt_one hS hσ hi hN hN1 h).2.2.2 j hj).1
  · exact ((IsPostingEq.of_eq_one hS hσ hi hN1 h).2.2.2 j hj).1
  · exact ((IsPostingEq.of_one_lt hS hσ hi hN1 h).2.2 j).2.1

/-- Nosal and Rocheteau (2011), p. 137: under competitive posting at the Friedman rule the
objective `σ [u(q) − c(q)]` is maximised exactly at `q*`. -/
theorem posting_fr_iff (hσ : 0 < σ) {q : ℝ} (hq : 0 ≤ q) :
    IsMaxOn (ubarObj P σ 0) (Set.Ici 0) q ↔ q = P.qstar := by
  rw [isMaxOn_affine_iff (g := P.surplus) (b := 0) hσ
    (fun x => by unfold ubarObj DMPrefs.surplus; ring)]
  constructor
  · intro hmax
    by_contra hne
    have h1 : P.surplus P.qstar ≤ P.surplus q := hmax (Set.mem_Ici.mpr P.qstar_pos.le)
    linarith [P.surplus_lt_qstar hq hne]
  · rintro rfl
    exact P.qstar_isMaxOn

end NosalRocheteau.OptimumQuantity.Protocols
