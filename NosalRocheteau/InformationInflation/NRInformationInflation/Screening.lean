/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.TakeItOrLeaveIt
import NREnvironment.Examples

/-!
# Informed sellers: the screening menu and its binding constraints

Nosal and Rocheteau (2011), Chapter 7 "Information, Monetary Policy, and the Inflation–Output
Trade-Off", Section 7.5, pp. 184–187, eqs. (7.32)–(7.39), and the appendix "Informed Sellers and
Uninformed Buyers", pp. 189–190, eqs. (7.42)–(7.49).

Sellers know the value of money, buyers do not: with probability `α` it is `φ_L` (high
inflation), with probability `1 − α` it is `φ_H > φ_L`. A buyer holding `m` offers a menu
`{(q_H, d_H), (q_L, d_L)}` (`Menu`) maximising (7.42) (`buyerObj`, equal to (7.32),
`buyerObj_eq_732`) subject to `d_L, d_H ∈ [0, m]`, the participation constraints (7.43)–(7.44)
and the incentive constraints (7.45)–(7.46) (`Feasible`; the main text's (7.33)–(7.36) are the
same four constraints in another order). An optimal menu is `IsOptimal`.

* The binding lemma (pp. 189–190): (7.44) and (7.46) are not both slack
  (`not_ir_H_lt_and_ic_H_lt`), nor are (7.43) and (7.45) (`not_ir_L_lt_and_ic_L_lt`); (7.46) binds
  (`ic_H_eq`); (7.43) binds (`ir_L_eq`); hence (7.47)–(7.48) = (7.37)–(7.38) and the
  informational rent (7.39) (`binding_747_748`, `rent_739`), positive iff `d_L > 0`
  (`rent_pos_iff`).
* For every feasible menu, (7.49) (`ineq_749`), `d_L ≤ d_H` and `q_L ≤ q_H` (`dL_le_dH`,
  `qL_le_qH`), and the menu is either pooling or strictly separating (`pooling_or_separating`).
* Conversely the binding equalities with `d_L ≤ d_H` give a feasible menu
  (`feasible_of_binding`, the reduction of p. 190).

**Printed error (p. 190).** The third step says "the seller would be able to increase his expected
payoff by lowering `q_L` and `q_H`". Lowering the common quantity of a pooling menu does raise the
*seller's* payoff, but it strictly *lowers the buyer's* objective (`lower_q_lowers_buyerObj`,
`lower_q_raises_seller`), so it contradicts nothing; the Lean counterexample
`printed_deviation_fails` exhibits a feasible pooling menu with (7.43) slack where the
printed deviation is feasible and the buyer loses. The deviation that works cuts the common
payment to `c(q)/φ_L` (`pooled_cut_payment`), which is how `ir_L_eq` is proved.
**Wrong cross-reference (p. 190).** "After `φ_H d_H` from (7.50) is substituted into (7.6)": the
substitution is into the objective `u(q_H) − φ_H d_H` of the `S_H^b` problem
(`substitute_750`); (7.6) is the money-demand condition of Section 7.1.

The existence of an optimal menu, which the book omits, is proved in the next module through the
reduction to one variable (`ScreeningReduction.exists_isOptimal`).
-/

namespace NosalRocheteau.InformationInflation.Screening

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs

/-- Nosal and Rocheteau (2011), p. 185 and p. 189, eq. (7.42): a menu of terms of trade
`{(q_H, d_H), (q_L, d_L)}`; `(q_L, d_L)` is intended for the seller who knows that the value of
money is `φ_L` (high inflation), `(q_H, d_H)` for the seller who knows it is `φ_H`. -/
structure Menu where
  qL : ℝ
  dL : ℝ
  qH : ℝ
  dH : ℝ

variable (P : DMPrefs) (α φL φH m : ℝ)

/-- Nosal and Rocheteau (2011), p. 189, eq. (7.42): the buyer's expected surplus
`α [u(q_L) − φ_L d_L] + (1 − α) [u(q_H) − φ_H d_H]`. -/
def buyerObj (x : Menu) : ℝ := α * (P.u x.qL - φL * x.dL) + (1 - α) * (P.u x.qH - φH * x.dH)

/-- Nosal and Rocheteau (2011), p. 189: the feasibility constraints `q ≥ 0`, `d_L, d_H ∈ [0, m]`,
the participation constraints (7.43)–(7.44) and the incentive constraints (7.45)–(7.46). In the
main text, p. 186, these are (7.34), (7.33), (7.36), (7.35). -/
structure Feasible (x : Menu) : Prop where
  qL_nonneg : 0 ≤ x.qL
  qH_nonneg : 0 ≤ x.qH
  dL_nonneg : 0 ≤ x.dL
  dL_le : x.dL ≤ m
  dH_nonneg : 0 ≤ x.dH
  dH_le : x.dH ≤ m
  ir_L : P.c x.qL ≤ φL * x.dL
  ir_H : P.c x.qH ≤ φH * x.dH
  ic_L : -P.c x.qH + φL * x.dH ≤ -P.c x.qL + φL * x.dL
  ic_H : -P.c x.qL + φH * x.dL ≤ -P.c x.qH + φH * x.dH

/-- Nosal and Rocheteau (2011), p. 189, eqs. (7.42)–(7.46): the menu `x` solves the buyer's
problem: it is feasible and no feasible menu gives a higher expected surplus. -/
def IsOptimal (x : Menu) : Prop :=
  Feasible P φL φH m x ∧ ∀ y, Feasible P φL φH m y → buyerObj P α φL φH y ≤ buyerObj P α φL φH x

variable {P α φL φH m}

/-- Nosal and Rocheteau (2011), p. 185, eq. (7.32): the objective (7.32) is the objective (7.42)
with the two states listed in the other order. -/
theorem buyerObj_eq_732 (x : Menu) :
    buyerObj P α φL φH x = (1 - α) * (P.u x.qH - φH * x.dH) + α * (P.u x.qL - φL * x.dL) := by
  unfold buyerObj
  ring

/-- Nosal and Rocheteau (2011), p. 189 (continuity of `c`, used in the first step): if
`c(q) < b` at `q ≥ 0`, then `c(q') < b` for some `q' > q`. -/
theorem exists_gt_c_lt {q b : ℝ} (hq : 0 ≤ q) (hb : P.c q < b) : ∃ q', q < q' ∧ P.c q' < b := by
  have hc : ContinuousWithinAt P.c (Set.Ioi q) q :=
    (P.c_continuousOn q (Set.mem_Ici.mpr hq)).mono
      (fun y (hy : q < y) => Set.mem_Ici.mpr (hq.trans hy.le))
  have h : ∀ᶠ y in 𝓝[>] q, P.c y < b := hc.tendsto.eventually (gt_mem_nhds hb)
  obtain ⟨y, hy1, hy2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨y, hy2, hy1⟩

/-- Nosal and Rocheteau (2011), pp. 189–190, first step: at an optimal menu (7.44) and (7.46)
cannot both hold with strict inequality (otherwise raising `q_H` raises the buyer's surplus). -/
theorem not_ir_H_lt_and_ic_H_lt (hα1 : α < 1) {x : Menu} (hx : IsOptimal P α φL φH m x) :
    ¬ (P.c x.qH < φH * x.dH ∧ -P.c x.qL + φH * x.dL < -P.c x.qH + φH * x.dH) := by
  rintro ⟨h1, h2⟩
  obtain ⟨hf, hmax⟩ := hx
  obtain ⟨q', hq', hcq'⟩ := exists_gt_c_lt (P := P) hf.qH_nonneg
    (lt_min h1 (by linarith : P.c x.qH < P.c x.qL - φH * x.dL + φH * x.dH))
  have hq'0 : 0 ≤ q' := hf.qH_nonneg.trans hq'.le
  have hcmono : P.c x.qH < P.c q' :=
    P.c_strictMonoOn (Set.mem_Ici.mpr hf.qH_nonneg) (Set.mem_Ici.mpr hq'0) hq'
  have hu : P.u x.qH < P.u q' :=
    P.u_strictMonoOn (Set.mem_Ici.mpr hf.qH_nonneg) (Set.mem_Ici.mpr hq'0) hq'
  have hb1 := hcq'.trans_le (min_le_left _ _)
  have hb2 := hcq'.trans_le (min_le_right _ _)
  have hy : Feasible P φL φH m ⟨x.qL, x.dL, q', x.dH⟩ :=
    ⟨hf.qL_nonneg, hq'0, hf.dL_nonneg, hf.dL_le, hf.dH_nonneg, hf.dH_le, hf.ir_L, hb1.le,
      by have := hf.ic_L; dsimp only at this ⊢; linarith, by dsimp only; linarith⟩
  have hle := hmax _ hy
  unfold buyerObj at hle
  dsimp only at hle
  nlinarith

/-- Nosal and Rocheteau (2011), pp. 189–190, first step ("by identical reasoning"): at an optimal
menu (7.43) and (7.45) cannot both hold with strict inequality (otherwise raising `q_L` raises the
buyer's surplus). -/
theorem not_ir_L_lt_and_ic_L_lt (hα0 : 0 < α) {x : Menu} (hx : IsOptimal P α φL φH m x) :
    ¬ (P.c x.qL < φL * x.dL ∧ -P.c x.qH + φL * x.dH < -P.c x.qL + φL * x.dL) := by
  rintro ⟨h1, h2⟩
  obtain ⟨hf, hmax⟩ := hx
  obtain ⟨q', hq', hcq'⟩ := exists_gt_c_lt (P := P) hf.qL_nonneg
    (lt_min h1 (by linarith : P.c x.qL < P.c x.qH - φL * x.dH + φL * x.dL))
  have hq'0 : 0 ≤ q' := hf.qL_nonneg.trans hq'.le
  have hcmono : P.c x.qL < P.c q' :=
    P.c_strictMonoOn (Set.mem_Ici.mpr hf.qL_nonneg) (Set.mem_Ici.mpr hq'0) hq'
  have hu : P.u x.qL < P.u q' :=
    P.u_strictMonoOn (Set.mem_Ici.mpr hf.qL_nonneg) (Set.mem_Ici.mpr hq'0) hq'
  have hb1 := hcq'.trans_le (min_le_left _ _)
  have hb2 := hcq'.trans_le (min_le_right _ _)
  have hy : Feasible P φL φH m ⟨q', x.dL, x.qH, x.dH⟩ :=
    ⟨hq'0, hf.qH_nonneg, hf.dL_nonneg, hf.dL_le, hf.dH_nonneg, hf.dH_le, hb1.le, hf.ir_H,
      by dsimp only; linarith, by have := hf.ic_H; dsimp only at this ⊢; linarith⟩
  have hle := hmax _ hy
  unfold buyerObj at hle
  dsimp only at hle
  nlinarith

/-- Nosal and Rocheteau (2011), p. 190, second step: at an optimal menu the incentive constraint
(7.46) of the `H`-seller binds (= (7.35) binding, (7.38)). -/
theorem ic_H_eq (hα1 : α < 1) (hφ : φL ≤ φH) {x : Menu} (hx : IsOptimal P α φL φH m x) :
    -P.c x.qL + φH * x.dL = -P.c x.qH + φH * x.dH := by
  by_contra hne
  have hf := hx.1
  have hlt : -P.c x.qL + φH * x.dL < -P.c x.qH + φH * x.dH := lt_of_le_of_ne hf.ic_H hne
  have hmul : φL * x.dL ≤ φH * x.dL := mul_le_mul_of_nonneg_right hφ hf.dL_nonneg
  have h44 : P.c x.qH < φH * x.dH := by have := hf.ir_L; linarith
  exact not_ir_H_lt_and_ic_H_lt hα1 hx ⟨h44, hlt⟩

/-- Nosal and Rocheteau (2011), p. 190, third step (corrected): if a feasible menu is pooling,
`q_L = q_H = q` and `d_L = d_H = d`, and (7.43) is slack, then cutting the common payment to
`c(q)/φ_L` keeps every constraint and strictly raises the buyer's surplus. -/
theorem pooled_cut_payment (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL ≤ φH)
    {q d : ℝ} (hf : Feasible P φL φH m ⟨q, d, q, d⟩) (hs : P.c q < φL * d) :
    Feasible P φL φH m ⟨q, P.c q / φL, q, P.c q / φL⟩ ∧
      buyerObj P α φL φH ⟨q, d, q, d⟩ < buyerObj P α φL φH ⟨q, P.c q / φL, q, P.c q / φL⟩ := by
  have hc0 := P.c_nonneg hf.qL_nonneg
  have hd' : P.c q / φL < d := by rw [div_lt_iff₀ hφL]; linarith
  have hd'0 : 0 ≤ P.c q / φL := div_nonneg hc0 hφL.le
  have hmul : φL * (P.c q / φL) = P.c q := by field_simp
  have hφH : 0 < φH := hφL.trans_le hφ
  refine ⟨⟨hf.qL_nonneg, hf.qL_nonneg, hd'0, hd'.le.trans hf.dL_le, hd'0, hd'.le.trans hf.dL_le,
    hmul.ge, ?_, le_rfl, le_rfl⟩, ?_⟩
  · dsimp only
    have : φL * (P.c q / φL) ≤ φH * (P.c q / φL) := mul_le_mul_of_nonneg_right hφ hd'0
    linarith
  · unfold buyerObj
    dsimp only
    have h1 : 0 < α * (φL * (d - P.c q / φL)) := mul_pos hα0 (mul_pos hφL (by linarith))
    have h2 : 0 < (1 - α) * (φH * (d - P.c q / φL)) :=
      mul_pos (by linarith) (mul_pos hφH (by linarith))
    nlinarith

/-- Nosal and Rocheteau (2011), p. 190, third step: at an optimal menu the participation
constraint (7.43) of the `L`-seller binds (= (7.34) binding, (7.37)). -/
theorem ir_L_eq (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) {x : Menu}
    (hx : IsOptimal P α φL φH m x) : P.c x.qL = φL * x.dL := by
  by_contra hne
  have hf := hx.1
  have hlt : P.c x.qL < φL * x.dL := lt_of_le_of_ne hf.ir_L hne
  have h45 : -P.c x.qH + φL * x.dH = -P.c x.qL + φL * x.dL := by
    by_contra h2
    exact not_ir_L_lt_and_ic_L_lt hα0 hx ⟨hlt, lt_of_le_of_ne hf.ic_L h2⟩
  have h46 := ic_H_eq hα1 hφ.le hx
  have hd : x.dH = x.dL := by
    have h : (φH - φL) * (x.dH - x.dL) = 0 := by linarith
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (by linarith)
    · linarith
  have hcq : P.c x.qH = P.c x.qL := by rw [hd] at h46; linarith
  have hq : x.qH = x.qL :=
    P.c_strictMonoOn.injOn (Set.mem_Ici.mpr hf.qH_nonneg) (Set.mem_Ici.mpr hf.qL_nonneg) hcq
  obtain ⟨qL, dL, qH, dH⟩ := x
  dsimp only at hq hd hlt
  subst hq hd
  obtain ⟨hy, hgt⟩ := pooled_cut_payment hα0 hα1 hφL hφ.le hf hlt
  exact absurd (hx.2 _ hy) (not_le.mpr hgt)

/-- Nosal and Rocheteau (2011), p. 190, eqs. (7.47)–(7.48) (= (7.37)–(7.38), p. 186): at an
optimal menu the `L`-seller gets no surplus and the `H`-seller's incentive constraint binds, so
`−c(q_H) + φ_H d_H = −c(q_L) + φ_H d_L = (φ_H − φ_L) d_L`. -/
theorem binding_747_748 (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) {x : Menu}
    (hx : IsOptimal P α φL φH m x) :
    -P.c x.qL + φL * x.dL = 0 ∧ -P.c x.qH + φH * x.dH = -P.c x.qL + φH * x.dL ∧
      -P.c x.qL + φH * x.dL = (φH - φL) * x.dL := by
  have h43 := ir_L_eq hα0 hα1 hφL hφ hx
  have h46 := ic_H_eq hα1 hφ.le hx
  refine ⟨by linarith, h46.symm, by linarith⟩

/-- Nosal and Rocheteau (2011), p. 186, eq. (7.39): the informational rent of the seller in the
low-inflation state, `−c(q_H) + φ_H d_H = (φ_H − φ_L) d_L`. -/
theorem rent_739 (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) {x : Menu}
    (hx : IsOptimal P α φL φH m x) : -P.c x.qH + φH * x.dH = (φH - φL) * x.dL := by
  obtain ⟨_, h2, h3⟩ := binding_747_748 hα0 hα1 hφL hφ hx
  rw [h2, h3]

/-- Nosal and Rocheteau (2011), p. 186, eq. (7.38), "`> 0`": at an optimal menu the `H`-seller's
rent is positive iff `d_L > 0`. -/
theorem rent_pos_iff (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) {x : Menu}
    (hx : IsOptimal P α φL φH m x) : 0 < -P.c x.qH + φH * x.dH ↔ 0 < x.dL := by
  rw [rent_739 hα0 hα1 hφL hφ hx]
  constructor
  · intro h
    by_contra h'
    have : (φH - φL) * x.dL ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp h')
    linarith
  · intro h
    exact mul_pos (by linarith) h

/-- Nosal and Rocheteau (2011), p. 190, eq. (7.49): for every feasible menu,
`φ_L (d_H − d_L) ≤ c(q_H) − c(q_L) ≤ φ_H (d_H − d_L)` (a rearrangement of (7.45)–(7.46)). -/
theorem ineq_749 {x : Menu} (hf : Feasible P φL φH m x) :
    φL * (x.dH - x.dL) ≤ P.c x.qH - P.c x.qL ∧ P.c x.qH - P.c x.qL ≤ φH * (x.dH - x.dL) := by
  have h1 := hf.ic_L
  have h2 := hf.ic_H
  constructor <;> linarith

/-- Nosal and Rocheteau (2011), p. 190 and p. 186: for every feasible menu, `d_L ≤ d_H` (sellers
in the high-inflation state receive less money). -/
theorem dL_le_dH (hφ : φL < φH) {x : Menu} (hf : Feasible P φL φH m x) : x.dL ≤ x.dH := by
  obtain ⟨h1, h2⟩ := ineq_749 hf
  by_contra h
  have : φH * (x.dH - x.dL) < φL * (x.dH - x.dL) :=
    mul_lt_mul_of_neg_right hφ (by linarith)
  linarith

/-- Nosal and Rocheteau (2011), p. 190 ("It also implies that `q_L ≤ q_H`") and p. 186: for every
feasible menu, `q_L ≤ q_H`. -/
theorem qL_le_qH (hφL : 0 < φL) (hφ : φL < φH) {x : Menu} (hf : Feasible P φL φH m x) :
    x.qL ≤ x.qH := by
  obtain ⟨h1, _⟩ := ineq_749 hf
  have hd := dL_le_dH hφ hf
  have : 0 ≤ φL * (x.dH - x.dL) := mul_nonneg hφL.le (by linarith)
  exact (P.c_strictMonoOn.le_iff_le (Set.mem_Ici.mpr hf.qL_nonneg)
    (Set.mem_Ici.mpr hf.qH_nonneg)).mp (by linarith)

/-- Nosal and Rocheteau (2011), pp. 186–187: every feasible menu is either pooling, `d_L = d_H`
and `q_L = q_H`, or strictly separating, `d_L < d_H` and `q_L < q_H`. -/
theorem pooling_or_separating (hφL : 0 < φL) (hφ : φL < φH) {x : Menu}
    (hf : Feasible P φL φH m x) :
    (x.dL = x.dH ∧ x.qL = x.qH) ∨ (x.dL < x.dH ∧ x.qL < x.qH) := by
  obtain ⟨h1, h2⟩ := ineq_749 hf
  have hq0 := Set.mem_Ici.mpr hf.qL_nonneg
  have hq1 := Set.mem_Ici.mpr hf.qH_nonneg
  rcases (dL_le_dH hφ hf).lt_or_eq with h | h
  · right
    refine ⟨h, (P.c_strictMonoOn.lt_iff_lt hq0 hq1).mp ?_⟩
    have : 0 < φL * (x.dH - x.dL) := mul_pos hφL (by linarith)
    linarith
  · left
    refine ⟨h, P.c_strictMonoOn.injOn hq0 hq1 ?_⟩
    rw [h, sub_self, mul_zero] at h1 h2
    linarith

/-- Nosal and Rocheteau (2011), p. 190, the reduction: a menu with `q ≥ 0`, `d_L ∈ [0, m]`,
`d_H ≤ m`, the binding equalities (7.47)–(7.48) and `d_L ≤ d_H` is feasible ((7.44) follows from
(7.48), and (7.45) from `d_L ≤ d_H`). -/
theorem feasible_of_binding (hφ : φL ≤ φH) {x : Menu} (hqL : 0 ≤ x.qL) (hqH : 0 ≤ x.qH)
    (hdL : 0 ≤ x.dL) (hdLm : x.dL ≤ m) (hdHm : x.dH ≤ m) (h747 : P.c x.qL = φL * x.dL)
    (h748 : -P.c x.qH + φH * x.dH = (φH - φL) * x.dL) (hd : x.dL ≤ x.dH) :
    Feasible P φL φH m x := by
  have hr : 0 ≤ (φH - φL) * x.dL := mul_nonneg (by linarith) hdL
  have hr2 : 0 ≤ (φH - φL) * (x.dH - x.dL) := mul_nonneg (by linarith) (by linarith)
  refine ⟨hqL, hqH, hdL, hdLm, hdL.trans hd, hdHm, h747.le, by linarith, ?_, by linarith⟩
  nlinarith

/-- Nosal and Rocheteau (2011), p. 190, eq. (7.45) "holds whenever `d_L ≤ d_H`": under the binding
equalities (7.47)–(7.48) and `φ_L < φ_H`, (7.45) holds iff `d_L ≤ d_H`. -/
theorem ic_L_iff_of_binding (hφ : φL < φH) {x : Menu} (h747 : P.c x.qL = φL * x.dL)
    (h748 : -P.c x.qH + φH * x.dH = (φH - φL) * x.dL) :
    -P.c x.qH + φL * x.dH ≤ -P.c x.qL + φL * x.dL ↔ x.dL ≤ x.dH := by
  have key : -P.c x.qH + φL * x.dH - (-P.c x.qL + φL * x.dL) = (φH - φL) * (x.dL - x.dH) := by
    linarith
  constructor
  · intro h
    by_contra h'
    have : 0 < (φH - φL) * (x.dL - x.dH) := mul_pos (by linarith) (by linarith)
    linarith
  · intro h
    have : (φH - φL) * (x.dL - x.dH) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (by linarith)
    linarith

/-- Nosal and Rocheteau (2011), p. 190 (the reference "(7.6)" should be to the objective of the
`S_H^b` problem): under the constraint (7.50), `−c(q_H) + φ_H d_H = (φ_H − φ_L) d_L`, the
objective `u(q_H) − φ_H d_H` equals `u(q_H) − c(q_H) − (φ_H − φ_L) d_L`. -/
theorem substitute_750 {qH dH dL : ℝ} (h : -P.c qH + φH * dH = (φH - φL) * dL) :
    P.u qH - φH * dH = P.u qH - P.c qH - (φH - φL) * dL := by
  linarith

/-- Nosal and Rocheteau (2011), p. 190, third step (printed error): lowering the common quantity
of a pooling menu from `q` to `q' ∈ [0, q)` strictly lowers the buyer's expected surplus (for
every `α`, since the two states then receive the same terms). -/
theorem lower_q_lowers_buyerObj {q q' d : ℝ} (hq' : 0 ≤ q')
    (hlt : q' < q) : buyerObj P α φL φH ⟨q', d, q', d⟩ < buyerObj P α φL φH ⟨q, d, q, d⟩ := by
  have hu := P.u_strictMonoOn (Set.mem_Ici.mpr hq') (Set.mem_Ici.mpr (hq'.trans hlt.le)) hlt
  unfold buyerObj
  dsimp only
  nlinarith

/-- Nosal and Rocheteau (2011), p. 190, third step (printed error): lowering the common quantity
of a pooling menu does raise the seller's payoff `−c(q) + φ d` in either state, which is what the
printed sentence asserts, but that is no contradiction with the buyer's optimality. -/
theorem lower_q_raises_seller {φ q q' d : ℝ} (hq' : 0 ≤ q') (hlt : q' < q) :
    -P.c q + φ * d < -P.c q' + φ * d := by
  have := P.c_strictMonoOn (Set.mem_Ici.mpr hq') (Set.mem_Ici.mpr (hq'.trans hlt.le)) hlt
  linarith

/-- Nosal and Rocheteau (2011), p. 190, third step (Lean counterexample to the printed argument):
with `u = 2√q`, `c = q`, `α = 1/2`, `φ_L = 1`, `φ_H = 2`, `m = 2`, the pooling menu
`q_L = q_H = 1`, `d_L = d_H = 2` is feasible with (7.43) slack, the printed deviation to
`q_L = q_H = 0` is feasible, and it strictly lowers the buyer's expected surplus. -/
theorem printed_deviation_fails :
    Feasible Examples.sqrtLinear 1 2 2 ⟨1, 2, 1, 2⟩ ∧ Examples.sqrtLinear.c 1 < 1 * 2 ∧
      Feasible Examples.sqrtLinear 1 2 2 ⟨0, 2, 0, 2⟩ ∧
      buyerObj Examples.sqrtLinear (1 / 2) 1 2 ⟨0, 2, 0, 2⟩ <
        buyerObj Examples.sqrtLinear (1 / 2) 1 2 ⟨1, 2, 1, 2⟩ := by
  have hc : ∀ q, Examples.sqrtLinear.c q = q := fun _ => rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    lower_q_lowers_buyerObj le_rfl one_pos⟩ <;>
    simp only [hc] <;> norm_num

end NosalRocheteau.InformationInflation.Screening
