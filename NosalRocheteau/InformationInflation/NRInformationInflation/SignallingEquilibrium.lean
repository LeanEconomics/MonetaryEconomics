/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRInformationInflation.SeparatingOffer
import NRInformationInflation.Uninformed
import Mathlib.Analysis.Calculus.Darboux

/-!
# Equilibrium under asymmetric information

Nosal and Rocheteau (2011), Chapter 7, Section 7.3 "Equilibrium under Asymmetric Information",
pp. 174–177, eqs. (7.21)–(7.29).

Write `k = γ̲/γ̄ = φ_L/φ_H ∈ (0, 1)` and `q_H = q_H(q_L)` for the H quantity of the separating
offer (`qHof`), the root of (7.22) `u(q_H) − k c(q_H) = u(q_L) − c(q_L)`.
Under `DMPrefs.Smooth`:

* **Implicit function (7.26).** `q_H` is continuous on `[0, q*]` (`qHof_continuousOn`),
  strictly increasing (`qHof_strictMonoOn`) and differentiable at every `q_L ∈ (0, q*]` with
  `dq_H/dq_L = (u'(q_L) − c'(q_L))/(u'(q_H) − k c'(q_H)) ≥ 0` (`hasDerivAt_qHof`, `dqH_nonneg`).
* **Marginal surpluses (7.24)–(7.25), (7.29).** `S_L' = u'(q_L) − c'(q_L) ≥ 0` and
  `dS_H/dq_L = R(q_H) S_L'` with `R(q) = (u'(q) − c'(q))/(u'(q) − k c'(q))`
  (`hasDerivAt_SL`, `hasDerivAt_SH`, `Rfun`). **Printed error (pp. 176–177):** the left sides of
  (7.25) and (7.29) are printed `dS_H/dq_H`; the derivative with respect to `q_H` is
  `u'(q_H) − c'(q_H)`, which differs from the right side, e.g. at `q_L = q*` where the right side
  is `0` (`printed_725_false`, instance `sqrtLinear_printed_725_false`). `R ∈ [0, 1)` and
  `R > 0` below `q*` (`Rfun_nonneg`, `Rfun_lt_one`, `Rfun_pos`), so `S_H' ≤ S_L'`, strictly iff
  `q_L < q*` (`SH_deriv_le`, `SH_deriv_lt_iff`). Both surpluses are increasing in `q_L`, strictly on
  `[0, q*]` (`SL_strictMonoOn`, `SH_strictMonoOn`).
* **The buyer's problem (7.21)–(7.23), (7.27).** The CM objective in money (7.21) is `β` times
  (7.23) in real balances `z = φ_{t−1} m` (`obj721_eq`); on `[0, γ̄ c(q*)]`, (7.23) at
  `z = γ̄ c(q_L)` is (7.27) (`obj723_eq_obj727`), and beyond, (7.23) is strictly lower when
  `ı̂ > 0` (`obj723_lt_of_gt`). **Concavity of (7.27)** (a gap: the book's argument needs `R`
  antitone, `Rfun_antitoneOn`): `S_H(q_L)` is concave on `[0, q*]` (`SH_concaveOn`) and the
  objective is strictly concave (`obj727_strictConcaveOn`). **Printed error (p. 174):** the
  display before (7.21) omits the resale value `φᵉ m` of unmatched buyers' money, so for
  `σ < 1` it is not (7.21) (`obj721_eq_obj174_add`, `printed_174_ne`,
  `sqrtLinear_printed_174_ne`); (7.21) itself is correct.
* **First-order condition (7.28).** Its right side tends to `+∞` as `q_L → 0⁺` (this needs
  `u'(0) = ∞`) and is `0` at `q*` (`tendsto_rhs728`, `rhs728_qstar`), and is strictly decreasing
  (`rhs728_strictAntiOn`). For `ı̂ > 0`, (7.28) has exactly one root in `(0, q*)` (Darboux's
  theorem applied to the derivative of (7.27): `rhs728_existsUnique`), and `q_L` solves (7.27)
  iff it is that root (`obj727_isMaxOn_iff`), the unique maximiser (`obj727_existsUnique`). For
  `ı̂ = 0`, `q*` is the unique maximiser (`obj727_isMaxOn_zero_iff`). The equilibrium quantity is
  `qLeq` (`qLeq_spec`), real balances solve (7.23) iff `z = γ̄ c(q_L)` (`obj723_isMaxOn_iff`),
  and market clearing gives `φ_{t−1} = γ̄ c(q_L)/M` (`phi_eq`).
-/

namespace NosalRocheteau.InformationInflation.SignallingEquilibrium

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.InformationInflation.SeparatingOffer
open NosalRocheteau.InformationInflation.Uninformed

variable {P : DMPrefs} {k : ℝ}

/-! ### Smoothness facts -/

/-- Nosal and Rocheteau (2011), (7.24), p. 176: `u'(q) − c'(q) = c'(q) (u'(q)/c'(q) − 1)`. -/
theorem deriv_sub_eq (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    deriv P.u q - deriv P.c q = deriv P.c q * (ratio P q - 1) := by
  have := (hS.deriv_c_pos hq).ne'
  rw [ratio]
  field_simp

/-- Nosal and Rocheteau (2011), (7.24), p. 176: `u'/c' ≥ 1` on `(0, q*]`. -/
theorem one_le_ratio (hS : P.Smooth) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ P.qstar) : 1 ≤ ratio P q := by
  rcases hq.lt_or_eq with h | h
  · exact (one_lt_ratio hS hq0 h).le
  · rw [h, ratio_qstar hS]

/-- Nosal and Rocheteau (2011), (7.24), p. 176: `u'(q) − c'(q) ≥ 0` on `(0, q*]`. -/
theorem deriv_sub_nonneg (hS : P.Smooth) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ P.qstar) :
    0 ≤ deriv P.u q - deriv P.c q := by
  rw [deriv_sub_eq hS hq0]
  exact mul_nonneg (hS.deriv_c_pos hq0).le (by linarith [one_le_ratio hS hq0 hq])

/-- Nosal and Rocheteau (2011), (7.24), p. 176: `u'(q) − c'(q) > 0` on `(0, q*)`. -/
theorem deriv_sub_pos (hS : P.Smooth) {q : ℝ} (hq0 : 0 < q) (hq : q < P.qstar) :
    0 < deriv P.u q - deriv P.c q := by
  rw [deriv_sub_eq hS hq0]
  exact mul_pos (hS.deriv_c_pos hq0) (by linarith [one_lt_ratio hS hq0 hq])

/-- Nosal and Rocheteau (2011), (7.24), p. 176: `u'(q*) − c'(q*) = 0`. -/
theorem deriv_sub_qstar (hS : P.Smooth) : deriv P.u P.qstar - deriv P.c P.qstar = 0 := by
  rw [hS.deriv_u_qstar, sub_self]

/-- Nosal and Rocheteau (2011), p. 177: `u'(q)/c'(q) → ∞` as `q → 0⁺` (from `u'(0) = ∞`). -/
theorem tendsto_ratio (hS : P.Smooth) : Tendsto (ratio P) (𝓝[>] 0) atTop := by
  have hc1 := hS.deriv_c_pos (by norm_num : (0 : ℝ) < 1)
  refine tendsto_atTop_mono' _ ?_ (hS.deriv_u_tendsto.atTop_div_const hc1)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1),
    hS.deriv_u_tendsto.eventually_gt_atTop 0] with q hq hu
  exact div_le_div_of_nonneg_left hu.le (hS.deriv_c_pos hq.1) (hS.deriv_c_mono hq.1 hq.2.le)

/-- Nosal and Rocheteau (2011), (7.24), p. 176: the match surplus has derivative `u' − c'` at
every `q > 0`. -/
theorem hasDerivAt_SL (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    HasDerivAt P.surplus (deriv P.u q - deriv P.c q) q :=
  (hS.u_differentiableAt q hq).hasDerivAt.sub (hS.c_differentiableAt q hq).hasDerivAt

/-- Nosal and Rocheteau (2011), (7.22), p. 175: `u − k c` has derivative `u' − k c'` at `q > 0`. -/
theorem hasDerivAt_lhs717 (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (lhs717 P k) (deriv P.u q - k * deriv P.c q) q :=
  (hS.u_differentiableAt q hq).hasDerivAt.sub
    ((hS.c_differentiableAt q hq).hasDerivAt.const_mul k)

/-- Nosal and Rocheteau (2011), (7.26), p. 176: for `k < 1`, `u'(q) − k c'(q) > 0` on `(0, q*]`. -/
theorem deriv_lhs717_pos (hS : P.Smooth) (hk : k < 1) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ P.qstar) :
    0 < deriv P.u q - k * deriv P.c q := by
  have h1 := deriv_sub_nonneg hS hq0 hq
  have h2 := hS.deriv_c_pos hq0
  nlinarith

/-! ### The inverse `hinv` and the implicit function `q_H(q_L)` -/

/-- Nosal and Rocheteau (2011), (7.22), p. 175: `hinv k` is monotone on the range
`[0, u(q*) − k c(q*)]`. -/
theorem hinv_monotoneOn (hk : k ≤ 1) :
    MonotoneOn (hinv P k) (Set.Icc 0 (lhs717 P k P.qstar)) := by
  intro x hx y hy hxy
  have sx := hinv_spec (P := P) hx
  have sy := hinv_spec (P := P) hy
  by_contra hlt
  have := lhs717_strictMonoOn hk sy.1 sx.1 (not_le.mp hlt)
  rw [sx.2, sy.2] at this
  linarith

/-- Nosal and Rocheteau (2011), (7.22), p. 175: `hinv k` maps `[0, u(q*) − k c(q*)]` onto
`[0, q*]`. -/
theorem hinv_image (hk : k ≤ 1) :
    hinv P k '' Set.Icc 0 (lhs717 P k P.qstar) = Set.Icc 0 P.qstar := by
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hinv_spec hy).1
  · intro hq
    refine ⟨lhs717 P k q, ⟨?_, ?_⟩, hinv_lhs717 hk hq⟩
    · rw [← lhs717_zero (P := P) (k := k)]
      exact (lhs717_strictMonoOn hk).monotoneOn ⟨le_rfl, P.qstar_pos.le⟩ hq hq.1
    · exact (lhs717_strictMonoOn hk).monotoneOn hq ⟨P.qstar_pos.le, le_rfl⟩ hq.2

/-- Nosal and Rocheteau (2011), (7.22), p. 175: `hinv k` is continuous at every interior point of
its domain. -/
theorem hinv_continuousAt (hk : k ≤ 1) {y : ℝ} (hy : y ∈ Set.Ioo 0 (lhs717 P k P.qstar)) :
    ContinuousAt (hinv P k) y := by
  have hs := hinv_spec (P := P) (k := k) ⟨hy.1.le, hy.2.le⟩
  refine continuousAt_of_monotoneOn_of_image_mem_nhds (hinv_monotoneOn hk)
    (Icc_mem_nhds hy.1 hy.2) ?_
  rw [hinv_image hk]
  refine Icc_mem_nhds (lt_of_le_of_ne hs.1.1 ?_) (lt_of_le_of_ne hs.1.2 ?_)
  · intro h
    have h2 := hs.2
    rw [← h, lhs717_zero] at h2
    exact hy.1.ne h2
  · intro h
    have h2 := hs.2
    rw [h] at h2
    exact hy.2.ne' h2

/-- Nosal and Rocheteau (2011), (7.26), p. 176: for `k < 1`, `hinv k` is differentiable at every
interior point `y` with derivative `1/(u'(q) − k c'(q))`, `q = hinv k y`. -/
theorem hasDerivAt_hinv (hS : P.Smooth) (hk : k < 1) {y : ℝ}
    (hy : y ∈ Set.Ioo 0 (lhs717 P k P.qstar)) :
    HasDerivAt (hinv P k) (deriv P.u (hinv P k y) - k * deriv P.c (hinv P k y))⁻¹ y := by
  have hs := hinv_spec (P := P) (k := k) ⟨hy.1.le, hy.2.le⟩
  have hq0 : 0 < hinv P k y := by
    refine lt_of_le_of_ne hs.1.1 ?_
    intro h
    have h2 := hs.2
    rw [← h, lhs717_zero] at h2
    exact hy.1.ne h2
  refine HasDerivAt.of_local_left_inverse (hinv_continuousAt hk.le hy)
    (hasDerivAt_lhs717 hS hq0) (deriv_lhs717_pos hS hk hq0 hs.1.2).ne' ?_
  filter_upwards [Icc_mem_nhds hy.1 hy.2] with z hz
  exact (hinv_spec hz).2

/-- Nosal and Rocheteau (2011), (7.22), p. 175: for `k < 1` and `q_L ∈ [0, q*]`, the right
side `u(q_L) − c(q_L)` is strictly below `u(q*) − k c(q*)`. -/
theorem surplus_lt_lhs717 (hk : k < 1) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) :
    P.surplus qL < lhs717 P k P.qstar := by
  have h1 := P.qstar_isMaxOn (Set.mem_Ici.mpr hqL.1)
  rw [lhs717_eq]
  have := mul_pos (by linarith : 0 < 1 - k) (P.c_pos P.qstar_pos)
  change P.surplus qL ≤ P.surplus P.qstar at h1
  linarith

/-- Nosal and Rocheteau (2011), (7.22), p. 175: `u(q_L) − c(q_L)` is interior to the range of
`u − k c` for `q_L ∈ (0, q*]`, `k < 1`. -/
theorem surplus_mem_Ioo (hk : k < 1) {qL : ℝ} (hq0 : 0 < qL) (hq : qL ≤ P.qstar) :
    P.surplus qL ∈ Set.Ioo 0 (lhs717 P k P.qstar) :=
  ⟨P.surplus_pos hq0 (hq.trans_lt P.qstar_lt_qbar), surplus_lt_lhs717 hk ⟨hq0.le, hq⟩⟩

/-- Nosal and Rocheteau (2011), (7.26), p. 176: for `k < 1` and `q_L ∈ (0, q*]`,
`dq_H/dq_L = (u'(q_L) − c'(q_L))/(u'(q_H) − k c'(q_H))`. -/
theorem hasDerivAt_qHof (hS : P.Smooth) (hk : k < 1) {qL : ℝ} (hq0 : 0 < qL)
    (hq : qL ≤ P.qstar) :
    HasDerivAt (qHof P k) ((deriv P.u qL - deriv P.c qL) /
      (deriv P.u (qHof P k qL) - k * deriv P.c (qHof P k qL))) qL := by
  have h := (hasDerivAt_hinv hS hk (surplus_mem_Ioo hk hq0 hq)).comp qL (hasDerivAt_SL hS hq0)
  rw [div_eq_inv_mul]
  exact h

/-- Nosal and Rocheteau (2011), (7.26), p. 176: `dq_H/dq_L ≥ 0` on `(0, q*]`, and `= 0` at
`q_L = q*`. -/
theorem dqH_nonneg (hS : P.Smooth) (hk : k < 1) {qL : ℝ} (hq0 : 0 < qL) (hq : qL ≤ P.qstar) :
    0 ≤ (deriv P.u qL - deriv P.c qL) /
      (deriv P.u (qHof P k qL) - k * deriv P.c (qHof P k qL)) := by
  have hI := qHof_mem_Ioo hk ⟨hq0.le, hq⟩ hq0
  exact div_nonneg (deriv_sub_nonneg hS hq0 hq)
    (deriv_lhs717_pos hS hk hI.1 (hI.2.le.trans hq)).le

/-- Nosal and Rocheteau (2011), p. 176: `q_H(0) = 0`. -/
theorem qHof_zero (hk : k ≤ 1) : qHof P k 0 = 0 := by
  have := qHof_unique (P := P) (qL := 0) hk ⟨le_rfl, P.qstar_pos.le⟩ (by
    simp [P.u_zero, P.c_zero])
  exact this.symm

/-- Nosal and Rocheteau (2011), p. 176: `q_H` is strictly increasing in `q_L` on `[0, q*]`. -/
theorem qHof_strictMonoOn (hk : k ≤ 1) : StrictMonoOn (qHof P k) (Set.Icc 0 P.qstar) := by
  intro x hx y hy hxy
  have sx := qHof_spec (P := P) hk hx
  have sy := qHof_spec (P := P) hk hy
  have hS := P.surplus_strictMonoOn hx hy hxy
  by_contra hle
  have := (lhs717_strictMonoOn hk).monotoneOn sy.1 sx.1 (not_lt.mp hle)
  rw [sx.2, sy.2] at this
  linarith

/-- Nosal and Rocheteau (2011), p. 176: for `k < 1`, `q_H` is continuous on `[0, q*]`. -/
theorem qHof_continuousOn (hS : P.Smooth) (hk : k < 1) :
    ContinuousOn (qHof P k) (Set.Icc 0 P.qstar) := by
  intro x hx
  rcases hx.1.lt_or_eq with h | h
  · exact (hasDerivAt_qHof hS hk h hx.2).continuousAt.continuousWithinAt
  · subst h
    rw [ContinuousWithinAt, qHof_zero hk.le]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact qHof_nonneg hk.le hy
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact qHof_le hk.le hy

/-! ### Marginal surpluses (7.24)–(7.26), (7.29) -/

/-- Nosal and Rocheteau (2011), (7.25), p. 176, and (7.29), p. 177: the factor
`R(q) = (u'(q) − c'(q))/(u'(q) − k c'(q))`, `k = γ̲/γ̄`. -/
noncomputable def Rfun (P : DMPrefs) (k q : ℝ) : ℝ :=
  (deriv P.u q - deriv P.c q) / (deriv P.u q - k * deriv P.c q)

/-- Nosal and Rocheteau (2011), (7.25), p. 176: `R(q) = (u'/c' − 1)/(u'/c' − k)`. -/
theorem Rfun_eq_ratio (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    Rfun P k q = (ratio P q - 1) / (ratio P q - k) := by
  have := (hS.deriv_c_pos hq).ne'
  rw [Rfun, ratio]
  field_simp

/-- Nosal and Rocheteau (2011), p. 177: `R(q) ≥ 0` on `(0, q*]` (`k < 1`). -/
theorem Rfun_nonneg (hS : P.Smooth) (hk : k < 1) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ P.qstar) :
    0 ≤ Rfun P k q :=
  div_nonneg (deriv_sub_nonneg hS hq0 hq) (deriv_lhs717_pos hS hk hq0 hq).le

/-- Nosal and Rocheteau (2011), p. 177: `R(q) > 0` on `(0, q*)` (`k < 1`). -/
theorem Rfun_pos (hS : P.Smooth) (hk : k < 1) {q : ℝ} (hq0 : 0 < q) (hq : q < P.qstar) :
    0 < Rfun P k q :=
  div_pos (deriv_sub_pos hS hq0 hq) (deriv_lhs717_pos hS hk hq0 hq.le)

/-- Nosal and Rocheteau (2011), p. 177: "the squared bracketed term … is less than one":
`R(q) < 1` on `(0, q*]` (`k < 1`). -/
theorem Rfun_lt_one (hS : P.Smooth) (hk : k < 1) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ P.qstar) :
    Rfun P k q < 1 := by
  have hd := deriv_lhs717_pos hS hk hq0 hq
  rw [Rfun, div_lt_one hd]
  have := hS.deriv_c_pos hq0
  nlinarith

/-- Nosal and Rocheteau (2011), p. 176 (the gap in the concavity argument): `R` is antitone on
`(0, q*]` because `u'/c'` is decreasing. -/
theorem Rfun_antitoneOn (hS : P.Smooth) (hk : k < 1) :
    AntitoneOn (Rfun P k) (Set.Ioc 0 P.qstar) := by
  intro x hx y hy hxy
  rw [Rfun_eq_ratio hS hx.1, Rfun_eq_ratio hS hy.1]
  have hrx := one_le_ratio hS hx.1 hx.2
  have hry := one_le_ratio hS hy.1 hy.2
  have hr : ratio P y ≤ ratio P x := (ratio_strictAntiOn hS).antitoneOn hx.1 hy.1 hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Nosal and Rocheteau (2011), (7.24), p. 176: `S_L` is strictly increasing on `[0, q*]`. -/
theorem SL_strictMonoOn : StrictMonoOn P.surplus (Set.Icc 0 P.qstar) := P.surplus_strictMonoOn

/-- Nosal and Rocheteau (2011), (7.25), p. 175–176: `S_H(q_L) = u(q_H) − c(q_H)` is strictly
increasing in `q_L` on `[0, q*]`. -/
theorem SH_strictMonoOn (hk : k ≤ 1) :
    StrictMonoOn (fun qL => P.surplus (qHof P k qL)) (Set.Icc 0 P.qstar) := by
  intro x hx y hy hxy
  have h := qHof_strictMonoOn (P := P) hk hx hy hxy
  have sx := qHof_spec (P := P) hk hx
  have sy := qHof_spec (P := P) hk hy
  exact P.surplus_strictMonoOn sx.1 sy.1 h

/-- Nosal and Rocheteau (2011), (7.25), p. 176, and (7.29), p. 177, corrected: the derivative of
`S_H` with respect to `q_L` is `R(q_H)(u'(q_L) − c'(q_L))`. -/
theorem hasDerivAt_SH (hS : P.Smooth) (hk : k < 1) {qL : ℝ} (hq0 : 0 < qL)
    (hq : qL ≤ P.qstar) :
    HasDerivAt (fun x => P.surplus (qHof P k x))
      (Rfun P k (qHof P k qL) * (deriv P.u qL - deriv P.c qL)) qL := by
  have hI := qHof_mem_Ioo hk ⟨hq0.le, hq⟩ hq0
  have h := (hasDerivAt_SL hS hI.1).comp qL (hasDerivAt_qHof hS hk hq0 hq)
  refine h.congr_deriv ?_
  unfold Rfun
  ring

/-- Nosal and Rocheteau (2011), (7.25), p. 176, and (7.29), p. 177, **printed error**: the
printed left side `dS_H/dq_H` (the derivative of `u − c` at `q_H`) is not the right side
`R(q_H)(u'(q_L) − c'(q_L))`: at `q_L = q*` the right side is `0` while `u'(q_H) − c'(q_H) > 0`. -/
theorem printed_725_false (hS : P.Smooth) (hk : k < 1) :
    deriv P.surplus (qHof P k P.qstar) ≠
      Rfun P k (qHof P k P.qstar) * (deriv P.u P.qstar - deriv P.c P.qstar) := by
  have hI := qHof_mem_Ioo hk ⟨P.qstar_pos.le, le_rfl⟩ P.qstar_pos
  rw [deriv_sub_qstar hS, mul_zero, (hasDerivAt_SL hS hI.1).deriv]
  exact (deriv_sub_pos hS hI.1 hI.2).ne'

/-- Nosal and Rocheteau (2011), (7.25), p. 176, printed error, instance `u = 2√q`, `c = q`,
`γ̲/γ̄ = 1/2`: `dS_H/dq_H` differs from the printed right side at `q_L = q* = 1`. -/
theorem sqrtLinear_printed_725_false :
    deriv Examples.sqrtLinear.surplus (qHof Examples.sqrtLinear (1 / 2) Examples.sqrtLinear.qstar)
      ≠ Rfun Examples.sqrtLinear (1 / 2) (qHof Examples.sqrtLinear (1 / 2)
          Examples.sqrtLinear.qstar) *
        (deriv Examples.sqrtLinear.u Examples.sqrtLinear.qstar -
          deriv Examples.sqrtLinear.c Examples.sqrtLinear.qstar) :=
  printed_725_false Examples.sqrtLinear_smooth (by norm_num)

/-- Nosal and Rocheteau (2011), p. 177: `S_H' = R(q_H) S_L' ≤ S_L'` on `(0, q*]`. -/
theorem SH_deriv_le (hS : P.Smooth) (hk : k < 1) {qL : ℝ} (hq0 : 0 < qL) (hq : qL ≤ P.qstar) :
    Rfun P k (qHof P k qL) * (deriv P.u qL - deriv P.c qL) ≤ deriv P.u qL - deriv P.c qL := by
  have hI := qHof_mem_Ioo hk ⟨hq0.le, hq⟩ hq0
  have h1 := Rfun_lt_one hS hk hI.1 (hI.2.le.trans hq)
  have h2 := deriv_sub_nonneg hS hq0 hq
  nlinarith

/-- Nosal and Rocheteau (2011), p. 177: `S_H' < S_L'` iff `q_L < q*` (for `q_L ∈ (0, q*]`). -/
theorem SH_deriv_lt_iff (hS : P.Smooth) (hk : k < 1) {qL : ℝ} (hq0 : 0 < qL)
    (hq : qL ≤ P.qstar) :
    Rfun P k (qHof P k qL) * (deriv P.u qL - deriv P.c qL) < deriv P.u qL - deriv P.c qL ↔
      qL < P.qstar := by
  have hI := qHof_mem_Ioo hk ⟨hq0.le, hq⟩ hq0
  have h1 := Rfun_lt_one hS hk hI.1 (hI.2.le.trans hq)
  constructor
  · intro h
    refine lt_of_le_of_ne hq ?_
    rintro rfl
    rw [deriv_sub_qstar hS, mul_zero] at h
    exact lt_irrefl _ h
  · intro h
    have h2 := deriv_sub_pos hS hq0 h
    nlinarith

/-! ### Concavity of (7.27) -/

/-- Nosal and Rocheteau (2011), p. 176 (a gap: the book's "we can deduce" needs `R` antitone):
`S_H(q_L) = u(q_H(q_L)) − c(q_H(q_L))` is concave on `[0, q*]` for `k < 1`. -/
theorem SH_concaveOn (hS : P.Smooth) (hk : k < 1) :
    ConcaveOn ℝ (Set.Icc 0 P.qstar) (fun x => P.surplus (qHof P k x)) := by
  have hcont : ContinuousOn (fun x => P.surplus (qHof P k x)) (Set.Icc 0 P.qstar) :=
    P.surplus_continuousOn.comp (qHof_continuousOn hS hk)
      (fun x hx => Set.mem_Ici.mpr (qHof_nonneg hk.le hx))
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hcont ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_SH hS hk hx.1 hx.2.le).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hasDerivAt_SH hS hk hx.1 hx.2.le).deriv, (hasDerivAt_SH hS hk hy.1 hy.2.le).deriv]
    have hIx := qHof_mem_Ioo hk ⟨hx.1.le, hx.2.le⟩ hx.1
    have hIy := qHof_mem_Ioo hk ⟨hy.1.le, hy.2.le⟩ hy.1
    have hq : qHof P k x ≤ qHof P k y :=
      (qHof_strictMonoOn hk.le).monotoneOn ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy
    have hR : Rfun P k (qHof P k y) ≤ Rfun P k (qHof P k x) :=
      Rfun_antitoneOn hS hk ⟨hIx.1, hIx.2.le.trans hx.2.le⟩ ⟨hIy.1, hIy.2.le.trans hy.2.le⟩ hq
    have hR0 := Rfun_nonneg hS hk hIy.1 (hIy.2.le.trans hy.2.le)
    have hSd : deriv P.u y - deriv P.c y ≤ deriv P.u x - deriv P.c x := by
      have hconc : ConcaveOn ℝ (Set.Ioi 0) P.surplus :=
        P.surplus_strictConcaveOn.concaveOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
      have := hconc.antitoneOn_deriv (fun z hz => (hasDerivAt_SL hS hz).differentiableAt)
        (Set.mem_Ioi.mpr hx.1) (Set.mem_Ioi.mpr hy.1) hxy
      rwa [(hasDerivAt_SL hS hx.1).deriv, (hasDerivAt_SL hS hy.1).deriv] at this
    have hSy := deriv_sub_nonneg hS hy.1 hy.2.le
    calc Rfun P k (qHof P k y) * (deriv P.u y - deriv P.c y)
        ≤ Rfun P k (qHof P k x) * (deriv P.u y - deriv P.c y) :=
          mul_le_mul_of_nonneg_right hR hSy
      _ ≤ Rfun P k (qHof P k x) * (deriv P.u x - deriv P.c x) :=
          mul_le_mul_of_nonneg_left hSd (hR0.trans hR)

/-! ### The buyer's problem (7.21)–(7.23), (7.27) -/

/-- Nosal and Rocheteau (2011), (7.27), p. 176: the buyer's objective as a choice of `q_L`,
`−ı̂ γ̄ c(q_L) + σ [α (u(q_L) − c(q_L)) + (1 − α)(u(q_H) − c(q_H))]`, `q_H = q_H(q_L)` from
(7.22) with `k = γ̲/γ̄`. -/
noncomputable def obj727 (P : DMPrefs) (σ α γL γH ih qL : ℝ) : ℝ :=
  -ih * (γH * P.c qL) + σ * (α * P.surplus qL + (1 - α) * P.surplus (qHof P (γL / γH) qL))

/-- Nosal and Rocheteau (2011), (7.27)–(7.28), p. 176: the derivative of the objective (7.27),
`−ı̂ γ̄ c'(q_L) + σ [α S_L' + (1 − α) R(q_H) S_L']`. -/
noncomputable def dobj727 (P : DMPrefs) (σ α γL γH ih qL : ℝ) : ℝ :=
  -ih * (γH * deriv P.c qL) + σ * (α * (deriv P.u qL - deriv P.c qL) +
    (1 - α) * (Rfun P (γL / γH) (qHof P (γL / γH) qL) * (deriv P.u qL - deriv P.c qL)))

/-- Nosal and Rocheteau (2011), (7.28), p. 176: the right side of (7.28),
`σ [(1 − α)(u'(q_H) − c'(q_H))/(γ̄ u'(q_H) − γ̲ c'(q_H)) + α/γ̄] (u'(q_L)/c'(q_L) − 1)`. -/
noncomputable def rhs728 (P : DMPrefs) (σ α γL γH qL : ℝ) : ℝ :=
  σ * ((1 - α) * ((deriv P.u (qHof P (γL / γH) qL) - deriv P.c (qHof P (γL / γH) qL)) /
    (γH * deriv P.u (qHof P (γL / γH) qL) - γL * deriv P.c (qHof P (γL / γH) qL))) + α / γH) *
    (ratio P qL - 1)

variable {σ α γL γH ih : ℝ}

/-- Nosal and Rocheteau (2011), p. 175: `k = γ̲/γ̄ < 1` for `0 < γ̲ < γ̄`. -/
theorem k_lt_one (hL : 0 < γL) (hLH : γL < γH) : γL / γH < 1 :=
  (div_lt_one (hL.trans hLH)).mpr hLH

/-- Nosal and Rocheteau (2011), (7.27), p. 176: under `DMPrefs.Smooth`, (7.27) has derivative
`dobj727` at every `q_L ∈ (0, q*]`. -/
theorem hasDerivAt_obj727 (hS : P.Smooth) (hL : 0 < γL) (hLH : γL < γH) {qL : ℝ}
    (hq0 : 0 < qL) (hq : qL ≤ P.qstar) :
    HasDerivAt (obj727 P σ α γL γH ih) (dobj727 P σ α γL γH ih qL) qL := by
  have h1 := ((hS.c_differentiableAt qL hq0).hasDerivAt.const_mul γH).const_mul (-ih)
  have h2 := hasDerivAt_SL hS hq0
  have h3 := hasDerivAt_SH hS (k_lt_one hL hLH) hq0 hq
  have := h1.add (((h2.const_mul α).add (h3.const_mul (1 - α))).const_mul σ)
  exact this

/-- Nosal and Rocheteau (2011), (7.28), p. 176:
`(u'(q) − c'(q))/(γ̄ u'(q) − γ̲ c'(q)) = R(q)/γ̄`. -/
theorem bracket_eq (hL : 0 < γL) (hLH : γL < γH) (q : ℝ) :
    (deriv P.u q - deriv P.c q) / (γH * deriv P.u q - γL * deriv P.c q) =
      Rfun P (γL / γH) q / γH := by
  have hH : 0 < γH := hL.trans hLH
  rw [Rfun, div_div]
  congr 1
  field_simp

/-- Nosal and Rocheteau (2011), (7.28), p. 176: the right side of (7.28) in terms of `R`,
`σ ((1 − α) R(q_H) + α)/γ̄ · (u'(q_L)/c'(q_L) − 1)`. -/
theorem rhs728_eq (hL : 0 < γL) (hLH : γL < γH) (qL : ℝ) :
    rhs728 P σ α γL γH qL =
      σ * ((1 - α) * Rfun P (γL / γH) (qHof P (γL / γH) qL) + α) / γH * (ratio P qL - 1) := by
  have hH : 0 < γH := hL.trans hLH
  rw [rhs728, bracket_eq hL hLH]
  field_simp

/-- Nosal and Rocheteau (2011), (7.27)–(7.28), p. 176: the derivative of (7.27) is
`γ̄ c'(q_L) (rhs(7.28) − ı̂)`, so (7.28) is the first-order condition of (7.27). -/
theorem dobj727_eq (hS : P.Smooth) (hL : 0 < γL) (hLH : γL < γH) {qL : ℝ} (hq0 : 0 < qL) :
    dobj727 P σ α γL γH ih qL = γH * deriv P.c qL * (rhs728 P σ α γL γH qL - ih) := by
  have hH : 0 < γH := hL.trans hLH
  rw [rhs728_eq hL hLH, dobj727, deriv_sub_eq hS hq0]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (7.28), p. 176: the first-order condition: for `q_L > 0`,
`dobj727 = 0` iff `ı̂ = rhs(7.28)`. -/
theorem dobj727_eq_zero_iff (hS : P.Smooth) (hL : 0 < γL) (hLH : γL < γH) {qL : ℝ}
    (hq0 : 0 < qL) : dobj727 P σ α γL γH ih qL = 0 ↔ ih = rhs728 P σ α γL γH qL := by
  rw [dobj727_eq hS hL hLH hq0]
  have h1 : γH * deriv P.c qL ≠ 0 := (mul_pos (hL.trans hLH) (hS.deriv_c_pos hq0)).ne'
  rw [mul_eq_zero, or_iff_right h1, sub_eq_zero, eq_comm]

/-- Nosal and Rocheteau (2011), p. 177: `rhs(7.28) ≥ σα/γ̄ (u'/c' − 1)` on `(0, q*]`. -/
theorem rhs728_ge (hS : P.Smooth) (hσ : 0 < σ) (hα1 : α ≤ 1) (hL : 0 < γL) (hLH : γL < γH)
    {qL : ℝ} (hq0 : 0 < qL) (hq : qL ≤ P.qstar) :
    σ * α / γH * (ratio P qL - 1) ≤ rhs728 P σ α γL γH qL := by
  have hH : 0 < γH := hL.trans hLH
  have hk := k_lt_one hL hLH
  have hI := qHof_mem_Ioo hk ⟨hq0.le, hq⟩ hq0
  have hR := Rfun_nonneg hS hk hI.1 (hI.2.le.trans hq)
  have hr := one_le_ratio hS hq0 hq
  rw [rhs728_eq hL hLH]
  have h1 : σ * α / γH ≤ σ * ((1 - α) * Rfun P (γL / γH) (qHof P (γL / γH) qL) + α) / γH := by
    apply div_le_div_of_nonneg_right _ hH.le
    have := mul_nonneg (by linarith : 0 ≤ 1 - α) hR
    nlinarith
  exact mul_le_mul_of_nonneg_right h1 (by linarith)

/-- Nosal and Rocheteau (2011), p. 177: "the right side of (7.28) varies from `+∞` …": it tends
to `+∞` as `q_L → 0⁺` (this uses `u'(0) = ∞`, part of `DMPrefs.Smooth`; a gap in the book). -/
theorem tendsto_rhs728 (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) : Tendsto (rhs728 P σ α γL γH) (𝓝[>] 0) atTop := by
  have hH : 0 < γH := hL.trans hLH
  have h := (tendsto_atTop_add_const_right _ (-1) (tendsto_ratio hS)).const_mul_atTop
    (div_pos (mul_pos hσ hα0) hH)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [Ioo_mem_nhdsGT P.qstar_pos] with q hq
  have := rhs728_ge hS hσ hα1 hL hLH hq.1 hq.2.le
  rw [← sub_eq_add_neg]
  exact this

/-- Nosal and Rocheteau (2011), p. 177: "… to `0` as `q_L` varies to `q*`": `rhs(7.28) = 0` at
`q*`. -/
theorem rhs728_qstar (hS : P.Smooth) : rhs728 P σ α γL γH P.qstar = 0 := by
  rw [rhs728, ratio_qstar hS, sub_self, mul_zero]

/-- Nosal and Rocheteau (2011), p. 177: `rhs(7.28) > 0` on `(0, q*)`. -/
theorem rhs728_pos (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) {qL : ℝ} (hq0 : 0 < qL) (hq : qL < P.qstar) : 0 < rhs728 P σ α γL γH qL :=
  lt_of_lt_of_le (mul_pos (div_pos (mul_pos hσ hα0) (hL.trans hLH))
    (by linarith [one_lt_ratio hS hq0 hq])) (rhs728_ge hS hσ hα1 hL hLH hq0 hq.le)

/-- Nosal and Rocheteau (2011), p. 177: the right side of (7.28) is strictly decreasing on
`(0, q*]`, hence (7.28) has at most one root. -/
theorem rhs728_strictAntiOn (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) :
    StrictAntiOn (rhs728 P σ α γL γH) (Set.Ioc 0 P.qstar) := by
  have hH : 0 < γH := hL.trans hLH
  have hk := k_lt_one hL hLH
  intro x hx y hy hxy
  rw [rhs728_eq hL hLH, rhs728_eq hL hLH]
  have hIx := qHof_mem_Ioo hk ⟨hx.1.le, hx.2⟩ hx.1
  have hIy := qHof_mem_Ioo hk ⟨hy.1.le, hy.2⟩ hy.1
  have hq : qHof P (γL / γH) x ≤ qHof P (γL / γH) y :=
    (qHof_strictMonoOn hk.le).monotoneOn ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy.le
  have hR : Rfun P (γL / γH) (qHof P (γL / γH) y) ≤ Rfun P (γL / γH) (qHof P (γL / γH) x) :=
    Rfun_antitoneOn hS hk ⟨hIx.1, hIx.2.le.trans hx.2⟩ ⟨hIy.1, hIy.2.le.trans hy.2⟩ hq
  have hR0 := Rfun_nonneg hS hk hIy.1 (hIy.2.le.trans hy.2)
  have hr : ratio P y < ratio P x := ratio_strictAntiOn hS hx.1 hy.1 hxy
  have hry := one_le_ratio hS hy.1 hy.2
  have hF1 : σ * ((1 - α) * Rfun P (γL / γH) (qHof P (γL / γH) y) + α) / γH ≤
      σ * ((1 - α) * Rfun P (γL / γH) (qHof P (γL / γH) x) + α) / γH := by
    apply div_le_div_of_nonneg_right _ hH.le
    have := mul_le_mul_of_nonneg_left hR (by linarith : 0 ≤ 1 - α)
    nlinarith
  have hF1x : 0 < σ * ((1 - α) * Rfun P (γL / γH) (qHof P (γL / γH) x) + α) / γH := by
    have := mul_nonneg (by linarith : 0 ≤ 1 - α) (hR0.trans hR)
    positivity
  calc σ * ((1 - α) * Rfun P (γL / γH) (qHof P (γL / γH) y) + α) / γH * (ratio P y - 1)
      ≤ σ * ((1 - α) * Rfun P (γL / γH) (qHof P (γL / γH) x) + α) / γH * (ratio P y - 1) :=
        mul_le_mul_of_nonneg_right hF1 (by linarith)
    _ < σ * ((1 - α) * Rfun P (γL / γH) (qHof P (γL / γH) x) + α) / γH * (ratio P x - 1) :=
        mul_lt_mul_of_pos_left (by linarith) hF1x

/-- Nosal and Rocheteau (2011), (7.27), p. 176 (a gap): for `ı̂ ≥ 0`, `σ > 0`, `α ∈ (0, 1]`, the
objective (7.27) is strictly concave on `[0, q*]`. -/
theorem obj727_strictConcaveOn (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) (hih : 0 ≤ ih) :
    StrictConcaveOn ℝ (Set.Icc 0 P.qstar) (obj727 P σ α γL γH ih) := by
  have hH : 0 < γH := hL.trans hLH
  have h1 : StrictConcaveOn ℝ (Set.Icc 0 P.qstar) (fun x => σ * α * P.surplus x) :=
    Examples.strictConcaveOn_const_mul (mul_pos hσ hα0)
      (P.surplus_strictConcaveOn.subset Set.Icc_subset_Ici_self (convex_Icc _ _))
  have h2 : ConcaveOn ℝ (Set.Icc 0 P.qstar)
      (fun x => σ * (1 - α) * P.surplus (qHof P (γL / γH) x)) :=
    (SH_concaveOn hS (k_lt_one hL hLH)).smul (mul_nonneg hσ.le (by linarith))
  have h3 : ConcaveOn ℝ (Set.Icc 0 P.qstar) (fun x => -(ih * γH * P.c x)) :=
    ((P.c_convexOn.smul (mul_nonneg hih hH.le)).subset Set.Icc_subset_Ici_self
      (convex_Icc _ _)).neg
  have := (h1.add_concaveOn h2).add_concaveOn h3
  refine this.congr (fun x _ => ?_)
  simp only [Pi.add_apply, obj727]
  ring

/-- Nosal and Rocheteau (2011), (7.28), p. 176: the first-order condition is sufficient: if
`q_L ∈ (0, q*)` solves (7.28), it maximises (7.27) on `[0, q*]` (`ı̂ ≥ 0`). -/
theorem obj727_isMaxOn_of_root (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) (hih : 0 ≤ ih) {qL : ℝ} (hq : qL ∈ Set.Ioo 0 P.qstar)
    (hroot : ih = rhs728 P σ α γL γH qL) :
    IsMaxOn (obj727 P σ α γL γH ih) (Set.Icc 0 P.qstar) qL := by
  have hF : HasDerivAt (obj727 P σ α γL γH ih) 0 qL := by
    have := hasDerivAt_obj727 (σ := σ) (α := α) (ih := ih) hS hL hLH hq.1 hq.2.le
    rwa [(dobj727_eq_zero_iff hS hL hLH hq.1).mpr hroot] at this
  have hconc := (obj727_strictConcaveOn hS hσ hα0 hα1 hL hLH hih).concaveOn
  have hmem : qL ∈ Set.Icc 0 P.qstar := ⟨hq.1.le, hq.2.le⟩
  intro y hy
  change obj727 P σ α γL γH ih y ≤ obj727 P σ α γL γH ih qL
  rcases lt_trichotomy y qL with hlt | heq | hgt
  · have hs := hconc.le_slope_of_hasDerivAt hy hmem hlt hF
    rw [slope_def_field] at hs
    have := (le_div_iff₀ (sub_pos.mpr hlt)).mp hs
    linarith
  · rw [heq]
  · have hs := hconc.slope_le_of_hasDerivAt hmem hy hgt hF
    rw [slope_def_field] at hs
    have := (div_le_iff₀ (sub_pos.mpr hgt)).mp hs
    linarith

/-- Nosal and Rocheteau (2011), p. 177: for `ı̂ > 0`, (7.28) has a root in `(0, q*)` (by
Darboux's theorem for the derivative of (7.27), positive near `0` and negative at `q*`). -/
theorem exists_root728 (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) (hih : 0 < ih) :
    ∃ qL ∈ Set.Ioo 0 P.qstar, ih = rhs728 P σ α γL γH qL := by
  have hH : 0 < γH := hL.trans hLH
  obtain ⟨a, ha1, ha2⟩ := ((tendsto_rhs728 (P := P) hS hσ hα0 hα1 hL hLH).eventually_gt_atTop
    ih |>.and (Ioo_mem_nhdsGT P.qstar_pos)).exists
  have hda : 0 < dobj727 P σ α γL γH ih a := by
    rw [dobj727_eq hS hL hLH ha2.1]
    exact mul_pos (mul_pos hH (hS.deriv_c_pos ha2.1)) (by linarith)
  have hdb : dobj727 P σ α γL γH ih P.qstar < 0 := by
    rw [dobj727_eq hS hL hLH P.qstar_pos, rhs728_qstar hS, zero_sub]
    have := mul_pos hH (hS.deriv_c_pos P.qstar_pos)
    nlinarith
  obtain ⟨x, hx, hx0⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt (f := obj727 P σ α γL γH ih)
    ha2.2.le (fun x hx => (hasDerivAt_obj727 hS hL hLH (ha2.1.trans_le hx.1)
      hx.2).hasDerivWithinAt) hda hdb
  refine ⟨x, ⟨ha2.1.trans hx.1, hx.2⟩, ?_⟩
  exact (dobj727_eq_zero_iff hS hL hLH (ha2.1.trans hx.1)).mp hx0

/-- Nosal and Rocheteau (2011), p. 177: "there is a unique `q_L` that solves (7.28)": for `ı̂ > 0`
exactly one root in `(0, q*)`. -/
theorem rhs728_existsUnique (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) (hih : 0 < ih) :
    ∃! qL, qL ∈ Set.Ioo 0 P.qstar ∧ ih = rhs728 P σ α γL γH qL := by
  obtain ⟨x, hx, hr⟩ := exists_root728 (P := P) hS hσ hα0 hα1 hL hLH hih
  refine ⟨x, ⟨hx, hr⟩, fun y ⟨hy, hry⟩ => ?_⟩
  exact (rhs728_strictAntiOn hS hσ hα0 hα1 hL hLH).injOn ⟨hy.1, hy.2.le⟩ ⟨hx.1, hx.2.le⟩
    (hry.symm.trans hr)

/-- Nosal and Rocheteau (2011), (7.27)–(7.28), pp. 176–177: for `ı̂ > 0`, `q_L` solves (7.27)
on `[0, q*]` iff it is the root of (7.28) in `(0, q*)`. -/
theorem obj727_isMaxOn_iff (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) (hih : 0 < ih) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) :
    IsMaxOn (obj727 P σ α γL γH ih) (Set.Icc 0 P.qstar) qL ↔
      qL ∈ Set.Ioo 0 P.qstar ∧ ih = rhs728 P σ α γL γH qL := by
  obtain ⟨x, hx, hr⟩ := exists_root728 (P := P) hS hσ hα0 hα1 hL hLH hih
  have hxmax := obj727_isMaxOn_of_root hS hσ hα0 hα1 hL hLH hih.le hx hr
  constructor
  · intro hmax
    have := (obj727_strictConcaveOn hS hσ hα0 hα1 hL hLH hih.le).eq_of_isMaxOn hmax hxmax hqL
      ⟨hx.1.le, hx.2.le⟩
    rw [this]
    exact ⟨hx, hr⟩
  · rintro ⟨hq, hroot⟩
    exact obj727_isMaxOn_of_root hS hσ hα0 hα1 hL hLH hih.le hq hroot

/-- Nosal and Rocheteau (2011), (7.27), p. 176: for `ı̂ > 0`, (7.27) has a unique maximiser on
`[0, q*]`. -/
theorem obj727_existsUnique (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) (hih : 0 < ih) :
    ∃! qL, qL ∈ Set.Icc 0 P.qstar ∧ IsMaxOn (obj727 P σ α γL γH ih) (Set.Icc 0 P.qstar) qL := by
  obtain ⟨x, ⟨hx, hr⟩, hu⟩ := rhs728_existsUnique (P := P) hS hσ hα0 hα1 hL hLH hih
  refine ⟨x, ⟨⟨hx.1.le, hx.2.le⟩, obj727_isMaxOn_of_root hS hσ hα0 hα1 hL hLH hih.le hx hr⟩,
    fun y ⟨hy, hmax⟩ => hu y ((obj727_isMaxOn_iff hS hσ hα0 hα1 hL hLH hih hy).mp hmax)⟩

/-- Nosal and Rocheteau (2011), p. 184: at `ı̂ = 0`, `q*` is the unique maximiser of (7.27) on
`[0, q*]`. -/
theorem obj727_isMaxOn_zero_iff (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) :
    IsMaxOn (obj727 P σ α γL γH 0) (Set.Icc 0 P.qstar) qL ↔ qL = P.qstar := by
  have hk := (k_lt_one hL hLH).le
  have hmono : StrictMonoOn (obj727 P σ α γL γH 0) (Set.Icc 0 P.qstar) := by
    intro x hx y hy hxy
    have h1 := P.surplus_strictMonoOn hx hy hxy
    have h2 := (SH_strictMonoOn (P := P) hk).monotoneOn hx hy hxy.le
    simp only [obj727, neg_zero, zero_mul, zero_add]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - α)
    have h4 := mul_lt_mul_of_pos_left h1 hα0
    nlinarith
  have hq : P.qstar ∈ Set.Icc 0 P.qstar := ⟨P.qstar_pos.le, le_rfl⟩
  constructor
  · intro hmax
    by_contra hne
    have := hmono hqL hq (lt_of_le_of_ne hqL.2 hne)
    exact absurd (hmax hq) (not_le.mpr this)
  · rintro rfl y hy
    exact hmono.monotoneOn hy hq hy.2

open Classical in
/-- Nosal and Rocheteau (2011), (7.28), p. 177: the equilibrium L quantity, the root of (7.28)
in `(0, q*)` (`q*` when there is none, which is the case `ı̂ ≤ 0`). -/
noncomputable def qLeq (P : DMPrefs) (σ α γL γH ih : ℝ) : ℝ :=
  if h : ∃ q, q ∈ Set.Ioo 0 P.qstar ∧ ih = rhs728 P σ α γL γH q then h.choose else P.qstar

/-- Nosal and Rocheteau (2011), (7.28), p. 177: for `ı̂ > 0`, `q_L ∈ (0, q*)` solves (7.28). -/
theorem qLeq_spec (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) (hih : 0 < ih) :
    qLeq P σ α γL γH ih ∈ Set.Ioo 0 P.qstar ∧ ih = rhs728 P σ α γL γH (qLeq P σ α γL γH ih) := by
  have h : ∃ q, q ∈ Set.Ioo 0 P.qstar ∧ ih = rhs728 P σ α γL γH q := by
    obtain ⟨x, hx, hr⟩ := exists_root728 (P := P) hS hσ hα0 hα1 hL hLH hih
    exact ⟨x, hx, hr⟩
  simp only [qLeq, h, ↓reduceDIte]
  exact h.choose_spec

/-- Nosal and Rocheteau (2011), p. 184: for `ı̂ ≤ 0` (7.28) has no root in `(0, q*)` and
`q_L = q*`. -/
theorem qLeq_of_nonpos (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) (hih : ih ≤ 0) : qLeq P σ α γL γH ih = P.qstar := by
  have h : ¬ ∃ q, q ∈ Set.Ioo 0 P.qstar ∧ ih = rhs728 P σ α γL γH q := by
    rintro ⟨q, hq, hr⟩
    have := rhs728_pos hS hσ hα0 hα1 hL hLH hq.1 hq.2
    linarith
  simp only [qLeq, h, ↓reduceDIte]

/-- Nosal and Rocheteau (2011), (7.27), p. 176: for `ı̂ > 0`, `q_L` is the unique maximiser of
(7.27). -/
theorem qLeq_isMaxOn (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) (hih : 0 < ih) :
    IsMaxOn (obj727 P σ α γL γH ih) (Set.Icc 0 P.qstar) (qLeq P σ α γL γH ih) := by
  have h := qLeq_spec (P := P) hS hσ hα0 hα1 hL hLH hih
  exact obj727_isMaxOn_of_root hS hσ hα0 hα1 hL hLH hih.le h.1 h.2

/-! ### From money holdings to `q_L`: (7.21)–(7.23) -/

/-- Nosal and Rocheteau (2011), (7.23), p. 175: the buyer's objective in real balances
`z = φ_{t−1} m`, `−ı̂ z + σ [α S(q_L) + (1 − α) S(q_H)]`, `q_L = min(q*, c⁻¹(z/γ̄))`. -/
noncomputable def obj723 (P : DMPrefs) (σ α γL γH ih z : ℝ) : ℝ :=
  -ih * z + σ * (α * P.surplus (tq P (z / γH)) +
    (1 - α) * P.surplus (qHof P (γL / γH) (tq P (z / γH))))

/-- Nosal and Rocheteau (2011), (7.21), p. 174: the buyer's CM objective in money with the
separating offers of §7.2 at `φ_L = φ_{t−1}/γ̄`, `φ_H = φ_{t−1}/γ̲`: matched buyers consume and
resell `m − d` at the realised value, unmatched buyers resell `m` (expected value `φᵉ m`). -/
noncomputable def obj721 (P : DMPrefs) (β σ α γL γH φ m : ℝ) : ℝ :=
  -φ * m + β * (σ * (α * (P.u (qL P (φ / γH) m) + φ / γH * (m - dL P (φ / γH) m)) +
    (1 - α) * (P.u (qH P (φ / γH) (φ / γL) m) + φ / γL * (m - dH P (φ / γH) (φ / γL) m))) +
    (1 - σ) * (Rbar α γL γH * φ) * m)

variable {β : ℝ}

/-- Nosal and Rocheteau (2011), (7.21)–(7.23), pp. 174–175: (7.21) is `β` times (7.23) at
`z = φ_{t−1} m`, with `ı̂ = β⁻¹ − R̄`. -/
theorem obj721_eq (hβ : 0 < β) (hL : 0 < γL) (hLH : γL ≤ γH) {φ m : ℝ} (hφ : 0 < φ)
    (hm : 0 ≤ m) :
    obj721 P β σ α γL γH φ m = β * obj723 P σ α γL γH (ihat β α γL γH) (φ * m) := by
  have hH : 0 < γH := hL.trans_le hLH
  have hφL : 0 < φ / γH := div_pos hφ hH
  have hLe : φ / γH ≤ φ / γL := div_le_div_of_nonneg_left hφ.le hL hLH
  have hk : φ / γH / (φ / γL) = γL / γH := by field_simp
  have hqL : qL P (φ / γH) m = tq P (φ * m / γH) := by
    rw [qL]
    congr 1
    ring
  have hqH : qH P (φ / γH) (φ / γL) m = qHof P (γL / γH) (tq P (φ * m / γH)) := by
    rw [qH, hk, hqL]
  have hdL : φ / γH * dL P (φ / γH) m = P.c (qL P (φ / γH) m) := by
    rw [dL, mul_div_cancel₀ _ hφL.ne']
  have hdH := pc_binds (P := P) hφL hLe hm
  unfold obj721 obj723 ihat Rbar
  rw [mul_sub, mul_sub, hdL, ← hdH, hqH, ← hqL]
  simp only [DMPrefs.surplus]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (7.21)–(7.23), p. 175: `m ≥ 0` solves (7.21) iff `z = φ_{t−1} m`
solves (7.23) over `z ≥ 0`. -/
theorem obj721_isMaxOn_iff (hβ : 0 < β) (hL : 0 < γL) (hLH : γL ≤ γH) {φ m : ℝ} (hφ : 0 < φ)
    (hm : 0 ≤ m) :
    IsMaxOn (obj721 P β σ α γL γH φ) (Set.Ici 0) m ↔
      IsMaxOn (obj723 P σ α γL γH (ihat β α γL γH)) (Set.Ici 0) (φ * m) := by
  constructor
  · intro h z (hz : 0 ≤ z)
    have := h (show z / φ ∈ Set.Ici 0 from div_nonneg hz hφ.le)
    simp only [Set.mem_ofPred_eq, obj721_eq hβ hL hLH hφ hm,
      obj721_eq hβ hL hLH hφ (div_nonneg hz hφ.le)] at this ⊢
    rw [mul_div_cancel₀ z hφ.ne'] at this
    exact le_of_mul_le_mul_left this hβ
  · intro h m' (hm' : 0 ≤ m')
    have := h (show φ * m' ∈ Set.Ici 0 from mul_nonneg hφ.le hm')
    simp only [Set.mem_ofPred_eq, obj721_eq hβ hL hLH hφ hm, obj721_eq hβ hL hLH hφ hm'] at this ⊢
    exact mul_le_mul_of_nonneg_left this hβ.le

/-- Nosal and Rocheteau (2011), p. 174, the display before (7.21), as printed:
`−φ_{t−1} m + βσ{α[u(q_L) + (φ_{t−1}/γ̄)(m − d_L)] + (1 − α)[u(q_H) + (φ_{t−1}/γ̲)(m − d_H)]}`
(it omits the resale value `φᵉ m` of the money of unmatched buyers). -/
noncomputable def obj174 (P : DMPrefs) (β σ α γL γH φ m : ℝ) : ℝ :=
  -φ * m + β * σ * (α * (P.u (qL P (φ / γH) m) + φ / γH * (m - dL P (φ / γH) m)) +
    (1 - α) * (P.u (qH P (φ / γH) (φ / γL) m) + φ / γL * (m - dH P (φ / γH) (φ / γL) m)))

/-- Nosal and Rocheteau (2011), p. 174, printed error: the display before (7.21) differs from
(7.21) by the unmatched buyers' resale value, `(7.21) = display + β(1 − σ) φᵉ m`. -/
theorem obj721_eq_obj174_add (φ m : ℝ) :
    obj721 P β σ α γL γH φ m = obj174 P β σ α γL γH φ m + β * (1 - σ) * (Rbar α γL γH * φ) * m := by
  unfold obj721 obj174
  ring

/-- Nosal and Rocheteau (2011), p. 174, printed error: for `σ < 1` the printed display is not the
objective (7.21) ("this problem becomes (7.21)" fails) whenever `β, φ_{t−1}, m, R̄ > 0`. -/
theorem printed_174_ne (hβ : 0 < β) (hσ1 : σ < 1) (hR : 0 < Rbar α γL γH) {φ m : ℝ}
    (hφ : 0 < φ) (hm : 0 < m) : obj174 P β σ α γL γH φ m ≠ obj721 P β σ α γL γH φ m := by
  rw [obj721_eq_obj174_add]
  have : 0 < β * (1 - σ) * (Rbar α γL γH * φ) * m :=
    mul_pos (mul_pos (mul_pos hβ (by linarith)) (mul_pos hR hφ)) hm
  linarith

/-- Nosal and Rocheteau (2011), p. 174, printed error, instance `u = 2√q`, `c = q`, `β = 9/10`,
`σ = α = 1/2`, `γ̲ = 1`, `γ̄ = 2`, `φ_{t−1} = m = 1`. -/
theorem sqrtLinear_printed_174_ne :
    obj174 Examples.sqrtLinear (9 / 10) (1 / 2) (1 / 2) 1 2 1 1 ≠
      obj721 Examples.sqrtLinear (9 / 10) (1 / 2) (1 / 2) 1 2 1 1 :=
  printed_174_ne (by norm_num) (by norm_num) (by norm_num [Rbar]) one_pos one_pos

/-- Nosal and Rocheteau (2011), (4.9), p. 64, used on p. 176: `q(c(q)) = q` for `q ∈ [0, q*]`. -/
theorem tq_c {q : ℝ} (hq : q ∈ Set.Icc 0 P.qstar) : tq P (P.c q) = q := by
  rcases hq.2.lt_or_eq with h | h
  · rw [tq_of_lt (P.c_strictMonoOn (Set.mem_Ici.mpr hq.1) (Set.mem_Ici.mpr P.qstar_pos.le) h),
      P.cinv_c hq.1]
  · rw [h, tq_of_le le_rfl]

/-- Nosal and Rocheteau (2011), p. 176: at `z = γ̄ c(q_L)`, `q_L ∈ [0, q*]`, (7.23) equals
(7.27). -/
theorem obj723_eq_obj727 (hL : 0 < γL) (hLH : γL < γH) {qL : ℝ}
    (hq : qL ∈ Set.Icc 0 P.qstar) :
    obj723 P σ α γL γH ih (γH * P.c qL) = obj727 P σ α γL γH ih qL := by
  have hH : 0 < γH := hL.trans hLH
  rw [obj723, mul_div_cancel_left₀ _ hH.ne', tq_c hq, obj727]

/-- Nosal and Rocheteau (2011), p. 176: "the buyer will never bring more money than what is
required to buy `q*` in the L-state": for `ı̂ > 0` and `z > γ̄ c(q*)`, (7.23) is strictly below
its value at `γ̄ c(q*)`. -/
theorem obj723_lt_of_gt (hL : 0 < γL) (hLH : γL < γH) (hih : 0 < ih) {z : ℝ}
    (hz : γH * P.c P.qstar < z) :
    obj723 P σ α γL γH ih z < obj723 P σ α γL γH ih (γH * P.c P.qstar) := by
  have hH : 0 < γH := hL.trans hLH
  have h1 : P.c P.qstar ≤ z / γH := (le_div_iff₀ hH).mpr (by linarith)
  rw [obj723, obj723, tq_of_le h1, mul_div_cancel_left₀ _ hH.ne', tq_of_le le_rfl]
  nlinarith

/-- Nosal and Rocheteau (2011), (7.23)–(7.28), pp. 175–177: for `ı̂ > 0`, real balances `z ≥ 0`
solve (7.23) iff `z = γ̄ c(q_L)` with `q_L` the root of (7.28). -/
theorem obj723_isMaxOn_iff (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) (hih : 0 < ih) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (obj723 P σ α γL γH ih) (Set.Ici 0) z ↔ z = γH * P.c (qLeq P σ α γL γH ih) := by
  have hH : 0 < γH := hL.trans hLH
  have hspec := qLeq_spec (P := P) hS hσ hα0 hα1 hL hLH hih
  have hmax := qLeq_isMaxOn (P := P) hS hσ hα0 hα1 hL hLH hih
  have hq0 : qLeq P σ α γL γH ih ∈ Set.Icc 0 P.qstar := ⟨hspec.1.1.le, hspec.1.2.le⟩
  have hqs : P.qstar ∈ Set.Icc 0 P.qstar := ⟨P.qstar_pos.le, le_rfl⟩
  -- every `y ∈ [0, γ̄ c(q*)]` is `γ̄ c(q')` with `q' = c⁻¹(y/γ̄) ∈ [0, q*]`
  have hrep : ∀ y, 0 ≤ y → y ≤ γH * P.c P.qstar →
      P.cinv (y / γH) ∈ Set.Icc 0 P.qstar ∧ y = γH * P.c (P.cinv (y / γH)) := by
    intro y hy hyb
    have hy' : 0 ≤ y / γH := div_nonneg hy hH.le
    refine ⟨⟨P.cinv_nonneg _, ?_⟩, ?_⟩
    · rw [← P.cinv_c P.qstar_pos.le]
      exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hy')
        (Set.mem_Ici.mpr (P.c_nonneg P.qstar_pos.le)) ((div_le_iff₀ hH).mpr (by linarith))
    · rw [P.c_cinv hy', mul_div_cancel₀ _ hH.ne']
  constructor
  · intro hzmax
    have hzb : z ≤ γH * P.c P.qstar := by
      by_contra hgt
      have := obj723_lt_of_gt (σ := σ) (α := α) (P := P) hL hLH hih (not_le.mp hgt)
      exact absurd (hzmax (Set.mem_Ici.mpr (mul_nonneg hH.le (P.c_nonneg P.qstar_pos.le))))
        (not_le.mpr this)
    obtain ⟨hq', hzq⟩ := hrep z hz hzb
    have hq'max : IsMaxOn (obj727 P σ α γL γH ih) (Set.Icc 0 P.qstar) (P.cinv (z / γH)) := by
      intro q hq
      change obj727 P σ α γL γH ih q ≤ obj727 P σ α γL γH ih (P.cinv (z / γH))
      rw [← obj723_eq_obj727 hL hLH hq, ← obj723_eq_obj727 hL hLH hq', ← hzq]
      exact hzmax (Set.mem_Ici.mpr (mul_nonneg hH.le (P.c_nonneg hq.1)))
    have := (obj727_strictConcaveOn hS hσ hα0 hα1 hL hLH hih.le).eq_of_isMaxOn hq'max hmax
      hq' hq0
    rw [hzq, this]
  · rintro rfl y (hy : 0 ≤ y)
    change obj723 P σ α γL γH ih y ≤ obj723 P σ α γL γH ih (γH * P.c (qLeq P σ α γL γH ih))
    rw [obj723_eq_obj727 hL hLH hq0]
    rcases le_or_gt y (γH * P.c P.qstar) with hyb | hyb
    · obtain ⟨hq', hyq⟩ := hrep y hy hyb
      rw [hyq, obj723_eq_obj727 hL hLH hq']
      exact hmax hq'
    · have := obj723_lt_of_gt (σ := σ) (α := α) (P := P) hL hLH hih hyb
      rw [obj723_eq_obj727 hL hLH hqs] at this
      exact this.le.trans (hmax hqs)

/-- Nosal and Rocheteau (2011), p. 177: market clearing `m = M_t` with `φ_{t−1} M_t = γ̄ c(q_L)`
gives `φ_{t−1} = γ̄ c(q_L)/M_t`. -/
theorem phi_eq {φ M qL : ℝ} (hM : 0 < M) (h : φ * M = γH * P.c qL) :
    φ = γH * P.c qL / M := by
  rw [← h, mul_div_cancel_right₀ _ hM.ne']

end NosalRocheteau.InformationInflation.SignallingEquilibrium
