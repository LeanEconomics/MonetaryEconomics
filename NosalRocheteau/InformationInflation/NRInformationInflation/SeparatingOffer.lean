/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.TakeItOrLeaveIt
import NREnvironment.Examples

/-!
# The separating offers of the signalling game

Nosal and Rocheteau (2011), Chapter 7, Section 7.2 "Bargaining under Asymmetric Information",
pp. 171–174, eqs. (7.12)–(7.20), Fig. 7.4.

A buyer who knows the value of money `φ ∈ {φ_L, φ_H}`, `0 < φ_L < φ_H`, holds `m ≥ 0`.

**L-type offer (7.12)–(7.14).** It is the complete-information take-it-or-leave-it offer of
Ch 4: `q_L = min(q*, c⁻¹(φ_L m))`, `d_L = min(c(q*)/φ_L, m)` (`qL`, `dL`, `qL_eq_min`,
`dL_eq_min`); it uniquely solves (7.12) (`offerL_isMaxOn`, `offerL_unique`) and gives
`U_L^b = u(q_L) − c(q_L)` (`UL`).

**H-type offer (7.15)–(7.19).** For `k ≤ 1` the function `u(q) − k c(q)` (`lhs717`) is
strictly increasing on `[0, q*]` (`lhs717_strictMonoOn`), and `hinv k` is its inverse there.
The H quantity is `q_H = hinv (φ_L/φ_H) (u(q_L) − c(q_L))` (`qHof`, `qH`), the root of (7.17)
`u(q_H) − (φ_L/φ_H) c(q_H) = u(q_L) − c(q_L)` in `[0, q_L]` (`lhs717_qHof`, `qHof_le`), and
it is the **smallest** nonnegative root (`qHof_le_of_root`). With `d_H = (u(q_H) − U_L^b)/φ_L`
(7.18) (`dH`, which equals `c(q_H)/φ_H`, `dH_eq`), the offer `(q_H, d_H)` is the unique solution
of (7.15)–(7.16) (`offerH_isMaxOn`, `offerH_unique`) and **both constraints bind** at every
solution (`offerH_binds`). The book's two steps: the complete-information H offer violates the
incentive constraint (7.16) when `m > 0` (`completeInfo_violates_ic`), and with (7.15) slack the
solution `d = 0` violates the seller's participation (`relaxed_violates_pc`). The H payoff is
(7.19) `U_H^b = U_L^b − (φ_H − φ_L) d_H = (φ_H/φ_L) U_L^b − ((φ_H − φ_L)/φ_L) u(q_H)`
(`UH_eq_719`, `UH_eq_of_ic_binds`), strictly decreasing in the quantity
(`payoff_strictAnti_of_ic_binds`).

**Separation (T7.8).** For `m > 0`: `0 < q_H < q_L`, `q_H` is the unique root of (7.17) in
`(0, q_L)` (`qH_mem_Ioo`, `qH_unique_root`), `c(q_H) = φ_H d_H < c(q_L) = φ_L d_L` and
`d_H < d_L ≤ m` (`c_qH_lt`, `dH_lt_dL`, `dL_le_m`). With `φ_H = φ_L`, `q_H = q_L` (`qHof_one`).

**Closed form (7.20).** For `u = 2√q`, `c = q`: `q_L = min(1, φ_L m)` and
`q_H = ((φ_H/φ_L)(1 − √(1 − (φ_L/φ_H)(2√q_L − q_L))))²` (`sqrtLinear_qL`, `sqrtLinear_qHof`,
`sqrtLinear_qH`), which reduces to `q_L` when `φ_H = φ_L` (`qH720_one`).
-/

namespace NosalRocheteau.InformationInflation.SeparatingOffer

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt

/-! ### The left side of (7.17) and its inverse on `[0, q*]` -/

/-- Nosal and Rocheteau (2011), (7.17), p. 173: the left side `u(q) − k c(q)`, with
`k = φ_L/φ_H`. -/
noncomputable def lhs717 (P : DMPrefs) (k q : ℝ) : ℝ := P.u q - k * P.c q

variable {P : DMPrefs} {k : ℝ}

/-- Nosal and Rocheteau (2011), (7.17), p. 173: `u(0) − k c(0) = 0`. -/
theorem lhs717_zero : lhs717 P k 0 = 0 := by simp [lhs717, P.u_zero, P.c_zero]

/-- Nosal and Rocheteau (2011), (7.17), p. 173: `u − k c = (u − c) + (1 − k) c`. -/
theorem lhs717_eq (q : ℝ) : lhs717 P k q = P.surplus q + (1 - k) * P.c q := by
  simp only [lhs717, DMPrefs.surplus]
  ring

/-- Nosal and Rocheteau (2011), p. 173: "for all `q_H ≤ q*`, the left side is increasing": for
`k ≤ 1`, `u − k c` is strictly increasing on `[0, q*]`. -/
theorem lhs717_strictMonoOn (hk : k ≤ 1) : StrictMonoOn (lhs717 P k) (Set.Icc 0 P.qstar) := by
  intro x hx y hy hxy
  rw [lhs717_eq, lhs717_eq]
  have h1 := P.surplus_strictMonoOn hx hy hxy
  have h2 : P.c x ≤ P.c y :=
    P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) hxy.le
  have h3 : (1 - k) * P.c x ≤ (1 - k) * P.c y := mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

/-- Nosal and Rocheteau (2011), (7.17), p. 173: `u − k c` is continuous on `[0, ∞)`. -/
theorem lhs717_continuousOn : ContinuousOn (lhs717 P k) (Set.Ici 0) :=
  P.u_continuousOn.sub (continuousOn_const.mul P.c_continuousOn)

/-- Nosal and Rocheteau (2011), (7.17), p. 173: for `k ≤ 1`, `u(q) − c(q) ≤ u(q) − k c(q)` for
`q ≥ 0`. -/
theorem surplus_le_lhs717 (hk : k ≤ 1) {q : ℝ} (hq : 0 ≤ q) : P.surplus q ≤ lhs717 P k q := by
  rw [lhs717_eq]
  have := mul_nonneg (by linarith : 0 ≤ 1 - k) (P.c_nonneg hq)
  linarith

/-- Nosal and Rocheteau (2011), (7.17), p. 173: the inverse of `u − k c` on `[0, q*]`. -/
noncomputable def hinv (P : DMPrefs) (k y : ℝ) : ℝ :=
  Function.invFunOn (lhs717 P k) (Set.Icc 0 P.qstar) y

/-- Nosal and Rocheteau (2011), (7.17), p. 173: for `0 ≤ y ≤ u(q*) − k c(q*)`,
`hinv k y ∈ [0, q*]` solves `u(q) − k c(q) = y` (intermediate value theorem). -/
theorem hinv_spec {y : ℝ} (hy : y ∈ Set.Icc 0 (lhs717 P k P.qstar)) :
    hinv P k y ∈ Set.Icc 0 P.qstar ∧ lhs717 P k (hinv P k y) = y := by
  have hex : ∃ a ∈ Set.Icc 0 P.qstar, lhs717 P k a = y := by
    have := intermediate_value_Icc P.qstar_pos.le
      (lhs717_continuousOn.mono Set.Icc_subset_Ici_self) (f := lhs717 P k)
    rw [lhs717_zero] at this
    exact this hy
  exact Function.invFunOn_pos hex

/-- Nosal and Rocheteau (2011), (7.17), p. 173: `hinv k` inverts `u − k c` on `[0, q*]`. -/
theorem hinv_lhs717 (hk : k ≤ 1) {q : ℝ} (hq : q ∈ Set.Icc 0 P.qstar) :
    hinv P k (lhs717 P k q) = q :=
  (lhs717_strictMonoOn hk).injOn.leftInvOn_invFunOn hq

/-- Nosal and Rocheteau (2011), (7.17), p. 173: a root in `[0, q*]` of `u − k c = y` is
`hinv k y`. -/
theorem eq_hinv (hk : k ≤ 1) {q y : ℝ} (hq : q ∈ Set.Icc 0 P.qstar) (h : lhs717 P k q = y) :
    q = hinv P k y := by
  rw [← h, hinv_lhs717 hk hq]

/-! ### The H quantity as a function of `q_L` -/

/-- Nosal and Rocheteau (2011), (7.17), p. 173, and (7.22), p. 175: the H quantity as a function
of `k = φ_L/φ_H = γ̲/γ̄` and the L quantity, the root in `[0, q*]` of
`u(q_H) − k c(q_H) = u(q_L) − c(q_L)`. -/
noncomputable def qHof (P : DMPrefs) (k qL : ℝ) : ℝ := hinv P k (P.surplus qL)

/-- Nosal and Rocheteau (2011), (7.17), p. 173: for `q_L ∈ [0, q*]`, the right side
`u(q_L) − c(q_L)` lies in the range `[0, u(q*) − k c(q*)]` of the left side (`k ≤ 1`). -/
theorem surplus_mem_range (hk : k ≤ 1) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) :
    P.surplus qL ∈ Set.Icc 0 (lhs717 P k P.qstar) := by
  refine ⟨?_, ?_⟩
  · rcases hqL.1.lt_or_eq with h | h
    · exact (P.surplus_pos h (hqL.2.trans_lt P.qstar_lt_qbar)).le
    · rw [← h, P.surplus_zero]
  · exact (P.qstar_isMaxOn (Set.mem_Ici.mpr hqL.1)).trans (surplus_le_lhs717 hk P.qstar_pos.le)

/-- Nosal and Rocheteau (2011), (7.17), p. 173: `q_H ∈ [0, q*]` and it solves (7.17). -/
theorem qHof_spec (hk : k ≤ 1) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) :
    qHof P k qL ∈ Set.Icc 0 P.qstar ∧ lhs717 P k (qHof P k qL) = P.surplus qL :=
  hinv_spec (surplus_mem_range hk hqL)

/-- Nosal and Rocheteau (2011), (7.17), p. 173: (7.17) holds at `q_H`,
`u(q_H) − k c(q_H) = u(q_L) − c(q_L)`. -/
theorem lhs717_qHof (hk : k ≤ 1) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) :
    P.u (qHof P k qL) - k * P.c (qHof P k qL) = P.u qL - P.c qL :=
  (qHof_spec hk hqL).2

/-- Nosal and Rocheteau (2011), p. 173: `0 ≤ q_H`. -/
theorem qHof_nonneg (hk : k ≤ 1) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) : 0 ≤ qHof P k qL :=
  (qHof_spec hk hqL).1.1

/-- Nosal and Rocheteau (2011), p. 173: `q_H ≤ q_L`. -/
theorem qHof_le (hk : k ≤ 1) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) : qHof P k qL ≤ qL := by
  have hs := qHof_spec hk hqL
  by_contra hlt
  have := lhs717_strictMonoOn hk hqL hs.1 (not_le.mp hlt)
  rw [hs.2] at this
  exact absurd (surplus_le_lhs717 hk hqL.1) (not_le.mpr this)

/-- Nosal and Rocheteau (2011), p. 173: if `q_L > 0` and `k < 1`, then `0 < q_H < q_L`: the left
side of (7.17) is below the right at `0` and above it at `q_L`. -/
theorem qHof_mem_Ioo (hk : k < 1) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) (hq0 : 0 < qL) :
    qHof P k qL ∈ Set.Ioo 0 qL := by
  have hs := qHof_spec hk.le hqL
  refine ⟨?_, lt_of_le_of_ne (qHof_le hk.le hqL) ?_⟩
  · rcases hs.1.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 := hs.2
      rw [← h, lhs717_zero] at h2
      exact absurd h2.symm (P.surplus_pos hq0 (hqL.2.trans_lt P.qstar_lt_qbar)).ne'
  · intro heq
    have h2 := hs.2
    rw [heq, lhs717_eq] at h2
    have : 0 < (1 - k) * P.c qL := mul_pos (by linarith) (P.c_pos hq0)
    linarith

/-- Nosal and Rocheteau (2011), p. 173: `q_H` is the only root of (7.17) in `[0, q*]` (in
particular in `[0, q_L]`). -/
theorem qHof_unique (hk : k ≤ 1) {qL q : ℝ} (hq : q ∈ Set.Icc 0 P.qstar)
    (h : P.u q - k * P.c q = P.u qL - P.c qL) : q = qHof P k qL :=
  eq_hinv hk hq h

/-- Nosal and Rocheteau (2011), p. 173: "the solution corresponds to the lowest `q_H` that solves
(7.17)": every nonnegative root of (7.17) is at least `q_H`. -/
theorem qHof_le_of_root (hk : k ≤ 1) {qL q : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) (hq : 0 ≤ q)
    (h : P.u q - k * P.c q = P.u qL - P.c qL) : qHof P k qL ≤ q := by
  have hs := qHof_spec hk hqL
  by_contra hlt
  have hq' : q ∈ Set.Icc 0 P.qstar := ⟨hq, (not_le.mp hlt).le.trans hs.1.2⟩
  have := lhs717_strictMonoOn hk hq' hs.1 (not_le.mp hlt)
  have h2 : lhs717 P k q = P.surplus qL := h
  rw [h2, hs.2] at this
  exact lt_irrefl _ this

/-- Nosal and Rocheteau (2011), p. 174: with `φ_H = φ_L` (`k = 1`), `q_H = q_L`. -/
theorem qHof_one {qL : ℝ} (hqL : qL ∈ Set.Icc 0 P.qstar) : qHof P 1 qL = qL :=
  (qHof_unique le_rfl hqL (by ring)).symm

/-! ### The L-type offer (7.12)–(7.14) -/

/-- Nosal and Rocheteau (2011), (7.13), p. 171: the L-type quantity
`q_L = min(q*, c⁻¹(φ_L m))`. -/
noncomputable def qL (P : DMPrefs) (φL m : ℝ) : ℝ := tq P (φL * m)

/-- Nosal and Rocheteau (2011), (7.14), p. 171: the L-type payment `d_L = c(q_L)/φ_L`. -/
noncomputable def dL (P : DMPrefs) (φL m : ℝ) : ℝ := P.c (qL P φL m) / φL

/-- Nosal and Rocheteau (2011), (7.12) and (7.16), p. 171: the L-type buyer's payoff
`U_L^b = u(q_L) − c(q_L)`. -/
noncomputable def UL (P : DMPrefs) (φL m : ℝ) : ℝ := P.u (qL P φL m) - P.c (qL P φL m)

/-- Nosal and Rocheteau (2011), (7.12), p. 171: the offers `(q, d)` with `q ≥ 0`, `0 ≤ d ≤ m`
acceptable to a seller who values money at `φ`: `−c(q) + φ d ≥ 0`. -/
def Accept (P : DMPrefs) (φ m : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ m ∧ P.c p.1 ≤ φ * p.2}

variable {φL φH m : ℝ}

/-- Nosal and Rocheteau (2011), (7.13), p. 171: `q_L = min(q*, c⁻¹(φ_L m))`. -/
theorem qL_eq_min (hφL : 0 ≤ φL) (hm : 0 ≤ m) : qL P φL m = min P.qstar (P.cinv (φL * m)) :=
  tq_eq_min (mul_nonneg hφL hm)

/-- Nosal and Rocheteau (2011), (7.13), p. 171: `q_L ∈ [0, q*]`. -/
theorem qL_mem (hφL : 0 ≤ φL) (hm : 0 ≤ m) : qL P φL m ∈ Set.Icc 0 P.qstar :=
  ⟨tq_nonneg _, tq_le_qstar (mul_nonneg hφL hm)⟩

/-- Nosal and Rocheteau (2011), (7.13), p. 171: `q_L > 0` when `φ_L, m > 0`. -/
theorem qL_pos (hφL : 0 < φL) (hm : 0 < m) : 0 < qL P φL m := by
  rw [qL_eq_min hφL.le hm.le]
  exact lt_min P.qstar_pos (P.cinv_pos (mul_pos hφL hm))

/-- Nosal and Rocheteau (2011), (7.14), p. 171: `d_L = min(c(q*)/φ_L, m)`. -/
theorem dL_eq_min (hφL : 0 < φL) (hm : 0 ≤ m) : dL P φL m = min (P.c P.qstar / φL) m := by
  unfold dL qL
  by_cases h : P.c P.qstar ≤ φL * m
  · rw [tq_of_le h, min_eq_left]
    rwa [div_le_iff₀ hφL, mul_comm]
  · have hlt := not_le.mp h
    rw [tq_of_lt hlt, P.c_cinv (mul_nonneg hφL.le hm), min_eq_right, mul_div_cancel_left₀ _
      hφL.ne']
    rw [le_div_iff₀ hφL, mul_comm]
    exact hlt.le

/-- Nosal and Rocheteau (2011), (7.14), p. 171: `d_L ≤ m`. -/
theorem dL_le_m (hφL : 0 < φL) (hm : 0 ≤ m) : dL P φL m ≤ m := by
  rw [dL_eq_min hφL hm]
  exact min_le_right _ _

/-- Nosal and Rocheteau (2011), (7.12)–(7.14), p. 171: the L-type offer `(q_L, d_L)` solves
(7.12), `max u(q) − φ_L d` over offers acceptable to a seller who knows that `φ = φ_L`. -/
theorem offerL_isMaxOn (hφL : 0 < φL) (hm : 0 ≤ m) :
    (qL P φL m, dL P φL m) ∈ Accept P φL m ∧
      IsMaxOn (fun p : ℝ × ℝ => P.u p.1 - φL * p.2) (Accept P φL m) (qL P φL m, dL P φL m) := by
  have hz : 0 ≤ φL * m := mul_nonneg hφL.le hm
  obtain ⟨_, hmax⟩ := tioli_isMaxOn (P := P) hz
  refine ⟨⟨tq_nonneg _, div_nonneg (P.c_nonneg (tq_nonneg _)) hφL.le, dL_le_m hφL hm, ?_⟩, ?_⟩
  · simp only [dL, qL]
    rw [mul_div_cancel₀ _ hφL.ne']
  · rintro ⟨q, d⟩ ⟨hq, _, hdm, hc⟩
    have := hmax (show Feasible (P := P) (φL * m) (q, φL * d) from
      ⟨hq, hc, mul_le_mul_of_nonneg_left hdm hφL.le⟩)
    simp only [Set.mem_ofPred_eq] at this ⊢
    simp only [dL, qL]
    rw [mul_div_cancel₀ _ hφL.ne']
    exact this

/-- Nosal and Rocheteau (2011), (7.12)–(7.14), p. 171: the solution of (7.12) is unique, and the
seller's participation binds, `φ_L d_L = c(q_L)`. -/
theorem offerL_unique (hφL : 0 < φL) (hm : 0 ≤ m) {p : ℝ × ℝ} (hp : p ∈ Accept P φL m)
    (hmax : P.u (qL P φL m) - φL * dL P φL m ≤ P.u p.1 - φL * p.2) :
    p = (qL P φL m, dL P φL m) := by
  obtain ⟨hq, hd, hdm, hc⟩ := hp
  have hz : 0 ≤ φL * m := mul_nonneg hφL.le hm
  have hφd : φL * dL P φL m = P.c (tq P (φL * m)) := by
    simp only [dL, qL]
    rw [mul_div_cancel₀ _ hφL.ne']
  have := tioli_unique (P := P) hz (p := (p.1, φL * p.2))
    ⟨hq, hc, mul_le_mul_of_nonneg_left hdm hφL.le⟩ (by
      simp only [qL] at hmax hφd
      rw [hφd] at hmax
      exact hmax)
  simp only [Prod.mk.injEq] at this
  ext
  · exact this.1
  · simp only [dL, qL]
    rw [← this.2, mul_div_cancel_left₀ _ hφL.ne']

/-- Nosal and Rocheteau (2011), p. 171: `U_L^b = u(q_L) − φ_L d_L ≥ 0`. -/
theorem UL_eq (hφL : 0 < φL) : UL P φL m = P.u (qL P φL m) - φL * dL P φL m := by
  simp only [UL, dL]
  rw [mul_div_cancel₀ _ hφL.ne']

/-- Nosal and Rocheteau (2011), p. 171: `U_L^b ≥ 0`. -/
theorem UL_nonneg (hφL : 0 ≤ φL) (hm : 0 ≤ m) : 0 ≤ UL P φL m :=
  (tioli P).Sb_nonneg (mul_nonneg hφL hm)

/-- Nosal and Rocheteau (2011), p. 173: `U_L^b > 0` when `φ_L, m > 0`. -/
theorem UL_pos (hφL : 0 < φL) (hm : 0 < m) : 0 < UL P φL m :=
  P.surplus_pos (qL_pos hφL hm) ((qL_mem hφL.le hm.le).2.trans_lt P.qstar_lt_qbar)

/-! ### The H-type offer (7.15)–(7.19) -/

/-- Nosal and Rocheteau (2011), (7.17), p. 173: the H-type quantity, the smallest root of
`u(q_H) − (φ_L/φ_H) c(q_H) = u(q_L) − c(q_L)`. -/
noncomputable def qH (P : DMPrefs) (φL φH m : ℝ) : ℝ := qHof P (φL / φH) (qL P φL m)

/-- Nosal and Rocheteau (2011), (7.18), p. 173: the H-type payment `d_H = (u(q_H) − U_L^b)/φ_L`. -/
noncomputable def dH (P : DMPrefs) (φL φH m : ℝ) : ℝ := (P.u (qH P φL φH m) - UL P φL m) / φL

/-- Nosal and Rocheteau (2011), (7.15)–(7.16), p. 171: the feasible set of the H-type problem:
offers with `q ≥ 0`, `0 ≤ d ≤ m`, accepted by a seller who knows `φ = φ_H` (7.15), and not
preferred by the L type to his own offer (7.16), `u(q) − φ_L d ≤ U_L^b`. -/
def HSet (P : DMPrefs) (φL φH m : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ Accept P φH m ∧ P.u p.1 - φL * p.2 ≤ UL P φL m}

/-- Nosal and Rocheteau (2011), standing assumption of §7.2, p. 167: `k = φ_L/φ_H ≤ 1`. -/
theorem ratio_le_one (hφL : 0 < φL) (hLH : φL ≤ φH) : φL / φH ≤ 1 :=
  (div_le_one (hφL.trans_le hLH)).mpr hLH

/-- Nosal and Rocheteau (2011), (7.17), p. 173: (7.17) at the H offer,
`u(q_H) − (φ_L/φ_H) c(q_H) = U_L^b`. -/
theorem qH_717 (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) :
    P.u (qH P φL φH m) - φL / φH * P.c (qH P φL φH m) = UL P φL m :=
  lhs717_qHof (ratio_le_one hφL hLH) (qL_mem hφL.le hm)

/-- Nosal and Rocheteau (2011), (7.17)–(7.18), p. 173: `d_H = c(q_H)/φ_H`, i.e. the seller's
participation constraint (7.15) binds. -/
theorem dH_eq (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) :
    dH P φL φH m = P.c (qH P φL φH m) / φH := by
  have h := qH_717 (P := P) hφL hLH hm
  have hH : 0 < φH := hφL.trans_le hLH
  unfold dH
  rw [← h]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (7.16), p. 173: the incentive constraint binds at the H offer,
`u(q_H) − φ_L d_H = U_L^b`. -/
theorem ic_binds (hφL : 0 < φL) : P.u (qH P φL φH m) - φL * dH P φL φH m = UL P φL m := by
  unfold dH
  rw [mul_div_cancel₀ _ hφL.ne']
  ring

/-- Nosal and Rocheteau (2011), (7.15), p. 173: the participation constraint binds at the H
offer, `c(q_H) = φ_H d_H`. -/
theorem pc_binds (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) :
    P.c (qH P φL φH m) = φH * dH P φL φH m := by
  rw [dH_eq hφL hLH hm, mul_div_cancel₀ _ (hφL.trans_le hLH).ne']

/-- Nosal and Rocheteau (2011), p. 173: `q_H ∈ [0, q_L]`. -/
theorem qH_mem (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) :
    qH P φL φH m ∈ Set.Icc 0 (qL P φL m) :=
  ⟨qHof_nonneg (ratio_le_one hφL hLH) (qL_mem hφL.le hm),
    qHof_le (ratio_le_one hφL hLH) (qL_mem hφL.le hm)⟩

/-- Nosal and Rocheteau (2011), p. 173: `d_H ≤ d_L`. -/
theorem dH_le_dL (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) : dH P φL φH m ≤ dL P φL m := by
  have hH : 0 < φH := hφL.trans_le hLH
  have hq := qH_mem (P := P) hφL hLH hm
  have hc : P.c (qH P φL φH m) ≤ P.c (qL P φL m) :=
    P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq.1) (Set.mem_Ici.mpr (hq.1.trans hq.2)) hq.2
  rw [dH_eq hφL hLH hm, dL]
  calc P.c (qH P φL φH m) / φH ≤ P.c (qL P φL m) / φH := div_le_div_of_nonneg_right hc hH.le
    _ ≤ P.c (qL P φL m) / φL :=
      div_le_div_of_nonneg_left (P.c_nonneg (hq.1.trans hq.2)) hφL hLH

/-- Nosal and Rocheteau (2011), (7.15)–(7.16), p. 173: the offer `(q_H, d_H)` is feasible for the
H-type problem. -/
theorem offerH_mem (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) :
    (qH P φL φH m, dH P φL φH m) ∈ HSet P φL φH m := by
  have hH : 0 < φH := hφL.trans_le hLH
  refine ⟨⟨(qH_mem hφL hLH hm).1, ?_, (dH_le_dL hφL hLH hm).trans (dL_le_m hφL hm), ?_⟩, ?_⟩
  · rw [dH_eq hφL hLH hm]
    exact div_nonneg (P.c_nonneg (qH_mem hφL hLH hm).1) hH.le
  · exact (pc_binds hφL hLH hm).le
  · exact (ic_binds hφL).le

/-- Nosal and Rocheteau (2011), (7.19), p. 173 (T7.9): when the incentive constraint binds,
`u(q) − φ_L d = U_L^b`, the H payoff is
`u(q) − φ_H d = (φ_H/φ_L) U_L^b − ((φ_H − φ_L)/φ_L) u(q)`. -/
theorem UH_eq_of_ic_binds (hφL : 0 < φL) {q d : ℝ} (h : P.u q - φL * d = UL P φL m) :
    P.u q - φH * d = φH / φL * UL P φL m - (φH - φL) / φL * P.u q := by
  rw [← h]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 173: "which is decreasing in `q_H`": along the binding
incentive constraint, the H payoff is strictly decreasing in the quantity. -/
theorem payoff_strictAnti_of_ic_binds (hφL : 0 < φL) (hLH : φL < φH) :
    StrictAntiOn (fun q => φH / φL * UL P φL m - (φH - φL) / φL * P.u q) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hu := P.u_strictMonoOn hx hy hxy
  have hpos : 0 < (φH - φL) / φL := div_pos (by linarith) hφL
  simp only
  nlinarith

/-- Nosal and Rocheteau (2011), (7.19), p. 173: `U_H^b = u(q_H) − φ_H d_H = U_L^b − (φ_H − φ_L) d_H
= (φ_H/φ_L) U_L^b − ((φ_H − φ_L)/φ_L) u(q_H)`. -/
theorem UH_eq_719 (hφL : 0 < φL) :
    P.u (qH P φL φH m) - φH * dH P φL φH m = UL P φL m - (φH - φL) * dH P φL φH m ∧
      P.u (qH P φL φH m) - φH * dH P φL φH m =
        φH / φL * UL P φL m - (φH - φL) / φL * P.u (qH P φL φH m) := by
  have h := ic_binds (P := P) (φH := φH) (m := m) hφL
  refine ⟨by linarith, UH_eq_of_ic_binds hφL h⟩

/-- Nosal and Rocheteau (2011), (7.15)–(7.19), pp. 171–173 (T7.7): the offer `(q_H, d_H)` solves
the H-type problem (7.15)–(7.16). -/
theorem offerH_isMaxOn (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) :
    IsMaxOn (fun p : ℝ × ℝ => P.u p.1 - φH * p.2) (HSet P φL φH m)
      (qH P φL φH m, dH P φL φH m) := by
  have hqs := qH_mem (P := P) hφL hLH hm
  have hqL := qL_mem (P := P) hφL.le hm
  have hval : P.u (qH P φL φH m) - φH * dH P φL φH m = P.surplus (qH P φL φH m) := by
    rw [← pc_binds hφL hLH hm]
    rfl
  rintro ⟨q, d⟩ ⟨⟨hq, _, _, hc⟩, hic⟩
  simp only [Set.mem_ofPred_eq] at hc hic ⊢
  rw [hval]
  rcases le_or_gt (qH P φL φH m) q with hge | hlt
  · have hu : P.u (qH P φL φH m) ≤ P.u q :=
      P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hqs.1) (Set.mem_Ici.mpr hq) hge
    have h1 : P.u q - φH * d ≤ φH / φL * UL P φL m - (φH - φL) / φL * P.u q := by
      have he : P.u q - φH * d = φH / φL * (P.u q - φL * d) - (φH - φL) / φL * P.u q := by
        field_simp
        ring
      rw [he]
      have := mul_le_mul_of_nonneg_left hic (div_nonneg (hφL.le.trans hLH) hφL.le)
      linarith
    have h2 := (UH_eq_719 (P := P) (φH := φH) (m := m) hφL).2
    rw [hval] at h2
    have h3 : (φH - φL) / φL * P.u (qH P φL φH m) ≤ (φH - φL) / φL * P.u q :=
      mul_le_mul_of_nonneg_left hu (div_nonneg (by linarith) hφL.le)
    linarith
  · have hle : P.u q - φH * d ≤ P.surplus q := by
      unfold DMPrefs.surplus
      linarith
    exact hle.trans (P.surplus_strictMonoOn.monotoneOn ⟨hq, hlt.le.trans (hqs.2.trans hqL.2)⟩
      ⟨hqs.1, hqs.2.trans hqL.2⟩ hlt.le)

/-- Nosal and Rocheteau (2011), (7.15)–(7.19), pp. 171–173 (T7.7): the solution of the H-type
problem is unique. -/
theorem offerH_unique (hφL : 0 < φL) (hLH : φL < φH) (hm : 0 ≤ m) {p : ℝ × ℝ}
    (hp : p ∈ HSet P φL φH m)
    (hmax : P.u (qH P φL φH m) - φH * dH P φL φH m ≤ P.u p.1 - φH * p.2) :
    p = (qH P φL φH m, dH P φL φH m) := by
  have hqs := qH_mem (P := P) hφL hLH.le hm
  have hqL := qL_mem (P := P) hφL.le hm
  have hval : P.u (qH P φL φH m) - φH * dH P φL φH m = P.surplus (qH P φL φH m) := by
    rw [← pc_binds hφL hLH.le hm]
    rfl
  obtain ⟨q, d⟩ := p
  obtain ⟨⟨hq, _, _, hc⟩, hic⟩ := hp
  simp only at hc hic hmax ⊢
  rw [hval] at hmax
  rcases le_or_gt (qH P φL φH m) q with hge | hlt
  · have hpos : 0 < (φH - φL) / φL := div_pos (by linarith) hφL
    have he : P.u q - φH * d = φH / φL * (P.u q - φL * d) - (φH - φL) / φL * P.u q := by
      field_simp
      ring
    have h2 := (UH_eq_719 (P := P) (φH := φH) (m := m) hφL).2
    rw [hval] at h2
    have hk0 : 0 < φH / φL := div_pos (hφL.trans hLH) hφL
    have hic' := mul_le_mul_of_nonneg_left hic hk0.le
    have hu : P.u q ≤ P.u (qH P φL φH m) := by nlinarith
    have hqe : q = qH P φL φH m := by
      by_contra hne
      have := P.u_strictMonoOn (Set.mem_Ici.mpr hqs.1) (Set.mem_Ici.mpr hq)
        (lt_of_le_of_ne hge (Ne.symm hne))
      linarith
    subst hqe
    have hb : P.u (qH P φL φH m) - φL * d = UL P φL m := by nlinarith
    have := ic_binds (P := P) (φH := φH) (m := m) hφL
    have hd : d = dH P φL φH m := by
      have h3 : φL * d = φL * dH P φL φH m := by linarith
      exact mul_left_cancel₀ hφL.ne' h3
    rw [hd]
  · exfalso
    have hle : P.u q - φH * d ≤ P.surplus q := by
      unfold DMPrefs.surplus
      linarith
    have := P.surplus_strictMonoOn ⟨hq, hlt.le.trans (hqs.2.trans hqL.2)⟩
      ⟨hqs.1, hqs.2.trans hqL.2⟩ hlt
    linarith

/-- Nosal and Rocheteau (2011), p. 172–173 (T7.7): "the solution to (7.15)–(7.16) has both
constraints binding": at every solution, `c(q) = φ_H d` and `u(q) − φ_L d = U_L^b`. -/
theorem offerH_binds (hφL : 0 < φL) (hLH : φL < φH) (hm : 0 ≤ m) {p : ℝ × ℝ}
    (hp : p ∈ HSet P φL φH m) (hmax : IsMaxOn (fun p : ℝ × ℝ => P.u p.1 - φH * p.2)
      (HSet P φL φH m) p) :
    P.c p.1 = φH * p.2 ∧ P.u p.1 - φL * p.2 = UL P φL m := by
  have := offerH_unique hφL hLH hm hp (hmax (offerH_mem hφL hLH.le hm))
  rw [this]
  exact ⟨pc_binds hφL hLH.le hm, ic_binds hφL⟩

/-- Nosal and Rocheteau (2011), p. 172 (first step of the binding argument): for `m > 0` the
complete-information H offer `(q, c(q)/φ_H)`, `q = min(q*, c⁻¹(φ_H m))`, violates the incentive
constraint (7.16): the L type strictly prefers it to his own offer. -/
theorem completeInfo_violates_ic (hφL : 0 < φL) (hLH : φL < φH) (hm : 0 < m) :
    UL P φL m < P.u (tq P (φH * m)) - φL * (P.c (tq P (φH * m)) / φH) := by
  have hH : 0 < φH := hφL.trans hLH
  have hq0 : 0 < tq P (φH * m) := by
    rw [tq_eq_min (mul_pos hH hm).le]
    exact lt_min P.qstar_pos (P.cinv_pos (mul_pos hH hm))
  have hS : UL P φL m ≤ P.surplus (tq P (φH * m)) := by
    have hmono := tioli_qMonotone (P := P) (Set.mem_Ici.mpr (mul_pos hφL hm).le)
      (Set.mem_Ici.mpr (mul_pos hH hm).le) (mul_le_mul_of_nonneg_right hLH.le hm.le)
    exact P.surplus_strictMonoOn.monotoneOn ⟨tq_nonneg _, tq_le_qstar (mul_pos hφL hm).le⟩
      ⟨tq_nonneg _, tq_le_qstar (mul_pos hH hm).le⟩ hmono
  have hc := P.c_pos hq0
  have he : P.u (tq P (φH * m)) - φL * (P.c (tq P (φH * m)) / φH) =
      P.surplus (tq P (φH * m)) + (φH - φL) * (P.c (tq P (φH * m)) / φH) := by
    unfold DMPrefs.surplus
    field_simp
    ring
  rw [he]
  have : 0 < (φH - φL) * (P.c (tq P (φH * m)) / φH) := mul_pos (by linarith) (div_pos hc hH)
  linarith

/-- Nosal and Rocheteau (2011), p. 173 (second step of the binding argument): with the seller's
participation dropped, the H type's best offer pays `d = 0` and gets `U_L^b`; if `U_L^b > 0`
such an offer has `q > 0` and violates the participation constraint `c(q) ≤ φ_H d`. -/
theorem relaxed_violates_pc (hφL : 0 < φL) (hm : 0 < m) {q : ℝ} (hq : 0 ≤ q)
    (h : P.u q - φL * 0 = UL P φL m) : ¬ P.c q ≤ φH * 0 := by
  have hU := UL_pos (P := P) hφL hm
  have hq0 : 0 < q := by
    rcases hq.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', P.u_zero] at h
      linarith
  rw [mul_zero, not_le]
  exact P.c_pos hq0

/-! ### Separation: `q_H < q_L` and `d_H < d_L ≤ m` (T7.8) -/

/-- Nosal and Rocheteau (2011), p. 173 (T7.8): for `m > 0` and `φ_L < φ_H`, `q_H ∈ (0, q_L)`. -/
theorem qH_mem_Ioo (hφL : 0 < φL) (hLH : φL < φH) (hm : 0 < m) :
    qH P φL φH m ∈ Set.Ioo 0 (qL P φL m) :=
  qHof_mem_Ioo ((div_lt_one (hφL.trans hLH)).mpr hLH) (qL_mem hφL.le hm.le) (qL_pos hφL hm)

/-- Nosal and Rocheteau (2011), p. 173 (T7.8): "(7.17) determines a unique `q_H` in the interval
`(0, q_L)`". -/
theorem qH_unique_root (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) {q : ℝ}
    (hq : q ∈ Set.Icc 0 (qL P φL m)) (h : P.u q - φL / φH * P.c q = UL P φL m) :
    q = qH P φL φH m :=
  qHof_unique (ratio_le_one hφL hLH) ⟨hq.1, hq.2.trans (qL_mem hφL.le hm).2⟩ h

/-- Nosal and Rocheteau (2011), p. 173: `q_H` is the smallest nonnegative root of (7.17). -/
theorem qH_le_of_root (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) {q : ℝ} (hq : 0 ≤ q)
    (h : P.u q - φL / φH * P.c q = UL P φL m) : qH P φL φH m ≤ q :=
  qHof_le_of_root (ratio_le_one hφL hLH) (qL_mem hφL.le hm) hq h

/-- Nosal and Rocheteau (2011), p. 173 (T7.8): `c(q_H) = φ_H d_H < c(q_L) = φ_L d_L`. -/
theorem c_qH_lt (hφL : 0 < φL) (hLH : φL < φH) (hm : 0 < m) :
    P.c (qH P φL φH m) = φH * dH P φL φH m ∧ φH * dH P φL φH m < φL * dL P φL m ∧
      φL * dL P φL m = P.c (qL P φL m) := by
  have hI := qH_mem_Ioo (P := P) hφL hLH hm
  have hc := P.c_strictMonoOn (Set.mem_Ici.mpr hI.1.le) (Set.mem_Ici.mpr (hI.1.trans hI.2).le)
    hI.2
  have h1 := pc_binds (P := P) hφL hLH.le hm.le
  have h2 : φL * dL P φL m = P.c (qL P φL m) := by
    rw [dL, mul_div_cancel₀ _ hφL.ne']
  exact ⟨h1, by rw [← h1, h2]; exact hc, h2⟩

/-- Nosal and Rocheteau (2011), pp. 173–174 (T7.8): `d_H < d_L ≤ m`: the H type spends less
money (lower velocity in the H state). -/
theorem dH_lt_dL (hφL : 0 < φL) (hLH : φL < φH) (hm : 0 < m) :
    dH P φL φH m < dL P φL m ∧ dL P φL m ≤ m := by
  obtain ⟨_, h2, h3⟩ := c_qH_lt (P := P) hφL hLH hm
  refine ⟨?_, dL_le_m hφL hm.le⟩
  have hd0 : 0 ≤ dH P φL φH m := ((offerH_mem (P := P) hφL hLH.le hm.le).1.2.1)
  have : φL * dH P φL φH m < φL * dL P φL m :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hLH.le hd0) h2
  exact lt_of_mul_lt_mul_left this hφL.le

/-! ### The closed form (7.20) for `u = 2√q`, `c = q` -/

/-- Nosal and Rocheteau (2011), (7.20), p. 174: the closed form
`q_H = ((φ_H/φ_L)(1 − √(1 − (φ_L/φ_H)(2√q_L − q_L))))²`. -/
noncomputable def qH720 (φL φH qL : ℝ) : ℝ :=
  (φH / φL * (1 - Real.sqrt (1 - φL / φH * (2 * Real.sqrt qL - qL)))) ^ 2

/-- Nosal and Rocheteau (2011), p. 174: for `u = 2√q`, `c = q`, `q_L = min(1, φ_L m)`. -/
theorem sqrtLinear_qL (hφL : 0 ≤ φL) (hm : 0 ≤ m) :
    qL Examples.sqrtLinear φL m = min 1 (φL * m) := by
  rw [qL_eq_min hφL hm, Examples.sqrtLinear_qstar]
  congr 1
  have := Examples.sqrtLinear.cinv_c (mul_nonneg hφL hm)
  exact this

/-- Nosal and Rocheteau (2011), (7.20), p. 174 (T7.10): for `u = 2√q`, `c = q`, `0 < φ_L ≤ φ_H`
and `q_L ∈ [0, 1]`, the H quantity is the closed form (7.20); it is the smallest root of
`(φ_L/φ_H) q_H − 2√q_H + 2√q_L − q_L = 0`. -/
theorem sqrtLinear_qHof (hφL : 0 < φL) (hLH : φL ≤ φH) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 1) :
    qHof Examples.sqrtLinear (φL / φH) qL = qH720 φL φH qL := by
  have hH : 0 < φH := hφL.trans_le hLH
  set k := φL / φH with hk_def
  have hk0 : 0 < k := div_pos hφL hH
  have hk1 : k ≤ 1 := ratio_le_one hφL hLH
  set s := Real.sqrt qL with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by
    rw [hs_def, Real.sqrt_le_left zero_le_one]
    simpa using hqL.2
  have hss : s ^ 2 = qL := Real.sq_sqrt hqL.1
  set A := 2 * s - qL with hA
  have hA0 : 0 ≤ A := by nlinarith
  have hA1 : A ≤ 1 := by nlinarith
  have hkA : 0 ≤ 1 - k * A := by nlinarith
  set r := Real.sqrt (1 - k * A) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = 1 - k * A := Real.sq_sqrt hkA
  have hr1 : r ≤ 1 := by nlinarith
  have hrs : 1 - k * s ≤ r := by
    rw [hr, Real.le_sqrt (by nlinarith) hkA]
    have h1 : k * k * s ^ 2 ≤ k * s ^ 2 := by
      have := mul_le_mul_of_nonneg_left hk1 (mul_nonneg hk0.le (sq_nonneg s))
      nlinarith
    have h2 : A = 2 * s - s ^ 2 := by rw [hA, hss]
    rw [h2]
    nlinarith
  set x := (1 - r) / k with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hk0.le
  have hxs : x ≤ s := by
    rw [hx, div_le_iff₀ hk0]
    nlinarith
  have hq : qH720 φL φH qL = x ^ 2 := by
    have hinvk : φH / φL = 1 / k := by
      rw [hk_def]
      field_simp
    simp only [qH720, hx]
    rw [← hk_def, ← hs_def, ← hA, ← hr, hinvk]
    ring
  rw [hq]
  have hsq : Real.sqrt (x ^ 2) = x := Real.sqrt_sq hx0
  have hmem : x ^ 2 ∈ Set.Icc 0 Examples.sqrtLinear.qstar := by
    rw [Examples.sqrtLinear_qstar]
    exact ⟨sq_nonneg _, by nlinarith⟩
  refine (qHof_unique hk1 hmem ?_).symm
  change 2 * Real.sqrt (x ^ 2) - k * x ^ 2 = 2 * Real.sqrt qL - qL
  rw [hsq, ← hs_def]
  have hkx : k * x = 1 - r := by
    rw [hx]
    field_simp
  have : k * x ^ 2 - 2 * x + A = 0 := by
    have h1 : k * (k * x ^ 2 - 2 * x + A) = 0 := by
      have : k * (k * x ^ 2 - 2 * x + A) = (k * x) ^ 2 - 2 * (k * x) + k * A := by ring
      rw [this, hkx]
      nlinarith
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hk0.ne'
    · exact h
  linarith

/-- Nosal and Rocheteau (2011), (7.20), p. 174 (T7.10): for `u = 2√q`, `c = q`, `0 < φ_L ≤ φ_H`,
`m ≥ 0`, the H quantity of the separating offer is (7.20) at `q_L = min(1, φ_L m)`. -/
theorem sqrtLinear_qH (hφL : 0 < φL) (hLH : φL ≤ φH) (hm : 0 ≤ m) :
    qH Examples.sqrtLinear φL φH m = qH720 φL φH (min 1 (φL * m)) := by
  have hmem := qL_mem (P := Examples.sqrtLinear) hφL.le hm
  rw [Examples.sqrtLinear_qstar] at hmem
  rw [qH, sqrtLinear_qHof hφL hLH hmem, sqrtLinear_qL hφL.le hm]

/-- Nosal and Rocheteau (2011), p. 174: "if `φ_H = φ_L`, then `q_H = q_L`": (7.20) with
`φ_H = φ_L` gives `q_L` for `q_L ∈ [0, 1]`. -/
theorem qH720_one (hφL : 0 < φL) {qL : ℝ} (hqL : qL ∈ Set.Icc 0 1) : qH720 φL φL qL = qL := by
  rw [← sqrtLinear_qHof hφL le_rfl hqL, div_self hφL.ne']
  exact qHof_one (by rw [Examples.sqrtLinear_qstar]; exact hqL)

end NosalRocheteau.InformationInflation.SeparatingOffer
