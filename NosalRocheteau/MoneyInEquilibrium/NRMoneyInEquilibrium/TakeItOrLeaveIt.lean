/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.Protocol
import NREnvironment.DecentralMarket

/-!
# Take-it-or-leave-it offers by buyers

Nosal and Rocheteau (2011), Chapter 4, Section 4.1, pp. 63–66, eqs. (4.5)–(4.10), (4.12).

With linear CM value functions the buyer's offer problem (4.5)–(4.7) reduces to (4.8):
`max u(q) − φ d` subject to `c(q) ≤ φ d` and `d ≤ m`. In real balances `z = φ m` its unique
solution is (4.9)–(4.10): `q = q*` if `z ≥ c(q*)`, `q = c⁻¹(z)` otherwise, and the seller's
participation constraint binds, `φ d = c(q)` (`tioli_isMaxOn`, `tioli_unique`, and the nominal
form `offer_isMaxOn`, `offer_unique` with the seller's holdings and the linear CM values of the
Environment core). This is a `TradingProtocol` (`tioli`) satiated at `c(q*)`.

The buyer's surplus `S(z) = u(q(z)) − c(q(z))` equals `u(c⁻¹(z)) − z` on `[0, c(q*)]`
((4.12), `tS_eq_g`); it is a `DemandShape` with threshold `c(q*)` (strictly concave there by
`u ∘ c⁻¹` strictly concave, the core lemma `DMPrefs.u_cinv_strictConcaveOn`; T4.3), strictly
increasing on `[0, c(q*)]` and concave on `[0, ∞)`, and, when `u` and `c` are differentiable
(`DMPrefs.Smooth`), a `DemandSmooth` with derivative `u'(q)/c'(q) − 1` at `z = c(q) < c(q*)`
and left derivative `0` at `c(q*)`. The inner maximisation of (4.12),
`max_{d ∈ [0, m]} [u ∘ c⁻¹(φ d) − φ d]`, has value `S(φ m)` (`inner_isMaxOn`), and the buyer's
DM value (4.11) is `V^b(m) = σ S(φ m) + φ m + W^b(0)` (`Vb_tioli`).

None of these results needs `c'(0) = 0` or strict convexity of `c`: the book's example
`c(q) = q` is covered.
-/

namespace NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64: the quantity of a buyer's take-it-or-leave-it
offer with real balances `z`: `q*` if `z ≥ c(q*)`, `c⁻¹(z)` otherwise. -/
noncomputable def tq (z : ℝ) : ℝ := if P.c P.qstar ≤ z then P.qstar else P.cinv z

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64: the satiation threshold `c(q*)` is
positive. -/
theorem zbar_pos : 0 < P.c P.qstar := P.c_pos P.qstar_pos

variable {P}

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64, Fig. 4.2: `q(z) = min(q*, c⁻¹(z))`. -/
theorem tq_eq_min {z : ℝ} (hz : 0 ≤ z) : tq P z = min P.qstar (P.cinv z) := by
  unfold tq
  by_cases h : P.c P.qstar ≤ z
  · simp only [h, ↓reduceIte]
    refine (min_eq_left ?_).symm
    rw [← P.cinv_c P.qstar_pos.le]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg P.qstar_pos.le))
      (Set.mem_Ici.mpr hz) h
  · simp only [h, ↓reduceIte]
    refine (min_eq_right ?_).symm
    exact ((P.cinv_lt_iff hz P.qstar_pos.le).mpr (not_le.mp h)).le

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64: `q(z) ≥ 0`. -/
theorem tq_nonneg (z : ℝ) : 0 ≤ tq P z := by
  unfold tq
  split_ifs
  · exact P.qstar_pos.le
  · exact P.cinv_nonneg z

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64: `q(z) ≤ q*`. -/
theorem tq_le_qstar {z : ℝ} (hz : 0 ≤ z) : tq P z ≤ P.qstar := by
  rw [tq_eq_min hz]
  exact min_le_left _ _

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64: `q(z) = c⁻¹(z)` below the threshold. -/
theorem tq_of_lt {z : ℝ} (hz : z < P.c P.qstar) : tq P z = P.cinv z := by
  simp [tq, not_le.mpr hz]

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64: `q(z) = q*` at and above the threshold. -/
theorem tq_of_le {z : ℝ} (hz : P.c P.qstar ≤ z) : tq P z = P.qstar := by
  simp [tq, hz]

/-- Nosal and Rocheteau (2011), Ch 4, (4.9)–(4.10), p. 64: the real payment `c(q(z))` never
exceeds the real balances `z`. -/
theorem c_tq_le {z : ℝ} (hz : 0 ≤ z) : P.c (tq P z) ≤ z := by
  unfold tq
  split_ifs with h
  · exact h
  · exact (P.c_cinv hz).le

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64: `c(q) ≤ u(q)` for `0 ≤ q ≤ q*`. -/
theorem c_le_u_of_le_qstar {q : ℝ} (hq : 0 ≤ q) (hqs : q ≤ P.qstar) : P.c q ≤ P.u q := by
  rcases hq.lt_or_eq with h | h
  · exact ((P.c_lt_u_iff h).mpr (hqs.trans_lt P.qstar_lt_qbar)).le
  · rw [← h, P.c_zero, P.u_zero]

variable (P)

/-- Nosal and Rocheteau (2011), Ch 4, (4.9)–(4.10), p. 64: buyer take-it-or-leave-it offers as a
`TradingProtocol`: `q(z)` from (4.9) and real payment `d(z) = c(q(z))` from (4.10). -/
noncomputable def tioli : TradingProtocol P where
  q := tq P
  d z := P.c (tq P z)
  q_nonneg z _ := tq_nonneg z
  d_le _ hz := c_tq_le hz
  seller_ir _ _ := le_rfl
  buyer_ir _ hz := c_le_u_of_le_qstar (tq_nonneg _) (tq_le_qstar hz)

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66: the buyer's take-it-or-leave-it surplus as
a function of real balances, `S(z) = u(q(z)) − c(q(z))`. -/
noncomputable def tS (z : ℝ) : ℝ := (tioli P).Sb z

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66: the function `g(z) = u(c⁻¹(z)) − z`
maximised over payments `z` in (4.12). -/
noncomputable def g (z : ℝ) : ℝ := P.u (P.cinv z) - z

variable {P}

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66: `S(z) = u(q(z)) − c(q(z))`, the match
surplus at `q(z)`. -/
theorem tS_eq_surplus (z : ℝ) : tS P z = P.surplus (tq P z) := rfl

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66: `g(c(q)) = u(q) − c(q)`. -/
theorem g_c {q : ℝ} (hq : 0 ≤ q) : g P (P.c q) = P.surplus q := by
  simp [g, P.cinv_c hq, DMPrefs.surplus]

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66: `S(z) = u(c⁻¹(z)) − z` on `[0, c(q*)]`. -/
theorem tS_eq_g {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ P.c P.qstar) : tS P z = g P z := by
  rcases hz'.lt_or_eq with h | h
  · rw [tS_eq_surplus, tq_of_lt h, ← g_c (P.cinv_nonneg z), P.c_cinv hz]
  · rw [tS_eq_surplus, tq_of_le h.ge, h, g_c P.qstar_pos.le]

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66: `g` is maximised at `c(q*)` over
`[0, ∞)`, with value `u(q*) − c(q*)`. -/
theorem g_le {y : ℝ} (hy : 0 ≤ y) : g P y ≤ P.surplus P.qstar := by
  rw [← P.c_cinv hy, g_c (P.cinv_nonneg y)]
  exact P.qstar_isMaxOn (Set.mem_Ici.mpr (P.cinv_nonneg y))

/-- Nosal and Rocheteau (2011), Ch 4, (4.9), p. 64: `S` is constant, `u(q*) − c(q*)`, from the
threshold `c(q*)` on. -/
theorem tS_of_le {z : ℝ} (hz : P.c P.qstar ≤ z) : tS P z = P.surplus P.qstar := by
  rw [tS_eq_surplus, tq_of_le hz]

/-- Nosal and Rocheteau (2011), Ch 4, (4.9)–(4.10), p. 64: take-it-or-leave-it is satiated at
`c(q*)`. -/
theorem tioli_satiates : (tioli P).SatiatesAt (P.c P.qstar) := fun _ hz =>
  ⟨tq_of_le hz, by change P.c (tq P _) = P.c (tq P _); rw [tq_of_le hz, tq_of_le le_rfl]⟩

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.2, p. 65: the quantity is nondecreasing in real
balances. -/
theorem tioli_qMonotone : (tioli P).QMonotone := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  change tq P x ≤ tq P y
  rw [tq_eq_min hx, tq_eq_min hy]
  exact min_le_min le_rfl (P.cinv_strictMonoOn.monotoneOn hx hy hxy)

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.2, p. 65: the quantity is continuous in real
balances. -/
theorem tq_continuousOn : ContinuousOn (tq P) (Set.Ici 0) :=
  (ContinuousOn.inf continuousOn_const P.cinv_continuousOn).congr (fun _ hz => tq_eq_min hz)

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.2, p. 65: the terms of trade are continuous in real
balances. -/
theorem tioli_termsContinuous : (tioli P).TermsContinuous :=
  ⟨tq_continuousOn, P.c_continuousOn.comp tq_continuousOn
    (fun z _ => Set.mem_Ici.mpr (tq_nonneg z))⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 66 (T4.3): `S` is strictly concave on `[0, c(q*)]`,
from strict concavity of `u ∘ c⁻¹`. -/
theorem tS_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc 0 (P.c P.qstar)) (tS P) := by
  have h1 : StrictConcaveOn ℝ (Set.Icc 0 (P.c P.qstar)) (fun y => P.u (P.cinv y)) :=
    P.u_cinv_strictConcaveOn.subset Set.Icc_subset_Ici_self (convex_Icc _ _)
  have h2 : StrictConcaveOn ℝ (Set.Icc 0 (P.c P.qstar)) (g P) := by
    refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have := h1.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul, g] at this ⊢
    nlinarith
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hm := (convex_Icc (0 : ℝ) (P.c P.qstar)) hx hy ha.le hb.le hab
  rw [tS_eq_g hx.1 hx.2, tS_eq_g hy.1 hy.2, tS_eq_g hm.1 hm.2]
  exact h2.2 hx hy hxy ha hb hab

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.2, p. 65: `S` is strictly increasing on
`[0, c(q*)]`. -/
theorem tS_strictMonoOn : StrictMonoOn (tS P) (Set.Icc 0 (P.c P.qstar)) := by
  intro x hx y hy hxy
  rw [tS_eq_surplus, tS_eq_surplus]
  have hx' : tq P x ∈ Set.Icc 0 P.qstar := ⟨tq_nonneg x, tq_le_qstar hx.1⟩
  have hy' : tq P y ∈ Set.Icc 0 P.qstar := ⟨tq_nonneg y, tq_le_qstar hy.1⟩
  refine P.surplus_strictMonoOn hx' hy' ?_
  have hxlt : x < P.c P.qstar := hxy.trans_le hy.2
  rw [tq_of_lt hxlt]
  rcases hy.2.lt_or_eq with h | h
  · rw [tq_of_lt h]
    exact P.cinv_strictMonoOn hx.1 hy.1 hxy
  · rw [tq_of_le h.ge]
    exact (P.cinv_lt_iff hx.1 P.qstar_pos.le).mpr hxlt

/-- Nosal and Rocheteau (2011), Ch 4, (4.12)–(4.14), pp. 66–67: the take-it-or-leave-it surplus
has the `DemandShape` of the money-demand problem, with threshold `c(q*)`. -/
theorem tS_demandShape : DemandShape (tS P) (P.c P.qstar) where
  zbar_pos := zbar_pos P
  map_zero := (tioli P).Sb_zero
  continuousOn := ((tioli P).Sb_continuousOn tioli_termsContinuous).mono Set.Icc_subset_Ici_self
  strictConcaveOn := tS_strictConcaveOn
  eq_of_le z hz := by rw [tS_of_le hz, tS_of_le le_rfl]
  inada := by
    have h := tendsto_atTop_add_const_right _ (-1) P.tendsto_u_cinv_div
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zbar_pos P)] with z hz
    rw [tS_eq_g hz.1.le hz.2.le, g, sub_div, div_self hz.1.ne']
    ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 66: the take-it-or-leave-it surplus is concave on
`[0, ∞)`. -/
theorem tS_concaveOn : ConcaveOn ℝ (Set.Ici 0) (tS P) :=
  tS_demandShape.concaveOn_Ici tS_strictMonoOn

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: under `DMPrefs.Smooth`, `S'(z) =
u'(c⁻¹(z))/c'(c⁻¹(z)) − 1` for `0 < z < c(q*)`. -/
theorem hasDerivAt_tS (hS : P.Smooth) {z : ℝ} (hz : 0 < z) (hz' : z < P.c P.qstar) :
    HasDerivAt (tS P) (deriv P.u (P.cinv z) / deriv P.c (P.cinv z) - 1) z := by
  have hg : HasDerivAt (g P) (deriv P.u (P.cinv z) / deriv P.c (P.cinv z) - 1) z :=
    (hS.hasDerivAt_u_cinv hz).sub (hasDerivAt_id z)
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hz hz'] with y hy
  exact tS_eq_g hy.1.le hy.2.le

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67, and p. 17: under `DMPrefs.Smooth`, `g` has
derivative `0` at `c(q*)` because `u'(q*) = c'(q*)`. -/
theorem hasDerivAt_g_zbar (hS : P.Smooth) : HasDerivAt (g P) 0 (P.c P.qstar) := by
  have h := (hS.hasDerivAt_u_cinv (zbar_pos P)).sub (hasDerivAt_id (P.c P.qstar))
  rw [P.cinv_c P.qstar_pos.le, hS.deriv_u_qstar,
    div_self (hS.deriv_c_pos P.qstar_pos).ne', sub_self] at h
  exact h

/-- Nosal and Rocheteau (2011), Ch 4, (4.13)–(4.14), pp. 66–67: under `DMPrefs.Smooth`, the
take-it-or-leave-it surplus is a `DemandSmooth` with left derivative `0` at `c(q*)`. -/
theorem tS_demandSmooth (hS : P.Smooth) : DemandSmooth (tS P) (P.c P.qstar) where
  differentiableAt _ hz hz' := (hasDerivAt_tS hS hz hz').differentiableAt
  leftDeriv_nonpos := by
    refine ⟨0, le_rfl, (hasDerivAt_g_zbar hS).hasDerivWithinAt.congr_of_eventuallyEq ?_
      (tS_eq_g (zbar_pos P).le le_rfl)⟩
    filter_upwards [Ioo_mem_nhdsLT (zbar_pos P)] with y hy
    exact tS_eq_g hy.1.le hy.2.le

/-- Nosal and Rocheteau (2011), Ch 4, (4.8), p. 64: the real form of the offer problem; a
proposal `(q, y)` (quantity, real payment `y = φ d`) is feasible with real balances `z` if
`q ≥ 0`, the seller participates, `c(q) ≤ y`, and the buyer can pay, `y ≤ z`. -/
def Feasible (z : ℝ) (p : ℝ × ℝ) : Prop := 0 ≤ p.1 ∧ P.c p.1 ≤ p.2 ∧ p.2 ≤ z

/-- Nosal and Rocheteau (2011), Ch 4, (4.9)–(4.10), p. 64 (T4.2): the take-it-or-leave-it offer
`(q(z), c(q(z)))` solves the real offer problem (4.8). -/
theorem tioli_isMaxOn {z : ℝ} (hz : 0 ≤ z) :
    Feasible (P := P) z (tq P z, P.c (tq P z)) ∧
      IsMaxOn (fun p : ℝ × ℝ => P.u p.1 - p.2) {p | Feasible (P := P) z p}
        (tq P z, P.c (tq P z)) := by
  refine ⟨⟨tq_nonneg z, le_rfl, c_tq_le hz⟩, fun p hp => ?_⟩
  obtain ⟨hq, hc, hy⟩ := hp
  change P.u p.1 - p.2 ≤ P.u (tq P z) - P.c (tq P z)
  have hsur : P.surplus p.1 ≤ P.surplus (tq P z) := by
    by_cases hzs : P.c P.qstar ≤ z
    · rw [tq_of_le hzs]
      exact P.qstar_isMaxOn (Set.mem_Ici.mpr hq)
    · have hlt : z < P.c P.qstar := not_le.mp hzs
      have hqz : p.1 ≤ P.cinv z := by
        rw [← P.cinv_c hq]
        exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg hq))
          (Set.mem_Ici.mpr hz) (hc.trans hy)
      rw [tq_of_lt hlt]
      have hzq : P.cinv z ≤ P.qstar := ((P.cinv_lt_iff hz P.qstar_pos.le).mpr hlt).le
      exact P.surplus_strictMonoOn.monotoneOn ⟨hq, hqz.trans hzq⟩ ⟨P.cinv_nonneg z, hzq⟩ hqz
  unfold DMPrefs.surplus at hsur
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.8)–(4.10), p. 64 (T4.2): the solution of the real offer
problem is unique, and the seller's participation constraint binds. -/
theorem tioli_unique {z : ℝ} (hz : 0 ≤ z) {p : ℝ × ℝ} (hp : Feasible (P := P) z p)
    (hmax : P.u (tq P z) - P.c (tq P z) ≤ P.u p.1 - p.2) :
    p = (tq P z, P.c (tq P z)) := by
  obtain ⟨hq, hc, hy⟩ := hp
  have hle := (tioli_isMaxOn (P := P) hz).2 (show Feasible (P := P) z (p.1, P.c p.1) from
    ⟨hq, le_rfl, hc.trans hy⟩)
  simp only [Set.mem_ofPred_eq] at hle
  have hbind : p.2 = P.c p.1 := by linarith
  have hsur : P.surplus (tq P z) ≤ P.surplus p.1 := by
    unfold DMPrefs.surplus; linarith
  have hq1 : p.1 = tq P z := by
    by_cases hzs : P.c P.qstar ≤ z
    · rw [tq_of_le hzs] at hsur ⊢
      by_contra hne
      exact absurd hsur (not_le.mpr (P.surplus_lt_qstar hq hne))
    · have hlt : z < P.c P.qstar := not_le.mp hzs
      have hqz : p.1 ≤ P.cinv z := by
        rw [← P.cinv_c hq]
        exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg hq))
          (Set.mem_Ici.mpr hz) (hc.trans hy)
      rw [tq_of_lt hlt] at hsur ⊢
      have hzq : P.cinv z ≤ P.qstar := ((P.cinv_lt_iff hz P.qstar_pos.le).mpr hlt).le
      by_contra hne
      exact absurd hsur (not_le.mpr (P.surplus_strictMonoOn ⟨hq, hqz.trans hzq⟩
        ⟨P.cinv_nonneg z, hzq⟩ (lt_of_le_of_ne hqz hne)))
  ext
  · exact hq1
  · rw [hbind, hq1]

/-- Nosal and Rocheteau (2011), Ch 4, (4.5)–(4.7), p. 63: the set of offers `(q, d)` (quantity,
nominal payment) feasible for a buyer with `m` and a seller with `m_s` money: `q ≥ 0`,
`−m_s ≤ d ≤ m`, and the seller's participation constraint `W^s(m_s) ≤ −c(q) + W^s(m_s + d)`. -/
def OfferSet (Ws : ℝ → ℝ) (m ms : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ -ms ≤ p.2 ∧ p.2 ≤ m ∧ Ws ms ≤ -P.c p.1 + Ws (ms + p.2)}

/-- Nosal and Rocheteau (2011), Ch 4, (4.9)–(4.10), p. 64: the buyer's offer in money,
`q = q(φ m)` and `d = c(q)/φ`. -/
noncomputable def offer (P : DMPrefs) (φ m : ℝ) : ℝ × ℝ := (tq P (φ * m), P.c (tq P (φ * m)) / φ)

/-- Nosal and Rocheteau (2011), Ch 4, (4.5)–(4.10), pp. 63–65 (T4.2): with linear CM value
functions `W^b(m) = φ m + W^b(0)` and `W^s(m) = φ m + W^s(0)` (Ch 4 (4.3)–(4.4)), the offer
`q = q(φ m)`, `d = c(q)/φ` solves the buyer's problem (4.5)–(4.7), whatever the seller's
holdings `m_s ≥ 0`. -/
theorem offer_isMaxOn {φ m ms : ℝ} {Wb Ws : ℝ → ℝ} (hφ : 0 < φ) (hm : 0 ≤ m) (hms : 0 ≤ ms)
    (hWb : ∀ x, Wb x = φ * x + Wb 0) (hWs : ∀ x, Ws x = φ * x + Ws 0) :
    offer P φ m ∈ OfferSet (P := P) Ws m ms ∧
      IsMaxOn (fun p : ℝ × ℝ => P.u p.1 + Wb (m - p.2)) (OfferSet (P := P) Ws m ms)
        (offer P φ m) := by
  have hz : 0 ≤ φ * m := mul_nonneg hφ.le hm
  have hpc : ∀ p : ℝ × ℝ, Ws ms ≤ -P.c p.1 + Ws (ms + p.2) ↔ P.c p.1 ≤ φ * p.2 :=
    fun p => DecentralMarket.seller_pc_iff hWs p.1 p.2 ms
  have hobj : ∀ p : ℝ × ℝ, P.u p.1 + Wb (m - p.2) = (P.u p.1 - φ * p.2) + Wb m :=
    fun p => DecentralMarket.buyer_objective_eq hWb p.1 p.2 m
  have hφd : φ * (P.c (tq P (φ * m)) / φ) = P.c (tq P (φ * m)) := by field_simp
  refine ⟨⟨tq_nonneg _, ?_, ?_, ?_⟩, fun p hp => ?_⟩
  · have := div_nonneg (P.c_nonneg (tq_nonneg (P := P) (φ * m))) hφ.le
    simp only [offer]; linarith
  · simp only [offer]
    rw [div_le_iff₀ hφ, mul_comm m φ]
    exact c_tq_le hz
  · rw [hpc]; simp only [offer]; rw [hφd]
  · obtain ⟨hq, -, hd, hs⟩ := hp
    change P.u p.1 + Wb (m - p.2) ≤ P.u (offer P φ m).1 + Wb (m - (offer P φ m).2)
    rw [hobj, hobj]
    have hfe : Feasible (P := P) (φ * m) (p.1, φ * p.2) :=
      ⟨hq, (hpc p).mp hs, mul_le_mul_of_nonneg_left hd hφ.le⟩
    have := (tioli_isMaxOn (P := P) hz).2 hfe
    simp only [Set.mem_ofPred_eq] at this
    simp only [offer]
    rw [hφd]
    linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.8)–(4.10), p. 64 (T4.2): the solution of the buyer's
offer problem (4.5)–(4.7) is unique; in particular the seller's participation constraint binds,
`φ d = c(q)`, and the terms of trade do not depend on the seller's holdings. -/
theorem offer_unique {φ m ms : ℝ} {Wb Ws : ℝ → ℝ} (hφ : 0 < φ) (hm : 0 ≤ m)
    (hWb : ∀ x, Wb x = φ * x + Wb 0) (hWs : ∀ x, Ws x = φ * x + Ws 0) {p : ℝ × ℝ}
    (hp : p ∈ OfferSet (P := P) Ws m ms)
    (hmax : P.u (offer P φ m).1 + Wb (m - (offer P φ m).2) ≤ P.u p.1 + Wb (m - p.2)) :
    p = offer P φ m := by
  have hz : 0 ≤ φ * m := mul_nonneg hφ.le hm
  obtain ⟨hq, -, hd, hs⟩ := hp
  rw [DecentralMarket.seller_pc_iff hWs] at hs
  rw [DecentralMarket.buyer_objective_eq hWb, DecentralMarket.buyer_objective_eq hWb] at hmax
  have hφd : φ * (P.c (tq P (φ * m)) / φ) = P.c (tq P (φ * m)) := by field_simp
  simp only [offer] at hmax
  rw [hφd] at hmax
  have hu := tioli_unique (P := P) hz (p := (p.1, φ * p.2))
    ⟨hq, hs, mul_le_mul_of_nonneg_left hd hφ.le⟩ (by simp only; linarith)
  simp only [Prod.mk.injEq] at hu
  ext
  · exact hu.1
  · simp only [offer]
    rw [← hu.2]
    field_simp

/-- Nosal and Rocheteau (2011), Ch 4, (4.12), p. 66: the inner problem
`max_{d ∈ [0, m]} [u ∘ c⁻¹(φ d) − φ d]` is solved by `d = min(m, c(q*)/φ)`, with value
`S(φ m)`. -/
theorem inner_isMaxOn {φ m : ℝ} (hφ : 0 < φ) (hm : 0 ≤ m) :
    min m (P.c P.qstar / φ) ∈ Set.Icc 0 m ∧
      g P (φ * min m (P.c P.qstar / φ)) = tS P (φ * m) ∧
      IsMaxOn (fun d => g P (φ * d)) (Set.Icc 0 m) (min m (P.c P.qstar / φ)) := by
  have hzb := zbar_pos P
  have hz : 0 ≤ φ * m := mul_nonneg hφ.le hm
  have hval : g P (φ * min m (P.c P.qstar / φ)) = tS P (φ * m) := by
    rw [mul_min_of_nonneg _ _ hφ.le, mul_div_cancel₀ _ hφ.ne']
    rcases le_total (φ * m) (P.c P.qstar) with h | h
    · rw [min_eq_left h, tS_eq_g hz h]
    · rw [min_eq_right h, tS_of_le h, g_c P.qstar_pos.le]
  refine ⟨⟨le_min hm (div_pos hzb hφ).le, min_le_left _ _⟩, hval, fun d hd => ?_⟩
  change g P (φ * d) ≤ g P (φ * min m (P.c P.qstar / φ))
  rw [hval]
  have hd0 : 0 ≤ φ * d := mul_nonneg hφ.le hd.1
  have hdm : φ * d ≤ φ * m := mul_le_mul_of_nonneg_left hd.2 hφ.le
  rcases le_total (φ * d) (P.c P.qstar) with h | h
  · rw [← tS_eq_g hd0 h]
    rcases le_total (φ * m) (P.c P.qstar) with h' | h'
    · exact tS_strictMonoOn.monotoneOn ⟨hd0, h⟩ ⟨hz, h'⟩ hdm
    · rw [tS_of_le h']
      exact (tioli P).Sb_le_surplus_qstar hd0
  · rw [tS_of_le (h.trans hdm)]
    exact g_le hd0

/-- Nosal and Rocheteau (2011), Ch 4, (4.11)–(4.12), p. 66: with a linear CM value function the
buyer's DM value under take-it-or-leave-it offers is `V^b(m) = σ S(φ m) + φ m + W^b(0)`. -/
theorem Vb_tioli {σ φ : ℝ} {W : ℝ → ℝ} (hφ : 0 < φ) (hW : ∀ m, W m = φ * m + W 0) (m : ℝ) :
    DecentralMarket.Vb σ P.u W (fun m => (offer P φ m).1) (fun m => (offer P φ m).2) m =
      σ * tS P (φ * m) + φ * m + W 0 := by
  rw [DecentralMarket.Vb_linear hW m]
  simp only [offer]
  rw [mul_div_cancel₀ _ hφ.ne', tS_eq_surplus, DMPrefs.surplus]

end NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
