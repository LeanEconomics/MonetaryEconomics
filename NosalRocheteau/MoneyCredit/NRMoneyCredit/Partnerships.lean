/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.MoneyDemand
import NRPureCredit.Reputation
import NREnvironment.Examples

/-!
# Short-term and long-term partnerships

Nosal and Rocheteau (2011), Chapter 8, Section 8.5 "Short-Term and Long-Term Partnerships",
pp. 219–225, eqs. (8.41)–(8.57), and the Appendix "Derivation of (8.57)", pp. 227–228,
eqs. (8.58)–(8.60).

Unmatched agents meet a long-term partner with probability `σ_L` and a short-term one with
probability `σ_S`; long-term matches dissolve with probability `λ` (written `l`); buyers make
take-it-or-leave-it offers (core `tq`, `tS`); `i = (γ − β)/β`.

* **Terms of trade (8.52)–(8.53).** By linearity, seller participation is `−c(q) + y + d ≥ 0`
  (`seller_participation_iff`) and the incentive constraint is `y ≤ W_L^b(0, 0) − W_u^b(0)`
  (`BuyerSystem.ic_iff`). If it is slack, the solutions are exactly `q = q*`, `y + d = c(q*)`
  (`lt_terms_iff`); it is slack for every `z` iff `c(q*) ≤ W_L^b(0, 0) − W_u^b(0)`
  (`qstar_all_z_iff`).
* **Value functions (8.41)–(8.51)** are given fixed-point equations (`BuyerSystem`,
  `SellerSystem`); a buyer system exists for all parameters (`exists_buyerSystem`) and the
  sellers' values are all zero (`SellerSystem.values_zero`: sellers are indifferent between
  being matched or not). From the equations: linearity, (8.47), buyers in long-term matches hold
  no money (`BuyerSystem.zl_eq_zero`), (8.54) (`BuyerSystem.zu_isMaxOn_854`), (8.55)
  (`BuyerSystem.eq_855`).
* **The incentive constraint.** The appendix (8.58)–(8.60) (`BuyerSystem.eq_858`,
  `BuyerSystem.eq_859`, `BuyerSystem.eq_860`, `BuyerSystem.eq_appendix_Vu`,
  `BuyerSystem.eq_appendix_main`) gives (8.56) ⇔ (8.57) (`BuyerSystem.eq_856_iff_857`), with
  `1 − (1 − λ)(1 − σ_L)β > 0`; the right side of (8.57) is
  `(1 − λ)β[(1 − σ_L)u(q*) − max_z(−iz + σ_S S(z))]` (`BuyerSystem.rhs_eq`, `rhs857`).
* **`σ_S = 0` is Ch 2.** Then `q_S = 0` (from (8.54); (8.55) is undefined at `σ_S = 0`) and
  (8.57) is exactly `(q*, c(q*)) ∈ A^R` of (2.46) (`BuyerSystem.ic_iff_mem_AR`).
* **Comparative statics without differentiability.** The right side of (8.57) is strictly
  decreasing in `σ_S` and strictly increasing in `i` (for `σ_S > 0`): more short-term matches
  tighten the constraint, inflation relaxes it (`rhs857_strictAntiOn_sigmaS`,
  `rhs857_strictMonoOn_i`, `ic857_of_sigmaS_le`, `ic857_of_i_le`).
* **Instance.** `u = 2√q`, `c = q`, `β = 19/20`, `λ = 0`, `σ_L = 1/10`, `σ_S = 1/2`, `i = 1`:
  `max_z(−iz + σ_S S(z)) = 1/6` and (8.57) holds (`sqrtLinear_ic857`).
-/

namespace NosalRocheteau.MoneyCredit.Partnerships

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand NosalRocheteau.PureCredit.Reputation
open NosalRocheteau.Environment.Allocations

/-! ### Terms of trade in long-term partnerships (8.52)–(8.53) -/

/-- Nosal and Rocheteau (2011), eqs. (8.52)–(8.53), p. 224: the constraints of the buyer's offer
`(q, y, d)` in a long-term match: seller participation `−c(q) + y + d ≥ 0`, `d ≤ z`, and the
incentive constraint `y ≤ Ȳ = W_L^b(0, 0) − W_u^b(0)` (and `q ≥ 0`). -/
def LTFeasible (P : DMPrefs) (Ybar z q y d : ℝ) : Prop :=
  0 ≤ q ∧ 0 ≤ -P.c q + y + d ∧ d ≤ z ∧ y ≤ Ybar

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), p. 224: "if the incentive-compatibility constraint (8.53) does
not bind … `q_L = q*` and `y_L + d_L = c(q*)`": for `c(q*) ≤ Ȳ` and `z ≥ 0` the solutions of
(8.52)–(8.53) are exactly the offers with `q = q*`, `y + d = c(q*)`, `d ≤ z`, `y ≤ Ȳ`. -/
theorem lt_terms_iff {Ybar z q y d : ℝ} (hY : P.c P.qstar ≤ Ybar) (hz : 0 ≤ z) :
    (LTFeasible P Ybar z q y d ∧ ∀ q' y' d', LTFeasible P Ybar z q' y' d' →
      P.u q' - y' - d' ≤ P.u q - y - d) ↔
      q = P.qstar ∧ y + d = P.c P.qstar ∧ d ≤ z ∧ y ≤ Ybar := by
  have hf0 : LTFeasible P Ybar z P.qstar (P.c P.qstar) 0 :=
    ⟨P.qstar_pos.le, by linarith, hz, hY⟩
  constructor
  · rintro ⟨⟨hq, hp, hdz, hyY⟩, hmax⟩
    have h1 := hmax _ _ _ hf0
    have h2 : P.surplus q ≤ P.surplus P.qstar := P.qstar_isMaxOn (Set.mem_Ici.mpr hq)
    unfold DMPrefs.surplus at h2
    have hqq : q = P.qstar := by
      by_contra hne
      have := P.surplus_lt_qstar hq hne
      unfold DMPrefs.surplus at this
      linarith
    subst hqq
    exact ⟨rfl, by linarith, hdz, hyY⟩
  · rintro ⟨rfl, hyd, hdz, hyY⟩
    refine ⟨⟨P.qstar_pos.le, by linarith, hdz, hyY⟩, fun q' y' d' ⟨hq', hp', _, _⟩ => ?_⟩
    have h2 : P.surplus q' ≤ P.surplus P.qstar := P.qstar_isMaxOn (Set.mem_Ici.mpr hq')
    unfold DMPrefs.surplus at h2
    linarith

/-- Nosal and Rocheteau (2011), p. 224: "without loss of generality … `d_L = 0`": with (8.53)
slack, the credit-only offer `(q*, c(q*), 0)` solves (8.52)–(8.53) for every `z ≥ 0`. -/
theorem lt_terms_credit_only {Ybar z : ℝ} (hY : P.c P.qstar ≤ Ybar) (hz : 0 ≤ z) :
    LTFeasible P Ybar z P.qstar (P.c P.qstar) 0 ∧ ∀ q' y' d', LTFeasible P Ybar z q' y' d' →
      P.u q' - y' - d' ≤ P.u P.qstar - P.c P.qstar - 0 :=
  (lt_terms_iff hY hz).mpr ⟨rfl, add_zero _, hz, hY⟩

/-- Nosal and Rocheteau (2011), p. 224: "the incentive-compatibility constraint (8.53) does not
bind for all values of `z`": `q*` can be bought with total payment `c(q*)` for every `z ≥ 0` iff
`c(q*) ≤ Ȳ` (the case `z = 0` is the binding one). -/
theorem qstar_all_z_iff {Ybar : ℝ} :
    (∀ z, 0 ≤ z → ∃ y d, LTFeasible P Ybar z P.qstar y d ∧ y + d = P.c P.qstar) ↔
      P.c P.qstar ≤ Ybar := by
  constructor
  · intro h
    obtain ⟨y, d, ⟨-, -, hd, hy⟩, hyd⟩ := h 0 le_rfl
    linarith
  · intro hY z hz
    exact ⟨P.c P.qstar, 0, ⟨P.qstar_pos.le, by linarith, hz, hY⟩, add_zero _⟩

/-! ### Sellers (8.43)–(8.46), (8.50)–(8.51) -/

/-- Nosal and Rocheteau (2011), eq. (8.51), p. 223: the value of a seller in a long-term match at
night, `W_L^s(z, y) = z + y + (1 − λ)βV_L^s + λβV_u^s`. -/
def WLs (β l VLs Vus z y : ℝ) : ℝ := z + y + (1 - l) * β * VLs + l * β * Vus

/-- Nosal and Rocheteau (2011), eq. (8.52), p. 224: by linearity of (8.51), the seller's
participation constraint `−c(q) + W_L^s(d, y) ≥ W_L^s(0, 0)` is `−c(q) + y + d ≥ 0`. -/
theorem seller_participation_iff (β l VLs Vus q y d : ℝ) :
    WLs β l VLs Vus 0 0 ≤ -P.c q + WLs β l VLs Vus d y ↔ 0 ≤ -P.c q + y + d := by
  unfold WLs
  constructor <;> intro h <;> linarith

variable (P) (β γ σL σS l T zS : ℝ)

/-- Nosal and Rocheteau (2011), eqs. (8.43)–(8.46), (8.50)–(8.51), pp. 221–223: the sellers'
values as given fixed-point equations, in an equilibrium where long-term terms are
`(q*, c(q*), 0)` and short-term terms are take-it-or-leave-it given the buyer's balances `z_S`. -/
structure SellerSystem where
  Wus : ℝ → ℝ
  Vus : ℝ
  VLs : ℝ
  VSs : ℝ
  eq_843 : ∀ z, Wus z = z + β * Vus
  eq_844 : Vus = σL * VLs + σS * VSs + (1 - σL - σS) * Wus 0
  eq_846 : VSs = -P.c (tq P zS) + P.c (tq P zS) + Wus 0
  eq_850 : VLs = -P.c P.qstar + WLs β l VLs Vus 0 (P.c P.qstar)

/-- Nosal and Rocheteau (2011), eqs. (8.41) and (8.49), pp. 221–223: the CM objective
`−γz' + βV(z')` of a buyer choosing real balances `z'` with continuation value `V`. -/
def cmVal (γ β : ℝ) (V : ℝ → ℝ) (z : ℝ) : ℝ := -γ * z + β * V z

/-- Nosal and Rocheteau (2011), eqs. (8.41)–(8.49), pp. 221–223: the buyers' values as given
fixed-point equations, in an equilibrium where long-term terms are `(q*, c(q*), 0)` (8.48) and
short-term terms are take-it-or-leave-it (8.45); `zu`, `zl` are the CM choices of an unmatched
buyer and of a buyer in a long-term match. -/
structure BuyerSystem where
  Wu : ℝ → ℝ
  Vu : ℝ → ℝ
  VL : ℝ → ℝ
  VS : ℝ → ℝ
  WL : ℝ → ℝ → ℝ
  zu : ℝ
  zl : ℝ
  zu_nonneg : 0 ≤ zu
  zl_nonneg : 0 ≤ zl
  zu_max : IsMaxOn (cmVal γ β Vu) (Set.Ici 0) zu
  zl_max : IsMaxOn (cmVal γ β VL) (Set.Ici 0) zl
  eq_841 : ∀ z, Wu z = z + T + cmVal γ β Vu zu
  eq_842 : ∀ z, Vu z = σL * VL z + σS * VS z + (1 - σL - σS) * Wu z
  eq_845 : ∀ z, VS z = P.u (tq P z) + Wu (z - P.c (tq P z))
  eq_848 : ∀ z, VL z = P.u P.qstar + WL z (-P.c P.qstar)
  eq_849 : ∀ z y, WL z (-y) = z - y + T + l * cmVal γ β Vu zu + (1 - l) * cmVal γ β VL zl

variable {P β γ σL σS l T zS}

namespace SellerSystem

/-- Nosal and Rocheteau (2011), p. 224: "in equilibrium, sellers are indifferent between being
matched and unmatched": for `β ∈ [0, 1)`, `σ_L, λ ∈ [0, 1]`, all sellers' values are zero,
`V_u^s = V_L^s = V_S^s = W_u^s(0) = 0`; in particular `V_S^s = W_u^s(0)` ((8.46)–(8.47)). -/
theorem values_zero (S : SellerSystem P β σL σS l zS) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hσL0 : 0 ≤ σL) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    S.Vus = 0 ∧ S.VLs = 0 ∧ S.VSs = 0 ∧ S.Wus 0 = 0 := by
  have e3 := S.eq_843 0
  have e4 := S.eq_844
  have e6 := S.eq_846
  have e0 := S.eq_850
  unfold WLs at e0
  have hb1 : 0 < 1 - β := by linarith
  have ha : S.Vus * (1 - (1 - σL) * β) = σL * S.VLs := by
    rw [e6, e3] at e4
    linarith
  have hb : S.VLs * (1 - (1 - l) * β) = l * β * S.Vus := by linarith
  have hdet : 0 < (1 - (1 - σL) * β) * (1 - (1 - l) * β) - σL * l * β := by
    have e : (1 - (1 - σL) * β) * (1 - (1 - l) * β) - σL * l * β =
        (1 - β) * ((1 - β) + β * (l + σL * (1 - l))) := by ring
    rw [e]
    exact mul_pos hb1 (add_pos_of_pos_of_nonneg hb1
      (mul_nonneg hβ0 (add_nonneg hl0 (mul_nonneg hσL0 (by linarith)))))
  have hv : S.Vus * ((1 - (1 - σL) * β) * (1 - (1 - l) * β) - σL * l * β) = 0 := by
    linear_combination (1 - (1 - l) * β) * ha + σL * hb
  have hv0 : S.Vus = 0 := (mul_eq_zero.mp hv).resolve_right hdet.ne'
  have hd2 : 0 < 1 - (1 - l) * β := by nlinarith
  have hw0 : S.VLs = 0 := by
    rw [hv0, mul_zero] at hb
    exact (mul_eq_zero.mp hb).resolve_right hd2.ne'
  have hW : S.Wus 0 = 0 := by rw [e3, hv0]; ring
  refine ⟨hv0, hw0, ?_, hW⟩
  rw [e6, hW]
  ring

end SellerSystem

/-- Nosal and Rocheteau (2011), eqs. (8.43)–(8.51), pp. 221–223: the seller system has a
solution (all values zero), for every parameter. -/
theorem exists_sellerSystem : Nonempty (SellerSystem P β σL σS l zS) :=
  ⟨{ Wus := fun z => z
     Vus := 0
     VLs := 0
     VSs := 0
     eq_843 := fun z => by ring
     eq_844 := by ring
     eq_846 := by ring
     eq_850 := by unfold WLs; ring }⟩

namespace BuyerSystem

variable (B : BuyerSystem P β γ σL σS l T)

/-- Nosal and Rocheteau (2011), eq. (8.41), p. 221: `W_u^b` is linear, `W_u^b(z) = z + W_u^b(0)`. -/
theorem Wu_linear (z : ℝ) : B.Wu z = z + B.Wu 0 := by
  rw [B.eq_841 z, B.eq_841 0]
  ring

/-- Nosal and Rocheteau (2011), eq. (8.49), p. 223: `W_L^b(z, −y) = z − y + W_L^b(0, 0)`. -/
theorem WL_linear (z y : ℝ) : B.WL z (-y) = z - y + B.WL 0 0 := by
  have h := B.eq_849 0 0
  rw [neg_zero] at h
  rw [B.eq_849 z y, h]
  ring

/-- Nosal and Rocheteau (2011), eq. (8.53), p. 224: by linearity the incentive constraint
`W_L^b(z − d, −y) ≥ W_u^b(z − d)` is `y ≤ W_L^b(0, 0) − W_u^b(0)`. -/
theorem ic_iff (z d y : ℝ) : B.Wu (z - d) ≤ B.WL (z - d) (-y) ↔ y ≤ B.WL 0 0 - B.Wu 0 := by
  rw [B.Wu_linear, B.WL_linear]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), eq. (8.47), p. 222:
`V_S^b(z) = u(q_S(z)) − c(q_S(z)) + z + W_u^b(0)`. -/
theorem VS_eq (z : ℝ) : B.VS z = tS P z + z + B.Wu 0 := by
  rw [B.eq_845, B.Wu_linear, tS_eq_surplus]
  unfold DMPrefs.surplus
  ring

/-- Nosal and Rocheteau (2011), eqs. (8.48)–(8.49), p. 223:
`V_L^b(z) = u(q*) − c(q*) + z + W_L^b(0, 0)`. -/
theorem VL_eq (z : ℝ) : B.VL z = P.u P.qstar - P.c P.qstar + z + B.WL 0 0 := by
  rw [B.eq_848, B.WL_linear]
  ring

/-- Nosal and Rocheteau (2011), eqs. (8.42), (8.47)–(8.48), pp. 221–223 (and the appendix,
p. 228): `V_u^b(z) = z + W_u^b(0) + σ_L[u* − c* + W_L^b(0, 0) − W_u^b(0)] + σ_S S(z)`. -/
theorem Vu_eq (z : ℝ) :
    B.Vu z = z + B.Wu 0 + σL * (P.u P.qstar - P.c P.qstar + B.WL 0 0 - B.Wu 0) +
      σS * tS P z := by
  rw [B.eq_842, B.VL_eq, B.VS_eq, B.Wu_linear z]
  ring

/-- Nosal and Rocheteau (2011), eqs. (8.41)–(8.49), p. 224: the unmatched buyer's CM objective is
`β[−iz + σ_S S(z)]` plus a constant, `i = (γ − β)/β`. -/
theorem cmVal_Vu (hβ : 0 < β) (z : ℝ) :
    cmVal γ β B.Vu z = β * demandObj (tS P) σS ((γ - β) / β) z +
      β * (B.Wu 0 + σL * (P.u P.qstar - P.c P.qstar + B.WL 0 0 - B.Wu 0)) := by
  rw [cmVal, B.Vu_eq, demandObj]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), eqs. (8.48)–(8.49), p. 224: the long-term buyer's CM objective is
`−(γ − β)z + β[u* − c* + W_L^b(0, 0)]`. -/
theorem cmVal_VL (z : ℝ) :
    cmVal γ β B.VL z = -(γ - β) * z + β * (P.u P.qstar - P.c P.qstar + B.WL 0 0) := by
  rw [cmVal, B.VL_eq]
  ring

/-- Nosal and Rocheteau (2011), p. 224: "a buyer in a long-term partnership at night will not
accumulate real balances (`z = 0` in equation 8.49)", for `γ > β`. -/
theorem zl_eq_zero (hγ : β < γ) : B.zl = 0 := by
  have h := (isMaxOn_iff.mp B.zl_max) 0 (Set.mem_Ici.mpr le_rfl)
  rw [B.cmVal_VL, B.cmVal_VL] at h
  have := B.zl_nonneg
  nlinarith

/-- Nosal and Rocheteau (2011), eq. (8.54), p. 224: the unmatched buyer's real balances solve
`max_{z ≥ 0} {−iz + σ_S[u(q_S(z)) − c(q_S(z))]}`. -/
theorem zu_isMaxOn_854 (hβ : 0 < β) :
    IsMaxOn (demandObj (tS P) σS ((γ - β) / β)) (Set.Ici 0) B.zu := by
  refine isMaxOn_iff.mpr fun y hy => ?_
  have h := (isMaxOn_iff.mp B.zu_max) y hy
  rw [B.cmVal_Vu hβ, B.cmVal_Vu hβ] at h
  have := le_of_mul_le_mul_left (by linarith : β * demandObj (tS P) σS ((γ - β) / β) y ≤
    β * demandObj (tS P) σS ((γ - β) / β) B.zu) hβ
  exact this

/-- Nosal and Rocheteau (2011), eq. (8.54), p. 224: for `γ > β` the unmatched buyer never holds
more than `c(q*)`, so `c(q_S) = z` (used in the appendix, "where we use `z = c(q_S)`"). -/
theorem c_qS (hβ : 0 < β) (hγ : β < γ) : P.c (tq P B.zu) = B.zu := by
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  have hle := le_zbar_of_isMaxOn tS_demandShape hi (B.zu_isMaxOn_854 hβ)
  rcases hle.lt_or_eq with h | h
  · rw [tq_of_lt h, P.c_cinv B.zu_nonneg]
  · rw [h, tq_of_le le_rfl]

/-- Nosal and Rocheteau (2011), eq. (8.55), p. 224: with derivatives and `σ_S > 0`,
`q_S = q(i)` (core money demand with matching probability `σ_S`) and
`u'(q_S)/c'(q_S) = 1 + i/σ_S`. -/
theorem eq_855 (hS : P.Smooth) (hβ : 0 < β) (hγ : β < γ) (hσS : 0 < σS) :
    tq P B.zu = qD P σS ((γ - β) / β) ∧ ratio P (tq P B.zu) = 1 + (γ - β) / β / σS := by
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  have hz := (tioli_isMaxOn_iff hS hσS hi B.zu_nonneg).mp (B.zu_isMaxOn_854 hβ)
  have hq := qD_mem (P := P) hS hσS hi
  have htq : tq P B.zu = qD P σS ((γ - β) / β) := by
    rw [hz, tq_of_lt (P.c_strictMonoOn (Set.mem_Ici.mpr hq.1.1.le)
      (Set.mem_Ici.mpr P.qstar_pos.le) hq.1.2), P.cinv_c hq.1.1.le]
  exact ⟨htq, by rw [htq, ratio_qD hS hσS hi]⟩

/-- Nosal and Rocheteau (2011), p. 225: "if `σ_S = 0` … `q_S = 0`": with no short-term matches
the unmatched buyer holds no money (from (8.54); (8.55) has no meaning at `σ_S = 0`). -/
theorem zu_eq_zero_of_sigmaS (hβ : 0 < β) (hγ : β < γ) (h0 : σS = 0) :
    B.zu = 0 ∧ tq P B.zu = 0 := by
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  have h := (isMaxOn_iff.mp (B.zu_isMaxOn_854 hβ)) 0 (Set.mem_Ici.mpr le_rfl)
  simp only [demandObj, h0, zero_mul, add_zero, mul_zero] at h
  have hz : B.zu = 0 := le_antisymm (by nlinarith) B.zu_nonneg
  refine ⟨hz, ?_⟩
  rw [hz, tq_of_lt (zbar_pos P), P.cinv_zero]

/-! ### The appendix: derivation of (8.57) -/

/-- Nosal and Rocheteau (2011), eq. (8.58), p. 227:
`W_L^b(0, 0) = T + (1 − λ)β[u(q*) − c(q*) + W_L^b(0, 0)] + λ[−γz + βV_u^b(z)]`. -/
theorem eq_858 (hγ : β < γ) :
    B.WL 0 0 = T + (1 - l) * β * (P.u P.qstar - P.c P.qstar + B.WL 0 0) +
      l * (-γ * B.zu + β * B.Vu B.zu) := by
  have h := B.eq_849 0 0
  rw [neg_zero, B.zl_eq_zero hγ, cmVal, cmVal, B.VL_eq] at h
  linear_combination h

/-- Nosal and Rocheteau (2011), eq. (8.59), p. 228: `W_u^b(0) = T − γz + βV_u^b(z)`. -/
theorem eq_859 : B.Wu 0 = T - γ * B.zu + β * B.Vu B.zu := by
  rw [B.eq_841 0, cmVal]
  ring

/-- Nosal and Rocheteau (2011), eq. (8.60), p. 228: `W_L^b(0, 0) − W_u^b(0) =
(1 − λ)β[u(q*) − c(q*) + W_L^b(0, 0) − (−(γ/β)z + V_u^b(z))]`. -/
theorem eq_860 (hβ : 0 < β) (hγ : β < γ) :
    B.WL 0 0 - B.Wu 0 = (1 - l) * β *
      (P.u P.qstar - P.c P.qstar + B.WL 0 0 - (-(γ / β) * B.zu + B.Vu B.zu)) := by
  have h1 := B.eq_858 hγ
  have hγβ : β * (γ / β) = γ := mul_div_cancel₀ γ hβ.ne'
  linear_combination h1 - B.eq_859 - (1 - l) * B.zu * hγβ

/-- Nosal and Rocheteau (2011), appendix, p. 228 ("From (8.42), (8.47), and (8.48)"):
`V_u^b(z) = σ_L[u(q*) − c(q*) + W_L^b(0, 0) − W_u^b(0)] + σ_S[u(q_S) − c(q_S)] + z + W_u^b(0)`. -/
theorem eq_appendix_Vu :
    B.Vu B.zu = σL * (P.u P.qstar - P.c P.qstar + B.WL 0 0 - B.Wu 0) +
      σS * (P.u (tq P B.zu) - P.c (tq P B.zu)) + B.zu + B.Wu 0 := by
  rw [B.Vu_eq, tS_eq_surplus]
  unfold DMPrefs.surplus
  ring

/-- Nosal and Rocheteau (2011), appendix, p. 228: `[1 − (1 − λ)(1 − σ_L)β](W_L^b(0, 0) −
W_u^b(0)) = (1 − λ)β{(1 − σ_L)[u(q*) − c(q*)] − [−iz + σ_S(u(q_S) − c(q_S))]}`. -/
theorem eq_appendix_main (hβ : 0 < β) (hγ : β < γ) :
    (1 - (1 - l) * (1 - σL) * β) * (B.WL 0 0 - B.Wu 0) = (1 - l) * β *
      ((1 - σL) * (P.u P.qstar - P.c P.qstar) -
        (-((γ - β) / β) * B.zu + σS * (P.u (tq P B.zu) - P.c (tq P B.zu)))) := by
  have h1 := B.eq_860 hβ hγ
  have hg : γ / β = 1 + (γ - β) / β := by
    field_simp
    ring
  rw [B.eq_appendix_Vu, hg] at h1
  linear_combination h1

/-- Nosal and Rocheteau (2011), eqs. (8.56)–(8.57), p. 225 and appendix p. 228: for
`β ∈ (0, 1)`, `γ > β`, `σ_L, λ ∈ [0, 1]`, the incentive condition (8.56)
`c(q*) ≤ W_L^b(0, 0) − W_u^b(0)` is equivalent to (8.57)
`c(q*) ≤ (1 − λ)β[(1 − σ_L)u(q*) + ic(q_S) − σ_S(u(q_S) − c(q_S))]`. -/
theorem eq_856_iff_857 (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : β < γ) (hσL0 : 0 ≤ σL)
    (hσL1 : σL ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    P.c P.qstar ≤ B.WL 0 0 - B.Wu 0 ↔
      P.c P.qstar ≤ (1 - l) * β * ((1 - σL) * P.u P.qstar + (γ - β) / β * P.c (tq P B.zu) -
        σS * (P.u (tq P B.zu) - P.c (tq P B.zu))) := by
  have hmain := B.eq_appendix_main hβ0 hγ
  have hden : 0 < 1 - (1 - l) * (1 - σL) * β := by
    have := den_pos hβ1 hσL0 hσL1 hl0 hl1
    linarith
  rw [B.c_qS hβ0 hγ]
  rw [B.c_qS hβ0 hγ] at hmain
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_left h hden.le
    rw [hmain] at this
    linarith
  · intro h
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul_of_pos_left hlt hden
    rw [hmain] at this
    linarith

/-- Nosal and Rocheteau (2011), p. 225: "if `σ_S = 0`, then … the incentive condition (8.57) is
identical to the one obtained in a model where money was absent": (8.56) holds iff
`(q*, c(q*)) ∈ A^R` of (2.46), iff `q*` is implementable in Ch 2 (2.47). -/
theorem ic_iff_mem_AR (B : BuyerSystem P β γ σL 0 l T) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ : β < γ) (hσL0 : 0 ≤ σL) (hσL1 : σL ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (P.c P.qstar ≤ B.WL 0 0 - B.Wu 0 ↔ (P.qstar, P.c P.qstar) ∈ AR P β σL l) ∧
      (P.c P.qstar ≤ B.WL 0 0 - B.Wu 0 ↔ ∃ y, (P.qstar, y) ∈ AR P β σL l) := by
  have h0 := (B.zu_eq_zero_of_sigmaS hβ0 hγ rfl).2
  have hk : (P.qstar, P.c P.qstar) ∈ AR P β σL l ↔ P.c P.qstar ≤ kR β σL l * P.u P.qstar := by
    unfold AR allocSet
    exact ⟨fun h => h.2.2, fun h => ⟨P.qstar_pos.le, le_rfl, h⟩⟩
  have he : P.c P.qstar ≤ B.WL 0 0 - B.Wu 0 ↔ P.c P.qstar ≤ kR β σL l * P.u P.qstar := by
    rw [B.eq_856_iff_857 hβ0 hβ1 hγ hσL0 hσL1 hl0 hl1, h0, P.c_zero, P.u_zero, kR]
    constructor <;> intro h <;> linarith
  exact ⟨he.trans hk.symm, he.trans (eq_2_47 P β σL l).symm⟩

end BuyerSystem

/-! ### Existence of the buyer system -/

/-- Nosal and Rocheteau (2011), eqs. (8.41)–(8.49), pp. 221–223: for `β ∈ (0, 1)`, `γ > β`,
`σ_L, λ ∈ [0, 1]` (any `σ_S`, `T`) the buyers' value system has a solution (explicitly: linear
values, the 2×2 system of the appendix for `W_u^b(0)` and `W_L^b(0, 0)`). -/
theorem exists_buyerSystem (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : β < γ) (hσL0 : 0 ≤ σL)
    (hσL1 : σL ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Nonempty (BuyerSystem P β γ σL σS l T) := by
  set i := (γ - β) / β with hidef
  have hi : 0 < i := div_pos (by linarith) hβ0
  have hγi : γ = β * (1 + i) := by
    rw [hidef]
    field_simp
    ring
  set zu := zD (tS P) σS i with hzu
  obtain ⟨hzu0, hzumax⟩ := zD_spec (σ := σS) (tS_demandShape (P := P)) hi
  set K := demandObj (tS P) σS i zu with hK
  set S := P.u P.qstar - P.c P.qstar with hS
  have hden : 0 < 1 - (1 - l) * (1 - σL) * β := by
    have := den_pos hβ1 hσL0 hσL1 hl0 hl1
    linarith
  set D := (1 - l) * β * ((1 - σL) * S - K) / (1 - (1 - l) * (1 - σL) * β) with hD
  have hDe : D * (1 - (1 - l) * (1 - σL) * β) = (1 - l) * β * ((1 - σL) * S - K) := by
    rw [hD]
    exact div_mul_cancel₀ _ hden.ne'
  have hb1 : (1 : ℝ) - β ≠ 0 := by linarith
  set A := (T + β * K + β * σL * (S + D)) / (1 - β) with hA
  have hAe : A * (1 - β) = T + β * K + β * σL * (S + D) := by
    rw [hA]
    exact div_mul_cancel₀ _ hb1
  let Wu : ℝ → ℝ := fun z => z + A
  let WL : ℝ → ℝ → ℝ := fun z y => z + y + (A + D)
  let VS : ℝ → ℝ := fun z => P.u (tq P z) + Wu (z - P.c (tq P z))
  let VL : ℝ → ℝ := fun z => P.u P.qstar + WL z (-P.c P.qstar)
  let Vu : ℝ → ℝ := fun z => σL * VL z + σS * VS z + (1 - σL - σS) * Wu z
  have hVu : ∀ z, cmVal γ β Vu z = β * demandObj (tS P) σS i z + β * (A + σL * (S + D)) := by
    intro z
    simp only [cmVal, Vu, VL, WL, VS, Wu, demandObj, tS_eq_surplus, DMPrefs.surplus, hγi]
    ring
  have hVL : ∀ z, cmVal γ β VL z = -(β * i) * z + β * (S + A + D) := by
    intro z
    simp only [cmVal, VL, WL, hγi]
    ring
  have hmaxu : IsMaxOn (cmVal γ β Vu) (Set.Ici 0) zu := by
    refine isMaxOn_iff.mpr fun y hy => ?_
    rw [hVu, hVu]
    have := (isMaxOn_iff.mp hzumax) y hy
    nlinarith
  have hmaxl : IsMaxOn (cmVal γ β VL) (Set.Ici 0) 0 := by
    refine isMaxOn_iff.mpr fun y (hy : 0 ≤ y) => ?_
    rw [hVL, hVL]
    nlinarith [mul_pos hβ0 hi]
  have hc : cmVal γ β Vu zu = A - T := by
    rw [hVu]
    linear_combination -hAe
  exact ⟨{ Wu := Wu, Vu := Vu, VL := VL, VS := VS, WL := WL, zu := zu, zl := 0
           zu_nonneg := hzu0
           zl_nonneg := le_rfl
           zu_max := hmaxu
           zl_max := hmaxl
           eq_841 := fun z => by rw [hc]; simp only [Wu]; ring
           eq_842 := fun z => rfl
           eq_845 := fun z => rfl
           eq_848 := fun z => rfl
           eq_849 := fun z y => by
             rw [hc, hVL]
             simp only [WL]
             linear_combination hDe + (1 - l) * hAe }⟩

/-! ### Comparative statics of (8.57) -/

/-- Nosal and Rocheteau (2011), eq. (8.54), p. 224: the maximal value
`max_{z ≥ 0} {−iz + σ_S S(z)}` of the unmatched buyer's problem. -/
noncomputable def mVal (P : DMPrefs) (σS i : ℝ) : ℝ := demandObj (tS P) σS i (zD (tS P) σS i)

/-- Nosal and Rocheteau (2011), eq. (8.57), p. 225 and p. 225 ("the term
`−ic(q_S) + σ_S[u(q_S) − c(q_S)]`"): the right side of (8.57),
`(1 − λ)β[(1 − σ_L)u(q*) − max_z(−iz + σ_S S(z))]`. -/
noncomputable def rhs857 (P : DMPrefs) (β σL σS l i : ℝ) : ℝ :=
  (1 - l) * β * ((1 - σL) * P.u P.qstar - mVal P σS i)

/-- Nosal and Rocheteau (2011), eq. (8.54), p. 224: `mVal` is the maximal value. -/
theorem le_mVal {σS i : ℝ} (hi : 0 < i) {z : ℝ} (hz : 0 ≤ z) :
    demandObj (tS P) σS i z ≤ mVal P σS i :=
  (isMaxOn_iff.mp (zD_spec (σ := σS) (tS_demandShape (P := P)) hi).2) z hz

/-- Nosal and Rocheteau (2011), eq. (8.57), p. 225: in a buyer system the right side of (8.57)
is `rhs857`: `ic(q_S) − σ_S(u(q_S) − c(q_S)) = −max_z(−iz + σ_S S(z))`. -/
theorem BuyerSystem.rhs_eq (B : BuyerSystem P β γ σL σS l T) (hβ : 0 < β) (hγ : β < γ) :
    (1 - l) * β * ((1 - σL) * P.u P.qstar + (γ - β) / β * P.c (tq P B.zu) -
      σS * (P.u (tq P B.zu) - P.c (tq P B.zu))) = rhs857 P β σL σS l ((γ - β) / β) := by
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  have h1 := le_mVal (P := P) (σS := σS) hi B.zu_nonneg
  have h2 := (isMaxOn_iff.mp (B.zu_isMaxOn_854 hβ)) _
    (zD_spec (σ := σS) (tS_demandShape (P := P)) hi).1
  have he : mVal P σS ((γ - β) / β) = demandObj (tS P) σS ((γ - β) / β) B.zu :=
    le_antisymm h2 h1
  rw [rhs857, he, demandObj, tS_eq_surplus]
  unfold DMPrefs.surplus
  rw [B.c_qS hβ hγ]
  ring

/-- Nosal and Rocheteau (2011), p. 225: the maximal value of (8.54) is strictly increasing in
`σ_S ≥ 0` (derivative-free). -/
theorem mVal_strictMonoOn_sigma {i : ℝ} (hi : 0 < i) :
    StrictMonoOn (fun s => mVal P s i) (Set.Ici 0) := by
  intro s₁ (h₁ : 0 ≤ s₁) s₂ (h₂ : 0 ≤ s₂) h12
  have hs₂ : 0 < s₂ := h₁.trans_lt h12
  obtain ⟨hz0, hmax⟩ := zD_spec (σ := s₁) (tS_demandShape (P := P)) hi
  have hle := le_zbar_of_isMaxOn tS_demandShape hi hmax
  simp only
  rcases hz0.lt_or_eq with hz | hz
  · have htS : 0 < tS P (zD (tS P) s₁ i) := by
      have := tS_strictMonoOn (P := P) ⟨le_rfl, (zbar_pos P).le⟩ ⟨hz.le, hle⟩ hz
      rwa [tS_demandShape.map_zero] at this
    have h3 := le_mVal (P := P) (σS := s₂) hi hz0
    unfold mVal at h3 ⊢
    unfold demandObj at h3 ⊢
    nlinarith
  · have hv1 : mVal P s₁ i = 0 := by
      rw [mVal, ← hz, demandObj, tS_demandShape.map_zero]
      ring
    rw [hv1]
    obtain ⟨hz2, hmax2⟩ := zD_spec (σ := s₂) (tS_demandShape (P := P)) hi
    have hpos := pos_of_isMaxOn tS_demandShape hs₂ hmax2 hz2
    by_contra hle2
    push Not at hle2
    have h0max : IsMaxOn (demandObj (tS P) s₂ i) (Set.Ici 0) 0 := by
      refine isMaxOn_iff.mpr fun y hy => ?_
      have := (isMaxOn_iff.mp hmax2) y hy
      have h00 : demandObj (tS P) s₂ i 0 = 0 := by
        rw [demandObj, tS_demandShape.map_zero]
        ring
      rw [h00]
      exact this.trans hle2
    have := isMaxOn_unique tS_demandShape hs₂ hi h0max hmax2 le_rfl hz2
    linarith

/-- Nosal and Rocheteau (2011), p. 225 ("from the envelope theorem, the term
`−ic(q_S) + σ_S[u(q_S) − c(q_S)]` decreases" with inflation): the maximal value of (8.54) is
nonincreasing in `i > 0`, strictly if `σ_S > 0` (derivative-free). -/
theorem mVal_antitoneOn_i {σS : ℝ} :
    AntitoneOn (fun i => mVal P σS i) (Set.Ioi 0) := by
  intro i₁ (h₁ : 0 < i₁) i₂ (h₂ : 0 < i₂) h12
  obtain ⟨hz0, -⟩ := zD_spec (σ := σS) (tS_demandShape (P := P)) h₂
  have h3 := le_mVal (P := P) (σS := σS) h₁ hz0
  simp only
  unfold mVal at h3 ⊢
  unfold demandObj at h3 ⊢
  nlinarith

/-- Nosal and Rocheteau (2011), p. 225: for `σ_S > 0` the maximal value of (8.54) is strictly
decreasing in `i > 0`. -/
theorem mVal_strictAntiOn_i {σS : ℝ} (hσS : 0 < σS) :
    StrictAntiOn (fun i => mVal P σS i) (Set.Ioi 0) := by
  intro i₁ (h₁ : 0 < i₁) i₂ (h₂ : 0 < i₂) h12
  obtain ⟨hz0, hmax⟩ := zD_spec (σ := σS) (tS_demandShape (P := P)) h₂
  have hpos := pos_of_isMaxOn tS_demandShape hσS hmax hz0
  have h3 := le_mVal (P := P) (σS := σS) h₁ hz0
  simp only
  unfold mVal at h3 ⊢
  unfold demandObj at h3 ⊢
  nlinarith

/-- Nosal and Rocheteau (2011), p. 225: "if the frequency of short-term matches, `σ_S`,
increases, … the incentive constraint (8.57) becomes more difficult to satisfy": for `β > 0`,
`λ < 1`, `i > 0`, the right side of (8.57) is strictly decreasing in `σ_S ≥ 0`. -/
theorem rhs857_strictAntiOn_sigmaS {β σL l i : ℝ} (hβ : 0 < β) (hl1 : l < 1) (hi : 0 < i) :
    StrictAntiOn (fun s => rhs857 P β σL s l i) (Set.Ici 0) := by
  intro s₁ h₁ s₂ h₂ h12
  have := mVal_strictMonoOn_sigma (P := P) hi h₁ h₂ h12
  simp only [rhs857] at this ⊢
  have hk : 0 < (1 - l) * β := mul_pos (by linarith) hβ
  nlinarith

/-- Nosal and Rocheteau (2011), p. 225: "a higher inflation rate reduces the buyer's incentive
to default": for `β > 0`, `λ < 1`, `σ_S > 0`, the right side of (8.57) is strictly increasing in
`i > 0` (nondecreasing for `σ_S = 0`, by `mVal_antitoneOn_i`). -/
theorem rhs857_strictMonoOn_i {β σL σS l : ℝ} (hβ : 0 < β) (hl1 : l < 1) (hσS : 0 < σS) :
    StrictMonoOn (fun i => rhs857 P β σL σS l i) (Set.Ioi 0) := by
  intro i₁ h₁ i₂ h₂ h12
  have := mVal_strictAntiOn_i (P := P) hσS h₁ h₂ h12
  simp only [rhs857] at this ⊢
  have hk : 0 < (1 - l) * β := mul_pos (by linarith) hβ
  nlinarith

/-- Nosal and Rocheteau (2011), p. 225: if (8.57) holds with short-term matching probability
`σ_S'`, it holds for every `σ_S ∈ [0, σ_S']`. -/
theorem ic857_of_sigmaS_le {β σL σS σS' l i : ℝ} (hβ : 0 < β) (hl1 : l < 1) (hi : 0 < i)
    (h0 : 0 ≤ σS) (hle : σS ≤ σS') (h : P.c P.qstar ≤ rhs857 P β σL σS' l i) :
    P.c P.qstar ≤ rhs857 P β σL σS l i :=
  h.trans ((rhs857_strictAntiOn_sigmaS (P := P) (σL := σL) hβ hl1 hi).antitoneOn h0
    (h0.trans hle) hle)

/-- Nosal and Rocheteau (2011), p. 225: if (8.57) holds at the nominal rate `i > 0` it holds at
every `i' ≥ i` (inflation relaxes the incentive constraint). -/
theorem ic857_of_i_le {β σL σS l i i' : ℝ} (hβ : 0 < β) (hl1 : l < 1) (hi : 0 < i)
    (hle : i ≤ i') (h : P.c P.qstar ≤ rhs857 P β σL σS l i) :
    P.c P.qstar ≤ rhs857 P β σL σS l i' := by
  refine h.trans ?_
  have := mVal_antitoneOn_i (P := P) (σS := σS) (Set.mem_Ioi.mpr hi)
    (Set.mem_Ioi.mpr (hi.trans_le hle)) hle
  simp only [rhs857] at this ⊢
  have hk : 0 < (1 - l) * β := mul_pos (by linarith) hβ
  nlinarith

/-- Nosal and Rocheteau (2011), p. 225: "if inequality (8.57) holds, then there exists an
equilibrium where buyers and sellers in long-term relationships consume and produce `q_L = q*`
… and `y_L = c(q*)`": for every buyer system, (8.57) (as `rhs857`) makes (8.53) slack and then
`(q*, c(q*), 0)` solves (8.52)–(8.53) for every `z ≥ 0`. -/
theorem lt_terms_of_857 (B : BuyerSystem P β γ σL σS l T) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ : β < γ) (hσL0 : 0 ≤ σL) (hσL1 : σL ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (h : P.c P.qstar ≤ rhs857 P β σL σS l ((γ - β) / β)) {z : ℝ} (hz : 0 ≤ z) :
    LTFeasible P (B.WL 0 0 - B.Wu 0) z P.qstar (P.c P.qstar) 0 ∧
      ∀ q' y' d', LTFeasible P (B.WL 0 0 - B.Wu 0) z q' y' d' →
        P.u q' - y' - d' ≤ P.u P.qstar - P.c P.qstar - 0 := by
  have hY : P.c P.qstar ≤ B.WL 0 0 - B.Wu 0 := by
    rw [B.eq_856_iff_857 hβ0 hβ1 hγ hσL0 hσL1 hl0 hl1, B.rhs_eq hβ0 hγ]
    exact h
  exact lt_terms_credit_only hY hz

/-- Nosal and Rocheteau (2011), p. 225: "if the frequency of short-term matches, `σ_S`,
increases, then from (8.55) agents will increase their real balance holdings": with derivatives
the unmatched buyer's real balances `z(i)` are strictly increasing in `σ_S > 0` (core). -/
theorem zu_strictMonoOn_sigmaS (hS : P.Smooth) {i : ℝ} (hi : 0 < i) :
    StrictMonoOn (fun s => zD (tS P) s i) (Set.Ioi 0) :=
  zD_strictMonoOn_sigma tS_demandShape (tS_demandSmooth hS) hi

/-! ### Instance: `u = 2√q`, `c = q` -/

open NosalRocheteau.Environment.Examples in
/-- Nosal and Rocheteau (2011), (8.54), p. 224, with `u = 2√q`, `c = q`, `σ_S = 1/2`, `i = 1`:
`z = q_S = 1/9` and `max_z(−iz + σ_S S(z)) = 1/6`. -/
theorem sqrtLinear_mVal : mVal sqrtLinear (1 / 2) 1 = 1 / 6 := by
  have h := (qD_mem sqrtLinear_smooth (by norm_num : (0 : ℝ) < 1 / 2) one_pos).2
  rw [sqrtLinear_qD (by norm_num) one_pos] at h
  have hz : zD (tS sqrtLinear) (1 / 2) 1 = 1 / 9 := by
    rw [← h]
    change ((1 : ℝ) / 2 / (1 / 2 + 1)) ^ 2 = 1 / 9
    norm_num
  have hlt : (1 / 9 : ℝ) < sqrtLinear.c sqrtLinear.qstar := by
    rw [sqrtLinear_qstar]
    change (1 / 9 : ℝ) < 1
    norm_num
  have hc : sqrtLinear.cinv (1 / 9) = (1 / 3) ^ 2 := by
    have := sqrtLinear.cinv_c (show (0 : ℝ) ≤ (1 / 3) ^ 2 by norm_num)
    rw [show sqrtLinear.c ((1 / 3) ^ 2) = 1 / 9 by change ((1 : ℝ) / 3) ^ 2 = 1 / 9; norm_num]
      at this
    exact this
  rw [mVal, hz, demandObj, tS_eq_surplus, tq_of_lt hlt, hc]
  change -1 * (1 / 9) + 1 / 2 * (2 * Real.sqrt ((1 / 3) ^ 2) - (1 / 3) ^ 2) = (1 : ℝ) / 6
  rw [Real.sqrt_sq (by norm_num)]
  norm_num

open NosalRocheteau.Environment.Examples in
/-- Nosal and Rocheteau (2011), (8.57), p. 225, with `u = 2√q`, `c = q` (`u(q*) = 2`,
`c(q*) = 1`), `β = 19/20`, `λ = 0`, `σ_L = 1/10`, `σ_S = 1/2`, `i = 1`: the right side of
(8.57) is `(19/20)(9/5 − 1/6) = 931/600 ≥ 1 = c(q*)`, so money and credit coexist. -/
theorem sqrtLinear_ic857 :
    rhs857 sqrtLinear (19 / 20) (1 / 10) (1 / 2) 0 1 = 931 / 600 ∧
      sqrtLinear.c sqrtLinear.qstar ≤ rhs857 sqrtLinear (19 / 20) (1 / 10) (1 / 2) 0 1 := by
  have hu : sqrtLinear.u sqrtLinear.qstar = 2 := by
    rw [sqrtLinear_qstar]
    change 2 * Real.sqrt 1 = 2
    rw [Real.sqrt_one]
    ring
  have hc : sqrtLinear.c sqrtLinear.qstar = 1 := by
    rw [sqrtLinear_qstar]
    rfl
  have hr : rhs857 sqrtLinear (19 / 20) (1 / 10) (1 / 2) 0 1 = 931 / 600 := by
    rw [rhs857, sqrtLinear_mVal, hu]
    norm_num
  rw [hr, hc]
  exact ⟨rfl, by norm_num⟩

end NosalRocheteau.MoneyCredit.Partnerships
