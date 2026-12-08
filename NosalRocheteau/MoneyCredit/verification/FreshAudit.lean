import NRMoneyInEquilibrium.MoneyDemand
import NREnvironment.CentralMarket
import NRPropertiesOfMoney.Reservation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen
import NRMoneyInEquilibrium.Proportional
import NREnvironment.Examples
import Mathlib.Data.Set.Card
import NRPureCredit.Reputation
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The dichotomy between money and credit

Nosal and Rocheteau (2011), Chapter 8 "Money and Credit", Section 8.1 "Dichotomy between Money
and Credit", pp. 196–202, eqs. (8.1)–(8.14).

The day market splits into a morning DM1, with record keeping and enforced IOUs, and an
afternoon DM2, where buyers are anonymous and must pay with money. DM1 preferences are a core
`DMPrefs` `P₁ = (υ, ψ)`, DM2 preferences `P₂ = (u, c)`; buyers meet a seller with probability
`σ₁` in DM1 and `σ₂` in DM2, and make take-it-or-leave-it offers.

* (8.1)–(8.4): the buyer's CM problem is the core `CentralMarket.W` in wealth `z − b + T`, so
  `W^b(z, −b) = z − b + W^b(0, 0)` (`CM.Wb_linear`, `CM.cmValues_iff_budget`); `W^s` is linear.
* (8.5)–(8.6): the DM2 offer is the Ch 4 offer `q₂ = min(q₂*, c⁻¹(z))`, `d₂ = c(q₂)`
  (`dm2_offer`).
* (8.8)–(8.10): the DM1 offer. Every solution has `q₁ = q₁*` and `d₁ + b₁ = ψ(q₁*)`; credit only
  (`d₁ = 0`, `b₁ = ψ(q₁*)`) is always a solution (`dm1_isMaxOn`); a solution with `d₁ > 0`
  exists iff the buyer still affords `q₂*` in DM2 (`dm1_isMaxOn_iff`): if `q₂ < q₂*` then
  `d₁ = 0` (`dm1_unique_of_lt`), and if `z ≥ c(q₂*) + ψ(q₁*)`, cash only is payoff-equivalent
  (`dm1_cash_isMaxOn`). The Kuhn–Tucker conditions (8.9)–(8.10) hold at the solution
  (`kkt_89`, `kkt_810_neg_iff`).
* (8.11)–(8.13): the buyer's value and the portfolio problem (8.13), which is the Ch 4
  money-demand problem with `σ = σ₂` and `i = (γ − β)/β` (`Vb_eq_812`, `cm_isMaxOn_iff_813`).
* (8.14) and the equilibrium: `q₁ = q₁*`, `b₁ = ψ(q₁*)`, `q₂` solves `u'/c' = 1 + i/σ₂`, and
  `φ_t = c(q₂)/M_t`; the equilibrium exists and is unique (`existsUnique_equilibrium`).
* The dichotomy: `q₁` does not depend on `i` (`q1_indep`), `q₂` is strictly decreasing in `i`
  (`q2_strictAntiOn`) and tends to `q₂*` as `i → 0⁺` (`tendsto_q2`); buyers who issue debt also
  hold money (`credit_and_money`); at `i = 0` money and credit are equivalent in DM1
  (`indifferent_at_zero`).
* Instance: `υ = u = 2√q`, `ψ = c = q`: `q₁ = 1`, `q₂ = (σ₂/(σ₂ + i))²`
  (`sqrtLinear_equilibrium`).
-/

namespace NosalRocheteau.MoneyCredit.Dichotomy

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand

/-! ### The centralised market, (8.1)–(8.4) -/

namespace CM

/-- Nosal and Rocheteau (2011), eqs. (8.1)–(8.2), p. 198: the buyer's CM value `W^b(z, −b)` with
real balances `z`, debt `b`, transfer `T`, gross money growth `γ` and next-period value `V`. It
is the core CM value `CentralMarket.W` in the wealth `z − b + T`, the choice being the outlay
`a' = γ z'` on next-period balances `z' = a'/γ ≥ 0`. -/
noncomputable def Wb (β γ T : ℝ) (V : ℝ → ℝ) (z b : ℝ) : ℝ :=
  CentralMarket.W (Set.Ici 0) id β (fun a => V (a / γ)) (z - b + T)

/-- Nosal and Rocheteau (2011), eq. (8.4), p. 199: the seller's CM value
`W^s(z, b) = z + b + β V^s`. -/
def Ws (β Vs z b : ℝ) : ℝ := z + b + β * Vs

/-- Nosal and Rocheteau (2011), eqs. (8.1)–(8.2), p. 198: a payoff `w` is attainable in the core
CM problem defining `Wb` iff there are `z' ≥ 0`, `x`, `h` with the budget (8.2)
`x + b + γ z' = z + h + T` and `w = x − h + β V(z')`. -/
theorem cmValues_iff_budget {β γ T : ℝ} {V : ℝ → ℝ} (hγ : 0 < γ) (z b w : ℝ) :
    w ∈ CentralMarket.cmValues (Set.Ici 0) id β (fun a => V (a / γ)) (z - b + T) ↔
      ∃ z', 0 ≤ z' ∧ ∃ x h : ℝ, x + b + γ * z' = z + h + T ∧ w = x - h + β * V z' := by
  simp only [CentralMarket.cmValues, Set.mem_Ici, id, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, x, h, hb, rfl⟩
    refine ⟨a / γ, div_nonneg ha hγ.le, x, h, ?_, rfl⟩
    rw [mul_div_cancel₀ a hγ.ne']
    linarith
  · rintro ⟨z', hz', x, h, hb, rfl⟩
    refine ⟨γ * z', mul_nonneg hγ.le hz', x, h, by linarith, ?_⟩
    rw [mul_div_cancel_left₀ z' hγ.ne']

/-- Nosal and Rocheteau (2011), eq. (8.3), p. 199: if `−γ z' + β V(z')` is bounded above on
`z' ≥ 0`, the buyer's CM value is linear, `W^b(z, −b) = z − b + W^b(0, 0)`. -/
theorem Wb_linear {β γ T : ℝ} {V : ℝ → ℝ}
    (hb : BddAbove (CentralMarket.contObj id β (fun a => V (a / γ)) '' Set.Ici 0)) (z b : ℝ) :
    Wb β γ T V z b = z - b + Wb β γ T V 0 0 := by
  unfold Wb
  rw [CentralMarket.W_affine ⟨0, Set.mem_Ici.mpr le_rfl⟩ hb (z - b + T) (0 - 0 + T)]
  simp only [id]
  ring

/-- Nosal and Rocheteau (2011), eq. (8.3), p. 199: the buyer's optimal outlays `γ z'` do not
depend on his current portfolio `(z, b)`. -/
theorem Wb_argmax_indep {β γ T : ℝ} {V : ℝ → ℝ}
    (hb : BddAbove (CentralMarket.contObj id β (fun a => V (a / γ)) '' Set.Ici 0))
    (z b z₂ b₂ : ℝ) :
    CentralMarket.cmArgmax (Set.Ici 0) id β (fun a => V (a / γ)) (z - b + T) =
      CentralMarket.cmArgmax (Set.Ici 0) id β (fun a => V (a / γ)) (z₂ - b₂ + T) :=
  CentralMarket.cmArgmax_indep ⟨0, Set.mem_Ici.mpr le_rfl⟩ hb _ _

/-- Nosal and Rocheteau (2011), eq. (8.4), p. 199: `W^s` is linear in both arguments. -/
theorem Ws_linear (β Vs z b : ℝ) : Ws β Vs z b = z + b + Ws β Vs 0 0 := by
  unfold Ws; ring

end CM

/-! ### The DM2 offer, (8.5)–(8.7) -/

variable {P₁ P₂ : DMPrefs}

/-- Nosal and Rocheteau (2011), eqs. (8.5)–(8.6), p. 199: in DM2 the buyer's take-it-or-leave-it
offer with real balances `z ≥ 0` is `q₂ = min(q₂*, c⁻¹(z))`, `d₂ = c(q₂)`; it solves the offer
problem, uniquely. -/
theorem dm2_offer {z : ℝ} (hz : 0 ≤ z) :
    tq P₂ z = min P₂.qstar (P₂.cinv z) ∧
      IsMaxOn (fun p : ℝ × ℝ => P₂.u p.1 - p.2) {p | Feasible (P := P₂) z p}
        (tq P₂ z, P₂.c (tq P₂ z)) ∧
      ∀ p, Feasible (P := P₂) z p → P₂.u (tq P₂ z) - P₂.c (tq P₂ z) ≤ P₂.u p.1 - p.2 →
        p = (tq P₂ z, P₂.c (tq P₂ z)) :=
  ⟨tq_eq_min hz, (tioli_isMaxOn hz).2, fun _ hp hmax => tioli_unique hz hp hmax⟩

/-- Nosal and Rocheteau (2011), p. 199: the DM2 surplus `u(q₂(z)) − c(q₂(z))` is nondecreasing in
real balances on `z ≥ 0`. -/
theorem tS_monotoneOn (P : DMPrefs) : MonotoneOn (tS P) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rw [tS_eq_surplus, tS_eq_surplus]
  exact P.surplus_strictMonoOn.monotoneOn ⟨tq_nonneg x, tq_le_qstar hx⟩
    ⟨tq_nonneg y, tq_le_qstar hy⟩ (tioli_qMonotone (P := P) hx hy hxy)

/-- Nosal and Rocheteau (2011), p. 199: below the satiation level, more real balances give a
strictly larger DM2 surplus: if `x < y` and `x < c(q₂*)`, then `S(x) < S(y)`. -/
theorem tS_lt_of_lt (P : DMPrefs) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hxs : x < P.c P.qstar) : tS P x < tS P y := by
  have hy : 0 ≤ y := hx.trans hxy.le
  have hm : tS P y = tS P (min y (P.c P.qstar)) := tS_demandShape.eq_min y
  rw [hm]
  exact tS_strictMonoOn ⟨hx, hxs.le⟩ ⟨le_min hy (zbar_pos P).le, min_le_right _ _⟩
    (lt_min hxy hxs)

/-- Nosal and Rocheteau (2011), eq. (8.7), p. 200: the buyer's value at the start of DM2 with
real balances `z` and debt `b`, given the CM value `Wb`:
`V₂^b(z, −b) = σ₂ [u(q₂(z)) − c(q₂(z))] + W^b(z, −b)`. -/
noncomputable def V2b (P₂ : DMPrefs) (σ₂ : ℝ) (Wb : ℝ → ℝ → ℝ) (z b : ℝ) : ℝ :=
  σ₂ * tS P₂ z + Wb z b

/-! ### The DM1 offer, (8.8)–(8.10) -/

/-- Nosal and Rocheteau (2011), p. 200: the DM1 offer problem's constraints for a buyer with real
balances `z`: a proposal `(q₁, d₁, b₁)` (quantity, cash, IOU) with `q₁ ≥ 0`, `0 ≤ d₁ ≤ z`,
`b₁ ≥ 0` and the seller's participation constraint `ψ(q₁) ≤ d₁ + b₁`. -/
def DM1Feasible (P₁ : DMPrefs) (z : ℝ) (p : ℝ × ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ z ∧ 0 ≤ p.2.2 ∧ P₁.c p.1 ≤ p.2.1 + p.2.2

/-- Nosal and Rocheteau (2011), p. 200: the seller's participation constraint in DM1,
`−ψ(q₁) + W^s(d₁, b₁) ≥ W^s(0, 0)`, is `ψ(q₁) ≤ d₁ + b₁` (linearity of `W^s`, (8.4)). -/
theorem seller_ir_iff (P₁ : DMPrefs) (β Vs q d b : ℝ) :
    CM.Ws β Vs 0 0 ≤ -P₁.c q + CM.Ws β Vs d b ↔ P₁.c q ≤ d + b := by
  unfold CM.Ws; constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), (8.8), p. 200: the DM1 objective net of the constant
`z + W^b(0, 0)`: `υ(q₁) − d₁ − b₁ + σ₂ S₂(z − d₁)`, where `S₂` is the DM2 surplus. -/
noncomputable def dm1Obj (P₁ P₂ : DMPrefs) (σ₂ z : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  P₁.u p.1 - (p.2.1 + p.2.2) + σ₂ * tS P₂ (z - p.2.1)

/-- Nosal and Rocheteau (2011), p. 200: with a linear CM value `W^b`, the buyer's DM1 payoff
`υ(q₁) + V₂^b(z − d₁, −b₁)` is `dm1Obj` plus the constant `z + W^b(0, 0)`. -/
theorem dm1_payoff_eq {Wb : ℝ → ℝ → ℝ} (hW : ∀ z b, Wb z b = z - b + Wb 0 0) (σ₂ z : ℝ)
    (p : ℝ × ℝ × ℝ) :
    P₁.u p.1 + V2b P₂ σ₂ Wb (z - p.2.1) p.2.2 = dm1Obj P₁ P₂ σ₂ z p + (z + Wb 0 0) := by
  unfold V2b dm1Obj
  rw [hW]
  ring

/-- Nosal and Rocheteau (2011), p. 200: the credit-only offer `(q₁*, 0, ψ(q₁*))`. -/
noncomputable def creditOffer (P₁ : DMPrefs) : ℝ × ℝ × ℝ := (P₁.qstar, 0, P₁.c P₁.qstar)

/-- Nosal and Rocheteau (2011), p. 200: the cash-only offer `(q₁*, ψ(q₁*), 0)`. -/
noncomputable def cashOffer (P₁ : DMPrefs) : ℝ × ℝ × ℝ := (P₁.qstar, P₁.c P₁.qstar, 0)

/-- Nosal and Rocheteau (2011), p. 200: an upper bound for the DM1 objective on the feasible set:
`υ(q₁) − d₁ − b₁ ≤ υ(q₁*) − ψ(q₁*)` and `S₂(z − d₁) ≤ S₂(z)`. -/
theorem dm1Obj_le {σ₂ z : ℝ} (hσ : 0 ≤ σ₂) {p : ℝ × ℝ × ℝ} (hp : DM1Feasible P₁ z p) :
    P₁.u p.1 - (p.2.1 + p.2.2) ≤ P₁.surplus P₁.qstar ∧ tS P₂ (z - p.2.1) ≤ tS P₂ z ∧
      dm1Obj P₁ P₂ σ₂ z p ≤ P₁.surplus P₁.qstar + σ₂ * tS P₂ z := by
  obtain ⟨hq, hd, hdz, -, hir⟩ := hp
  have h1 : P₁.u p.1 - (p.2.1 + p.2.2) ≤ P₁.surplus P₁.qstar := by
    have := P₁.qstar_isMaxOn (Set.mem_Ici.mpr hq)
    simp only [Set.mem_ofPred_eq, DMPrefs.surplus] at this ⊢
    linarith
  have h2 : tS P₂ (z - p.2.1) ≤ tS P₂ z :=
    tS_monotoneOn P₂ (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith))
      (by linarith)
  refine ⟨h1, h2, ?_⟩
  unfold dm1Obj
  nlinarith

/-- Nosal and Rocheteau (2011), (8.8)–(8.9), p. 200 (T8.2): the credit-only offer
`q₁ = q₁*`, `d₁ = 0`, `b₁ = ψ(q₁*)` is feasible and solves the DM1 offer problem. -/
theorem dm1_isMaxOn {σ₂ z : ℝ} (hz : 0 ≤ z) (hσ : 0 ≤ σ₂) :
    DM1Feasible P₁ z (creditOffer P₁) ∧
      IsMaxOn (dm1Obj P₁ P₂ σ₂ z) {p | DM1Feasible P₁ z p} (creditOffer P₁) := by
  refine ⟨⟨P₁.qstar_pos.le, le_rfl, hz, P₁.c_nonneg P₁.qstar_pos.le, by simp [creditOffer]⟩,
    fun p hp => ?_⟩
  have := (dm1Obj_le (P₂ := P₂) hσ hp).2.2
  simp only [Set.mem_ofPred_eq, dm1Obj, creditOffer, sub_zero, zero_add] at this ⊢
  unfold DMPrefs.surplus at this
  linarith

/-- Nosal and Rocheteau (2011), (8.8)–(8.10), p. 200 (T8.2): a feasible offer solves the DM1
problem iff `q₁ = q₁*`, the seller's constraint binds, `d₁ + b₁ = ψ(q₁*)`, and either `d₁ = 0` or
the buyer keeps enough money to buy `q₂*` in DM2, `c(q₂*) ≤ z − d₁` (`σ₂ > 0`). -/
theorem dm1_isMaxOn_iff {σ₂ z : ℝ} (hz : 0 ≤ z) (hσ : 0 < σ₂) {p : ℝ × ℝ × ℝ}
    (hp : DM1Feasible P₁ z p) :
    IsMaxOn (dm1Obj P₁ P₂ σ₂ z) {p | DM1Feasible P₁ z p} p ↔
      p.1 = P₁.qstar ∧ p.2.1 + p.2.2 = P₁.c P₁.qstar ∧
        (p.2.1 = 0 ∨ P₂.c P₂.qstar ≤ z - p.2.1) := by
  obtain ⟨h1, h2, -⟩ := dm1Obj_le (P₂ := P₂) hσ.le hp
  obtain ⟨hq, hd, hdz, hb, hir⟩ := hp
  have hopt := (dm1_isMaxOn (P₁ := P₁) (P₂ := P₂) hz hσ.le).2
  have hval : dm1Obj P₁ P₂ σ₂ z (creditOffer P₁) = P₁.surplus P₁.qstar + σ₂ * tS P₂ z := by
    simp only [dm1Obj, creditOffer, sub_zero, zero_add, DMPrefs.surplus]
  constructor
  · intro hmax
    have hge := hmax (show DM1Feasible P₁ z (creditOffer P₁) from
      (dm1_isMaxOn (P₁ := P₁) (P₂ := P₂) hz hσ.le).1)
    simp only [Set.mem_ofPred_eq] at hge
    rw [hval] at hge
    unfold dm1Obj at hge
    have e1 : P₁.u p.1 - (p.2.1 + p.2.2) = P₁.surplus P₁.qstar := by nlinarith
    have e2 : tS P₂ (z - p.2.1) = tS P₂ z := by nlinarith
    have hsq : P₁.surplus p.1 = P₁.surplus P₁.qstar := by
      have := P₁.qstar_isMaxOn (Set.mem_Ici.mpr hq)
      simp only [Set.mem_ofPred_eq] at this
      unfold DMPrefs.surplus at e1 this ⊢
      linarith
    have hq1 : p.1 = P₁.qstar := by
      by_contra hne
      exact absurd hsq (P₁.surplus_lt_qstar hq hne).ne
    refine ⟨hq1, ?_, ?_⟩
    · unfold DMPrefs.surplus at hsq e1
      rw [hq1] at hir e1
      linarith
    · by_contra hcon
      push Not at hcon
      have hlt := tS_lt_of_lt P₂ (by linarith : 0 ≤ z - p.2.1)
        (by linarith [lt_of_le_of_ne hd (Ne.symm hcon.1)] : z - p.2.1 < z) hcon.2
      linarith
  · rintro ⟨hq1, hsum, hcase⟩ y hy
    simp only [Set.mem_ofPred_eq]
    have hy' := hopt hy
    simp only [Set.mem_ofPred_eq] at hy'
    rw [hval] at hy'
    have e2 : tS P₂ (z - p.2.1) = tS P₂ z := by
      rcases hcase with h0 | hge
      · rw [h0, sub_zero]
      · rw [tS_of_le hge, tS_of_le (hge.trans (by linarith))]
    unfold dm1Obj
    rw [e2, hsum, hq1]
    unfold dm1Obj DMPrefs.surplus at hy'
    linarith

/-- Nosal and Rocheteau (2011), p. 200: "if `q₂ < q₂*`, then `d₁ = 0`": when the buyer cannot
afford `q₂*` in DM2 (`z < c(q₂*)`), the credit-only offer is the unique solution of the DM1
problem. -/
theorem dm1_unique_of_lt {σ₂ z : ℝ} (hz : 0 ≤ z) (hσ : 0 < σ₂) (hlt : z < P₂.c P₂.qstar)
    {p : ℝ × ℝ × ℝ} (hp : DM1Feasible P₁ z p)
    (hmax : IsMaxOn (dm1Obj P₁ P₂ σ₂ z) {p | DM1Feasible P₁ z p} p) : p = creditOffer P₁ := by
  obtain ⟨hq1, hsum, hcase⟩ := (dm1_isMaxOn_iff hz hσ hp).mp hmax
  have hd0 : p.2.1 = 0 := by
    rcases hcase with h | h
    · exact h
    · have := hp.2.1; linarith
  obtain ⟨a, b, c⟩ := p
  simp only at hq1 hsum hd0
  simp only [creditOffer, hq1, hd0, Prod.mk.injEq, true_and]
  linarith

/-- Nosal and Rocheteau (2011), p. 200: "if `q₂ = q₂*`, the buyer is indifferent between credit
and cash": with `z ≥ c(q₂*) + ψ(q₁*)` the cash-only offer `(q₁*, ψ(q₁*), 0)` also solves the DM1
problem, with the same payoff. -/
theorem dm1_cash_isMaxOn {σ₂ z : ℝ} (hσ : 0 < σ₂)
    (hz : P₂.c P₂.qstar + P₁.c P₁.qstar ≤ z) :
    DM1Feasible P₁ z (cashOffer P₁) ∧
      IsMaxOn (dm1Obj P₁ P₂ σ₂ z) {p | DM1Feasible P₁ z p} (cashOffer P₁) ∧
      dm1Obj P₁ P₂ σ₂ z (cashOffer P₁) = dm1Obj P₁ P₂ σ₂ z (creditOffer P₁) := by
  have hc1 := P₁.c_nonneg P₁.qstar_pos.le
  have hc2 := P₂.c_nonneg P₂.qstar_pos.le
  have hz0 : 0 ≤ z := by linarith
  have hf : DM1Feasible P₁ z (cashOffer P₁) :=
    ⟨P₁.qstar_pos.le, hc1, by simp only [cashOffer]; linarith, le_rfl, by simp [cashOffer]⟩
  have hiff := (dm1_isMaxOn_iff (P₂ := P₂) hz0 hσ hf).mpr
    ⟨rfl, by simp [cashOffer], Or.inr (by simp only [cashOffer]; linarith)⟩
  refine ⟨hf, hiff, le_antisymm ((dm1_isMaxOn (P₁ := P₁) (P₂ := P₂) hz0 hσ.le).2 hf) ?_⟩
  exact hiff (dm1_isMaxOn (P₁ := P₁) (P₂ := P₂) hz0 hσ.le).1

/-- Nosal and Rocheteau (2011), eq. (8.9), p. 200: at the solution, `υ'(q₁)/ψ'(q₁) − 1 = 0` with
`q₁ = q₁*` (the condition holds with equality since `b₁ > 0`), and `q₁*` is the unique positive
root of `υ'(q) = ψ'(q)`. -/
theorem kkt_89 (hS₁ : P₁.Smooth) :
    ratio P₁ P₁.qstar - 1 = 0 ∧ 0 < P₁.c P₁.qstar ∧
      ∀ q, 0 < q → (deriv P₁.u q = deriv P₁.c q ↔ q = P₁.qstar) := by
  refine ⟨?_, P₁.c_pos P₁.qstar_pos, fun q hq => hS₁.deriv_eq_iff hq⟩
  rw [ratio, hS₁.deriv_u_qstar, div_self (hS₁.deriv_c_pos P₁.qstar_pos).ne', sub_self]

/-- Nosal and Rocheteau (2011), eq. (8.10), p. 200: at `q₁ = q₁*`, the left side of (8.10),
`υ'(q₁)/ψ'(q₁) − σ₂ [u'(q₂)/c'(q₂) − 1] − 1`, with `q₂ = q₂(z)`, `z > 0`, `σ₂ > 0`, is negative
(so `d₁ = 0`) iff `q₂ < q₂*`, i.e. `z < c(q₂*)`; it is zero when `q₂ = q₂*`. -/
theorem kkt_810_neg_iff (hS₁ : P₁.Smooth) (hS₂ : P₂.Smooth) {σ₂ z : ℝ} (hσ : 0 < σ₂)
    (hz : 0 < z) :
    (ratio P₁ P₁.qstar - σ₂ * (ratio P₂ (tq P₂ z) - 1) - 1 < 0 ↔ z < P₂.c P₂.qstar) ∧
      (P₂.c P₂.qstar ≤ z → ratio P₁ P₁.qstar - σ₂ * (ratio P₂ (tq P₂ z) - 1) - 1 = 0) := by
  have h89 := (kkt_89 hS₁).1
  have hr2 : ratio P₂ P₂.qstar = 1 := by
    rw [ratio, hS₂.deriv_u_qstar, div_self (hS₂.deriv_c_pos P₂.qstar_pos).ne']
  refine ⟨⟨fun hneg => ?_, fun hlt => ?_⟩, fun hge => ?_⟩
  · by_contra hge
    rw [tq_of_le (not_lt.mp hge), hr2] at hneg
    linarith
  · rw [tq_of_lt hlt]
    have hq0 := P₂.cinv_pos hz
    have hq1 : P₂.cinv z < P₂.qstar := (P₂.cinv_lt_iff hz.le P₂.qstar_pos.le).mpr hlt
    have := one_lt_ratio hS₂ hq0 hq1
    nlinarith
  · rw [tq_of_le hge, hr2]
    linarith

/-! ### The buyer's value and portfolio problem, (8.11)–(8.14) -/

/-- Nosal and Rocheteau (2011), eq. (8.11), p. 200: the buyer's value at the start of the period,
`V^b(z) = σ₁ [υ(q₁*) + V₂^b(z, −ψ(q₁*))] + (1 − σ₁) V₂^b(z, 0)`. -/
noncomputable def Vb (P₁ P₂ : DMPrefs) (σ₁ σ₂ : ℝ) (Wb : ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  σ₁ * (P₁.u P₁.qstar + V2b P₂ σ₂ Wb z (P₁.c P₁.qstar)) + (1 - σ₁) * V2b P₂ σ₂ Wb z 0

/-- Nosal and Rocheteau (2011), eq. (8.12), p. 201: with `W^b` linear,
`V^b(z) = σ₁ [υ(q₁*) − ψ(q₁*)] + σ₂ [u(q₂(z)) − c(q₂(z))] + z + W^b(0, 0)`. -/
theorem Vb_eq_812 {Wb : ℝ → ℝ → ℝ} (hW : ∀ z b, Wb z b = z - b + Wb 0 0) (σ₁ σ₂ z : ℝ) :
    Vb P₁ P₂ σ₁ σ₂ Wb z =
      σ₁ * (P₁.u P₁.qstar - P₁.c P₁.qstar) + σ₂ * tS P₂ z + z + Wb 0 0 := by
  unfold Vb V2b
  rw [hW z, hW z 0]
  ring

/-- Nosal and Rocheteau (2011), eq. (8.13), p. 201: substituting (8.12) into (8.3), the buyer's
CM choice of real balances maximises `−γ z + β V^b(z)` iff it solves the money-demand problem
`max_{z ≥ 0} {−i z + σ₂ [u(q₂(z)) − c(q₂(z))]}` with `i = (γ − β)/β`. -/
theorem cm_isMaxOn_iff_813 {Wb : ℝ → ℝ → ℝ} (hW : ∀ z b, Wb z b = z - b + Wb 0 0)
    {β γ σ₁ σ₂ z : ℝ} (hβ : 0 < β) :
    IsMaxOn (fun z => -γ * z + β * Vb P₁ P₂ σ₁ σ₂ Wb z) (Set.Ici 0) z ↔
      IsMaxOn (demandObj (tS P₂) σ₂ ((γ - β) / β)) (Set.Ici 0) z := by
  have key : ∀ y, -γ * y + β * Vb P₁ P₂ σ₁ σ₂ Wb y = β * demandObj (tS P₂) σ₂ ((γ - β) / β) y +
      β * (σ₁ * (P₁.u P₁.qstar - P₁.c P₁.qstar) + Wb 0 0) := by
    intro y
    rw [Vb_eq_812 hW, demandObj]
    field_simp
    ring
  constructor
  · intro h y hy
    have := h hy
    simp only [Set.mem_ofPred_eq, key] at this ⊢
    nlinarith
  · intro h y hy
    have := h hy
    simp only [Set.mem_ofPred_eq, key] at this ⊢
    nlinarith

/-- Nosal and Rocheteau (2011), eq. (8.14), p. 201: for `i > 0` and `σ₂ > 0` the buyer's real
balances are exactly `z = c(q₂)` with `q₂ = q(i)` the unique positive root of
`u'(q₂)/c'(q₂) = 1 + i/σ₂` (the Ch 4 / Ch 6 (6.8) quantity `qD`). -/
theorem eq_814 (hS₂ : P₂.Smooth) {σ₂ i : ℝ} (hσ : 0 < σ₂) (hi : 0 < i) :
    (∀ z, 0 ≤ z → (IsMaxOn (demandObj (tS P₂) σ₂ i) (Set.Ici 0) z ↔ z = P₂.c (qD P₂ σ₂ i))) ∧
      ratio P₂ (qD P₂ σ₂ i) = 1 + i / σ₂ ∧
      ∀ q, 0 < q → (ratio P₂ q = 1 + i / σ₂ ↔ q = qD P₂ σ₂ i) :=
  ⟨fun _ hz => tioli_isMaxOn_iff hS₂ hσ hi hz, ratio_qD hS₂ hσ hi,
    fun _ hq => eq_qD_iff hS₂ hσ hi hq⟩

/-! ### Equilibrium and the dichotomy -/

/-- Nosal and Rocheteau (2011), p. 201: a (monetary) stationary equilibrium is a list
`(q₁, q₂, b₁, d₂, {φ_t})` with `q₁ = q₁*`, `b₁ = ψ(q₁*)`, `d₂ = c(q₂)` (8.6), `q₂ > 0` solving
(8.14), and `φ_t = c(q₂)/M_t`. -/
def IsEquilibrium (P₁ P₂ : DMPrefs) (σ₂ i : ℝ) (M : ℕ → ℝ) (q₁ q₂ b₁ d₂ : ℝ) (φ : ℕ → ℝ) :
    Prop :=
  q₁ = P₁.qstar ∧ b₁ = P₁.c P₁.qstar ∧ d₂ = P₂.c q₂ ∧ 0 < q₂ ∧ ratio P₂ q₂ = 1 + i / σ₂ ∧
    ∀ t, φ t = P₂.c q₂ / M t

/-- Nosal and Rocheteau (2011), p. 201: for `i > 0`, `σ₂ > 0`, the equilibrium exists and is
unique: `q₁ = q₁*`, `b₁ = ψ(q₁*)`, `q₂ = q(i)`, `d₂ = c(q(i))`, `φ_t = c(q(i))/M_t`. -/
theorem isEquilibrium_iff (hS₂ : P₂.Smooth) {σ₂ i : ℝ} (hσ : 0 < σ₂) (hi : 0 < i) (M : ℕ → ℝ)
    (q₁ q₂ b₁ d₂ : ℝ) (φ : ℕ → ℝ) :
    IsEquilibrium P₁ P₂ σ₂ i M q₁ q₂ b₁ d₂ φ ↔
      q₁ = P₁.qstar ∧ b₁ = P₁.c P₁.qstar ∧ q₂ = qD P₂ σ₂ i ∧ d₂ = P₂.c (qD P₂ σ₂ i) ∧
        φ = fun t => P₂.c (qD P₂ σ₂ i) / M t := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hq := (eq_qD_iff hS₂ hσ hi h4).mp h5
    subst hq
    exact ⟨h1, h2, rfl, h3, funext h6⟩
  · rintro ⟨h1, h2, rfl, h3, rfl⟩
    exact ⟨h1, h2, h3, (qD_mem hS₂ hσ hi).1.1, ratio_qD hS₂ hσ hi, fun _ => rfl⟩

/-- Nosal and Rocheteau (2011), p. 201: existence and uniqueness of the equilibrium. -/
theorem existsUnique_equilibrium (hS₂ : P₂.Smooth) {σ₂ i : ℝ} (hσ : 0 < σ₂) (hi : 0 < i)
    (M : ℕ → ℝ) :
    ∃! e : ℝ × ℝ × ℝ × ℝ × (ℕ → ℝ),
      IsEquilibrium P₁ P₂ σ₂ i M e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 := by
  refine ⟨(P₁.qstar, qD P₂ σ₂ i, P₁.c P₁.qstar, P₂.c (qD P₂ σ₂ i),
    fun t => P₂.c (qD P₂ σ₂ i) / M t),
    (isEquilibrium_iff hS₂ hσ hi M _ _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨a, b, c, d, e⟩ he
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := (isEquilibrium_iff hS₂ hσ hi M _ _ _ _ _).mp he
  rfl

/-- Nosal and Rocheteau (2011), p. 201: with money growth `M_{t+1} = γ M_t`, the equilibrium price
of money falls at rate `γ`: `φ_{t+1}/φ_t = γ⁻¹`. -/
theorem phi_ratio {σ₂ i γ : ℝ} (hγ : 0 < γ)
    {M : ℕ → ℝ} (hM : ∀ t, 0 < M t) (hMg : ∀ t, M (t + 1) = γ * M t) {q₁ q₂ b₁ d₂ : ℝ}
    {φ : ℕ → ℝ} (he : IsEquilibrium P₁ P₂ σ₂ i M q₁ q₂ b₁ d₂ φ) (t : ℕ) :
    φ (t + 1) / φ t = γ⁻¹ := by
  have hc : 0 < P₂.c q₂ := P₂.c_pos he.2.2.2.1
  rw [he.2.2.2.2.2, he.2.2.2.2.2, hMg]
  have := hM t
  field_simp

/-- Nosal and Rocheteau (2011), p. 201 (the dichotomy): the DM1 quantity is the same, `q₁*`, at
every nominal rate; it depends neither on `q₂` nor on the value of money. -/
theorem q1_indep {σ₂ i i' : ℝ} {M M' : ℕ → ℝ} {q₁ q₂ b₁ d₂ q₁' q₂' b₁' d₂' : ℝ}
    {φ φ' : ℕ → ℝ} (he : IsEquilibrium P₁ P₂ σ₂ i M q₁ q₂ b₁ d₂ φ)
    (he' : IsEquilibrium P₁ P₂ σ₂ i' M' q₁' q₂' b₁' d₂' φ') : q₁ = q₁' ∧ b₁ = b₁' :=
  ⟨he.1.trans he'.1.symm, he.2.1.trans he'.2.1.symm⟩

/-- Nosal and Rocheteau (2011), p. 201 (the dichotomy): the DM2 quantity `q₂ = q(i)` is strictly
decreasing in the nominal rate `i > 0`. -/
theorem q2_strictAntiOn (hS₂ : P₂.Smooth) {σ₂ : ℝ} (hσ : 0 < σ₂) :
    StrictAntiOn (qD P₂ σ₂) (Set.Ioi 0) :=
  qD_strictAntiOn hS₂ hσ

/-- Nosal and Rocheteau (2011), pp. 201–202: as `i → 0⁺`, the DM2 quantity tends to `q₂*`. -/
theorem tendsto_q2 (hS₂ : P₂.Smooth) {σ₂ : ℝ} (hσ : 0 < σ₂) :
    Tendsto (qD P₂ σ₂) (𝓝[>] 0) (𝓝 P₂.qstar) :=
  tendsto_qD hS₂ hσ

/-- Nosal and Rocheteau (2011), p. 201: buyers who issue debt in DM1 also hold money: for `i > 0`
the IOU `b₁ = ψ(q₁*)` and the real balances `z = c(q₂)` are both positive, and `q₂ < q₂*`. -/
theorem credit_and_money (hS₂ : P₂.Smooth) {σ₂ i : ℝ} (hσ : 0 < σ₂) (hi : 0 < i) :
    0 < P₁.c P₁.qstar ∧ 0 < P₂.c (qD P₂ σ₂ i) ∧ qD P₂ σ₂ i < P₂.qstar :=
  ⟨P₁.c_pos P₁.qstar_pos, P₂.c_pos (qD_mem hS₂ hσ hi).1.1, (qD_mem hS₂ hσ hi).1.2⟩

/-- Nosal and Rocheteau (2011), p. 202: at `i = 0` the solutions of (8.13) are the `z ≥ c(q₂*)`,
and a buyer holding `z ≥ c(q₂*) + ψ(q₁*)` (optimal for (8.13)) is indifferent between credit and
cash in DM1: both offers solve the DM1 problem with the same payoff. -/
theorem indifferent_at_zero {σ₂ z : ℝ} (hσ : 0 < σ₂) (hz : P₂.c P₂.qstar + P₁.c P₁.qstar ≤ z) :
    IsMaxOn (demandObj (tS P₂) σ₂ 0) (Set.Ici 0) z ∧
      IsMaxOn (dm1Obj P₁ P₂ σ₂ z) {p | DM1Feasible P₁ z p} (cashOffer P₁) ∧
      IsMaxOn (dm1Obj P₁ P₂ σ₂ z) {p | DM1Feasible P₁ z p} (creditOffer P₁) := by
  have hc1 := P₁.c_nonneg P₁.qstar_pos.le
  have hc2 := P₂.c_nonneg P₂.qstar_pos.le
  refine ⟨(tioli_isMaxOn_zero_iff hσ (by linarith)).mpr (by linarith),
    (dm1_cash_isMaxOn hσ hz).2.1, (dm1_isMaxOn (by linarith) hσ.le).2⟩

/-! ### Instance -/

/-- Nosal and Rocheteau (2011), p. 201, with `υ = u = 2√q`, `ψ = c = q`: the equilibrium has
`q₁ = 1`, `b₁ = 1` and `q₂ = (σ₂/(σ₂ + i))²`. -/
theorem sqrtLinear_equilibrium {σ₂ i : ℝ} (hσ : 0 < σ₂) (hi : 0 < i) (M : ℕ → ℝ) :
    IsEquilibrium Examples.sqrtLinear Examples.sqrtLinear σ₂ i M 1 ((σ₂ / (σ₂ + i)) ^ 2) 1
      ((σ₂ / (σ₂ + i)) ^ 2) (fun t => (σ₂ / (σ₂ + i)) ^ 2 / M t) := by
  rw [isEquilibrium_iff Examples.sqrtLinear_smooth hσ hi, sqrtLinear_qD hσ hi,
    Examples.sqrtLinear_qstar]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end NosalRocheteau.MoneyCredit.Dichotomy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Costly record keeping

Nosal and Rocheteau (2011), Chapter 8 "Money and Credit", Section 8.2 "Costly Record Keeping",
pp. 202–207, eqs. (8.15)–(8.21).

A matched buyer draws a match-specific preference shock `ε ∼ F` (a probability measure `μ` on
`[0, ε_max]`, `ShockOn`) and gets `ε u(q)`; recording a credit trade costs him `ζ > 0`. The
efficient quantity `q*_ε` is the Ch 5 core `qstarEps`; we assume `AllRoots` (so that it exists for
every `ε > 0`) and, where derivatives appear, `DMPrefs.Smooth`; `u = 2√q`, `c = q` satisfies both
(`standing_instance`).

* (8.15): `S^b(z, ε) = max{smax(ε) − ζ, smon(z, ε)}` (`Sb`), with `smax(ε) = ε u(q*_ε) − c(q*_ε)`,
  `smon(z, ε) = ε u(q_ε(z)) − c(q_ε(z))`, `q_ε(z) = min(q*_ε, c⁻¹(z))`. It is the value of the
  take-it-or-leave-it offer problem with the fixed cost (`offer_le_Sb`, `exists_offer_eq_Sb`),
  nondecreasing in `ε`, and the two terms have the envelope slopes `u(q*_ε)` and `u(q_ε(z))`
  (`hasDerivAt_smax`, `hasDerivAt_smon`).
* `ε̄(z) = c'(c⁻¹z)/u'(c⁻¹z)` (`epsBar`, the core `epsTilde`): `q*_{ε̄} = c⁻¹(z)`
  (`qstarEps_epsBar`), strictly increasing in `z` (`epsBar_strictMonoOn`).
* (8.16): `D(z, ε) = smax(ε) − ζ − smon(z, ε)` is `−ζ` on `[0, ε̄]` and strictly increasing
  after, so there is a unique `ε_c(z) > ε̄(z)` with `D = 0` (`existsUnique_epsC`, `eq_816`;
  intermediate value theorem); credit is used iff `ε > ε_c(z)` (`D_pos_iff`). **Gap**: `ε_c(z)`
  may exceed `ε_max`, and then no trade uses credit (`money_only_of_le`, `sqrtLinear_epsC_gt`).
* `dε_c/dz = [ε_c u'(c⁻¹z)/c'(c⁻¹z) − 1]/[u(q*_{ε_c}) − u(c⁻¹z)] > 0` (`hasDerivAt_epsC`, a
  one-dimensional implicit-function argument), so `ε_c` is strictly increasing
  (`epsC_strictMonoOn`) and the credit share `F(ε > ε_c(z))` falls with `z`.
* (8.17)–(8.18): the CM problem is `max_{z ≥ 0} {−i z + σ ∫ S^b(z, ε) dF}` (`cm_isMaxOn_iff_818`);
  the objective is continuous (dominated convergence), constant beyond `c(q*_{ε_max})`, and has
  a solution in `[0, c(q*_{ε_max})]` (`exists_isMaxOn_818`, `le_zmax_of_isMaxOn`).
* (8.20)–(8.21): solutions are antitone in `i` (`le_of_lt_818`, the core lemma); strictly when
  the solution at the higher rate is positive and the objective is differentiable there
  (`lt_of_isMaxOn_of_lt`, `lt_of_lt_818`), and then credit use rises (`credit_rises_with_i`).
* (8.19): if `F` has no atom at `ε_c(z)`, the Leibniz rule gives
  `d/dz ∫ S^b = ∫_{ε̄}^{ε_c} [ε u'(c⁻¹z)/c'(c⁻¹z) − 1] dF` (`hasDerivAt_ES`), whence the
  first-order condition (`eq_819`). **Gap**: with an atom at `ε_c(z)` the objective has a kink
  and is not differentiable (`kink_counterexample`).
* **Error, p. 207**: "`z = z'` when `i < i'` is inconsistent with (8.19)" fails when the
  solutions are `0`, which `u'(0) = ∞` does not exclude: for `F` concentrated on high shocks
  `z = 0` is the unique solution for all `i > 1/3` (`zero_demand_counterexample`).
* As `i → 0⁺`, every selection of solutions tends to `c(q*_{ε_max})` when `ε_max` is the top of
  the support of `F` (`tendsto_zmax`), and then all trades use money (`epsC_zmax_gt`).
* Instance `u = 2√q`, `c = q`: `ε̄(z) = √z`, `ε_c(z) = √z + √ζ` (`sqrtLinear_epsBar`,
  `sqrtLinear_epsC`).
-/

namespace NosalRocheteau.MoneyCredit.RecordKeeping

open MeasureTheory Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.PropertiesOfMoney.Reservation.Value
open NosalRocheteau.PropertiesOfMoney.Reservation.Planner

/-! ### A one-dimensional envelope lemma -/

/-- Nosal and Rocheteau (2011), p. 204 (the envelope argument): if `F y − F x ≥ (y − x) a(x)` on
`U`, then every slope of `F` at `x` lies between `a(x)` and `a(y)`. -/
theorem abs_slope_sub_le {F a : ℝ → ℝ} {U : Set ℝ}
    (h : ∀ x ∈ U, ∀ y ∈ U, (y - x) * a x ≤ F y - F x) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U)
    (hne : y ≠ x) : |slope F x y - a x| ≤ |a y - a x| := by
  have h1 := h x hx y hy
  have h2 := h y hy x hx
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd : y - x < 0 := sub_neg.mpr hlt
    have l1 : (F y - F x) / (y - x) ≤ a x := by rw [div_le_iff_of_neg hd]; linarith
    have l2 : a y ≤ (F y - F x) / (y - x) := by rw [le_div_iff_of_neg hd]; linarith
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (a y - a x), le_abs_self (a y - a x)]
  · have hd : 0 < y - x := sub_pos.mpr hgt
    have l1 : a x ≤ (F y - F x) / (y - x) := by rw [le_div_iff₀ hd]; linarith
    have l2 : (F y - F x) / (y - x) ≤ a y := by rw [div_le_iff₀ hd]; linarith
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (a y - a x), le_abs_self (a y - a x)]

/-- Nosal and Rocheteau (2011), p. 204 (the envelope argument): if `F y − F x ≥ (y − x) a(x)` for
`x, y` in a neighbourhood of `e` and `a` is continuous at `e`, then `F'(e) = a(e)`. -/
theorem hasDerivAt_of_supporting {F a : ℝ → ℝ} {U : Set ℝ} {e : ℝ} (hU : U ∈ 𝓝 e)
    (h : ∀ x ∈ U, ∀ y ∈ U, (y - x) * a x ≤ F y - F x) (ha : ContinuousAt a e) :
    HasDerivAt F (a e) e := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun y => |a y - a e|) (𝓝[≠] e) (𝓝 0) := by
    have := ((ha.tendsto.sub_const (a e)).abs).mono_left (nhdsWithin_le_nhds (s := {e}ᶜ))
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with y hyU (hne : y ≠ e)
  exact abs_slope_sub_le h (mem_of_mem_nhds hU) hyU hne

/-! ### The efficient match surplus `smax(ε)` -/

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), p. 203: `q*_ε = 0` (the junk value) for `ε ≤ 0`. -/
theorem qstarEps_of_nonpos {ε : ℝ} (hε : ε ≤ 0) : qstarEps P ε = 0 := by
  have h : ¬ HasRoot P ε := fun h => absurd h.1 (not_lt.mpr hε)
  unfold qstarEps
  simp [h]

/-- Nosal and Rocheteau (2011), p. 203: `q*_ε ≥ 0`. -/
theorem qstarEps_nonneg (hA : AllRoots P) (ε : ℝ) : 0 ≤ qstarEps P ε := by
  rcases le_or_gt ε 0 with h | h
  · rw [qstarEps_of_nonpos h]
  · exact (qstarEps_pos (hasRoot_of_allRoots hA h)).le

/-- Nosal and Rocheteau (2011), p. 203: `q*_ε` is nondecreasing in `ε ∈ ℝ`. -/
theorem qstarEps_monotone (hA : AllRoots P) : Monotone (qstarEps P) := by
  intro x y hxy
  rcases le_or_gt x 0 with hx | hx
  · rw [qstarEps_of_nonpos hx]; exact qstarEps_nonneg hA y
  · exact qstarEps_mono (hasRoot_of_allRoots hA hx) (hasRoot_of_allRoots hA (hx.trans_le hxy)) hxy

variable (P) in
/-- Nosal and Rocheteau (2011), eq. (8.15), p. 203: the efficient match surplus
`smax(ε) = ε u(q*_ε) − c(q*_ε)`, the buyer's surplus when he pays with credit, gross of `ζ`. -/
noncomputable def smax (ε : ℝ) : ℝ := ε * P.u (qstarEps P ε) - P.c (qstarEps P ε)

/-- Nosal and Rocheteau (2011), p. 203: `smax(ε) = 0` for `ε ≤ 0`. -/
theorem smax_of_nonpos {ε : ℝ} (hε : ε ≤ 0) : smax P ε = 0 := by
  simp [smax, qstarEps_of_nonpos hε, P.u_zero, P.c_zero]

/-- Nosal and Rocheteau (2011), p. 203: `ε u(q) − c(q) ≤ smax(ε)` for `ε > 0`, `q ≥ 0`. -/
theorem le_smax (hA : AllRoots P) {ε q : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) :
    ε * P.u q - P.c q ≤ smax P ε :=
  qstarEps_isMaxOn (hasRoot_of_allRoots hA hε) (Set.mem_Ici.mpr hq)

/-- Nosal and Rocheteau (2011), p. 203: `smax(ε) > 0` for `ε > 0`. -/
theorem smax_pos (hA : AllRoots P) {ε : ℝ} (hε : 0 < ε) : 0 < smax P ε :=
  planner_surplus_pos (hasRoot_of_allRoots hA hε)

/-- Nosal and Rocheteau (2011), p. 204 (envelope): for `x, y > 0`,
`smax(y) − smax(x) ≥ (y − x) u(q*_x)`. -/
theorem smax_supporting (hA : AllRoots P) {x y : ℝ} (hy : 0 < y) :
    (y - x) * P.u (qstarEps P x) ≤ smax P y - smax P x := by
  have := le_smax hA hy (qstarEps_nonneg hA x)
  unfold smax at this ⊢
  linarith

/-- Nosal and Rocheteau (2011), p. 204: `smax` is nondecreasing on `ℝ`. -/
theorem smax_monotone (hA : AllRoots P) : Monotone (smax P) := by
  intro x y hxy
  rcases le_or_gt y 0 with hy | hy
  · rw [smax_of_nonpos hy, smax_of_nonpos (hxy.trans hy)]
  rcases le_or_gt x 0 with hx | hx
  · rw [smax_of_nonpos hx]; exact (smax_pos hA hy).le
  · have := smax_supporting (x := x) hA hy
    have hu := P.u_nonneg (qstarEps_nonneg hA x)
    nlinarith

/-- Nosal and Rocheteau (2011), p. 204: `q*_ε` is continuous at every `ε > 0` (the maximiser of
the strictly concave `ε u − c` moves continuously with `ε`). -/
theorem qstarEps_continuousAt (hA : AllRoots P) {e : ℝ} (he : 0 < e) :
    ContinuousAt (qstarEps P) e := by
  have hR := hasRoot_of_allRoots hA he
  set Q := qstarEps P e with hQdef
  have hQ : 0 < Q := qstarEps_pos hR
  have hstrict : ∀ q, 0 ≤ q → q ≠ Q → e * P.u q - P.c q < e * P.u Q - P.c Q := by
    intro q hq hne
    have := (epsPrefs P e hR).surplus_lt_qstar hq (by rwa [← qstarEps_eq hR])
    rw [← qstarEps_eq hR] at this
    exact this
  have hev : ∀ q, 0 ≤ q → q ≠ Q →
      ∀ᶠ ε in 𝓝 e, 0 < ε ∧ ε * P.u q - P.c q < ε * P.u Q - P.c Q := by
    intro q hq hne
    have hc : Continuous (fun ε : ℝ => (ε * P.u Q - P.c Q) - (ε * P.u q - P.c q)) := by
      fun_prop
    have h0 : 0 < (e * P.u Q - P.c Q) - (e * P.u q - P.c q) := sub_pos.mpr (hstrict q hq hne)
    filter_upwards [Ioi_mem_nhds he, hc.continuousAt.eventually (lt_mem_nhds h0)] with ε hε h
    exact ⟨hε, sub_pos.mp h⟩
  have hconc : ∀ ε, 0 < ε → ConcaveOn ℝ (Set.Ici 0) (fun q => ε * P.u q - P.c q) :=
    fun ε hε => (epsPrefs P ε (hasRoot_of_allRoots hA hε)).surplus_strictConcaveOn.concaveOn
  have hmax : ∀ ε, 0 < ε → ε * P.u Q - P.c Q ≤ smax P ε := fun ε hε => le_smax hA hε hQ.le
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    set a' := max a (Q / 2)
    have ha' : a' < Q := max_lt ha (by linarith)
    have ha0 : 0 ≤ a' := le_max_of_le_right (by linarith)
    filter_upwards [hev a' ha0 ha'.ne] with ε ⟨hε, hlt⟩
    refine lt_of_le_of_lt (le_max_left a (Q / 2)) (lt_of_not_ge fun hle => ?_)
    have hm := (hconc ε hε).min_le_of_mem_Icc (Set.mem_Ici.mpr (qstarEps_nonneg hA ε))
      (Set.mem_Ici.mpr hQ.le) ⟨hle, ha'.le⟩
    have := hmax ε hε
    unfold smax at this
    rw [min_eq_right this] at hm
    linarith
  · intro b hb
    filter_upwards [hev b (hQ.le.trans hb.le) hb.ne'] with ε ⟨hε, hlt⟩
    refine lt_of_not_ge fun hle => ?_
    have hm := (hconc ε hε).min_le_of_mem_Icc (Set.mem_Ici.mpr hQ.le)
      (Set.mem_Ici.mpr (qstarEps_nonneg hA ε)) ⟨hb.le, hle⟩
    have := hmax ε hε
    unfold smax at this
    rw [min_eq_left this] at hm
    linarith

/-- Nosal and Rocheteau (2011), p. 204 (T8.4, envelope): the slope of the first term of (8.15) is
`d smax/dε = u(q*_ε)` at every `ε > 0`. -/
theorem hasDerivAt_smax (hA : AllRoots P) {e : ℝ} (he : 0 < e) :
    HasDerivAt (smax P) (P.u (qstarEps P e)) e := by
  have hu : ContinuousAt P.u (qstarEps P e) :=
    P.u_continuousOn.continuousAt (Ici_mem_nhds (qstarEps_pos (hasRoot_of_allRoots hA he)))
  exact hasDerivAt_of_supporting (Ioi_mem_nhds he)
    (fun x hx y hy => smax_supporting hA hy) (hu.comp (qstarEps_continuousAt hA he))

/-! ### The monetary surplus `smon(z, ε)` and `S^b(z, ε)` -/

variable (P) in
/-- Nosal and Rocheteau (2011), p. 203: the quantity bought with money only,
`q_ε(z) = min(q*_ε, c⁻¹(z))`. -/
noncomputable def qEps (z ε : ℝ) : ℝ := min (qstarEps P ε) (P.cinv z)

variable (P) in
/-- Nosal and Rocheteau (2011), eq. (8.15), p. 203: the buyer's surplus when he pays with money
only, `smon(z, ε) = ε u(q_ε(z)) − c(q_ε(z))`. -/
noncomputable def smon (z ε : ℝ) : ℝ := ε * P.u (qEps P z ε) - P.c (qEps P z ε)

variable (P) in
/-- Nosal and Rocheteau (2011), eq. (8.15), p. 203: the buyer's surplus in a match,
`S^b(z, ε) = max{ε u(q*_ε) − c(q*_ε) − ζ, ε u(q_ε(z)) − c(q_ε(z))}`. -/
noncomputable def Sb (ζ z ε : ℝ) : ℝ := max (smax P ε - ζ) (smon P z ε)

/-- Nosal and Rocheteau (2011), p. 203: `0 ≤ q_ε(z) ≤ c⁻¹(z)`. -/
theorem qEps_mem (hA : AllRoots P) (z ε : ℝ) : qEps P z ε ∈ Set.Icc 0 (P.cinv z) :=
  ⟨le_min (qstarEps_nonneg hA ε) (P.cinv_nonneg z), min_le_right _ _⟩

/-- Nosal and Rocheteau (2011), p. 203: `smon(z, ε) = 0` for `ε ≤ 0`. -/
theorem smon_of_nonpos {z ε : ℝ} (hε : ε ≤ 0) : smon P z ε = 0 := by
  have : qEps P z ε = 0 := by
    rw [qEps, qstarEps_of_nonpos hε, min_eq_left (P.cinv_nonneg z)]
  simp [smon, this, P.u_zero, P.c_zero]

/-- Nosal and Rocheteau (2011), p. 203 (T8.1 in money only): for `ε > 0`, `q_ε(z)` maximises the
match surplus `ε u(q) − c(q)` over the quantities `q ≤ c⁻¹(z)` the buyer can pay for. -/
theorem smon_isMaxOn (hA : AllRoots P) {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    IsMaxOn (fun q => ε * P.u q - P.c q) (Set.Icc 0 (P.cinv z)) (qEps P z ε) := by
  have h := hasRoot_of_allRoots hA hε
  have hmono : MonotoneOn (fun q => ε * P.u q - P.c q) (Set.Icc 0 (qstarEps P ε)) := by
    rw [qstarEps_eq h]; exact (epsPrefs P ε h).surplus_strictMonoOn.monotoneOn
  intro q ⟨hq0, hqz⟩
  change ε * P.u q - P.c q ≤ ε * P.u (qEps P z ε) - P.c (qEps P z ε)
  by_cases hle : q ≤ qstarEps P ε
  · exact hmono ⟨hq0, hle⟩ ⟨(qEps_mem hA z ε).1, min_le_left _ _⟩ (le_min hle hqz)
  · have hlt : qstarEps P ε < P.cinv z := (not_le.mp hle).trans_le hqz
    rw [qEps, min_eq_left hlt.le]
    exact le_smax hA hε hq0

/-- Nosal and Rocheteau (2011), p. 203: `0 ≤ smon(z, ε)` for `ε ≥ 0`. -/
theorem smon_nonneg (hA : AllRoots P) {z ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ smon P z ε := by
  rcases hε.lt_or_eq with h | h
  · have := smon_isMaxOn hA h z (Set.mem_Icc.mpr ⟨le_rfl, P.cinv_nonneg z⟩)
    simp only [Set.mem_ofPred_eq, P.u_zero, P.c_zero, mul_zero, sub_zero] at this
    exact this
  · rw [smon_of_nonpos h.ge]

/-- Nosal and Rocheteau (2011), p. 203: `smon(z, ε) ≤ smax(ε)`. -/
theorem smon_le_smax (hA : AllRoots P) (z ε : ℝ) : smon P z ε ≤ smax P ε := by
  rcases le_or_gt ε 0 with h | h
  · rw [smon_of_nonpos h, smax_of_nonpos h]
  · exact le_smax hA h (qEps_mem hA z ε).1

/-- Nosal and Rocheteau (2011), p. 203: if `q*_ε ≤ c⁻¹(z)` the buyer buys `q*_ε` with money and
`smon(z, ε) = smax(ε)`. -/
theorem smon_eq_smax_of_le {z ε : ℝ} (h : qstarEps P ε ≤ P.cinv z) : smon P z ε = smax P ε := by
  simp only [smon, qEps, min_eq_left h, smax]

/-- Nosal and Rocheteau (2011), p. 203: if `c⁻¹(z) ≤ q*_ε` the buyer spends all his balances,
`smon(z, ε) = ε u(c⁻¹(z)) − z`. -/
theorem smon_eq_of_ge {z ε : ℝ} (hz : 0 ≤ z) (h : P.cinv z ≤ qstarEps P ε) :
    smon P z ε = ε * P.u (P.cinv z) - z := by
  simp only [smon, qEps, min_eq_right h, P.c_cinv hz]

/-- Nosal and Rocheteau (2011), p. 203: if `c⁻¹(z) < q*_ε`, money only gives strictly less than
the efficient surplus. -/
theorem smon_lt_smax (hA : AllRoots P) {z ε : ℝ} (hε : 0 < ε) (h : P.cinv z < qstarEps P ε) :
    smon P z ε < smax P ε := by
  have hR := hasRoot_of_allRoots hA hε
  have := (epsPrefs P ε hR).surplus_lt_qstar (P.cinv_nonneg z)
    (by rw [← qstarEps_eq hR]; exact h.ne)
  rw [← qstarEps_eq hR] at this
  simp only [smon, qEps, min_eq_right h.le, smax]
  exact this

/-- Nosal and Rocheteau (2011), p. 204 (envelope): for `x, y > 0`,
`smon(z, y) − smon(z, x) ≥ (y − x) u(q_x(z))`. -/
theorem smon_supporting (hA : AllRoots P) (z : ℝ) {x y : ℝ} (hy : 0 < y) :
    (y - x) * P.u (qEps P z x) ≤ smon P z y - smon P z x := by
  have := smon_isMaxOn hA hy z (qEps_mem hA z x)
  simp only [Set.mem_ofPred_eq] at this
  unfold smon
  linarith

/-- Nosal and Rocheteau (2011), p. 204: `smon(z, ·)` is nondecreasing on `ℝ`. -/
theorem smon_monotone (hA : AllRoots P) (z : ℝ) : Monotone (smon P z) := by
  intro x y hxy
  rcases le_or_gt y 0 with hy | hy
  · rw [smon_of_nonpos hy, smon_of_nonpos (hxy.trans hy)]
  rcases le_or_gt x 0 with hx | hx
  · rw [smon_of_nonpos hx]; exact smon_nonneg hA hy.le
  · have := smon_supporting hA z (x := x) hy
    have hu := P.u_nonneg (qEps_mem hA z x).1
    nlinarith

/-- Nosal and Rocheteau (2011), p. 204: `smon(·, ε)` is nondecreasing in real balances `z ≥ 0`. -/
theorem smon_monotoneOn_z (hA : AllRoots P) (ε : ℝ) :
    MonotoneOn (fun z => smon P z ε) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rcases le_or_gt ε 0 with h | h
  · simp only [smon_of_nonpos h, le_refl]
  · have hm : qEps P x ε ∈ Set.Icc 0 (P.cinv y) :=
      ⟨(qEps_mem hA x ε).1, (qEps_mem hA x ε).2.trans
        (P.cinv_strictMonoOn.monotoneOn hx hy hxy)⟩
    exact smon_isMaxOn hA h y hm

/-- Nosal and Rocheteau (2011), p. 204 (T8.4, envelope): the slope of the second term of (8.15)
in `ε` is `u(q_ε(z))` at every `ε > 0`. -/
theorem hasDerivAt_smon (hA : AllRoots P) (z : ℝ) {e : ℝ} (he : 0 < e) :
    HasDerivAt (smon P z) (P.u (qEps P z e)) e := by
  have hq : ContinuousAt (fun ε => qEps P z ε) e :=
    (qstarEps_continuousAt hA he).min continuousAt_const
  have hu : ContinuousWithinAt P.u (Set.Ici 0) (qEps P z e) :=
    P.u_continuousOn _ (Set.mem_Ici.mpr (qEps_mem hA z e).1)
  have hcomp : ContinuousAt (fun ε => P.u (qEps P z ε)) e :=
    hu.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hq.tendsto, Eventually.of_forall fun ε => Set.mem_Ici.mpr (qEps_mem hA z ε).1⟩)
  exact hasDerivAt_of_supporting (Ioi_mem_nhds he)
    (fun x _ y hy => smon_supporting hA z (x := x) hy) hcomp

/-- Nosal and Rocheteau (2011), p. 204: `S^b(z, ε)` is nondecreasing in `ε` ("both terms in the
maximization problem (8.15) increase with `ε`"). -/
theorem Sb_monotone (hA : AllRoots P) (ζ z : ℝ) : Monotone (Sb P ζ z) :=
  Monotone.max (fun _ _ h => by linarith [smax_monotone hA h]) (smon_monotone hA z)

/-- Nosal and Rocheteau (2011), p. 203: `S^b(z, ·)` is measurable (it is monotone). -/
theorem Sb_measurable (hA : AllRoots P) (ζ z : ℝ) : Measurable (Sb P ζ z) :=
  (Sb_monotone hA ζ z).measurable

/-- Nosal and Rocheteau (2011), p. 203: bounds `0 ≤ S^b(z, ε) ≤ smax(ε)` for `ε ≥ 0`, `ζ ≥ 0`. -/
theorem Sb_mem (hA : AllRoots P) {ζ z ε : ℝ} (hζ : 0 ≤ ζ) (hε : 0 ≤ ε) :
    0 ≤ Sb P ζ z ε ∧ Sb P ζ z ε ≤ smax P ε :=
  ⟨le_max_of_le_right (smon_nonneg hA hε),
    max_le (by linarith) (smon_le_smax hA z ε)⟩

/-- Nosal and Rocheteau (2011), p. 203: `S^b(·, ε)` is nondecreasing in `z ≥ 0`. -/
theorem Sb_monotoneOn_z (hA : AllRoots P) (ζ ε : ℝ) :
    MonotoneOn (fun z => Sb P ζ z ε) (Set.Ici 0) :=
  fun _ hx _ hy hxy => max_le_max le_rfl (smon_monotoneOn_z hA ε hx hy hxy)

/-- Nosal and Rocheteau (2011), p. 203: `smon(·, ε)` is continuous on `z ≥ 0`. -/
theorem smon_continuousOn_z (hA : AllRoots P) (ε : ℝ) :
    ContinuousOn (fun z => smon P z ε) (Set.Ici 0) := by
  have hq : ContinuousOn (fun z => qEps P z ε) (Set.Ici 0) :=
    fun x hx => continuousWithinAt_const.min (P.cinv_continuousOn x hx)
  have hmap : Set.MapsTo (fun z => qEps P z ε) (Set.Ici 0) (Set.Ici 0) :=
    fun z _ => Set.mem_Ici.mpr (qEps_mem hA z ε).1
  exact (continuousOn_const.mul (P.u_continuousOn.comp hq hmap)).sub
    (P.c_continuousOn.comp hq hmap)

/-- Nosal and Rocheteau (2011), p. 203: `S^b(·, ε)` is continuous on `z ≥ 0`. -/
theorem Sb_continuousOn_z (hA : AllRoots P) (ζ ε : ℝ) :
    ContinuousOn (fun z => Sb P ζ z ε) (Set.Ici 0) :=
  fun x hx => continuousWithinAt_const.max (smon_continuousOn_z hA ε x hx)

/-! ### The offer problem with costly record keeping -/

/-- Nosal and Rocheteau (2011), p. 202: the buyer's payoff `ε u(q) − d − b − ζ I{b > 0}` from an
offer `(q, d, b)` (quantity, money, IOU). -/
noncomputable def offerObj (P : DMPrefs) (ζ ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  ε * P.u p.1 - p.2.1 - p.2.2 - if 0 < p.2.2 then ζ else 0

/-- Nosal and Rocheteau (2011), p. 202: the offer constraints `q ≥ 0`, `0 ≤ d ≤ z`, `b ≥ 0` and
the seller's participation constraint `c(q) ≤ d + b`. -/
def OfferFeasible (P : DMPrefs) (z : ℝ) (p : ℝ × ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ z ∧ 0 ≤ p.2.2 ∧ P.c p.1 ≤ p.2.1 + p.2.2

/-- Nosal and Rocheteau (2011), eq. (8.15), p. 203: every feasible offer gives the buyer at most
`S^b(z, ε)` (for `ε > 0`, `z ≥ 0`). -/
theorem offer_le_Sb (hA : AllRoots P) {ζ z ε : ℝ} (hε : 0 < ε) (hz : 0 ≤ z) {p : ℝ × ℝ × ℝ}
    (hp : OfferFeasible P z p) : offerObj P ζ ε p ≤ Sb P ζ z ε := by
  obtain ⟨hq, hd, hdz, hb, hir⟩ := hp
  unfold offerObj
  by_cases hb0 : 0 < p.2.2
  · simp only [hb0, ↓reduceIte]
    have := le_smax hA hε hq
    exact le_max_of_le_left (by linarith)
  · have hb' : p.2.2 = 0 := le_antisymm (not_lt.mp hb0) hb
    simp only [hb0, ↓reduceIte, sub_zero]
    have hqz : p.1 ≤ P.cinv z := by
      rw [← P.cinv_c hq]
      exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg hq))
        (Set.mem_Ici.mpr hz) (by linarith)
    have := smon_isMaxOn hA hε z ⟨hq, hqz⟩
    simp only [Set.mem_ofPred_eq] at this
    exact le_max_of_le_right (by unfold smon; linarith)

/-- Nosal and Rocheteau (2011), p. 203: the money-only offer `(q_ε(z), c(q_ε(z)), 0)` and the
credit-only offer `(q*_ε, 0, c(q*_ε))` are feasible and give `smon(z, ε)` and `smax(ε) − ζ`;
hence `S^b(z, ε)` is the value of the offer problem (it is attained). -/
theorem exists_offer_eq_Sb (hA : AllRoots P) {ζ z ε : ℝ} (hε : 0 < ε) (hz : 0 ≤ z) :
    OfferFeasible P z (qEps P z ε, P.c (qEps P z ε), 0) ∧
      offerObj P ζ ε (qEps P z ε, P.c (qEps P z ε), 0) = smon P z ε ∧
      OfferFeasible P z (qstarEps P ε, 0, P.c (qstarEps P ε)) ∧
      offerObj P ζ ε (qstarEps P ε, 0, P.c (qstarEps P ε)) = smax P ε - ζ ∧
      ∃ p, OfferFeasible P z p ∧ offerObj P ζ ε p = Sb P ζ z ε := by
  have hm := qEps_mem hA z ε
  have hq := qstarEps_pos (hasRoot_of_allRoots hA hε)
  have hcq := P.c_pos hq
  have hcz : P.c (qEps P z ε) ≤ z := by
    have := P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hm.1) (Set.mem_Ici.mpr
      (P.cinv_nonneg z)) hm.2
    rwa [P.c_cinv hz] at this
  have h1 : OfferFeasible P z (qEps P z ε, P.c (qEps P z ε), 0) :=
    ⟨hm.1, P.c_nonneg hm.1, hcz, le_rfl, by simp⟩
  have h2 : offerObj P ζ ε (qEps P z ε, P.c (qEps P z ε), 0) = smon P z ε := by
    simp [offerObj, smon]
  have h3 : OfferFeasible P z (qstarEps P ε, 0, P.c (qstarEps P ε)) :=
    ⟨hq.le, le_rfl, hz, hcq.le, by simp⟩
  have h4 : offerObj P ζ ε (qstarEps P ε, 0, P.c (qstarEps P ε)) = smax P ε - ζ := by
    simp only [offerObj, hcq, ↓reduceIte, smax]
    ring
  refine ⟨h1, h2, h3, h4, ?_⟩
  rcases le_total (smax P ε - ζ) (smon P z ε) with h | h
  · exact ⟨_, h1, by rw [h2, Sb, max_eq_right h]⟩
  · exact ⟨_, h3, by rw [h4, Sb, max_eq_left h]⟩

/-! ### The threshold `ε̄(z)` -/

variable (P) in
/-- Nosal and Rocheteau (2011), p. 204: `ε̄(z) = c'(c⁻¹(z))/u'(c⁻¹(z))`, the shock with
`ε̄ u'(c⁻¹(z)) = c'(c⁻¹(z))`, i.e. `c(q*_{ε̄}) = z` (the core `epsTilde`). -/
noncomputable def epsBar (z : ℝ) : ℝ := epsTilde P z

/-- Nosal and Rocheteau (2011), p. 204: `ε̄(z) > 0` for `z > 0`. -/
theorem epsBar_pos (hS : P.Smooth) {z : ℝ} (hz : 0 < z) : 0 < epsBar P z :=
  div_pos (hS.deriv_c_pos (P.cinv_pos hz)) (hS.deriv_u_pos (P.cinv_pos hz))

/-- Nosal and Rocheteau (2011), p. 204: for `z > 0`, `q*_ε < c⁻¹(z)` iff `ε < ε̄(z)` (all `ε`). -/
theorem qstarEps_lt_cinv_iff (hA : AllRoots P) (hS : P.Smooth) {z : ℝ} (hz : 0 < z) (ε : ℝ) :
    qstarEps P ε < P.cinv z ↔ ε < epsBar P z := by
  rcases le_or_gt ε 0 with h | h
  · rw [qstarEps_of_nonpos h]
    exact iff_of_true (P.cinv_pos hz) (h.trans_lt (epsBar_pos hS hz))
  · exact qstarEps_lt_iff hS hz (hasRoot_of_allRoots hA h)

/-- Nosal and Rocheteau (2011), p. 204: for `z > 0`, `c⁻¹(z) < q*_ε` iff `ε̄(z) < ε` (all `ε`). -/
theorem cinv_lt_qstarEps_iff (hA : AllRoots P) (hS : P.Smooth) {z : ℝ} (hz : 0 < z) (ε : ℝ) :
    P.cinv z < qstarEps P ε ↔ epsBar P z < ε := by
  rcases le_or_gt ε 0 with h | h
  · rw [qstarEps_of_nonpos h]
    exact iff_of_false (not_lt.mpr (P.cinv_nonneg z))
      (not_lt.mpr (h.trans (epsBar_pos hS hz).le))
  · exact lt_qstarEps_iff hS hz (hasRoot_of_allRoots hA h)

/-- Nosal and Rocheteau (2011), p. 204: `c(q*_{ε̄(z)}) = z`: `q*_{ε̄(z)} = c⁻¹(z)`. -/
theorem qstarEps_epsBar (hA : AllRoots P) (hS : P.Smooth) {z : ℝ} (hz : 0 < z) :
    qstarEps P (epsBar P z) = P.cinv z := by
  rcases lt_trichotomy (qstarEps P (epsBar P z)) (P.cinv z) with h | h | h
  · exact absurd ((qstarEps_lt_cinv_iff hA hS hz _).mp h) (lt_irrefl _)
  · exact h
  · exact absurd ((cinv_lt_qstarEps_iff hA hS hz _).mp h) (lt_irrefl _)

/-- Nosal and Rocheteau (2011), p. 205 ("as `z` increases, `ε̄` increases"): `ε̄` is strictly
increasing on `z > 0`. -/
theorem epsBar_strictMonoOn (hA : AllRoots P) (hS : P.Smooth) :
    StrictMonoOn (epsBar P) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [← qstarEps_lt_cinv_iff hA hS hy, qstarEps_epsBar hA hS hx]
  exact P.cinv_strictMonoOn (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hy.le) hxy

/-- Nosal and Rocheteau (2011), p. 204: `ε̄(c(q*_ε)) = ε` for `ε > 0`. -/
theorem epsBar_c_qstarEps (hA : AllRoots P) (hS : P.Smooth) {ε : ℝ} (hε : 0 < ε) :
    epsBar P (P.c (qstarEps P ε)) = ε := by
  have hR := hasRoot_of_allRoots hA hε
  have hq := qstarEps_pos hR
  have hfoc := (qstarEps_foc hS hR hq).mpr rfl
  rw [epsBar, epsTilde, P.cinv_c hq.le, ← hfoc, mul_div_assoc,
    div_self (hS.deriv_u_pos hq).ne', mul_one]

/-! ### The credit threshold `ε_c(z)`, (8.16) -/

variable (P) in
/-- Nosal and Rocheteau (2011), (8.15)–(8.16), p. 204: the gain from using credit,
`D(z, ε) = [ε u(q*_ε) − c(q*_ε) − ζ] − [ε u(q_ε(z)) − c(q_ε(z))]`. -/
noncomputable def D (ζ z ε : ℝ) : ℝ := smax P ε - ζ - smon P z ε

/-- Nosal and Rocheteau (2011), p. 204: for `ε ≤ ε̄(z)` the two terms of (8.15) differ by `ζ`:
`D(z, ε) = −ζ`. -/
theorem D_of_le (hA : AllRoots P) (hS : P.Smooth) {ζ z ε : ℝ} (hz : 0 < z)
    (hε : ε ≤ epsBar P z) : D P ζ z ε = -ζ := by
  have : qstarEps P ε ≤ P.cinv z :=
    not_lt.mp fun h => absurd ((cinv_lt_qstarEps_iff hA hS hz ε).mp h) (not_lt.mpr hε)
  rw [D, smon_eq_smax_of_le this]
  ring

/-- Nosal and Rocheteau (2011), (8.16), p. 204: for `ε ≥ ε̄(z)`,
`D(z, ε) = ε u(q*_ε) − c(q*_ε) − ζ − [ε u(c⁻¹(z)) − z]`. -/
theorem D_of_ge (hA : AllRoots P) (hS : P.Smooth) {ζ z ε : ℝ} (hz : 0 < z)
    (hε : epsBar P z ≤ ε) : D P ζ z ε = smax P ε - ζ - (ε * P.u (P.cinv z) - z) := by
  have : P.cinv z ≤ qstarEps P ε :=
    not_lt.mp fun h => absurd ((qstarEps_lt_cinv_iff hA hS hz ε).mp h) (not_lt.mpr hε)
  rw [D, smon_eq_of_ge hz.le this]

/-- Nosal and Rocheteau (2011), p. 204 (single crossing): `D(z, ·)` is strictly increasing on
`[ε̄(z), ∞)` (its slope `u(q*_ε) − u(c⁻¹(z))` is positive there). -/
theorem D_strictMonoOn (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hz : 0 < z) :
    StrictMonoOn (D P ζ z) (Set.Ici (epsBar P z)) := by
  intro a (ha : epsBar P z ≤ a) b (hb : epsBar P z ≤ b) hab
  have hε0 := epsBar_pos hS hz
  set m := (a + b) / 2
  have ham : a < m := by simp only [m]; linarith
  have hmb : m < b := by simp only [m]; linarith
  have ha0 : 0 < a := hε0.trans_le ha
  have hm0 : 0 < m := ha0.trans ham
  rw [D_of_ge hA hS hz ha, D_of_ge hA hS hz hb]
  have hD2 := D_of_ge hA hS hz (ha.trans ham.le) (ζ := ζ)
  have s1 := smax_supporting (x := a) hA hm0
  have s2 := smax_supporting (x := m) hA (hm0.trans hmb)
  have hqa : P.cinv z ≤ qstarEps P a :=
    not_lt.mp fun h => absurd ((qstarEps_lt_cinv_iff hA hS hz a).mp h) (not_lt.mpr ha)
  have hqm : P.cinv z < qstarEps P m := (cinv_lt_qstarEps_iff hA hS hz m).mpr (ha.trans_lt ham)
  have u1 := P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.cinv_nonneg z))
    (Set.mem_Ici.mpr (qstarEps_nonneg hA a)) hqa
  have u2 := P.u_strictMonoOn (Set.mem_Ici.mpr (P.cinv_nonneg z))
    (Set.mem_Ici.mpr (qstarEps_nonneg hA m)) hqm
  nlinarith

/-- Nosal and Rocheteau (2011), p. 204: `smax` is continuous on `ε > 0`. -/
theorem smax_continuousOn (hA : AllRoots P) : ContinuousOn (smax P) (Set.Ioi 0) :=
  fun _ he => (hasDerivAt_smax hA he).continuousAt.continuousWithinAt

/-- Nosal and Rocheteau (2011), p. 204: `D(z, ·)` is continuous on `[ε̄(z), ∞)`. -/
theorem D_continuousOn (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hz : 0 < z) :
    ContinuousOn (D P ζ z) (Set.Ici (epsBar P z)) := by
  have hsub : Set.Ici (epsBar P z) ⊆ Set.Ioi 0 := fun _ h =>
    (epsBar_pos hS hz).trans_le h
  refine ContinuousOn.congr (f := fun ε => smax P ε - ζ - (ε * P.u (P.cinv z) - z)) ?_
    (fun ε hε => D_of_ge hA hS hz hε)
  exact (((smax_continuousOn hA).mono hsub).sub continuousOn_const).sub
    ((continuousOn_id.mul continuousOn_const).sub continuousOn_const)

/-- Nosal and Rocheteau (2011), p. 204: "for `ε > ε̄` sufficiently large" the gain from credit is
positive: there is `E > ε̄(z)` with `D(z, E) > 0`. -/
theorem exists_D_pos (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hz : 0 < z) :
    ∃ E, epsBar P z < E ∧ 0 < D P ζ z E := by
  set qz := P.cinv z
  have hqz := P.cinv_nonneg z
  have hΔ : 0 < P.u (qz + 1) - P.u qz := sub_pos.mpr
    (P.u_strictMonoOn (Set.mem_Ici.mpr hqz) (Set.mem_Ici.mpr (by linarith)) (by linarith))
  set E := max (epsBar P z) ((P.c (qz + 1) + |ζ|) / (P.u (qz + 1) - P.u qz)) + 1
  have hE1 : epsBar P z < E := by
    have := le_max_left (epsBar P z) ((P.c (qz + 1) + |ζ|) / (P.u (qz + 1) - P.u qz))
    simp only [E]; linarith
  have hE2 : (P.c (qz + 1) + |ζ|) / (P.u (qz + 1) - P.u qz) < E := by
    have := le_max_right (epsBar P z) ((P.c (qz + 1) + |ζ|) / (P.u (qz + 1) - P.u qz))
    simp only [E]; linarith
  have hE0 : 0 < E := (epsBar_pos hS hz).trans hE1
  refine ⟨E, hE1, ?_⟩
  rw [D_of_ge hA hS hz hE1.le]
  have h1 := le_smax hA hE0 (by linarith : (0 : ℝ) ≤ qz + 1)
  have h2 : P.c (qz + 1) + |ζ| < E * (P.u (qz + 1) - P.u qz) := by rwa [div_lt_iff₀ hΔ] at hE2
  have h3 := le_abs_self ζ
  nlinarith

/-- Nosal and Rocheteau (2011), (8.16), p. 204 (T8.5, intermediate value theorem): for `z > 0` and
`ζ > 0` there is `ε_c > ε̄(z)` with `D(z, ε_c) = 0`. -/
theorem exists_root (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ) (hz : 0 < z) :
    ∃ e, epsBar P z < e ∧ D P ζ z e = 0 := by
  obtain ⟨E, hE, hpos⟩ := exists_D_pos (ζ := ζ) hA hS hz
  have hcont := (D_continuousOn (ζ := ζ) hA hS hz).mono
    (Set.Icc_subset_Ici_self : Set.Icc (epsBar P z) E ⊆ _)
  have hivt := intermediate_value_Icc hE.le hcont
  rw [D_of_le hA hS hz le_rfl] at hivt
  obtain ⟨e, ⟨he1, -⟩, he⟩ := hivt ⟨by linarith, hpos.le⟩
  refine ⟨e, lt_of_le_of_ne he1 fun h => ?_, he⟩
  rw [← h, D_of_le hA hS hz le_rfl] at he
  linarith

open Classical in
variable (P) in
/-- Nosal and Rocheteau (2011), (8.16), p. 204: the credit threshold `ε_c(z)`, the root of
`D(z, ·)` above `ε̄(z)` (junk value `0` when there is none). -/
noncomputable def epsC (ζ z : ℝ) : ℝ :=
  if h : ∃ e, epsBar P z < e ∧ D P ζ z e = 0 then h.choose else 0

/-- Nosal and Rocheteau (2011), (8.16), p. 204: `ε̄(z) < ε_c(z)` and `D(z, ε_c(z)) = 0`. -/
theorem epsC_spec (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ) (hz : 0 < z) :
    epsBar P z < epsC P ζ z ∧ D P ζ z (epsC P ζ z) = 0 := by
  have h := exists_root hA hS hζ hz
  simp only [epsC, h, ↓reduceDIte]
  exact h.choose_spec

/-- Nosal and Rocheteau (2011), p. 204: the buyer prefers money (`D < 0`) iff `ε < ε_c(z)`. -/
theorem D_neg_iff (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ) (hz : 0 < z)
    (ε : ℝ) : D P ζ z ε < 0 ↔ ε < epsC P ζ z := by
  obtain ⟨hlt, h0⟩ := epsC_spec hA hS hζ hz
  rcases le_or_gt ε (epsBar P z) with hε | hε
  · rw [D_of_le hA hS hz hε]
    exact iff_of_true (by linarith) (hε.trans_lt hlt)
  · rw [← h0]
    exact (D_strictMonoOn hA hS hz).lt_iff_lt (Set.mem_Ici.mpr hε.le) (Set.mem_Ici.mpr hlt.le)

/-- Nosal and Rocheteau (2011), p. 204: the buyer uses credit (`D > 0`) iff `ε > ε_c(z)`. -/
theorem D_pos_iff (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ) (hz : 0 < z)
    (ε : ℝ) : 0 < D P ζ z ε ↔ epsC P ζ z < ε := by
  obtain ⟨hlt, h0⟩ := epsC_spec hA hS hζ hz
  rcases le_or_gt ε (epsBar P z) with hε | hε
  · rw [D_of_le hA hS hz hε]
    exact iff_of_false (by linarith) (not_lt.mpr (hε.trans hlt.le))
  · rw [← h0]
    exact (D_strictMonoOn hA hS hz).lt_iff_lt (Set.mem_Ici.mpr hlt.le) (Set.mem_Ici.mpr hε.le)

/-- Nosal and Rocheteau (2011), (8.16), p. 204 (T8.5): `ε_c(z)` is the unique root of `D(z, ·)`
(on all of `ℝ`), and it lies above `ε̄(z)`. -/
theorem existsUnique_epsC (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ)
    (hz : 0 < z) : ∃! e, D P ζ z e = 0 := by
  refine ⟨epsC P ζ z, (epsC_spec hA hS hζ hz).2, fun e he => ?_⟩
  rcases lt_trichotomy e (epsC P ζ z) with h | h | h
  · have := (D_neg_iff hA hS hζ hz e).mpr h; linarith
  · exact h
  · have := (D_pos_iff hA hS hζ hz e).mpr h; linarith

/-- Nosal and Rocheteau (2011), eq. (8.16), p. 204, as printed:
`ε_c u(q*_{ε_c}) − c(q*_{ε_c}) − ζ = ε_c u(c⁻¹(z)) − z`. -/
theorem eq_816 (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ) (hz : 0 < z) :
    epsC P ζ z * P.u (qstarEps P (epsC P ζ z)) - P.c (qstarEps P (epsC P ζ z)) - ζ =
      epsC P ζ z * P.u (P.cinv z) - z := by
  obtain ⟨hlt, h0⟩ := epsC_spec hA hS hζ hz
  rw [D_of_ge hA hS hz hlt.le, smax] at h0
  linarith

/-- Nosal and Rocheteau (2011), p. 204: with money, `S^b(z, ε) = smon(z, ε)` for
`ε ≤ ε_c(z)`. -/
theorem Sb_of_le_epsC (hA : AllRoots P) (hS : P.Smooth) {ζ z ε : ℝ} (hζ : 0 < ζ) (hz : 0 < z)
    (hε : ε ≤ epsC P ζ z) : Sb P ζ z ε = smon P z ε := by
  have : D P ζ z ε ≤ 0 := not_lt.mp fun h => absurd ((D_pos_iff hA hS hζ hz ε).mp h)
    (not_lt.mpr hε)
  rw [Sb, max_eq_right (by unfold D at this; linarith)]

/-- Nosal and Rocheteau (2011), p. 204: with credit, `S^b(z, ε) = smax(ε) − ζ` for
`ε > ε_c(z)`. -/
theorem Sb_of_epsC_lt (hA : AllRoots P) (hS : P.Smooth) {ζ z ε : ℝ} (hζ : 0 < ζ) (hz : 0 < z)
    (hε : epsC P ζ z < ε) : Sb P ζ z ε = smax P ε - ζ := by
  have := (D_pos_iff hA hS hζ hz ε).mpr hε
  rw [Sb, max_eq_left (by unfold D at this; linarith)]

/-- Nosal and Rocheteau (2011), p. 204 (gap: the degenerate case the book does not mention): if
`ε_c(z) ≥ ε_max`, no trade in `[0, ε_max]` uses credit, `S^b(z, ε) = smon(z, ε)`. -/
theorem money_only_of_le (hA : AllRoots P) (hS : P.Smooth) {ζ z εmax : ℝ} (hζ : 0 < ζ)
    (hz : 0 < z) (hle : εmax ≤ epsC P ζ z) {ε : ℝ} (hε : ε ≤ εmax) :
    Sb P ζ z ε = smon P z ε :=
  Sb_of_le_epsC hA hS hζ hz (hε.trans hle)

/-! ### Continuity and the derivative of `ε_c(z)` -/

/-- Nosal and Rocheteau (2011), p. 204: `D(·, ε)` is continuous at every `z > 0`. -/
theorem D_continuousAt_z (hA : AllRoots P) {ζ z : ℝ} (hz : 0 < z) (ε : ℝ) :
    ContinuousAt (fun y => D P ζ y ε) z := by
  have := (smon_continuousOn_z hA ε).continuousAt (Ici_mem_nhds hz)
  exact continuousAt_const.sub this

/-- Nosal and Rocheteau (2011), p. 205: `ε_c` is continuous at every `z > 0`. -/
theorem epsC_continuousAt (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ)
    (hz : 0 < z) : ContinuousAt (epsC P ζ) z := by
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    have h0 : D P ζ z a < 0 := (D_neg_iff hA hS hζ hz a).mpr ha
    filter_upwards [Ioi_mem_nhds hz,
      (D_continuousAt_z (ζ := ζ) hA hz a).eventually (gt_mem_nhds h0)] with y hy hD
    exact (D_neg_iff hA hS hζ hy a).mp hD
  · intro b hb
    have h0 : 0 < D P ζ z b := (D_pos_iff hA hS hζ hz b).mpr hb
    filter_upwards [Ioi_mem_nhds hz,
      (D_continuousAt_z (ζ := ζ) hA hz b).eventually (lt_mem_nhds h0)] with y hy hD
    exact (D_pos_iff hA hS hζ hy b).mp hD

variable (P) in
/-- Nosal and Rocheteau (2011), p. 204: `(u∘c⁻¹)'(z) = u'(c⁻¹(z))/c'(c⁻¹(z))`. -/
noncomputable def gder (z : ℝ) : ℝ := deriv P.u (P.cinv z) / deriv P.c (P.cinv z)

/-- Nosal and Rocheteau (2011), p. 204: at `ε_c(z)`, the numerator
`ε_c u'(c⁻¹z)/c'(c⁻¹z) − 1` and the denominator `u(q*_{ε_c}) − u(c⁻¹z)` of `dε_c/dz` are positive
("since `q*_{ε_c} > c⁻¹(z)`"). -/
theorem epsC_num_den_pos (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ)
    (hz : 0 < z) :
    0 < epsC P ζ z * gder P z - 1 ∧
      0 < P.u (qstarEps P (epsC P ζ z)) - P.u (P.cinv z) := by
  have hlt := (epsC_spec hA hS hζ hz).1
  have hq := P.cinv_pos hz
  have hu := hS.deriv_u_pos hq
  have hc := hS.deriv_c_pos hq
  refine ⟨?_, sub_pos.mpr (P.u_strictMonoOn (Set.mem_Ici.mpr hq.le)
    (Set.mem_Ici.mpr (qstarEps_nonneg hA _)) ((cinv_lt_qstarEps_iff hA hS hz _).mpr hlt))⟩
  have h1 : deriv P.c (P.cinv z) < epsC P ζ z * deriv P.u (P.cinv z) := by
    rw [epsBar, epsTilde, div_lt_iff₀ hu] at hlt
    exact hlt
  rw [gder, sub_pos, ← mul_div_assoc, one_lt_div hc]
  exact h1

/-- Nosal and Rocheteau (2011), p. 204 (T8.6): `ε_c` is differentiable at every `z > 0` with
`dε_c/dz = [ε_c u'(c⁻¹z)/c'(c⁻¹z) − 1]/[u(q*_{ε_c}) − u(c⁻¹z)]` (implicit differentiation of
(8.16)). -/
theorem hasDerivAt_epsC (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ) (hz : 0 < z) :
    HasDerivAt (epsC P ζ)
      ((epsC P ζ z * gder P z - 1) / (P.u (qstarEps P (epsC P ζ z)) - P.u (P.cinv z))) z := by
  set g : ℝ → ℝ := fun y => P.u (P.cinv y) with hg_def
  obtain ⟨hNpos, hKpos⟩ := epsC_num_den_pos hA hS hζ hz
  have he0 : 0 < (epsC P ζ z) := (epsBar_pos hS hz).trans (epsC_spec hA hS hζ hz).1
  -- the identity (8.16) along the curve
  have hid : ∀ y, 0 < y → smax P (epsC P ζ y) - ζ - (epsC P ζ y * g y - y) = 0 := by
    intro y hy
    have := (epsC_spec hA hS hζ hy).2
    rwa [D_of_ge hA hS hy (epsC_spec hA hS hζ hy).1.le] at this
  have hez : ∀ y, 0 < y → 0 < epsC P ζ y := fun y hy =>
    (epsBar_pos hS hy).trans (epsC_spec hA hS hζ hy).1
  -- the slope of smax between ε_c(z) and ε_c(y), with the value u(q*_{ε_c(z)}) if they coincide
  set sf : ℝ → ℝ := fun y => if epsC P ζ y = (epsC P ζ z) then P.u (qstarEps P (epsC P ζ z))
    else slope (smax P) (epsC P ζ z) (epsC P ζ y) with hsf_def
  have hsfb : ∀ y, 0 < y →
      |sf y - P.u (qstarEps P (epsC P ζ z))| ≤
        |P.u (qstarEps P (epsC P ζ y)) - P.u (qstarEps P (epsC P ζ z))| := by
    intro y hy
    by_cases h : epsC P ζ y = (epsC P ζ z)
    · simp only [hsf_def, h, ↓reduceIte, sub_self, abs_zero, le_refl]
    · simp only [hsf_def, h, ↓reduceIte]
      exact abs_slope_sub_le (U := Set.Ioi 0) (F := smax P)
        (a := fun ε => P.u (qstarEps P ε)) (fun x hx y hy => smax_supporting hA hy) he0
        (hez y hy) h
  have hcomp : ContinuousAt (fun y => P.u (qstarEps P (epsC P ζ y))) z := by
    have hu : ContinuousAt P.u (qstarEps P (epsC P ζ z)) :=
      P.u_continuousOn.continuousAt (Ici_mem_nhds (qstarEps_pos (hasRoot_of_allRoots hA he0)))
    exact ContinuousAt.comp (g := P.u) (f := fun y => qstarEps P (epsC P ζ y)) hu
      (ContinuousAt.comp (g := qstarEps P) (f := epsC P ζ) (qstarEps_continuousAt hA he0)
        (epsC_continuousAt hA hS hζ hz))
  have hsf : Tendsto sf (𝓝[≠] z) (𝓝 (P.u (qstarEps P (epsC P ζ z)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun y => |P.u (qstarEps P (epsC P ζ y)) - P.u (qstarEps P (epsC P ζ z))|)
        (𝓝[≠] z) (𝓝 0) := by
      have := ((hcomp.tendsto.sub_const (P.u (qstarEps P (epsC P ζ z)))).abs).mono_left
        (nhdsWithin_le_nhds (s := {z}ᶜ))
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hz)] with y hy
    exact hsfb y hy
  have hgd : HasDerivAt g (gder P z) z := hS.hasDerivAt_u_cinv hz
  have hgc : Tendsto g (𝓝[≠] z) (𝓝 (g z)) :=
    hgd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun y => sf y - g y) (𝓝[≠] z)
      (𝓝 (P.u (qstarEps P (epsC P ζ z)) - P.u (P.cinv z))) := hsf.sub hgc
  have hnum : Tendsto (fun y => epsC P ζ z * slope g z y - 1) (𝓝[≠] z)
      (𝓝 (epsC P ζ z * gder P z - 1)) :=
    ((hgd.tendsto_slope).const_mul (epsC P ζ z)).sub_const 1
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hnum.div hden hKpos.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hz),
    hden.eventually (lt_mem_nhds hKpos)] with y (hne : y ≠ z) (hy : 0 < y) hpos
  have hyz : y - z ≠ 0 := sub_ne_zero.mpr hne
  -- (ε_c(y) − ε_c(z))(sf y − g y) = ε_c(z) (g y − g z) − (y − z)
  have key : (epsC P ζ y - epsC P ζ z) * (sf y - g y) =
      epsC P ζ z * (g y - g z) - (y - z) := by
    have i1 := hid y hy
    have i2 := hid z hz
    by_cases h : epsC P ζ y = (epsC P ζ z)
    · rw [h] at i1
      rw [h, sub_self, zero_mul]
      linarith
    · have hs : sf y * (epsC P ζ y - epsC P ζ z) =
          smax P (epsC P ζ y) - smax P (epsC P ζ z) := by
        simp only [hsf_def, h, ↓reduceIte, slope_def_field]
        field_simp [sub_ne_zero.mpr h]
      linear_combination hs + i1 - i2
  have hp : sf y - g y ≠ 0 := hpos.ne'
  simp only [Pi.div_apply, slope_def_field]
  rw [div_eq_div_iff hp hyz, key]
  field_simp

/-- Nosal and Rocheteau (2011), p. 204: `dε_c/dz > 0` at every `z > 0`. -/
theorem deriv_epsC_pos (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ) (hz : 0 < z) :
    0 < deriv (epsC P ζ) z := by
  rw [(hasDerivAt_epsC hA hS hζ hz).deriv]
  obtain ⟨h1, h2⟩ := epsC_num_den_pos hA hS hζ hz
  exact div_pos h1 h2

/-- Nosal and Rocheteau (2011), p. 205 ("money and credit are substitutes"): `ε_c` is strictly
increasing on `z > 0`. -/
theorem epsC_strictMonoOn (hA : AllRoots P) (hS : P.Smooth) {ζ : ℝ} (hζ : 0 < ζ) :
    StrictMonoOn (epsC P ζ) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun z hz => (epsC_continuousAt hA hS hζ hz).continuousWithinAt) (fun z hz => ?_)
  rw [interior_Ioi] at hz
  exact deriv_epsC_pos hA hS hζ hz

/-- Nosal and Rocheteau (2011), p. 206: the expected fraction of credit trades `F(ε > ε_c(z))`
falls as real balances rise ("money and credit are substitutes"). -/
theorem credit_share_antitoneOn (hA : AllRoots P) (hS : P.Smooth) {ζ : ℝ} (hζ : 0 < ζ)
    (μ : Measure ℝ) {z₁ z₂ : ℝ} (h₁ : 0 < z₁) (h₁₂ : z₁ ≤ z₂) :
    μ (Set.Ioi (epsC P ζ z₂)) ≤ μ (Set.Ioi (epsC P ζ z₁)) :=
  measure_mono (Set.Ioi_subset_Ioi ((epsC_strictMonoOn hA hS hζ).monotoneOn h₁
    (h₁.trans_le h₁₂) h₁₂))

/-! ### The buyer's portfolio problem, (8.17)–(8.18) -/

variable (μ : Measure ℝ) (εmax : ℝ)

/-- Nosal and Rocheteau (2011), p. 202: the distribution `F` of the match-specific shock, a
probability measure `μ` concentrated on `[0, ε_max]`, `ε_max > 0`. -/
structure ShockOn where
  isProb : IsProbabilityMeasure μ
  supp : ∀ᵐ ε ∂μ, ε ∈ Set.Icc 0 εmax
  emax_pos : 0 < εmax

variable {μ εmax}

/-- Nosal and Rocheteau (2011), p. 202: a point mass at `a ∈ [0, ε_max]` is a shock
distribution on `[0, ε_max]`. -/
theorem shockOn_dirac {a : ℝ} (ha : a ∈ Set.Icc 0 εmax) (he : 0 < εmax) :
    ShockOn (Measure.dirac a) εmax where
  isProb := inferInstance
  supp := (ae_dirac_iff measurableSet_Icc).mpr ha
  emax_pos := he

variable (P) in
/-- Nosal and Rocheteau (2011), eq. (8.17), p. 205: the expected DM surplus
`∫₀^{ε_max} S^b(z, ε) dF(ε)`. -/
noncomputable def ES (ζ : ℝ) (μ : Measure ℝ) (z : ℝ) : ℝ := ∫ ε, Sb P ζ z ε ∂μ

/-- Nosal and Rocheteau (2011), p. 206: `c(q*_{ε_max})`, the real balances that buy the efficient
quantity in every match. -/
noncomputable def zmax (P : DMPrefs) (εmax : ℝ) : ℝ := P.c (qstarEps P εmax)

/-- Nosal and Rocheteau (2011), p. 205: `S^b(z, ·)` is integrable, bounded by `smax(ε_max)`. -/
theorem Sb_integrable (F : ShockOn μ εmax) (hA : AllRoots P) {ζ : ℝ} (hζ : 0 ≤ ζ) (z : ℝ) :
    Integrable (Sb P ζ z) μ := by
  have := F.isProb
  refine Integrable.of_bound (Sb_measurable hA ζ z).aestronglyMeasurable (smax P εmax) ?_
  filter_upwards [F.supp] with ε hε
  have h := Sb_mem (z := z) hA hζ hε.1
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2.trans (smax_monotone hA hε.2)

/-- Nosal and Rocheteau (2011), p. 206 ("the objective function in (8.18) is continuous"): the
expected surplus is continuous on `z ≥ 0` (dominated convergence). -/
theorem ES_continuousOn (F : ShockOn μ εmax) (hA : AllRoots P) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    ContinuousOn (ES P ζ μ) (Set.Ici 0) := by
  have := F.isProb
  refine continuousOn_of_dominated (bound := fun _ => smax P εmax)
    (fun z _ => (Sb_measurable hA ζ z).aestronglyMeasurable) (fun z _ => ?_)
    (integrable_const _) (Eventually.of_forall fun ε => Sb_continuousOn_z hA ζ ε)
  filter_upwards [F.supp] with ε hε
  have h := Sb_mem (z := z) hA hζ hε.1
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2.trans (smax_monotone hA hε.2)

/-- Nosal and Rocheteau (2011), p. 206: the expected surplus is nondecreasing in `z ≥ 0`. -/
theorem ES_monotoneOn (F : ShockOn μ εmax) (hA : AllRoots P) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    MonotoneOn (ES P ζ μ) (Set.Ici 0) := fun _ hx _ hy hxy =>
  integral_mono (Sb_integrable F hA hζ _) (Sb_integrable F hA hζ _)
    (fun ε => Sb_monotoneOn_z hA ζ ε hx hy hxy)

/-- Nosal and Rocheteau (2011), p. 206: for `ε ≤ ε_max` and `z ≥ c(q*_{ε_max})` the buyer is
satiated: `S^b(z, ε) = smax(ε)`. -/
theorem Sb_of_zmax_le (hA : AllRoots P) {ζ z ε : ℝ} (hζ : 0 ≤ ζ) (hε : ε ≤ εmax)
    (hz : zmax P εmax ≤ z) : Sb P ζ z ε = smax P ε := by
  have h0 : 0 ≤ zmax P εmax := P.c_nonneg (qstarEps_nonneg hA εmax)
  have hq : qstarEps P ε ≤ P.cinv z := by
    have := P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr (h0.trans hz)) hz
    rw [zmax, P.cinv_c (qstarEps_nonneg hA εmax)] at this
    exact (qstarEps_monotone hA hε).trans this
  rw [Sb, smon_eq_smax_of_le hq, max_eq_right (by linarith)]

/-- Nosal and Rocheteau (2011), p. 206: "if `z > c(q*_{ε_max})`, the surplus is maximum in all
matches and independent of `z`". -/
theorem ES_of_zmax_le (F : ShockOn μ εmax) (hA : AllRoots P) {ζ z : ℝ} (hζ : 0 ≤ ζ)
    (hz : zmax P εmax ≤ z) : ES P ζ μ z = ES P ζ μ (zmax P εmax) := by
  refine integral_congr_ae ?_
  filter_upwards [F.supp] with ε hε
  rw [Sb_of_zmax_le hA hζ hε.2 hz, Sb_of_zmax_le hA hζ hε.2 le_rfl]

/-- Nosal and Rocheteau (2011), eqs. (8.17)–(8.18), p. 206: with `V^b(z) = σ ∫ S^b(z, ε) dF + z +
W^b(0, 0)`, the CM choice maximising `−γ z + β V^b(z)` is the solution of (8.18),
`max_{z ≥ 0} {−i z + σ ∫ S^b(z, ε) dF}`, `i = (γ − β)/β`. -/
theorem cm_isMaxOn_iff_818 {ζ β γ σ W0 z : ℝ} (hβ : 0 < β) :
    IsMaxOn (fun z => -γ * z + β * (σ * ES P ζ μ z + z + W0)) (Set.Ici 0) z ↔
      IsMaxOn (MoneyInEquilibrium.MoneyDemand.demandObj (ES P ζ μ) σ ((γ - β) / β))
        (Set.Ici 0) z := by
  have key : ∀ y, -γ * y + β * (σ * ES P ζ μ y + y + W0) =
      β * MoneyInEquilibrium.MoneyDemand.demandObj (ES P ζ μ) σ ((γ - β) / β) y + β * W0 := by
    intro y
    rw [MoneyInEquilibrium.MoneyDemand.demandObj]
    field_simp
    ring
  constructor
  · intro h y hy
    have := h hy
    simp only [Set.mem_ofPred_eq, key] at this ⊢
    nlinarith
  · intro h y hy
    have := h hy
    simp only [Set.mem_ofPred_eq, key] at this ⊢
    nlinarith

open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), p. 206 (T8.7): for `i > 0` every solution of (8.18) lies in
`[0, c(q*_{ε_max})]`. -/
theorem le_zmax_of_isMaxOn (F : ShockOn μ εmax) (hA : AllRoots P) {ζ σ i z : ℝ} (hζ : 0 ≤ ζ)
    (hi : 0 < i) (hz : IsMaxOn (demandObj (ES P ζ μ) σ i) (Set.Ici 0) z) :
    z ≤ zmax P εmax := by
  by_contra hlt
  push Not at hlt
  have h0 : 0 ≤ zmax P εmax := P.c_nonneg (qstarEps_nonneg hA εmax)
  have := hz (Set.mem_Ici.mpr h0)
  simp only [Set.mem_ofPred_eq, demandObj, ES_of_zmax_le F hA hζ hlt.le] at this
  nlinarith

open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), p. 206 (T8.7): for `i > 0` problem (8.18) has a solution, in
`[0, c(q*_{ε_max})]` (a continuous function on a compact set). -/
theorem exists_isMaxOn_818 (F : ShockOn μ εmax) (hA : AllRoots P) {ζ σ i : ℝ} (hζ : 0 ≤ ζ)
    (hi : 0 < i) :
    ∃ z ∈ Set.Icc 0 (zmax P εmax), IsMaxOn (demandObj (ES P ζ μ) σ i) (Set.Ici 0) z := by
  have h0 : 0 ≤ zmax P εmax := P.c_nonneg (qstarEps_nonneg hA εmax)
  have hc : ContinuousOn (demandObj (ES P ζ μ) σ i) (Set.Icc 0 (zmax P εmax)) :=
    ((continuousOn_const.mul continuousOn_id).add
      (continuousOn_const.mul (ES_continuousOn F hA hζ))).mono Set.Icc_subset_Ici_self
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr h0⟩ hc
  refine ⟨z, hz, fun y (hy : 0 ≤ y) => ?_⟩
  rcases le_or_gt y (zmax P εmax) with hyz | hyz
  · exact hmax ⟨hy, hyz⟩
  · have h1 := hmax (Set.right_mem_Icc.mpr h0)
    simp only [Set.mem_ofPred_eq, demandObj, ES_of_zmax_le F hA hζ hyz.le] at h1 ⊢
    nlinarith

open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), eqs. (8.20)–(8.21), p. 207 (T8.8): monotone comparative statics
(the core lemma `MoneyInEquilibrium.MoneyDemand.le_of_isMaxOn_of_lt`, valid for any surplus):
if `z` solves (8.18) at `i` and `z'` at `i' > i`, then `z' ≤ z`. -/
theorem le_of_lt_818 {ζ σ i i' z z' : ℝ} (hii : i < i')
    (hz : IsMaxOn (demandObj (ES P ζ μ) σ i) (Set.Ici 0) z)
    (hz' : IsMaxOn (demandObj (ES P ζ μ) σ i') (Set.Ici 0) z') (h0 : 0 ≤ z) (h0' : 0 ≤ z') :
    z' ≤ z :=
  le_of_isMaxOn_of_lt hii hz hz' h0 h0'

open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), p. 207 (T8.8, strictness, for any surplus `S`): if `z` solves the
problem at `i`, `z'` at `i' > i`, `z' > 0` and `S` is differentiable at `z'`, then `z' < z`
(both first-order conditions cannot hold at the same `z`). -/
theorem lt_of_isMaxOn_of_lt {S : ℝ → ℝ} {σ i i' z z' s : ℝ} (hii : i < i')
    (hz : IsMaxOn (demandObj S σ i) (Set.Ici 0) z) (hz' : IsMaxOn (demandObj S σ i') (Set.Ici 0) z')
    (h0 : 0 ≤ z) (h0' : 0 < z') (hd : HasDerivAt S s z') : z' < z := by
  refine lt_of_le_of_ne (le_of_isMaxOn_of_lt hii hz hz' h0 h0'.le) fun heq => ?_
  have hD : ∀ j, HasDerivAt (demandObj S σ j) (-j + σ * s) z' := fun j => by
    have := ((hasDerivAt_id z').const_mul (-j)).add (hd.const_mul σ)
    rw [mul_one] at this
    exact this
  have e1 := (hz'.isLocalMax (Ici_mem_nhds h0')).hasDerivAt_eq_zero (hD i')
  rw [← heq] at hz
  have e2 := (hz.isLocalMax (Ici_mem_nhds h0')).hasDerivAt_eq_zero (hD i)
  linarith

/-! ### The first-order condition (8.19) -/

variable (P) in
/-- Nosal and Rocheteau (2011), eq. (8.19), p. 206: the integrand of the first-order condition,
`ε u'(c⁻¹z)/c'(c⁻¹z) − 1` on `ε̄(z) < ε < ε_c(z)` and `0` elsewhere. -/
noncomputable def fprime (ζ z ε : ℝ) : ℝ :=
  Set.indicator (Set.Ioo (epsBar P z) (epsC P ζ z)) (fun ε => ε * gder P z - 1) ε

/-- Nosal and Rocheteau (2011), p. 206: `u∘c⁻¹(z) − u∘c⁻¹(y) ≤ (u∘c⁻¹(a)/a)(z − y)` for
`0 < a ≤ y ≤ z` (concavity of `u∘c⁻¹`). -/
theorem g_sub_le {a y z : ℝ} (ha : 0 < a) (hay : a ≤ y) (hyz : y ≤ z) :
    P.u (P.cinv z) - P.u (P.cinv y) ≤ P.u (P.cinv a) / a * (z - y) := by
  set g : ℝ → ℝ := fun x => P.u (P.cinv x)
  have hg0 : g 0 = 0 := by simp [g, P.cinv_zero, P.u_zero]
  rcases hyz.lt_or_eq with hlt | heq
  · have hy : 0 < y := ha.trans_le hay
    have h1 := P.u_cinv_strictConcaveOn.concaveOn.slope_anti_adjacent
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (hy.trans hlt).le) hy hlt
    have h2 : g y / y ≤ g a / a := by
      rcases hay.lt_or_eq with h | h
      · exact (strictConcave_div_lt_div P.u_cinv_strictConcaveOn hg0 ha h).le
      · rw [h]
    change (g z - g y) / (z - y) ≤ (g y - g 0) / (y - 0) at h1
    rw [hg0, sub_zero, sub_zero] at h1
    have := (div_le_iff₀ (sub_pos.mpr hlt)).mp (h1.trans h2)
    change g z - g y ≤ g a / a * (z - y)
    linarith
  · rw [heq]; simp

/-- Nosal and Rocheteau (2011), p. 206: `smon(·, ε)` is Lipschitz on `[a, ∞)`, `a > 0`, with
constant `ε u∘c⁻¹(a)/a` (for `ε ≥ 0`): `0 ≤ smon(z, ε) − smon(y, ε) ≤ ε (u∘c⁻¹(a)/a)(z − y)`. -/
theorem smon_sub_le (hA : AllRoots P) {a y z ε : ℝ} (ha : 0 < a) (hay : a ≤ y) (hyz : y ≤ z)
    (hε : 0 ≤ ε) :
    0 ≤ smon P z ε - smon P y ε ∧
      smon P z ε - smon P y ε ≤ ε * (P.u (P.cinv a) / a) * (z - y) := by
  have hy : 0 ≤ y := ha.le.trans hay
  have hmono := smon_monotoneOn_z (P := P) hA ε (Set.mem_Ici.mpr hy)
    (Set.mem_Ici.mpr (hy.trans hyz)) hyz
  refine ⟨sub_nonneg.mpr hmono, ?_⟩
  rcases hε.lt_or_eq with hε | hε
  swap
  · rw [← hε, smon_of_nonpos le_rfl, smon_of_nonpos le_rfl]; simp
  have hcy := P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hy)
    (Set.mem_Ici.mpr (hy.trans hyz)) hyz
  have hm : qEps P y ε ≤ qEps P z ε := min_le_min le_rfl hcy
  have hc := P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (qEps_mem hA y ε).1)
    (Set.mem_Ici.mpr (qEps_mem hA z ε).1) hm
  have hu : P.u (qEps P z ε) - P.u (qEps P y ε) ≤ P.u (P.cinv z) - P.u (P.cinv y) := by
    rcases le_total (qstarEps P ε) (P.cinv y) with h | h
    · have h' : qstarEps P ε ≤ P.cinv z := h.trans hcy
      rw [qEps, qEps, min_eq_left h, min_eq_left h', sub_self]
      exact sub_nonneg.mpr (P.u_cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hy)
        (Set.mem_Ici.mpr (hy.trans hyz)) hyz)
    · rw [show qEps P y ε = P.cinv y from min_eq_right h]
      have := P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (qEps_mem hA z ε).1)
        (Set.mem_Ici.mpr (P.cinv_nonneg z)) (qEps_mem hA z ε).2
      exact sub_le_sub_right this _
  have hg := g_sub_le (P := P) ha hay hyz
  unfold smon
  nlinarith

/-- Nosal and Rocheteau (2011), p. 206: `D(z, ε̄(z)) = −ζ < 0`, so near `z` the buyer with shock
`ε̄(z)` pays with money. -/
theorem eventually_D_neg_epsBar (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ)
    (hz : 0 < z) : ∀ᶠ y in 𝓝 z, D P ζ y (epsBar P z) < 0 := by
  have h0 : D P ζ z (epsBar P z) < 0 := by rw [D_of_le hA hS hz le_rfl]; linarith
  exact (D_continuousAt_z (ζ := ζ) hA hz _).eventually (gt_mem_nhds h0)

/-- Nosal and Rocheteau (2011), eq. (8.19), p. 206: for every `ε ≠ ε_c(z)`, `S^b(·, ε)` is
differentiable at `z > 0`, with derivative `ε u'(c⁻¹z)/c'(c⁻¹z) − 1` if `ε̄(z) < ε < ε_c(z)` and
`0` otherwise (no kink at `ε̄(z)`, where `ε̄ u'/c' = 1`). -/
theorem hasDerivAt_Sb_z (hA : AllRoots P) (hS : P.Smooth) {ζ z ε : ℝ} (hζ : 0 < ζ) (hz : 0 < z)
    (hε : ε ≠ epsC P ζ z) : HasDerivAt (fun y => Sb P ζ y ε) (fprime P ζ z ε) z := by
  have hlt := (epsC_spec hA hS hζ hz).1
  have hcz : ContinuousAt P.cinv z := P.cinv_continuousAt hz
  rcases lt_trichotomy ε (epsBar P z) with h | h | h
  · -- money, satiated: locally constant
    have hq := (qstarEps_lt_cinv_iff hA hS hz ε).mpr h
    have hf : fprime P ζ z ε = 0 :=
      Set.indicator_of_notMem (fun hm => absurd hm.1 (not_lt.mpr h.le)) _
    rw [hf]
    refine (hasDerivAt_const z (smax P ε)).congr_of_eventuallyEq ?_
    filter_upwards [hcz.eventually (lt_mem_nhds hq)] with y hy
    rw [Sb, smon_eq_smax_of_le hy.le, max_eq_right (by linarith)]
  · -- the kink-free point ε = ε̄(z)
    subst h
    have hf : fprime P ζ z (epsBar P z) = 0 :=
      Set.indicator_of_notMem (fun hm => lt_irrefl _ hm.1) _
    rw [hf]
    have hu := hS.deriv_u_pos (P.cinv_pos hz)
    have hc := hS.deriv_c_pos (P.cinv_pos hz)
    set k : ℝ → ℝ := fun y => epsBar P z * P.u (P.cinv y) - y
    have hk0 : epsBar P z * gder P z - 1 = 0 := by
      rw [epsBar, epsTilde, gder]
      field_simp
      ring
    have hk : HasDerivAt k (epsBar P z * gder P z - 1) z :=
      ((hS.hasDerivAt_u_cinv hz).const_mul (epsBar P z)).sub (hasDerivAt_id z)
    rw [hk0] at hk
    have hsm : ∀ y, 0 < y → smon P y (epsBar P z) - smon P z (epsBar P z) =
        if y ≤ z then k y - k z else 0 := by
      intro y hy
      have hqb := qstarEps_epsBar hA hS hz
      split_ifs with hyz
      · have hcy : P.cinv y ≤ qstarEps P (epsBar P z) := by
          rw [hqb]
          exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hy.le)
            (Set.mem_Ici.mpr hz.le) hyz
        rw [smon_eq_of_ge hy.le hcy, smon_eq_of_ge hz.le hqb.ge]
      · have hcy : qstarEps P (epsBar P z) ≤ P.cinv y := by
          rw [hqb]
          exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hz.le)
            (Set.mem_Ici.mpr hy.le) (not_le.mp hyz).le
        rw [smon_eq_smax_of_le hcy, smon_eq_smax_of_le hqb.le, sub_self]
    have hsl : HasDerivAt (fun y => smon P y (epsBar P z)) 0 z := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hks := hk.tendsto_slope
      refine squeeze_zero_norm' ?_ (by simpa using hks.norm)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hz)] with y (hy : 0 < y)
      rw [slope_def_field, slope_def_field, hsm y hy]
      split_ifs
      · exact le_rfl
      · simp
    refine hsl.congr_of_eventuallyEq ?_
    filter_upwards [eventually_D_neg_epsBar hA hS hζ hz] with y hy
    rw [Sb, max_eq_right (by unfold D at hy; linarith)]
  · rcases lt_or_gt_of_ne hε with h2 | h2
    · -- money, constrained: S^b = ε u(c⁻¹ y) − y
      have hq := (cinv_lt_qstarEps_iff hA hS hz ε).mpr h
      have hf : fprime P ζ z ε = ε * gder P z - 1 :=
        Set.indicator_of_mem (show ε ∈ Set.Ioo _ _ from ⟨h, h2⟩) _
      rw [hf]
      have hd := ((hS.hasDerivAt_u_cinv hz).const_mul ε).sub (hasDerivAt_id z)
      refine hd.congr_of_eventuallyEq ?_
      have hD : D P ζ z ε < 0 := (D_neg_iff hA hS hζ hz ε).mpr h2
      filter_upwards [hcz.eventually (gt_mem_nhds hq), Ioi_mem_nhds hz,
        (D_continuousAt_z (ζ := ζ) hA hz ε).eventually (gt_mem_nhds hD)] with y hy hy0 hDy
      rw [Sb, max_eq_right (by unfold D at hDy; linarith), smon_eq_of_ge hy0.le hy.le]
      rfl
    · -- credit: locally constant
      have hf : fprime P ζ z ε = 0 :=
        Set.indicator_of_notMem (fun hm => absurd hm.2 (not_lt.mpr h2.le)) _
      rw [hf]
      refine (hasDerivAt_const z (smax P ε - ζ)).congr_of_eventuallyEq ?_
      have hD : 0 < D P ζ z ε := (D_pos_iff hA hS hζ hz ε).mpr h2
      filter_upwards [(D_continuousAt_z (ζ := ζ) hA hz ε).eventually (lt_mem_nhds hD)] with y hDy
      rw [Sb, max_eq_left (by unfold D at hDy; linarith)]

/-- Nosal and Rocheteau (2011), eq. (8.19), p. 206 (T8.9, Leibniz rule): if `F` has no atom at
`ε_c(z)`, the expected surplus is differentiable at `z > 0` with derivative
`∫_{ε̄(z)}^{ε_c(z)} [ε u'(c⁻¹z)/c'(c⁻¹z) − 1] dF(ε)`. -/
theorem hasDerivAt_ES (F : ShockOn μ εmax) (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ}
    (hζ : 0 < ζ) (hz : 0 < z) (hatom : μ {epsC P ζ z} = 0) :
    HasDerivAt (ES P ζ μ) (∫ ε, fprime P ζ z ε ∂μ) z := by
  have := F.isProb
  set B : ℝ := εmax * (P.u (P.cinv (z / 2)) / (z / 2))
  have hlip : ∀ᵐ ε ∂μ, LipschitzOnWith (Real.nnabs B) (fun y => Sb P ζ y ε)
      (Metric.ball z (z / 2)) := by
    filter_upwards [F.supp] with ε hε
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_nnabs, Real.dist_eq, Real.dist_eq]
    have hx' : z / 2 ≤ x := by
      have := (abs_lt.mp (Real.dist_eq x z ▸ Metric.mem_ball.mp hx)).1; linarith
    have hy' : z / 2 ≤ y := by
      have := (abs_lt.mp (Real.dist_eq y z ▸ Metric.mem_ball.mp hy)).1; linarith
    have hB0 : 0 ≤ P.u (P.cinv (z / 2)) / (z / 2) :=
      div_nonneg (P.u_nonneg (P.cinv_nonneg _)) (by linarith)
    have hbnd : ∀ a b, z / 2 ≤ a → a ≤ b → |Sb P ζ b ε - Sb P ζ a ε| ≤ |B| * |b - a| := by
      intro a b ha hab
      have h := smon_sub_le (P := P) hA (half_pos hz) ha hab hε.1
      have hm : |Sb P ζ b ε - Sb P ζ a ε| ≤ |smon P b ε - smon P a ε| := by
        unfold Sb
        rw [max_comm (smax P ε - ζ) (smon P b ε), max_comm (smax P ε - ζ) (smon P a ε)]
        exact abs_max_sub_max_le_abs (smon P b ε) (smon P a ε) (smax P ε - ζ)
      have hε2 : ε * (P.u (P.cinv (z / 2)) / (z / 2)) ≤ B :=
        mul_le_mul_of_nonneg_right hε.2 hB0
      calc |Sb P ζ b ε - Sb P ζ a ε| ≤ |smon P b ε - smon P a ε| := hm
        _ = smon P b ε - smon P a ε := abs_of_nonneg h.1
        _ ≤ ε * (P.u (P.cinv (z / 2)) / (z / 2)) * (b - a) := h.2
        _ ≤ B * (b - a) := mul_le_mul_of_nonneg_right hε2 (by linarith)
        _ ≤ |B| * |b - a| := by
          rw [abs_of_nonneg (by linarith : 0 ≤ b - a)]
          exact mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
    rcases le_total x y with hxy | hxy
    · rw [abs_sub_comm (Sb P ζ x ε), abs_sub_comm x y]; exact hbnd x y hx' hxy
    · exact hbnd y x hy' hxy
  have hne : ∀ᵐ ε ∂μ, ε ≠ epsC P ζ z := by
    rw [ae_iff]
    simpa [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using hatom
  have hmeas : Measurable (fprime P ζ z) :=
    ((measurable_id.mul_const _).sub_const _).indicator measurableSet_Ioo
  exact (hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun _ => B)
    (Metric.ball_mem_nhds z (half_pos hz))
    (Eventually.of_forall fun y => (Sb_measurable hA ζ y).aestronglyMeasurable)
    (Sb_integrable F hA hζ.le z) hmeas.aestronglyMeasurable hlip (integrable_const _)
    (by filter_upwards [hne] with ε hε; exact hasDerivAt_Sb_z hA hS hζ hz hε)).2

/-- Nosal and Rocheteau (2011), eq. (8.19), p. 206: the derivative of the expected surplus as the
printed integral `∫_{ε̄(z)}^{ε_c(z)} [ε u'(c⁻¹z)/c'(c⁻¹z) − 1] dF(ε)`. -/
theorem integral_fprime {ζ z : ℝ} :
    ∫ ε, fprime P ζ z ε ∂μ =
      ∫ ε in Set.Ioo (epsBar P z) (epsC P ζ z), (ε * gder P z - 1) ∂μ :=
  integral_indicator measurableSet_Ioo

open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), eq. (8.19), p. 206 (T8.9): at a solution `z > 0` of (8.18), if `F`
has no atom at `ε_c(z)`, `i = σ ∫_{ε̄(z)}^{ε_c(z)} [ε u'(c⁻¹z)/c'(c⁻¹z) − 1] dF(ε)`. -/
theorem eq_819 (F : ShockOn μ εmax) (hA : AllRoots P) (hS : P.Smooth) {ζ σ i z : ℝ}
    (hζ : 0 < ζ) (hz : 0 < z) (hatom : μ {epsC P ζ z} = 0)
    (hmax : IsMaxOn (demandObj (ES P ζ μ) σ i) (Set.Ici 0) z) :
    i = σ * ∫ ε in Set.Ioo (epsBar P z) (epsC P ζ z), (ε * gder P z - 1) ∂μ := by
  have hd := hasDerivAt_ES F hA hS hζ hz hatom
  have hD : HasDerivAt (demandObj (ES P ζ μ) σ i) (-i + σ * ∫ ε, fprime P ζ z ε ∂μ) z := by
    have := ((hasDerivAt_id z).const_mul (-i)).add (hd.const_mul σ)
    rw [mul_one] at this
    exact this
  have := (hmax.isLocalMax (Ici_mem_nhds hz)).hasDerivAt_eq_zero hD
  rw [integral_fprime] at this
  linarith

open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), p. 207 (T8.8, "Hence `z > z'`"): if `i < i'`, `z` and `z'` solve
(8.18) at `i` and `i'`, `z' > 0` and `F` has no atom at `ε_c(z')`, then `z' < z`: inflation
strictly reduces real balances. -/
theorem lt_of_lt_818 (F : ShockOn μ εmax) (hA : AllRoots P) (hS : P.Smooth) {ζ σ i i' z z' : ℝ}
    (hζ : 0 < ζ) (hii : i < i') (hz : IsMaxOn (demandObj (ES P ζ μ) σ i) (Set.Ici 0) z)
    (hz' : IsMaxOn (demandObj (ES P ζ μ) σ i') (Set.Ici 0) z') (h0 : 0 ≤ z) (h0' : 0 < z')
    (hatom : μ {epsC P ζ z'} = 0) : z' < z :=
  lt_of_isMaxOn_of_lt hii hz hz' h0 h0' (hasDerivAt_ES F hA hS hζ h0' hatom)

open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), p. 207 ("an increase in inflation ... increases the use of costly
credit"): under the hypotheses of `lt_of_lt_818`, `ε_c` is strictly lower at `i'`, and the
fraction of credit trades `F(ε > ε_c)` is weakly higher. -/
theorem credit_rises_with_i (F : ShockOn μ εmax) (hA : AllRoots P) (hS : P.Smooth)
    {ζ σ i i' z z' : ℝ} (hζ : 0 < ζ) (hii : i < i')
    (hz : IsMaxOn (demandObj (ES P ζ μ) σ i) (Set.Ici 0) z)
    (hz' : IsMaxOn (demandObj (ES P ζ μ) σ i') (Set.Ici 0) z') (h0 : 0 ≤ z) (h0' : 0 < z')
    (hatom : μ {epsC P ζ z'} = 0) :
    epsC P ζ z' < epsC P ζ z ∧ μ (Set.Ioi (epsC P ζ z)) ≤ μ (Set.Ioi (epsC P ζ z')) := by
  have hlt := lt_of_lt_818 F hA hS hζ hii hz hz' h0 h0' hatom
  exact ⟨epsC_strictMonoOn hA hS hζ h0' (h0'.trans hlt) hlt,
    credit_share_antitoneOn hA hS hζ μ h0' hlt.le⟩

/-! ### The limit `i → 0` -/

/-- Nosal and Rocheteau (2011), p. 204: `ε̄(c(q*_{ε_max})) = ε_max`. -/
theorem epsBar_zmax (hA : AllRoots P) (hS : P.Smooth) (he : 0 < εmax) :
    epsBar P (zmax P εmax) = εmax :=
  epsBar_c_qstarEps hA hS he

/-- Nosal and Rocheteau (2011), p. 207: at `z = c(q*_{ε_max})` buyers "trade with money only":
`ε_c(z) > ε_max`. -/
theorem epsC_zmax_gt (hA : AllRoots P) (hS : P.Smooth) {ζ : ℝ} (hζ : 0 < ζ) (he : 0 < εmax) :
    εmax < epsC P ζ (zmax P εmax) := by
  have hz : 0 < zmax P εmax := P.c_pos (qstarEps_pos (hasRoot_of_allRoots hA he))
  have := (epsC_spec hA hS hζ hz).1
  rwa [epsBar_zmax hA hS he] at this

/-- Nosal and Rocheteau (2011), p. 207: if `ε_max` is the top of the support of `F`
(`F(a, ε_max] > 0` for `a < ε_max`), the expected surplus is strictly below its maximum for every
`0 < w < c(q*_{ε_max})`. -/
theorem ES_lt_zmax (F : ShockOn μ εmax) (hA : AllRoots P) (hS : P.Smooth) {ζ w : ℝ}
    (hζ : 0 < ζ) (htop : ∀ a < εmax, 0 < μ (Set.Ioc a εmax)) (hw : 0 < w)
    (hwz : w < zmax P εmax) : ES P ζ μ w < ES P ζ μ (zmax P εmax) := by
  have he := F.emax_pos
  have hzm : 0 < zmax P εmax := hw.trans hwz
  have hbar : epsBar P w < εmax := by
    rw [← epsBar_zmax hA hS he]; exact epsBar_strictMonoOn hA hS hw hzm hwz
  have hmono : ∀ ε, Sb P ζ w ε ≤ Sb P ζ (zmax P εmax) ε := fun ε =>
    Sb_monotoneOn_z hA ζ ε (Set.mem_Ici.mpr hw.le) (Set.mem_Ici.mpr hzm.le) hwz.le
  have hint := (Sb_integrable F hA hζ.le (zmax P εmax)).sub (Sb_integrable F hA hζ.le w)
  have hpos : 0 < ∫ ε, (Sb P ζ (zmax P εmax) ε - Sb P ζ w ε) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun ε => sub_nonneg.mpr (hmono ε)) hint]
    refine (htop _ hbar).trans_le (measure_mono fun ε hε => ?_)
    have hε0 : 0 < ε := (epsBar_pos hS hw).trans hε.1
    have hq := (cinv_lt_qstarEps_iff hA hS hw ε).mpr hε.1
    have h1 := smon_lt_smax hA hε0 hq
    rw [Function.mem_support, Sb_of_zmax_le hA hζ.le hε.2 le_rfl, Sb]
    exact (sub_pos.mpr (max_lt (by linarith) h1)).ne'
  rw [integral_sub (Sb_integrable F hA hζ.le _) (Sb_integrable F hA hζ.le _)] at hpos
  unfold ES
  linarith

open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), p. 207: "as the cost of holding real balances approaches zero ...
real balances approach `c(q*_{ε_max})`": for any selection `z(i)` of solutions of (8.18),
`z(i) → c(q*_{ε_max})` as `i → 0⁺`, provided `ε_max` is the top of the support of `F`
(`F(a, ε_max] > 0` for every `a < ε_max`, the book's "support `[0, ε_max]`"). -/
theorem tendsto_zmax (F : ShockOn μ εmax) (hA : AllRoots P) (hS : P.Smooth) {ζ σ : ℝ}
    (hζ : 0 < ζ) (hσ : 0 < σ) (htop : ∀ a < εmax, 0 < μ (Set.Ioc a εmax)) {zsel : ℝ → ℝ}
    (hsel : ∀ i, 0 < i → 0 ≤ zsel i ∧ IsMaxOn (demandObj (ES P ζ μ) σ i) (Set.Ici 0) (zsel i)) :
    Tendsto zsel (𝓝[>] 0) (𝓝 (zmax P εmax)) := by
  have he := F.emax_pos
  have hzm : 0 < zmax P εmax := P.c_pos (qstarEps_pos (hasRoot_of_allRoots hA he))
  rw [tendsto_order]
  constructor
  · intro a ha
    set w := max a (zmax P εmax / 2)
    have hw0 : 0 < w := lt_max_of_lt_right (by linarith)
    have hwz : w < zmax P εmax := max_lt ha (by linarith)
    have hgap := ES_lt_zmax F hA hS hζ htop hw0 hwz
    set Δ := σ * (ES P ζ μ (zmax P εmax) - ES P ζ μ w)
    have hΔ : 0 < Δ := mul_pos hσ (by linarith)
    filter_upwards [Ioo_mem_nhdsGT (div_pos hΔ hzm)] with i hi
    obtain ⟨hz0, hmax⟩ := hsel i hi.1
    refine lt_of_le_of_lt (le_max_left a (zmax P εmax / 2)) (lt_of_not_ge fun hle => ?_)
    have h1 := hmax (Set.mem_Ici.mpr hzm.le)
    have h2 := ES_monotoneOn F hA hζ.le (Set.mem_Ici.mpr hz0) (Set.mem_Ici.mpr hw0.le) hle
    have h3 : i * zmax P εmax < Δ := by
      have := hi.2; rwa [lt_div_iff₀ hzm] at this
    simp only [Set.mem_ofPred_eq, demandObj] at h1
    have h4 : 0 ≤ i * zsel i := mul_nonneg hi.1.le hz0
    have h5 := mul_le_mul_of_nonneg_left h2 hσ.le
    simp only [Δ] at h3
    nlinarith
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with i (hi : 0 < i)
    exact (le_zmax_of_isMaxOn F hA hζ.le hi (hsel i hi).2).trans_lt hb

/-! ### Instance and counterexamples: `u = 2√q`, `c = q` -/

open Examples in
/-- Nosal and Rocheteau (2011), p. 204, `u = 2√q`, `c = q`: `c⁻¹(z) = z` for `z ≥ 0`. -/
theorem sqrtLinear_cinv {z : ℝ} (hz : 0 ≤ z) : sqrtLinear.cinv z = z :=
  sqrtLinear.cinv_c (q := z) hz

open Examples NosalRocheteau.PropertiesOfMoney.Reservation.Instances in
/-- Nosal and Rocheteau (2011), p. 203, `u = 2√q`, `c = q`: `smax(ε) = ε²` for `ε > 0`. -/
theorem sqrtLinear_smax {ε : ℝ} (hε : 0 < ε) : smax sqrtLinear ε = ε ^ 2 := by
  rw [smax, sqrtLinear_qstarEps hε]
  change ε * (2 * Real.sqrt (ε ^ 2)) - ε ^ 2 = ε ^ 2
  rw [Real.sqrt_sq hε.le]
  ring

open Examples NosalRocheteau.PropertiesOfMoney.Reservation.Instances in
/-- Nosal and Rocheteau (2011), p. 203, `u = 2√q`, `c = q`: for `ε > 0`, `z ≥ 0`,
`smon(z, ε) = 2 ε √m − m` with `m = min(ε², z)`. -/
theorem sqrtLinear_smon {z ε : ℝ} (hz : 0 ≤ z) (hε : 0 < ε) :
    smon sqrtLinear z ε = ε * (2 * Real.sqrt (min (ε ^ 2) z)) - min (ε ^ 2) z := by
  rw [smon, qEps, sqrtLinear_qstarEps hε, sqrtLinear_cinv hz]
  rfl

open Examples in
/-- Nosal and Rocheteau (2011), p. 204, `u = 2√q`, `c = q`: `ε̄(z) = √z`. -/
theorem sqrtLinear_epsBar {z : ℝ} (hz : 0 < z) : epsBar sqrtLinear z = Real.sqrt z := by
  have hu : HasDerivAt sqrtLinear.u (2 * (1 / (2 * Real.sqrt z))) z :=
    HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt hz.ne')
  have hc : HasDerivAt sqrtLinear.c 1 z := hasDerivAt_id _
  have hs := Real.sqrt_pos.mpr hz
  rw [epsBar, epsTilde, sqrtLinear_cinv hz.le, hu.deriv, hc.deriv]
  field_simp

open Examples NosalRocheteau.PropertiesOfMoney.Reservation.Instances in
/-- Nosal and Rocheteau (2011), (8.16), p. 204, `u = 2√q`, `c = q`: `ε_c(z) = √z + √ζ`. -/
theorem sqrtLinear_epsC {ζ z : ℝ} (hζ : 0 < ζ) (hz : 0 < z) :
    epsC sqrtLinear ζ z = Real.sqrt z + Real.sqrt ζ := by
  have hS := sqrtLinear_smooth
  have hA := sqrtLinear_allRoots
  have hsz := Real.sqrt_pos.mpr hz
  have hsζ := Real.sqrt_pos.mpr hζ
  have hge : epsBar sqrtLinear z ≤ Real.sqrt z + Real.sqrt ζ := by
    rw [sqrtLinear_epsBar hz]; linarith
  have hD : D sqrtLinear ζ z (Real.sqrt z + Real.sqrt ζ) = 0 := by
    rw [D_of_ge hA hS hz hge, sqrtLinear_smax (by linarith), sqrtLinear_cinv hz.le]
    change (Real.sqrt z + Real.sqrt ζ) ^ 2 - ζ -
      ((Real.sqrt z + Real.sqrt ζ) * (2 * Real.sqrt z) - z) = 0
    have h1 := Real.sq_sqrt hz.le
    have h2 := Real.sq_sqrt hζ.le
    nlinarith
  obtain ⟨e, -, he⟩ := existsUnique_epsC hA hS hζ hz
  rw [he _ (epsC_spec hA hS hζ hz).2, he _ hD]

open Examples NosalRocheteau.PropertiesOfMoney.Reservation.Instances in
/-- Nosal and Rocheteau (2011), p. 204 (gap): `ε_c(z)` can exceed `ε_max`: with `u = 2√q`,
`c = q` and `ζ ≥ ε_max²`, `ε_c(z) = √z + √ζ > ε_max` for every `z > 0`, so no trade uses credit. -/
theorem sqrtLinear_epsC_gt {ζ z εmax : ℝ} (hζ : 0 < ζ) (hz : 0 < z) (he : 0 ≤ εmax)
    (hle : εmax ^ 2 ≤ ζ) : εmax < epsC sqrtLinear ζ z := by
  rw [sqrtLinear_epsC hζ hz]
  have h1 : εmax ≤ Real.sqrt ζ := by
    rw [← Real.sqrt_sq he]; exact Real.sqrt_le_sqrt hle
  have := Real.sqrt_pos.mpr hz
  linarith

open Examples NosalRocheteau.PropertiesOfMoney.Reservation.Instances in
/-- Nosal and Rocheteau (2011), p. 206 (counterexample shape): with `u = 2√q`, `c = q`, `ζ = 1`
and `ε = 2`, `S^b(y, 2) = max(3, 4√m − m)`, `m = min(4, y)`. -/
theorem sqrtLinear_Sb_two {y : ℝ} (hy : 0 ≤ y) :
    Sb sqrtLinear 1 y 2 = max 3 (2 * (2 * Real.sqrt (min 4 y)) - min 4 y) := by
  rw [Sb, sqrtLinear_smax two_pos, sqrtLinear_smon hy two_pos]
  norm_num

open Examples NosalRocheteau.PropertiesOfMoney.Reservation.Instances in
/-- Nosal and Rocheteau (2011), p. 206 (gap in (8.19): the kink at `ε_c`): with `u = 2√q`, `c = q`,
`ζ = 1` and `F` a point mass at `ε = 2 = ε_c(1)`, the expected surplus is not differentiable at
`z = 1` (left derivative `0`, right derivative `1`), so the Leibniz rule needs `F` atomless at
`ε_c(z)`. -/
theorem kink_counterexample :
    epsC sqrtLinear 1 1 = 2 ∧
      ¬ DifferentiableAt ℝ (ES sqrtLinear 1 (Measure.dirac 2)) 1 := by
  refine ⟨by rw [sqrtLinear_epsC one_pos one_pos, Real.sqrt_one]; norm_num, fun hd => ?_⟩
  have hES : ∀ y, ES sqrtLinear 1 (Measure.dirac 2) y = Sb sqrtLinear 1 y 2 := fun y =>
    integral_dirac _ _
  have hdiff := hd.hasDerivAt
  set d := deriv (ES sqrtLinear 1 (Measure.dirac 2)) 1
  -- left of 1 the function is constant 3
  have hL : HasDerivWithinAt (ES sqrtLinear 1 (Measure.dirac 2)) 0 (Set.Iic 1) 1 := by
    refine (hasDerivWithinAt_const (1 : ℝ) (Set.Iic 1) (3 : ℝ)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioc_mem_nhdsLE (by norm_num : (0 : ℝ) < 1)] with y hy
      rw [hES, sqrtLinear_Sb_two hy.1.le, min_eq_right (by linarith [hy.2]),
        max_eq_left]
      have hs := Real.sq_sqrt hy.1.le
      have hs1 : Real.sqrt y ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy.2
      nlinarith [Real.sqrt_nonneg y]
    · rw [hES, sqrtLinear_Sb_two zero_le_one, min_eq_right (by norm_num : (1 : ℝ) ≤ 4),
        Real.sqrt_one]
      norm_num
  -- right of 1 the function is 4√y − y
  have hR : HasDerivWithinAt (ES sqrtLinear 1 (Measure.dirac 2)) 1 (Set.Ici 1) 1 := by
    have hsq0 : HasDerivAt (fun y => 2 * (2 * Real.sqrt y) - y)
        (2 * (2 * (1 / (2 * Real.sqrt 1))) - 1) 1 :=
      (((Real.hasDerivAt_sqrt one_ne_zero).const_mul 2).const_mul 2).sub (hasDerivAt_id (1 : ℝ))
    have e : (2 * (2 * (1 / (2 * Real.sqrt 1))) - 1 : ℝ) = 1 := by
      rw [Real.sqrt_one]; norm_num
    have hsq : HasDerivAt (fun y => 2 * (2 * Real.sqrt y) - y) 1 1 := by
      convert hsq0 using 1
      exact e.symm
    refine hsq.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ico_mem_nhdsGE (by norm_num : (1 : ℝ) < 4)] with y hy
      have hy0 : 0 ≤ y := by linarith [hy.1]
      rw [hES, sqrtLinear_Sb_two hy0, min_eq_right hy.2.le, max_eq_right]
      have hs := Real.sq_sqrt hy0
      have hs1 : 1 ≤ Real.sqrt y := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy.1
      have hs2 : Real.sqrt y ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hy.2.le
      nlinarith
    · rw [hES, sqrtLinear_Sb_two zero_le_one, min_eq_right (by norm_num : (1 : ℝ) ≤ 4),
        Real.sqrt_one]
      norm_num
  have e1 := (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _ hdiff.hasDerivWithinAt hL
  have e2 := (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ hdiff.hasDerivWithinAt hR
  rw [e1] at e2
  norm_num at e2

open Examples NosalRocheteau.PropertiesOfMoney.Reservation.Instances
open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), p. 207 (error: "`z = z'` when `i < i'` is inconsistent with
(8.19). Hence `z > z'`" needs `z' > 0`, which `u'(0) = ∞` does not deliver): with `u = 2√q`,
`c = q`, `ζ = 1`, `σ = 1` and `F` a point mass at `ε = 2` on `[0, 2]`, `z = 0` is the unique
solution of (8.18) for every `i > 1/3`, so `z(1) = z(2) = 0`. -/
theorem zero_demand_counterexample {i : ℝ} (hi : 1 / 3 < i) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj (ES sqrtLinear 1 (Measure.dirac 2)) 1 i) (Set.Ici 0) z ↔ z = 0 := by
  have hES : ∀ y, ES sqrtLinear 1 (Measure.dirac 2) y = Sb sqrtLinear 1 y 2 := fun y =>
    integral_dirac _ _
  have hbound : ∀ y, 0 ≤ y → Sb sqrtLinear 1 y 2 ≤ 3 + y / 3 := by
    intro y hy
    rw [sqrtLinear_Sb_two hy]
    have hm0 : 0 ≤ min 4 y := le_min (by norm_num) hy
    have hmy : min 4 y ≤ y := min_le_right _ _
    have hs := Real.sq_sqrt hm0
    refine max_le (by linarith) ?_
    nlinarith [sq_nonneg (2 * Real.sqrt (min 4 y) - 3), Real.sqrt_nonneg (min 4 y)]
  have h0 : Sb sqrtLinear 1 0 2 = 3 := by
    rw [sqrtLinear_Sb_two le_rfl, min_eq_right (by norm_num), Real.sqrt_zero]; norm_num
  have hlt : ∀ y, 0 < y → demandObj (ES sqrtLinear 1 (Measure.dirac 2)) 1 i y <
      demandObj (ES sqrtLinear 1 (Measure.dirac 2)) 1 i 0 := by
    intro y hy
    simp only [demandObj, hES, h0]
    have := hbound y hy.le
    nlinarith
  constructor
  · intro hmax
    by_contra hne
    have := hmax (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
    simp only [Set.mem_ofPred_eq] at this
    exact absurd this (not_le.mpr (hlt z (lt_of_le_of_ne hz (Ne.symm hne))))
  · rintro rfl y (hy : 0 ≤ y)
    rcases hy.lt_or_eq with h | h
    · exact (hlt y h).le
    · rw [← h]
      exact le_refl (demandObj (ES sqrtLinear 1 (Measure.dirac 2)) 1 i 0)

open Examples NosalRocheteau.PropertiesOfMoney.Reservation.Instances in
/-- Nosal and Rocheteau (2011), p. 202: non-vacuity of the standing assumptions of this module:
`u = 2√q`, `c = q` satisfy `AllRoots` and `DMPrefs.Smooth`, and a point mass at `ε_max` is a shock
distribution with `ε_max` at the top of its support. -/
theorem standing_instance {εmax : ℝ} (he : 0 < εmax) :
    AllRoots sqrtLinear ∧ sqrtLinear.Smooth ∧
      Nonempty (ShockOn (Measure.dirac εmax) εmax) ∧
      ∀ a < εmax, 0 < Measure.dirac εmax (Set.Ioc a εmax) := by
  refine ⟨sqrtLinear_allRoots, sqrtLinear_smooth, ⟨shockOn_dirac ⟨he.le, le_rfl⟩ he⟩,
    fun a ha => ?_⟩
  rw [Measure.dirac_apply_of_mem (show εmax ∈ Set.Ioc a εmax from ⟨ha, le_rfl⟩)]
  exact one_pos

end NosalRocheteau.MoneyCredit.RecordKeeping

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Strategic complementarities and payments

Nosal and Rocheteau (2011), Chapter 8, Section 8.3 "Strategic Complementarities and Payments",
pp. 207–214, eqs. (8.22)–(8.31).

Sellers invest (utility cost `ζ > 0`) in a record-keeping technology before matching; terms of
trade are proportional (buyer share `θ ∈ (0, 1)`), reusing the core proportional solution
`NosalRocheteau.MoneyInEquilibrium.Proportional`.

* **Terms of trade (8.22)–(8.25).** With credit, the liquidity constraint never binds: the
  solutions are exactly `q = q*`, `d + b = (1 − θ)u(q*) + θc(q*)`, `d ≤ z`; `d = 0` is one of them
  (`credit_terms_iff`, `credit_terms_credit_only`). Without credit (`b = 0`) the problem is the core
  proportional problem, with `q(z) = z_θ⁻¹(z) < q*` below `z_θ(q*)` (`nocredit_terms_iff`,
  `qP_lt_qstar`).
* **Sellers (8.26)–(8.28).** The payoff from not investing rises with `z` from `0` to
  `σ(1 − θ)(u* − c*)`; a threshold `z_c ∈ (0, z_θ(q*))` solving (8.27) exists, and is unique,
  iff `ζ < σ(1 − θ)(u* − c*)` (`zc_existsUnique_iff`); the seller's best response is the step
  function (8.28) (`sellerBR_iff`); for `ζ > σ(1 − θ)(u* − c*)` not investing is strictly dominant
  (`sellerBR_iff_of_bound_lt`). The buyer's gain from credit is `θ/(1 − θ)` times the seller's
  (`buyer_gain_eq`), the hold-up problem.
* **Buyers (8.29)–(8.31).** The buyer's problem has a unique solution `z(Λ)` for every
  `Λ ∈ [0, 1]` (`buyer_existsUnique`); `z(Λ) = 0` iff `Λ ≥ Λ_c = [σθ − (1 − θ)i]/(σθ)`
  (`zB_eq_zero_iff`, derivative-free), and `Λ_c > 0` iff `i < σθ/(1 − θ)` (`lamC_pos_iff`);
  `z(Λ)` is antitone (`zB_antitoneOn`, revealed preference, derivative-free) and, with
  derivatives, strictly decreasing on `[0, Λ_c]` (`zB_strictAntiOn`), with the closed form and
  the first-order conditions (8.30)–(8.31) (`zB_eq_of_lt`, `ratio_eq_831`, `numerator_830_eq_zero`,
  `num830_neg`).
* **Equilibria.** (a) `ζ > σ(1 − θ)(u* − c*)`: the unique equilibrium is `Λ = 0`
  (`isEquilibrium_iff_of_bound_lt`); (b) `ζ < σ(1 − θ)(u* − c*)` and `z_0 > z_c`: **exactly
  three** equilibria, pure monetary, pure credit and mixed (`equilibria_eq_three`,
  `equilibria_ncard_three`); (c) `z_0 < z_c`: the unique equilibrium is `Λ = 1`
  (`isEquilibrium_iff_of_z0_lt`). `z_0 > z_c` for all small `i` and `z_0 < z_c` for
  `i ≥ σθ/(1 − θ)` (`eventually_zc_lt_z0`, `z0_lt_zc_of_le`). Two edge cases the book omits:
  at `ζ = σ(1 − θ)(u* − c*)` there is a continuum of credit equilibria
  (`isEquilibrium_iff_of_eq_bound`, `equilibria_infinite_of_eq_bound`), and at `z_0 = z_c`
  exactly two equilibria (`isEquilibrium_iff_of_z0_eq`).
* **Welfare.** The book's "`ζ ≈ …`" (p. 213) is made exact: at `z_0 = z_c`,
  `W_1 − W_0 = σθ[(u* − c*) − (u − c)(q(z_0))] > 0` (`welfare_gap_at_zc`), so `W_1 > W_0` for all
  `z_0` near `z_c` (`eventually_welfare_zero_lt_one`); as `i → 0`, `W_0 → σ(u* − c*) > W_1`
  (`tendsto_welfare_z0`, `eventually_welfare_one_lt_zero`).
* **Instances** with `u = 2√q`, `c = q`, `σ = 1`, `θ = 1/2`: three equilibria at `i = 1/9`,
  `ζ = 1/4` (`SqrtLinear.sqrtLinear_three_equilibria`), a unique credit equilibrium at `i = 1`
  (`SqrtLinear.sqrtLinear_unique_credit`), a unique monetary equilibrium at `ζ = 1`
  (`SqrtLinear.sqrtLinear_unique_monetary`).
-/

namespace NosalRocheteau.MoneyCredit.Complementarities

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.Environment.Bargaining NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.Proportional
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus

variable {P : DMPrefs} {θ : ℝ}

/-! ### Terms of trade (8.22)–(8.25) -/

/-- Nosal and Rocheteau (2011), eqs. (8.22)–(8.24), p. 208: the constraints of the bargaining
problem in a match with a seller who accepts credit: `q ≥ 0`, the proportional split (8.23)
`−c(q) + d + b = ((1 − θ)/θ)(u(q) − d − b)` and the liquidity constraint (8.24) `d ≤ z`. -/
def CreditFeasible (P : DMPrefs) (θ z q d b : ℝ) : Prop :=
  0 ≤ q ∧ -P.c q + d + b = (1 - θ) / θ * (P.u q - d - b) ∧ d ≤ z

/-- Nosal and Rocheteau (2011), eq. (8.23), p. 208: for `θ > 0` the split constraint is the core
proportional constraint on the total payment `d + b`. -/
theorem creditFeasible_iff (hθ : 0 < θ) {z q d b : ℝ} :
    CreditFeasible P θ z q d b ↔ 0 ≤ q ∧ propConstraint P θ q (d + b) ∧ d ≤ z := by
  unfold CreditFeasible propConstraint
  rw [div_mul_eq_mul_div, eq_div_iff hθ.ne']
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, h3⟩

/-- Nosal and Rocheteau (2011), p. 208: with credit "`d ≤ z` never constrains the purchase of
`q`": for `θ ∈ (0, 1]` and `z ≥ 0`, `(q, d, b)` solves (8.22)–(8.24) iff `q = q*`,
`d + b = (1 − θ)u(q*) + θc(q*)` and `d ≤ z`. -/
theorem credit_terms_iff (hθ : 0 < θ) {z : ℝ} (hz : 0 ≤ z) {q d b : ℝ} :
    (CreditFeasible P θ z q d b ∧ ∀ q' d' b', CreditFeasible P θ z q' d' b' →
      P.u q' - d' - b' ≤ P.u q - d - b) ↔
      q = P.qstar ∧ d + b = nashPayment P θ ∧ d ≤ z := by
  constructor
  · rintro ⟨hf, hmax⟩
    rw [creditFeasible_iff hθ] at hf
    have key := (proportional_iff P (q := q) (y := d + b) hθ).mp ⟨hf.1, hf.2.1,
      fun q' y' hq' hc' => by
        have := hmax q' 0 y' ((creditFeasible_iff hθ).mpr ⟨hq', by rwa [zero_add], hz⟩)
        linarith⟩
    exact ⟨key.1, key.2, hf.2.2⟩
  · rintro ⟨hq, hy, hdz⟩
    have key := (proportional_iff P (q := q) (y := d + b) hθ).mpr ⟨hq, hy⟩
    refine ⟨(creditFeasible_iff hθ).mpr ⟨key.1, key.2.1, hdz⟩, fun q' d' b' hf' => ?_⟩
    rw [creditFeasible_iff hθ] at hf'
    have := key.2.2 q' (d' + b') hf'.1 hf'.2.1
    linarith

/-- Nosal and Rocheteau (2011), p. 208: "without loss of generality, assume that `d = 0`": the
credit-only terms `(q*, 0, (1 − θ)u(q*) + θc(q*))` solve (8.22)–(8.24) for every `z ≥ 0`. -/
theorem credit_terms_credit_only (hθ : 0 < θ) {z : ℝ} (hz : 0 ≤ z) :
    CreditFeasible P θ z P.qstar 0 (nashPayment P θ) ∧ ∀ q' d' b',
      CreditFeasible P θ z q' d' b' → P.u q' - d' - b' ≤ P.u P.qstar - 0 - nashPayment P θ :=
  (credit_terms_iff hθ hz).mpr ⟨rfl, zero_add _, hz⟩

/-- Nosal and Rocheteau (2011), p. 208: without credit (`b = 0`) the problem (8.22)–(8.24) is
the core proportional problem (4.35)–(4.37). -/
theorem nocredit_iff (hθ : 0 < θ) {z q d : ℝ} :
    CreditFeasible P θ z q d 0 ↔ PropFeasible P θ z q d := by
  rw [creditFeasible_iff hθ, add_zero]
  rfl

/-- Nosal and Rocheteau (2011), (8.25), p. 208: without credit the unique solution is
`q = q(z)` with payment `z_θ(q(z)) = min(z, z_θ(q*))`, `z_θ(q) = (1 − θ)u(q) + θc(q)`. -/
theorem nocredit_terms_iff (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {z : ℝ} (hz : 0 ≤ z) {q d : ℝ} :
    (CreditFeasible P θ z q d 0 ∧ ∀ q' d', CreditFeasible P θ z q' d' 0 →
      P.u q' - d' - 0 ≤ P.u q - d - 0) ↔ q = qP P θ z ∧ d = zP P θ (qP P θ z) := by
  simp only [sub_zero, nocredit_iff hθ0]
  constructor
  · rintro ⟨hf, hmax⟩
    exact prop_unique hθ0 hθ1 hf (hmax _ _ (prop_isMaxOn hθ0 hθ1 hz).1)
  · rintro ⟨rfl, rfl⟩
    exact prop_isMaxOn hθ0 hθ1 hz

/-- Nosal and Rocheteau (2011), (8.25), p. 208: `z(q) = (1 − θ)u(q) + θc(q)` is the core
payment schedule `z_θ`. -/
theorem zP_eq_825 (θ q : ℝ) : zP P θ q = (1 - θ) * P.u q + θ * P.c q := by
  unfold zP
  ring

/-- Nosal and Rocheteau (2011), (8.25), p. 208: "`q(z) < q*`" when `z < z_θ(q*)`. -/
theorem qP_lt_qstar (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ℝ} (hz : 0 ≤ z)
    (hzb : z < zP P θ P.qstar) : qP P θ z < P.qstar := by
  rcases (qP_mem (P := P) θ z).2.lt_or_eq with h | h
  · exact h
  · have := zP_qP_of_le (P := P) hθ0 hθ1 hz hzb.le
    rw [h] at this
    linarith

/-! ### The surplus in a money-only match -/

/-- Nosal and Rocheteau (2011), (8.26), p. 209: `q(0) = 0`. -/
theorem qP_zero (θ : ℝ) : qP P θ 0 = 0 := by
  simp only [qP, Inverse.invQ, le_refl, ↓reduceIte]

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus `(u − c)(q(z))` is `0` at
`z = 0`. -/
theorem surplus_qP_zero (θ : ℝ) : P.surplus (qP P θ 0) = 0 := by
  rw [qP_zero, P.surplus_zero]

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus `(u − c)(q(z))` is
nondecreasing in `z`. -/
theorem surplus_qP_monotone (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Monotone (fun z => P.surplus (qP P θ z)) := fun _ _ hxy =>
  P.surplus_strictMonoOn.monotoneOn (qP_mem θ _) (qP_mem θ _) (qP_monotone hθ0 hθ1 hxy)

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus is strictly increasing in `z`
on `[0, z_θ(q*)]`. -/
theorem surplus_qP_strictMonoOn (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    StrictMonoOn (fun z => P.surplus (qP P θ z)) (Set.Icc 0 (zP P θ P.qstar)) :=
  fun _ hx _ hy hxy => P.surplus_strictMonoOn (qP_mem θ _) (qP_mem θ _)
    (qP_strictMonoOn hθ0 hθ1 hx hy hxy)

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus is continuous in `z`. -/
theorem surplus_qP_continuous (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Continuous (fun z => P.surplus (qP P θ z)) :=
  P.surplus_continuousOn.comp_continuous (qP_continuous hθ0 hθ1)
    fun z => Set.mem_Ici.mpr (qP_mem θ z).1

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus is `u* − c*` for
`z ≥ z_θ(q*)`. -/
theorem surplus_qP_of_le (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ℝ} (hz : zP P θ P.qstar ≤ z) :
    P.surplus (qP P θ z) = P.surplus P.qstar := by
  rw [qP_of_le hθ0 hθ1 hz]

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus is below `u* − c*` for
`0 ≤ z < z_θ(q*)`. -/
theorem surplus_qP_lt (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ℝ} (hz : 0 ≤ z)
    (hzb : z < zP P θ P.qstar) : P.surplus (qP P θ z) < P.surplus P.qstar :=
  P.surplus_lt_qstar (qP_mem θ z).1 (qP_lt_qstar hθ0 hθ1 hz hzb).ne

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus is positive for `z > 0`. -/
theorem surplus_qP_pos (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ℝ} (hz : 0 < z) :
    0 < P.surplus (qP P θ z) := by
  have hq : 0 < qP P θ z := by
    rcases le_or_gt (zP P θ P.qstar) z with h | h
    · rw [qP_of_le hθ0 hθ1 h]
      exact P.qstar_pos
    · have := qP_strictMonoOn (P := P) hθ0 hθ1 ⟨le_rfl, (zP_qstar_pos hθ0 hθ1).le⟩
        ⟨hz.le, h.le⟩ hz
      rwa [qP_zero] at this
  exact P.surplus_pos hq ((qP_mem θ z).2.trans_lt P.qstar_lt_qbar)

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus is nonnegative. -/
theorem surplus_qP_nonneg (θ z : ℝ) : 0 ≤ P.surplus (qP P θ z) := by
  have := P.surplus_strictMonoOn.monotoneOn ⟨le_rfl, P.qstar_pos.le⟩ (qP_mem θ z)
    (qP_mem θ z).1
  rwa [P.surplus_zero] at this

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus is at most `u* − c*`. -/
theorem surplus_qP_le (θ z : ℝ) : P.surplus (qP P θ z) ≤ P.surplus P.qstar :=
  P.qstar_isMaxOn (Set.mem_Ici.mpr (qP_mem θ z).1)

/-- Nosal and Rocheteau (2011), (8.26), p. 209: below a point `w < z_θ(q*)` the match surplus is
strictly ordered: for `z, w ≥ 0`, `z < w ↔ (u − c)(q(z)) < (u − c)(q(w))`. -/
theorem lt_iff_surplus_qP_lt (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z w : ℝ} (hz : 0 ≤ z)
    (hw : 0 ≤ w) (hwb : w < zP P θ P.qstar) :
    z < w ↔ P.surplus (qP P θ z) < P.surplus (qP P θ w) := by
  constructor
  · intro h
    exact surplus_qP_strictMonoOn hθ0 hθ1 ⟨hz, (h.trans hwb).le⟩ ⟨hw, hwb.le⟩ h
  · intro h
    by_contra hle
    have := surplus_qP_monotone (P := P) hθ0 hθ1 (not_lt.mp hle)
    exact absurd h (not_lt.mpr this)

/-- Nosal and Rocheteau (2011), (8.26), p. 209: if `0 ≤ w < z_θ(q*)` and `w < z`, the match
surplus at `z` strictly exceeds that at `w` (also beyond `z_θ(q*)`). -/
theorem surplus_qP_lt_of_lt (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z w : ℝ} (hw : 0 ≤ w)
    (hwb : w < zP P θ P.qstar) (h : w < z) :
    P.surplus (qP P θ w) < P.surplus (qP P θ z) := by
  rcases le_or_gt z (zP P θ P.qstar) with hz | hz
  · exact surplus_qP_strictMonoOn hθ0 hθ1 ⟨hw, hwb.le⟩ ⟨hw.trans h.le, hz⟩ h
  · rw [surplus_qP_of_le hθ0 hθ1 hz.le]
    exact surplus_qP_lt hθ0 hθ1 hw hwb

/-! ### The seller's investment decision (8.26)–(8.28) -/

/-- Nosal and Rocheteau (2011), eq. (8.26), p. 209, left side: a seller's expected payoff when he
does not invest and buyers hold real balances `z`, `σ(1 − θ)[u(q(z)) − c(q(z))]`. -/
noncomputable def sellerNo (P : DMPrefs) (θ σ z : ℝ) : ℝ := σ * (1 - θ) * P.surplus (qP P θ z)

/-- Nosal and Rocheteau (2011), eq. (8.26), p. 209, right side: a seller's expected payoff when
he invests, `σ(1 − θ)[u(q*) − c(q*)] − ζ`. -/
noncomputable def sellerYes (P : DMPrefs) (θ σ ζ : ℝ) : ℝ :=
  σ * (1 - θ) * P.surplus P.qstar - ζ

variable {σ i ζ : ℝ}

/-- Nosal and Rocheteau (2011), p. 209: the left side of (8.26) "equals `0` if `z = 0`". -/
theorem sellerNo_zero (θ σ : ℝ) : sellerNo P θ σ 0 = 0 := by
  rw [sellerNo, surplus_qP_zero, mul_zero]

/-- Nosal and Rocheteau (2011), p. 209: "the left side of (8.26) is increasing in `z`"
(nondecreasing on `ℝ`, strictly on `[0, z_θ(q*)]` by `surplus_qP_strictMonoOn`). -/
theorem sellerNo_monotone (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hσ : 0 ≤ σ) :
    Monotone (sellerNo P θ σ) := fun _ _ hxy =>
  mul_le_mul_of_nonneg_left (surplus_qP_monotone hθ0 hθ1 hxy) (mul_nonneg hσ (by linarith))

/-- Nosal and Rocheteau (2011), p. 209: the left side of (8.26) equals `σ(1 − θ)(u* − c*)` for
`z ≥ (1 − θ)u(q*) + θc(q*)`. -/
theorem sellerNo_of_le (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ℝ} (hz : zP P θ P.qstar ≤ z) :
    sellerNo P θ σ z = σ * (1 - θ) * P.surplus P.qstar := by
  rw [sellerNo, surplus_qP_of_le hθ0 hθ1 hz]

/-- Nosal and Rocheteau (2011), Fig. 8.5, p. 210: the buyer's gain from credit,
`θ[(u* − c*) − (u − c)(q(z))]`, is `θ/(1 − θ)` times the seller's gain
`(1 − θ)[(u* − c*) − (u − c)(q(z))]` (the hold-up problem). -/
theorem buyer_gain_eq (hθ1 : θ < 1) (z : ℝ) :
    θ * (P.surplus P.qstar - P.surplus (qP P θ z)) =
      θ / (1 - θ) * ((1 - θ) * (P.surplus P.qstar - P.surplus (qP P θ z))) := by
  have : (1 : ℝ) - θ ≠ 0 := by linarith
  field_simp

open Classical in
/-- Nosal and Rocheteau (2011), eq. (8.27), p. 209: the threshold `z_c ∈ (0, z_θ(q*))` solving
`u(q(z_c)) − c(q(z_c)) = u(q*) − c(q*) − ζ/(σ(1 − θ))` (`0` if there is none). -/
noncomputable def zc (P : DMPrefs) (θ σ ζ : ℝ) : ℝ :=
  if h : ∃ z, z ∈ Set.Ioo 0 (zP P θ P.qstar) ∧
      P.surplus (qP P θ z) = P.surplus P.qstar - ζ / (σ * (1 - θ)) then h.choose else 0

/-- Nosal and Rocheteau (2011), eq. (8.27), p. 209: for `θ ∈ (0, 1)`, `σ > 0` and `ζ > 0`, a
threshold `z_c ∈ (0, z_θ(q*))` solving (8.27) exists, and is unique, iff
`ζ < σ(1 − θ)(u* − c*)`. -/
theorem zc_existsUnique_iff (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ) :
    (∃! z, z ∈ Set.Ioo 0 (zP P θ P.qstar) ∧
      P.surplus (qP P θ z) = P.surplus P.qstar - ζ / (σ * (1 - θ))) ↔
      ζ < σ * (1 - θ) * P.surplus P.qstar := by
  have hk : 0 < σ * (1 - θ) := mul_pos hσ (by linarith)
  constructor
  · rintro ⟨z, ⟨hz, he⟩, -⟩
    have := surplus_qP_pos (P := P) hθ0.le hθ1.le hz.1
    rw [he, sub_pos, div_lt_iff₀ hk] at this
    linarith
  · intro hb
    set t := P.surplus P.qstar - ζ / (σ * (1 - θ)) with ht
    have ht0 : 0 < t := by
      rw [ht, sub_pos, div_lt_iff₀ hk]
      linarith
    have ht1 : t < P.surplus P.qstar := by
      rw [ht]
      linarith [div_pos hζ hk]
    have hab := (zP_qstar_pos (P := P) hθ0.le hθ1.le).le
    obtain ⟨z, hz, he⟩ := intermediate_value_Ioo hab
      (surplus_qP_continuous (P := P) hθ0.le hθ1.le).continuousOn
      (show t ∈ Set.Ioo (P.surplus (qP P θ 0)) (P.surplus (qP P θ (zP P θ P.qstar))) by
        rw [surplus_qP_zero, surplus_qP_of_le hθ0.le hθ1.le le_rfl]
        exact ⟨ht0, ht1⟩)
    refine ⟨z, ⟨hz, he⟩, fun w ⟨hw, hwe⟩ => ?_⟩
    exact (surplus_qP_strictMonoOn hθ0.le hθ1.le).injOn ⟨hw.1.le, hw.2.le⟩
      ⟨hz.1.le, hz.2.le⟩ (hwe.trans he.symm)

/-- Nosal and Rocheteau (2011), eq. (8.27), p. 209: if `0 < ζ < σ(1 − θ)(u* − c*)`, `z_c` lies
in `(0, z_θ(q*))` and solves (8.27). -/
theorem zc_spec (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) :
    zc P θ σ ζ ∈ Set.Ioo 0 (zP P θ P.qstar) ∧
      P.surplus (qP P θ (zc P θ σ ζ)) = P.surplus P.qstar - ζ / (σ * (1 - θ)) := by
  have h := ((zc_existsUnique_iff (P := P) hθ0 hθ1 hσ hζ).mpr hb).exists
  simp only [zc, h, ↓reduceDIte]
  exact h.choose_spec

/-- Nosal and Rocheteau (2011), eqs. (8.26)–(8.27), p. 209: the seller's net gain from
investing is `σ(1 − θ)[(u − c)(q(z_c)) − (u − c)(q(z))]`. -/
theorem sellerYes_sub_sellerNo (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) (z : ℝ) :
    sellerYes P θ σ ζ - sellerNo P θ σ z =
      σ * (1 - θ) * (P.surplus (qP P θ (zc P θ σ ζ)) - P.surplus (qP P θ z)) := by
  have h1 : (1 : ℝ) - θ ≠ 0 := by linarith
  have h2 : σ ≠ 0 := hσ.ne'
  rw [(zc_spec hθ0 hθ1 hσ hζ hb).2, sellerYes, sellerNo]
  field_simp

/-- Nosal and Rocheteau (2011), p. 209: sellers strictly prefer to invest iff buyers' real
balances are below the threshold, `z < z_c`. -/
theorem sellerNo_lt_iff (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) {z : ℝ} (hz : 0 ≤ z) :
    sellerNo P θ σ z < sellerYes P θ σ ζ ↔ z < zc P θ σ ζ := by
  have hk : 0 < σ * (1 - θ) := mul_pos hσ (by linarith)
  have hs := zc_spec (P := P) hθ0 hθ1 hσ hζ hb
  rw [← sub_pos, sellerYes_sub_sellerNo hθ0 hθ1 hσ hζ hb, mul_pos_iff_of_pos_left hk, sub_pos,
    lt_iff_surplus_qP_lt hθ0.le hθ1.le hz hs.1.1.le hs.1.2]

/-- Nosal and Rocheteau (2011), p. 209: sellers strictly prefer not to invest iff `z > z_c`. -/
theorem sellerYes_lt_iff (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) {z : ℝ} :
    sellerYes P θ σ ζ < sellerNo P θ σ z ↔ zc P θ σ ζ < z := by
  have hk : 0 < σ * (1 - θ) := mul_pos hσ (by linarith)
  have hs := zc_spec (P := P) hθ0 hθ1 hσ hζ hb
  rw [← sub_neg, sellerYes_sub_sellerNo hθ0 hθ1 hσ hζ hb, mul_neg_iff, sub_neg]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · by_contra hle
      exact absurd h (not_lt.mpr (surplus_qP_monotone hθ0.le hθ1.le (not_lt.mp hle)))
    · exact absurd hk (not_lt.mpr h.le)
  · intro h
    exact Or.inl ⟨hk, surplus_qP_lt_of_lt hθ0.le hθ1.le hs.1.1.le hs.1.2 h⟩

/-- Nosal and Rocheteau (2011), eq. (8.28), p. 209: the seller's best response: a measure
`Λ ∈ [0, 1]` of sellers invest, all of them if investing is strictly better, none if it is
strictly worse. -/
def SellerBR (P : DMPrefs) (θ σ ζ z Λ : ℝ) : Prop :=
  Λ ∈ Set.Icc 0 1 ∧ (sellerNo P θ σ z < sellerYes P θ σ ζ → Λ = 1) ∧
    (sellerYes P θ σ ζ < sellerNo P θ σ z → Λ = 0)

/-- Nosal and Rocheteau (2011), eq. (8.28), p. 209: for `0 < ζ < σ(1 − θ)(u* − c*)` the seller's
reaction function is the decreasing step function `Λ = 1` if `z < z_c`, `Λ ∈ [0, 1]` if
`z = z_c`, `Λ = 0` if `z > z_c`. -/
theorem sellerBR_iff (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) {z Λ : ℝ} (hz : 0 ≤ z) :
    SellerBR P θ σ ζ z Λ ↔ (z < zc P θ σ ζ ∧ Λ = 1) ∨ (z = zc P θ σ ζ ∧ Λ ∈ Set.Icc 0 1) ∨
      (zc P θ σ ζ < z ∧ Λ = 0) := by
  rw [SellerBR, sellerNo_lt_iff hθ0 hθ1 hσ hζ hb hz, sellerYes_lt_iff hθ0 hθ1 hσ hζ hb]
  constructor
  · rintro ⟨hΛ, h1, h2⟩
    rcases lt_trichotomy z (zc P θ σ ζ) with h | h | h
    · exact Or.inl ⟨h, h1 h⟩
    · exact Or.inr (Or.inl ⟨h, hΛ⟩)
    · exact Or.inr (Or.inr ⟨h, h2 h⟩)
  · rintro (⟨h, rfl⟩ | ⟨rfl, hΛ⟩ | ⟨h, rfl⟩)
    · exact ⟨⟨zero_le_one, le_rfl⟩, fun _ => rfl, fun h' => absurd (h.trans h') (lt_irrefl _)⟩
    · exact ⟨hΛ, fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (lt_irrefl _)⟩
    · exact ⟨⟨le_rfl, zero_le_one⟩, fun h' => absurd (h.trans h') (lt_irrefl _), fun _ => rfl⟩

/-- Nosal and Rocheteau (2011), p. 212: if `ζ > σ(1 − θ)(u* − c*)` "it is a strictly dominant
strategy for sellers not to invest": `sellerYes < sellerNo z` for every `z`. -/
theorem not_invest_dominant (hθ1 : θ ≤ 1) (hσ : 0 ≤ σ)
    (hb : σ * (1 - θ) * P.surplus P.qstar < ζ) (z : ℝ) :
    sellerYes P θ σ ζ < sellerNo P θ σ z := by
  have h2 : 0 ≤ sellerNo P θ σ z :=
    mul_nonneg (mul_nonneg hσ (by linarith)) (surplus_qP_nonneg θ z)
  rw [sellerYes]
  linarith

/-- Nosal and Rocheteau (2011), p. 212: if `ζ > σ(1 − θ)(u* − c*)` the seller's best response is
`Λ = 0` whatever `z`. -/
theorem sellerBR_iff_of_bound_lt (hθ1 : θ ≤ 1) (hσ : 0 ≤ σ)
    (hb : σ * (1 - θ) * P.surplus P.qstar < ζ) {z Λ : ℝ} :
    SellerBR P θ σ ζ z Λ ↔ Λ = 0 := by
  have h := not_invest_dominant (P := P) hθ1 hσ hb z
  constructor
  · rintro ⟨-, -, h2⟩
    exact h2 h
  · rintro rfl
    exact ⟨⟨le_rfl, zero_le_one⟩, fun h' => absurd (h.trans h') (lt_irrefl _), fun _ => rfl⟩

/-- Nosal and Rocheteau (2011), p. 212, the boundary case `ζ = σ(1 − θ)(u* − c*)` the book
leaves out: sellers strictly prefer not to invest if `z > 0` and are indifferent at `z = 0`. -/
theorem sellerBR_iff_of_eq_bound (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hb : ζ = σ * (1 - θ) * P.surplus P.qstar) {z Λ : ℝ} (hz : 0 ≤ z) :
    SellerBR P θ σ ζ z Λ ↔ (z = 0 ∧ Λ ∈ Set.Icc 0 1) ∨ (0 < z ∧ Λ = 0) := by
  have hk : 0 < σ * (1 - θ) := mul_pos hσ (by linarith)
  have hy : sellerYes P θ σ ζ = 0 := by rw [sellerYes, hb, sub_self]
  rw [SellerBR, hy]
  rcases hz.lt_or_eq with h | h
  · have hp : 0 < sellerNo P θ σ z := mul_pos hk (surplus_qP_pos hθ0.le hθ1.le h)
    constructor
    · rintro ⟨-, -, h2⟩
      exact Or.inr ⟨h, h2 hp⟩
    · rintro (⟨h', -⟩ | ⟨-, rfl⟩)
      · exact absurd h' h.ne'
      · exact ⟨⟨le_rfl, zero_le_one⟩, fun h' => absurd (h'.trans hp) (lt_irrefl _),
          fun _ => rfl⟩
  · subst h
    rw [sellerNo_zero]
    constructor
    · rintro ⟨hΛ, -, -⟩
      exact Or.inl ⟨rfl, hΛ⟩
    · rintro (⟨-, hΛ⟩ | ⟨h', -⟩)
      · exact ⟨hΛ, fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (lt_irrefl _)⟩
      · exact absurd h' (lt_irrefl _)

/-! ### The buyer's choice of real balances (8.29)–(8.31) -/

/-- Nosal and Rocheteau (2011), eq. (8.29), p. 210: the buyer's objective when a measure `Λ` of
sellers accept credit, `−iz + σ(1 − Λ)θ[u(q(z)) − c(q(z))] + σΛθ[u(q*) − c(q*)]`. -/
noncomputable def buyerObj (P : DMPrefs) (θ σ i Λ z : ℝ) : ℝ :=
  -i * z + σ * (1 - Λ) * θ * P.surplus (qP P θ z) + σ * Λ * θ * P.surplus P.qstar

/-- Nosal and Rocheteau (2011), eq. (8.29), p. 210: up to a constant, (8.29) is the core
proportional money-demand objective (4.30) with matching probability `σ(1 − Λ)`. -/
theorem buyerObj_eq (θ σ i Λ z : ℝ) :
    buyerObj P θ σ i Λ z =
      demandObj (propSb P θ) (σ * (1 - Λ)) i z + σ * Λ * θ * P.surplus P.qstar := by
  unfold buyerObj demandObj propSb
  ring

/-- Nosal and Rocheteau (2011), eq. (8.29), p. 210: the maximisers of (8.29) are those of the
core problem with matching probability `σ(1 − Λ)`. -/
theorem isMaxOn_buyerObj_iff {Λ z : ℝ} :
    IsMaxOn (buyerObj P θ σ i Λ) (Set.Ici 0) z ↔
      IsMaxOn (demandObj (propSb P θ) (σ * (1 - Λ)) i) (Set.Ici 0) z := by
  simp only [isMaxOn_iff, buyerObj_eq, add_le_add_iff_right]

/-- Nosal and Rocheteau (2011), p. 211: if every seller accepts credit (`Λ = 1`) and `i > 0`, the
buyer holds no real balances. -/
theorem isMaxOn_buyerObj_one_iff (hi : 0 < i) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (buyerObj P θ σ i 1) (Set.Ici 0) z ↔ z = 0 := by
  have hf : ∀ x, buyerObj P θ σ i 1 x = -i * x + σ * 1 * θ * P.surplus P.qstar := by
    intro x
    unfold buyerObj
    ring
  simp only [isMaxOn_iff, hf, Set.mem_Ici]
  constructor
  · intro h
    have := h 0 le_rfl
    refine le_antisymm ?_ hz
    nlinarith
  · rintro rfl x hx
    nlinarith

/-- Nosal and Rocheteau (2011), eq. (8.29), p. 210: for `θ ∈ (0, 1]`, `σ > 0`, `i > 0` and every
`Λ ∈ [0, 1]`, the buyer's problem has a unique solution. -/
theorem buyer_existsUnique (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) {Λ : ℝ}
    (hΛ : Λ ∈ Set.Icc 0 1) : ∃! z, 0 ≤ z ∧ IsMaxOn (buyerObj P θ σ i Λ) (Set.Ici 0) z := by
  rcases hΛ.2.lt_or_eq with h | rfl
  · simp only [isMaxOn_buyerObj_iff]
    exact prop_existsUnique_demand hθ0 hθ1 (mul_pos hσ (by linarith)) hi
  · refine ⟨0, ⟨le_rfl, (isMaxOn_buyerObj_one_iff hi le_rfl).mpr rfl⟩, fun y hy => ?_⟩
    exact (isMaxOn_buyerObj_one_iff hi hy.1).mp hy.2

open Classical in
/-- Nosal and Rocheteau (2011), eq. (8.29) and Fig. 8.4, p. 210: the buyer's reaction function
`z(Λ)`, the solution of (8.29) (`0` if there is none). -/
noncomputable def zB (P : DMPrefs) (θ σ i Λ : ℝ) : ℝ :=
  if h : ∃ z, 0 ≤ z ∧ IsMaxOn (buyerObj P θ σ i Λ) (Set.Ici 0) z then h.choose else 0

/-- Nosal and Rocheteau (2011), eq. (8.29), p. 210: `z(Λ)` solves (8.29). -/
theorem zB_spec (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) {Λ : ℝ}
    (hΛ : Λ ∈ Set.Icc 0 1) :
    0 ≤ zB P θ σ i Λ ∧ IsMaxOn (buyerObj P θ σ i Λ) (Set.Ici 0) (zB P θ σ i Λ) := by
  have h := (buyer_existsUnique (P := P) hθ0 hθ1 hσ hi hΛ).exists
  simp only [zB, h, ↓reduceDIte]
  exact h.choose_spec

/-- Nosal and Rocheteau (2011), eq. (8.29), p. 210: `z ≥ 0` solves (8.29) iff `z = z(Λ)`. -/
theorem isMaxOn_iff_eq_zB (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) {Λ z : ℝ}
    (hΛ : Λ ∈ Set.Icc 0 1) (hz : 0 ≤ z) :
    IsMaxOn (buyerObj P θ σ i Λ) (Set.Ici 0) z ↔ z = zB P θ σ i Λ := by
  constructor
  · intro h
    exact (buyer_existsUnique hθ0 hθ1 hσ hi hΛ).unique ⟨hz, h⟩ (zB_spec hθ0 hθ1 hσ hi hΛ)
  · rintro rfl
    exact (zB_spec hθ0 hθ1 hσ hi hΛ).2

/-- Nosal and Rocheteau (2011), p. 212: the critical measure of credit-accepting sellers,
`Λ_c = [σθ − (1 − θ)i]/(σθ)`. -/
noncomputable def lamC (θ σ i : ℝ) : ℝ := (σ * θ - (1 - θ) * i) / (σ * θ)

/-- Nosal and Rocheteau (2011), p. 212: the denominator of (8.31),
`σ(1 − Λ)θ − i(1 − θ)`, is nonpositive iff `Λ ≥ Λ_c`. -/
theorem wedge_nonpos_iff (hθ0 : 0 < θ) (hσ : 0 < σ) {Λ : ℝ} :
    σ * (1 - Λ) * θ - i * (1 - θ) ≤ 0 ↔ lamC θ σ i ≤ Λ := by
  rw [lamC, div_le_iff₀ (mul_pos hσ hθ0)]
  constructor <;> intro h <;> nlinarith

/-- Nosal and Rocheteau (2011), p. 212: `Λ_c ≤ 1` for `θ ≤ 1`, `i ≥ 0`. -/
theorem lamC_le_one (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 ≤ i) :
    lamC θ σ i ≤ 1 := by
  rw [lamC, div_le_one (mul_pos hσ hθ0)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 212: `Λ_c < 1` for `θ < 1`, `i > 0`. -/
theorem lamC_lt_one (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hi : 0 < i) :
    lamC θ σ i < 1 := by
  rw [lamC, div_lt_one (mul_pos hσ hθ0)]
  nlinarith [mul_pos (sub_pos.mpr hθ1) hi]

/-- Nosal and Rocheteau (2011), p. 212: "`Λ_c > 0` if `i < σθ/(1 − θ)`" (and only then). -/
theorem lamC_pos_iff (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) :
    0 < lamC θ σ i ↔ i < σ * θ / (1 - θ) := by
  rw [lamC, div_pos_iff_of_pos_right (mul_pos hσ hθ0), lt_div_iff₀ (by linarith : (0 : ℝ) < 1 - θ)]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 212: if the denominator of (8.31) is positive, `z = 0` does
not solve the money-demand problem (derivative-free: from `u'(0) = ∞` in the form
`c(q) < k u(q)` for small `q`). -/
theorem not_isMaxOn_zero (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {s : ℝ} (hs : 0 < s) (hi : 0 ≤ i)
    (hA : 0 < s * θ - i * (1 - θ)) :
    ¬ IsMaxOn (demandObj (propSb P θ) s i) (Set.Ici 0) 0 := by
  intro hmax
  have hB : 0 < (i + s) * θ := by positivity
  have hB' := hB.ne'
  obtain ⟨q, hq1, hq2⟩ := ((P.eventually_c_lt_mul_u (div_pos hA hB)).and
    (Ioo_mem_nhdsGT P.qstar_pos)).exists
  have hqm : q ∈ Set.Icc 0 P.qstar := ⟨hq2.1.le, hq2.2.le⟩
  have hmono := (zP_strictMonoOn (P := P) hθ0.le hθ1).monotoneOn
  have hz0 : 0 ≤ zP P θ q := by
    rw [← zP_zero (P := P) θ]
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hq2.1.le) hq2.1.le
  have hz1 : zP P θ q ≤ zP P θ P.qstar :=
    hmono (Set.mem_Ici.mpr hq2.1.le) (Set.mem_Ici.mpr P.qstar_pos.le) hq2.2.le
  have h1 := (isMaxOn_iff.mp hmax) (zP P θ q) hz0
  rw [demandObj_eq_propObj hθ0.le hθ1 hz0 hz1, qP_zP hθ0.le hθ1 hqm,
    demandObj_eq_propObj hθ0.le hθ1 le_rfl (zP_qstar_pos hθ0.le hθ1).le, qP_zero,
    propObj_eq_442, propObj_eq_442, P.u_zero, P.c_zero] at h1
  have e : (i + s) * θ * ((s * θ - i * (1 - θ)) / ((i + s) * θ) * P.u q) =
      (s * θ - i * (1 - θ)) * P.u q := by
    field_simp
  have hlt := mul_lt_mul_of_pos_left hq1 hB
  rw [e] at hlt
  linarith

/-- Nosal and Rocheteau (2011), p. 212: the buyer holds no real balances, `z(Λ) = 0`, iff
`Λ ≥ Λ_c = [σθ − (1 − θ)i]/(σθ)` (derivative-free). -/
theorem zB_eq_zero_iff (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) {Λ : ℝ}
    (hΛ : Λ ∈ Set.Icc 0 1) : zB P θ σ i Λ = 0 ↔ lamC θ σ i ≤ Λ := by
  have hspec := zB_spec (P := P) hθ0 hθ1 hσ hi hΛ
  rcases hΛ.2.lt_or_eq with h | h
  · have hs : 0 < σ * (1 - Λ) := mul_pos hσ (by linarith)
    rw [← wedge_nonpos_iff hθ0 hσ]
    constructor
    · intro h0
      by_contra hA
      push Not at hA
      have := hspec.2
      rw [h0, isMaxOn_buyerObj_iff] at this
      exact not_isMaxOn_zero hθ0 hθ1 hs hi.le hA this
    · intro hA
      have := hspec.2
      rw [isMaxOn_buyerObj_iff] at this
      exact (prop_isMaxOn_demand_zero_iff hθ0 hθ1 hs hi hA hspec.1).mp this
  · subst h
    exact ⟨fun _ => lamC_le_one hθ0 hθ1 hσ hi.le,
      fun _ => (isMaxOn_buyerObj_one_iff hi hspec.1).mp hspec.2⟩

/-- Nosal and Rocheteau (2011), p. 212: `z(Λ) > 0` iff `Λ < Λ_c`. -/
theorem zB_pos_iff (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) {Λ : ℝ}
    (hΛ : Λ ∈ Set.Icc 0 1) : 0 < zB P θ σ i Λ ↔ Λ < lamC θ σ i := by
  have h0 := (zB_spec (P := P) hθ0 hθ1 hσ hi hΛ).1
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := (zB_eq_zero_iff (P := P) hθ0 hθ1 hσ hi hΛ).mpr hle
    linarith
  · intro h
    rcases h0.lt_or_eq with h' | h'
    · exact h'
    · exact absurd ((zB_eq_zero_iff hθ0 hθ1 hσ hi hΛ).mp h'.symm) (not_le.mpr h)

/-- Nosal and Rocheteau (2011), p. 211: the buyer never holds more than `z_θ(q*)`. -/
theorem zB_le (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) {Λ : ℝ}
    (hΛ : Λ ∈ Set.Icc 0 1) : zB P θ σ i Λ ≤ zP P θ P.qstar := by
  have hspec := zB_spec (P := P) hθ0 hθ1 hσ hi hΛ
  rcases hΛ.2.lt_or_eq with h | h
  · have := hspec.2
    rw [isMaxOn_buyerObj_iff, demandObj_eq_reduced] at this
    exact le_sat_of_isMaxOn (propSb_surplusShape hθ0 hθ1) hi this
  · subst h
    rw [(isMaxOn_buyerObj_one_iff hi hspec.1).mp hspec.2]
    exact (zP_qstar_pos hθ0.le hθ1).le

/-- Nosal and Rocheteau (2011), p. 211 and Fig. 8.4: "the buyer's choice of real balances is
decreasing in `Λ`": `z(Λ)` is antitone on `[0, 1]` (revealed preference, derivative-free). -/
theorem zB_antitoneOn (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) :
    AntitoneOn (zB P θ σ i) (Set.Icc 0 1) := by
  intro Λ₁ h₁ Λ₂ h₂ h12
  rcases h12.lt_or_eq with hlt | heq
  swap
  · rw [heq]
  obtain ⟨hz1, hm1⟩ := zB_spec (P := P) hθ0 hθ1 hσ hi h₁
  obtain ⟨hz2, hm2⟩ := zB_spec (P := P) hθ0 hθ1 hσ hi h₂
  have hb2 := zB_le (P := P) hθ0 hθ1 hσ hi h₂
  have e1 := (isMaxOn_iff.mp hm1) _ hz2
  have e2 := (isMaxOn_iff.mp hm2) _ hz1
  simp only [buyerObj] at e1 e2
  have key : 0 ≤ σ * θ * (Λ₂ - Λ₁) * (P.surplus (qP P θ (zB P θ σ i Λ₁)) -
      P.surplus (qP P θ (zB P θ σ i Λ₂))) := by
    linarith
  have hpos : 0 < σ * θ * (Λ₂ - Λ₁) := mul_pos (mul_pos hσ hθ0) (sub_pos.mpr hlt)
  have hG := (mul_nonneg_iff_of_pos_left hpos).mp key
  by_contra hcon
  push Not at hcon
  have := surplus_qP_strictMonoOn (P := P) hθ0.le hθ1 ⟨hz1, (hcon.trans_le hb2).le⟩
    ⟨hz2, hb2⟩ hcon
  linarith

/-! ### First-order conditions (8.30)–(8.31) -/

/-- Nosal and Rocheteau (2011), eq. (8.30), p. 211: the numerator
`[σ(1 − Λ)θ − i(1 − θ)]u'(q) − [i + σ(1 − Λ)]θc'(q)`. -/
noncomputable def num830 (P : DMPrefs) (θ σ i Λ q : ℝ) : ℝ :=
  (σ * (1 - Λ) * θ - i * (1 - θ)) * deriv P.u q - (i + σ * (1 - Λ)) * θ * deriv P.c q

/-- Nosal and Rocheteau (2011), eq. (8.30), p. 211: the denominator
`(1 − θ)u'(q) + θc'(q) = z'(q)`. -/
noncomputable def den830 (P : DMPrefs) (θ q : ℝ) : ℝ :=
  (1 - θ) * deriv P.u q + θ * deriv P.c q

/-- Nosal and Rocheteau (2011), eq. (8.30), p. 211: the denominator is positive for `q > 0`. -/
theorem den830_pos (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    0 < den830 P θ q := by
  have hu := hS.deriv_u_pos hq
  have hc := hS.deriv_c_pos hq
  unfold den830
  nlinarith

/-- Nosal and Rocheteau (2011), eq. (8.30), p. 211: for `0 < z < z_θ(q*)` the objective (8.29) is
differentiable in `z` with derivative (8.30), numerator over denominator at `q = q(z)` (the
inverse-function rule for `q(z) = z_θ⁻¹(z)`). -/
theorem hasDerivAt_buyerObj (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {Λ z : ℝ}
    (hz : 0 < z) (hzb : z < zP P θ P.qstar) :
    HasDerivAt (buyerObj P θ σ i Λ)
      (num830 P θ σ i Λ (qP P θ z) / den830 P θ (qP P θ z)) z := by
  set q := qP P θ z with hqdef
  have hq : 0 < q := by
    have := qP_strictMonoOn (P := P) hθ0.le hθ1 ⟨le_rfl, (zP_qstar_pos hθ0.le hθ1).le⟩
      ⟨hz.le, hzb.le⟩ hz
    rwa [qP_zero] at this
  have hD := den830_pos hS hθ0 hθ1 hq
  have hu := (hS.u_differentiableAt q hq).hasDerivAt
  have hc := (hS.c_differentiableAt q hq).hasDerivAt
  have hzP : HasDerivAt (zP P θ) (den830 P θ q) q := by
    have h0 := (hc.const_mul θ).add (hu.const_mul (1 - θ))
    refine h0.congr_deriv ?_
    unfold den830
    ring
  have hfg : ∀ᶠ y in 𝓝 z, zP P θ (qP P θ y) = y := by
    filter_upwards [Ioo_mem_nhds hz hzb] with y hy
    exact zP_qP_of_le hθ0.le hθ1 hy.1.le hy.2.le
  have hqP : HasDerivAt (qP P θ) (den830 P θ q)⁻¹ z :=
    HasDerivAt.of_local_left_inverse (qP_continuous hθ0.le hθ1).continuousAt hzP hD.ne' hfg
  have hsurp : HasDerivAt P.surplus (deriv P.u q - deriv P.c q) q := HasDerivAt.sub hu hc
  have hcomp := hsurp.comp z hqP
  have h1 : HasDerivAt (fun y => -i * y) (-i * 1) z := (hasDerivAt_id' z).const_mul (-i)
  have h3 := (HasDerivAt.add h1 (hcomp.const_mul (σ * (1 - Λ) * θ))).add_const
    (σ * Λ * θ * P.surplus P.qstar)
  refine h3.congr_deriv ?_
  unfold num830
  field_simp
  unfold den830
  ring

/-- Nosal and Rocheteau (2011), eq. (8.30), p. 211: if `Λ ≥ Λ_c` the numerator of (8.30) is
negative at every `q > 0`, so the marginal value of real balances is negative and `z = 0`. -/
theorem num830_neg (hS : P.Smooth) (hθ0 : 0 < θ) (hσ : 0 < σ) (hi : 0 < i) {Λ : ℝ}
    (hΛ : Λ ≤ 1) (hc : lamC θ σ i ≤ Λ) {q : ℝ} (hq : 0 < q) : num830 P θ σ i Λ q < 0 := by
  have hA := (wedge_nonpos_iff (i := i) hθ0 hσ).mpr hc
  have hu := hS.deriv_u_pos hq
  have hcd := hS.deriv_c_pos hq
  have hB : 0 < (i + σ * (1 - Λ)) * θ := mul_pos (by nlinarith) hθ0
  unfold num830
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hA hu.le, mul_pos hB hcd]

/-- Nosal and Rocheteau (2011), p. 212: for `Λ < Λ_c` the denominator of (8.31) is positive. -/
theorem wedge_pos_of_lt (hθ0 : 0 < θ) (hσ : 0 < σ) {Λ : ℝ} (hlt : Λ < lamC θ σ i) :
    0 < σ * (1 - Λ) * θ - i * (1 - θ) := by
  by_contra h
  push Not at h
  exact absurd ((wedge_nonpos_iff hθ0 hσ).mp h) (not_le.mpr hlt)

/-- Nosal and Rocheteau (2011), eq. (8.31), p. 211: for `Λ < Λ_c` the buyer's real balances are
`z(Λ) = z_θ(q)` with `q` the core proportional quantity at matching probability `σ(1 − Λ)`. -/
theorem zB_eq_of_lt (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i)
    {Λ : ℝ} (hΛ : Λ ∈ Set.Icc 0 1) (hlt : Λ < lamC θ σ i) :
    zB P θ σ i Λ = zP P θ (qProp P θ (σ * (1 - Λ)) i) := by
  have hΛ1 : Λ < 1 := hlt.trans_le (lamC_le_one hθ0 hθ1 hσ hi.le)
  have hs : 0 < σ * (1 - Λ) := mul_pos hσ (by linarith)
  have hA := wedge_pos_of_lt (i := i) hθ0 hσ hlt
  have hspec := zB_spec (P := P) hθ0 hθ1 hσ hi hΛ
  have := hspec.2
  rw [isMaxOn_buyerObj_iff] at this
  exact (prop_isMaxOn_demand_iff hS hθ0 hθ1 hs hi hA hspec.1).mp this

/-- Nosal and Rocheteau (2011), eq. (8.31), p. 211: for `Λ < Λ_c`, `q(z(Λ))` is the core
proportional quantity, in `(0, q*)`. -/
theorem qP_zB (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i)
    {Λ : ℝ} (hΛ : Λ ∈ Set.Icc 0 1) (hlt : Λ < lamC θ σ i) :
    qP P θ (zB P θ σ i Λ) = qProp P θ (σ * (1 - Λ)) i ∧
      qProp P θ (σ * (1 - Λ)) i ∈ Set.Ioo 0 P.qstar := by
  have hm := qProp_mem (θ := θ) (σ := σ * (1 - Λ)) hS hi (wedge_pos_of_lt hθ0 hσ hlt)
  rw [zB_eq_of_lt hS hθ0 hθ1 hσ hi hΛ hlt]
  exact ⟨qP_zP hθ0.le hθ1 ⟨hm.1.le, hm.2.le⟩, hm⟩

/-- Nosal and Rocheteau (2011), eq. (8.31), p. 211: for `Λ < Λ_c`,
`u'(q)/c'(q) = [i + σ(1 − Λ)]θ/([i + σ(1 − Λ)]θ − i)` at `q = q(z(Λ))`. -/
theorem ratio_eq_831 (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i)
    {Λ : ℝ} (hΛ : Λ ∈ Set.Icc 0 1) (hlt : Λ < lamC θ σ i) :
    ratio P (qP P θ (zB P θ σ i Λ)) = (i + σ * (1 - Λ)) * θ / ((i + σ * (1 - Λ)) * θ - i) := by
  rw [(qP_zB hS hθ0 hθ1 hσ hi hΛ hlt).1, ratio_qProp hS hi (wedge_pos_of_lt hθ0 hσ hlt)]
  congr 1
  ring

/-- Nosal and Rocheteau (2011), eq. (8.30), p. 211: "(8.30) holds with an equality if `z > 0`":
for `Λ < Λ_c`, `z(Λ) ∈ (0, z_θ(q*))` and the derivative (8.30) vanishes there, so its numerator
is `0`. -/
theorem numerator_830_eq_zero (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ)
    (hi : 0 < i) {Λ : ℝ} (hΛ : Λ ∈ Set.Icc 0 1) (hlt : Λ < lamC θ σ i) :
    zB P θ σ i Λ ∈ Set.Ioo 0 (zP P θ P.qstar) ∧
      num830 P θ σ i Λ (qP P θ (zB P θ σ i Λ)) = 0 := by
  have hq := qP_zB (P := P) hS hθ0 hθ1 hσ hi hΛ hlt
  have hmono := zP_strictMonoOn (P := P) hθ0.le hθ1
  have hmem : zB P θ σ i Λ ∈ Set.Ioo 0 (zP P θ P.qstar) := by
    rw [zB_eq_of_lt hS hθ0 hθ1 hσ hi hΛ hlt]
    refine ⟨?_, hmono (Set.mem_Ici.mpr hq.2.1.le) (Set.mem_Ici.mpr P.qstar_pos.le) hq.2.2⟩
    rw [← zP_zero (P := P) θ]
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hq.2.1.le) hq.2.1
  refine ⟨hmem, ?_⟩
  have hd := hasDerivAt_buyerObj (σ := σ) (i := i) (Λ := Λ) hS hθ0 hθ1 hmem.1 hmem.2
  have hmax := (zB_spec (P := P) hθ0 hθ1 hσ hi hΛ).2
  have hloc := hmax.isLocalMax (Ici_mem_nhds hmem.1)
  have h0 := hloc.hasDerivAt_eq_zero hd
  have hD := den830_pos hS hθ0 hθ1 (hq.1 ▸ hq.2.1)
  rwa [div_eq_zero_iff, or_iff_left hD.ne'] at h0

/-- Nosal and Rocheteau (2011), p. 211: "the right side of (8.31) is increasing with `Λ`", on
`Λ < Λ_c` where its denominator is positive. -/
theorem rhs831_strictMonoOn (hθ0 : 0 < θ) (hσ : 0 < σ) (hi : 0 < i) :
    StrictMonoOn (fun Λ => (i + σ * (1 - Λ)) * θ / ((i + σ * (1 - Λ)) * θ - i))
      (Set.Iio (lamC θ σ i)) := by
  intro Λ₁ h₁ Λ₂ h₂ h12
  have hA₁ := wedge_pos_of_lt (i := i) hθ0 hσ h₁
  have hA₂ := wedge_pos_of_lt (i := i) hθ0 hσ h₂
  have e₁ : (i + σ * (1 - Λ₁)) * θ - i = σ * (1 - Λ₁) * θ - i * (1 - θ) := by ring
  have e₂ : (i + σ * (1 - Λ₂)) * θ - i = σ * (1 - Λ₂) * θ - i * (1 - θ) := by ring
  simp only
  rw [e₁, e₂, div_lt_div_iff₀ hA₁ hA₂]
  have : 0 < σ * θ * (Λ₂ - Λ₁) := mul_pos (mul_pos hσ hθ0) (sub_pos.mpr h12)
  nlinarith

/-- Nosal and Rocheteau (2011), p. 211 and Fig. 8.4: "an increase in `Λ` will decrease `q`, and
hence `z`": with derivatives, `z(Λ)` is strictly decreasing on `[0, Λ_c]`. -/
theorem zB_strictAntiOn (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ)
    (hi : 0 < i) : StrictAntiOn (zB P θ σ i) (Set.Icc 0 (lamC θ σ i)) := by
  have hc1 := lamC_le_one hθ0 hθ1 hσ hi.le
  intro Λ₁ h₁ Λ₂ h₂ h12
  have hm₁ : Λ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨h₁.1, h₁.2.trans hc1⟩
  have hm₂ : Λ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨h₂.1, h₂.2.trans hc1⟩
  have hl₁ : Λ₁ < lamC θ σ i := h12.trans_le h₂.2
  rcases h₂.2.lt_or_eq with hl₂ | hl₂
  · rw [zB_eq_of_lt hS hθ0 hθ1 hσ hi hm₁ hl₁, zB_eq_of_lt hS hθ0 hθ1 hσ hi hm₂ hl₂]
    have hA₁ := wedge_pos_of_lt (i := i) hθ0 hσ hl₁
    have hA₂ := wedge_pos_of_lt (i := i) hθ0 hσ hl₂
    have hq₂ := qProp_mem (P := P) (θ := θ) (σ := σ * (1 - Λ₂)) hS hi hA₂
    have hq₁ := qProp_mem (P := P) (θ := θ) (σ := σ * (1 - Λ₁)) hS hi hA₁
    refine zP_strictMonoOn hθ0.le hθ1 (Set.mem_Ici.mpr hq₂.1.le) (Set.mem_Ici.mpr hq₁.1.le) ?_
    unfold qProp
    refine qD_strictAntiOn hS one_pos (div_pos hi hA₁) (div_pos hi hA₂) ?_
    refine div_lt_div_of_pos_left hi hA₂ ?_
    nlinarith [mul_pos (mul_pos hσ hθ0) (sub_pos.mpr h12)]
  · have h0 : zB P θ σ i Λ₂ = 0 := (zB_eq_zero_iff hθ0 hθ1 hσ hi hm₂).mpr hl₂.ge
    rw [h0]
    exact (zB_pos_iff hθ0 hθ1 hσ hi hm₁).mpr hl₁

/-! ### Equilibria -/

/-- Nosal and Rocheteau (2011), p. 212: a stationary symmetric equilibrium is a pair `(z, Λ)`
solving (8.28) (sellers' best response) and (8.29) (buyers' best response). -/
def IsEquilibrium (P : DMPrefs) (θ σ i ζ Λ z : ℝ) : Prop :=
  0 ≤ z ∧ SellerBR P θ σ ζ z Λ ∧ IsMaxOn (buyerObj P θ σ i Λ) (Set.Ici 0) z

/-- Nosal and Rocheteau (2011), p. 212: `(z, Λ)` is an equilibrium iff `Λ` is a seller best
response to `z` and `z = z(Λ)`. -/
theorem isEquilibrium_iff (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) {Λ z : ℝ} :
    IsEquilibrium P θ σ i ζ Λ z ↔ SellerBR P θ σ ζ z Λ ∧ z = zB P θ σ i Λ := by
  constructor
  · rintro ⟨hz, hs, hm⟩
    exact ⟨hs, (isMaxOn_iff_eq_zB hθ0 hθ1 hσ hi hs.1 hz).mp hm⟩
  · rintro ⟨hs, rfl⟩
    exact ⟨(zB_spec hθ0 hθ1 hσ hi hs.1).1, hs, (zB_spec hθ0 hθ1 hσ hi hs.1).2⟩

/-- Nosal and Rocheteau (2011), p. 212, case (a): if `ζ > σ(1 − θ)(u* − c*)` there is a unique
equilibrium, `Λ = 0` and `z = z_0 = z(0)`. -/
theorem isEquilibrium_iff_of_bound_lt (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i)
    (hb : σ * (1 - θ) * P.surplus P.qstar < ζ) {Λ z : ℝ} :
    IsEquilibrium P θ σ i ζ Λ z ↔ Λ = 0 ∧ z = zB P θ σ i 0 := by
  rw [isEquilibrium_iff hθ0 hθ1 hσ hi, sellerBR_iff_of_bound_lt hθ1 hσ.le hb]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- Nosal and Rocheteau (2011), p. 211: with all sellers accepting credit the buyer holds no
money, `z(1) = 0`. -/
theorem zB_one (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) : zB P θ σ i 1 = 0 :=
  (zB_eq_zero_iff hθ0 hθ1 hσ hi ⟨zero_le_one, le_rfl⟩).mpr (lamC_le_one hθ0 hθ1 hσ hi.le)

/-- Nosal and Rocheteau (2011), p. 212: for `0 < ζ < σ(1 − θ)(u* − c*)` the pure credit
allocation `Λ = 1`, `z = 0` is always an equilibrium. -/
theorem isEquilibrium_one_zero (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hi : 0 < i)
    (hζ : 0 < ζ) (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) : IsEquilibrium P θ σ i ζ 1 0 := by
  rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff hθ0 hθ1 hσ hζ hb le_rfl,
    zB_one hθ0 hθ1.le hσ hi]
  exact ⟨Or.inl ⟨(zc_spec hθ0 hθ1 hσ hζ hb).1.1, rfl⟩, rfl⟩

/-- Nosal and Rocheteau (2011), p. 212: if `z_0 > z_c` the pure monetary allocation `Λ = 0`,
`z = z_0` is an equilibrium. -/
theorem isEquilibrium_zero_z0 (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hi : 0 < i)
    (hζ : 0 < ζ) (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) (hz : zc P θ σ ζ < zB P θ σ i 0) :
    IsEquilibrium P θ σ i ζ 0 (zB P θ σ i 0) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [isEquilibrium_iff hθ0 hθ1.le hσ hi,
    sellerBR_iff hθ0 hθ1 hσ hζ hb (zB_spec hθ0 hθ1.le hσ hi h0).1]
  exact ⟨Or.inr (Or.inr ⟨hz, rfl⟩), rfl⟩

/-- Nosal and Rocheteau (2011), (8.25), p. 208: for `0 < z < z_θ(q*)`, `q(z) ∈ (0, q*)`. -/
theorem qP_mem_Ioo (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {z : ℝ} (hz : 0 < z)
    (hzb : z < zP P θ P.qstar) : qP P θ z ∈ Set.Ioo 0 P.qstar := by
  refine ⟨?_, qP_lt_qstar hθ0.le hθ1 hz.le hzb⟩
  have := qP_strictMonoOn (P := P) hθ0.le hθ1 ⟨le_rfl, (zP_qstar_pos hθ0.le hθ1).le⟩
    ⟨hz.le, hzb.le⟩ hz
  rwa [qP_zero] at this

/-- Nosal and Rocheteau (2011), Fig. 8.4, p. 210: with derivatives, every level `w ∈ (0, z_0)` is
attained by the buyer's reaction function at some `Λ ∈ (0, 1)` with `Λ < Λ_c` (explicit
inversion of (8.31); unique by `zB_strictAntiOn`). -/
theorem exists_zB_eq (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i)
    {w : ℝ} (hw0 : 0 < w) (hw : w < zB P θ σ i 0) :
    ∃ Λ ∈ Set.Ioo (0 : ℝ) 1, Λ < lamC θ σ i ∧ zB P θ σ i Λ = w := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc0 : 0 < lamC θ σ i := (zB_pos_iff hθ0 hθ1 hσ hi h0).mp (hw0.trans hw)
  have hwb : w < zP P θ P.qstar := hw.trans_le (zB_le hθ0 hθ1 hσ hi h0)
  have hqc := qP_mem_Ioo (P := P) hθ0 hθ1 hw0 hwb
  obtain ⟨hκ, hqκ⟩ := qD_iq hS one_pos hqc.1 hqc.2
  set κ := iq P 1 (qP P θ w) with hκdef
  set s' := (i / κ + i * (1 - θ)) / θ with hs'def
  have hs'pos : 0 < s' := div_pos (by nlinarith [div_pos hi hκ]) hθ0
  have hwed : s' * θ - i * (1 - θ) = i / κ := by
    rw [hs'def]
    field_simp
    ring
  have hA0 := wedge_pos_of_lt (i := i) hθ0 hσ hc0
  rw [sub_zero, mul_one] at hA0
  have hz0 := zB_eq_of_lt hS hθ0 hθ1 hσ hi h0 hc0
  rw [sub_zero, mul_one] at hz0
  have hlt_q : qD P 1 κ < qD P 1 (i / (σ * θ - i * (1 - θ))) := by
    have hq0 := qProp_mem (P := P) (θ := θ) (σ := σ) hS hi hA0
    by_contra hle
    push Not at hle
    have := (zP_strictMonoOn (P := P) hθ0.le hθ1).monotoneOn (Set.mem_Ici.mpr hq0.1.le)
      (Set.mem_Ici.mpr hqc.1.le) (by rw [← hqκ]; exact hle)
    rw [← hz0, zP_qP_of_le hθ0.le hθ1 hw0.le hwb.le] at this
    exact absurd hw (not_lt.mpr this)
  have hrate : i / (σ * θ - i * (1 - θ)) < κ := by
    by_contra hle
    push Not at hle
    exact absurd hlt_q (not_lt.mpr ((qD_strictAntiOn hS one_pos).antitoneOn hκ
      (div_pos hi hA0) hle))
  have hs'σ : s' < σ := by
    have : i / κ < σ * θ - i * (1 - θ) := by
      rw [div_lt_iff₀ hκ]
      rw [div_lt_iff₀ hA0] at hrate
      linarith
    nlinarith
  refine ⟨1 - s' / σ, ⟨?_, ?_⟩, ?_⟩
  · rw [sub_pos, div_lt_one hσ]
    exact hs'σ
  · linarith [div_pos hs'pos hσ]
  have he : σ * (1 - (1 - s' / σ)) = s' := by
    field_simp
    ring
  have hlt : 1 - s' / σ < lamC θ σ i := by
    by_contra hle
    push Not at hle
    have := (wedge_nonpos_iff (i := i) hθ0 hσ).mpr hle
    rw [he, hwed] at this
    linarith [div_pos hi hκ]
  refine ⟨hlt, ?_⟩
  have hmem : 1 - s' / σ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by rw [sub_nonneg, div_le_one hσ]; exact hs'σ.le, by linarith [div_pos hs'pos hσ]⟩
  rw [zB_eq_of_lt hS hθ0 hθ1 hσ hi hmem hlt, he, qProp, hwed, div_div_cancel₀ hi.ne', hqκ,
    zP_qP_of_le hθ0.le hθ1 hw0.le hwb.le]

/-- Nosal and Rocheteau (2011), p. 212, case (b): if `0 < ζ < σ(1 − θ)(u* − c*)` and
`z_0 > z_c`, the equilibria are exactly the pure monetary `(Λ, z) = (0, z_0)`, the pure credit
`(1, 0)` and a mixed `(Λ_m, z_c)` with `Λ_m ∈ (0, 1)`. -/
theorem equilibria_eq_three (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hi : 0 < i) (hζ : 0 < ζ) (hb : ζ < σ * (1 - θ) * P.surplus P.qstar)
    (hz : zc P θ σ ζ < zB P θ σ i 0) :
    ∃ Λm ∈ Set.Ioo (0 : ℝ) 1, {p : ℝ × ℝ | IsEquilibrium P θ σ i ζ p.1 p.2} =
      {((0 : ℝ), zB P θ σ i 0), ((1 : ℝ), (0 : ℝ)), (Λm, zc P θ σ ζ)} := by
  have hzc := zc_spec (P := P) hθ0 hθ1 hσ hζ hb
  obtain ⟨Λm, hΛm, hlm, hzm⟩ := exists_zB_eq hS hθ0 hθ1.le hσ hi hzc.1.1 hz
  refine ⟨Λm, hΛm, ?_⟩
  ext ⟨Λ, z⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro he
    have hz0 := he.1
    rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff hθ0 hθ1 hσ hζ hb hz0] at he
    obtain ⟨hsel, rfl⟩ := he
    rcases hsel with ⟨-, rfl⟩ | ⟨heq, hΛ⟩ | ⟨-, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, zB_one hθ0 hθ1.le hσ hi⟩)
    · refine Or.inr (Or.inr ⟨?_, heq⟩)
      have hl : Λ < lamC θ σ i := (zB_pos_iff hθ0 hθ1.le hσ hi hΛ).mp (heq ▸ hzc.1.1)
      exact (zB_strictAntiOn hS hθ0 hθ1.le hσ hi).injOn ⟨hΛ.1, hl.le⟩
        ⟨hΛm.1.le, hlm.le⟩ (heq.trans hzm.symm)
    · exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isEquilibrium_zero_z0 hθ0 hθ1 hσ hi hζ hb hz
    · exact isEquilibrium_one_zero hθ0 hθ1 hσ hi hζ hb
    · rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff hθ0 hθ1 hσ hζ hb hzc.1.1.le]
      exact ⟨Or.inr (Or.inl ⟨rfl, hΛm.1.le, hΛm.2.le⟩), hzm.symm⟩

/-- Nosal and Rocheteau (2011), p. 212 and Fig. 8.4: "the buyers' and sellers' reaction
functions intersect three times": in case (b) there are exactly three equilibria. -/
theorem equilibria_ncard_three (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hi : 0 < i) (hζ : 0 < ζ) (hb : ζ < σ * (1 - θ) * P.surplus P.qstar)
    (hz : zc P θ σ ζ < zB P θ σ i 0) :
    {p : ℝ × ℝ | IsEquilibrium P θ σ i ζ p.1 p.2}.ncard = 3 := by
  obtain ⟨Λm, hΛm, he⟩ := equilibria_eq_three hS hθ0 hθ1 hσ hi hζ hb hz
  rw [he, Set.ncard_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · intro h
    have := congrArg Prod.fst h
    simp only at this
    norm_num at this
  · intro h
    have := congrArg Prod.fst h
    simp only at this
    exact absurd this hΛm.1.ne
  · intro h
    have := congrArg Prod.fst h
    simp only at this
    exact absurd this hΛm.2.ne'

/-- Nosal and Rocheteau (2011), p. 213, case (c): if `0 < ζ < σ(1 − θ)(u* − c*)` and
`z_0 < z_c`, the unique equilibrium is pure credit, `Λ = 1`, `z = 0` (derivative-free). -/
theorem isEquilibrium_iff_of_z0_lt (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hi : 0 < i)
    (hζ : 0 < ζ) (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) (hz : zB P θ σ i 0 < zc P θ σ ζ)
    {Λ z : ℝ} : IsEquilibrium P θ σ i ζ Λ z ↔ Λ = 1 ∧ z = 0 := by
  constructor
  · intro he
    have hz0 := he.1
    rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff hθ0 hθ1 hσ hζ hb hz0] at he
    obtain ⟨hsel, rfl⟩ := he
    rcases hsel with ⟨-, rfl⟩ | ⟨heq, hΛ⟩ | ⟨h, rfl⟩
    · exact ⟨rfl, zB_one hθ0 hθ1.le hσ hi⟩
    · have := zB_antitoneOn (P := P) hθ0 hθ1.le hσ hi ⟨le_rfl, zero_le_one⟩ hΛ hΛ.1
      linarith
    · linarith
  · rintro ⟨rfl, rfl⟩
    exact isEquilibrium_one_zero hθ0 hθ1 hσ hi hζ hb

/-- Nosal and Rocheteau (2011), p. 212, the boundary case `ζ = σ(1 − θ)(u* − c*)` the book
omits: the equilibria are `(Λ, 0)` for every `Λ ∈ [max(0, Λ_c), 1]`, together with `(0, z_0)`
when `z_0 > 0`. -/
theorem isEquilibrium_iff_of_eq_bound (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hi : 0 < i)
    (hb : ζ = σ * (1 - θ) * P.surplus P.qstar) {Λ z : ℝ} :
    IsEquilibrium P θ σ i ζ Λ z ↔ (z = 0 ∧ Λ ∈ Set.Icc 0 1 ∧ lamC θ σ i ≤ Λ) ∨
      (0 < zB P θ σ i 0 ∧ Λ = 0 ∧ z = zB P θ σ i 0) := by
  constructor
  · intro he
    have hz0 := he.1
    rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff_of_eq_bound hθ0 hθ1 hσ hb hz0] at he
    obtain ⟨hsel, rfl⟩ := he
    rcases hsel with ⟨h0, hΛ⟩ | ⟨hpos, rfl⟩
    · exact Or.inl ⟨h0, hΛ, (zB_eq_zero_iff hθ0 hθ1.le hσ hi hΛ).mp h0⟩
    · exact Or.inr ⟨hpos, rfl, rfl⟩
  · rintro (⟨rfl, hΛ, hc⟩ | ⟨hpos, rfl, rfl⟩)
    · rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff_of_eq_bound hθ0 hθ1 hσ hb le_rfl]
      exact ⟨Or.inl ⟨rfl, hΛ⟩, ((zB_eq_zero_iff hθ0 hθ1.le hσ hi hΛ).mpr hc).symm⟩
    · rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff_of_eq_bound hθ0 hθ1 hσ hb hpos.le]
      exact ⟨Or.inr ⟨hpos, rfl⟩, rfl⟩

/-- Nosal and Rocheteau (2011), p. 212, the boundary case `ζ = σ(1 − θ)(u* − c*)`: there are
infinitely many equilibria (the book's "unique equilibrium" for `ζ > …` fails at equality). -/
theorem equilibria_infinite_of_eq_bound (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hi : 0 < i)
    (hb : ζ = σ * (1 - θ) * P.surplus P.qstar) :
    {p : ℝ × ℝ | IsEquilibrium P θ σ i ζ p.1 p.2}.Infinite := by
  have hlt : max 0 (lamC θ σ i) < 1 := max_lt one_pos (lamC_lt_one hθ0 hθ1 hσ hi)
  have hinf : ((fun Λ : ℝ => (Λ, (0 : ℝ))) '' Set.Icc (max 0 (lamC θ σ i)) 1).Infinite :=
    (Set.Icc_infinite hlt).image fun a _ b _ h => congrArg Prod.fst h
  refine hinf.mono ?_
  rintro _ ⟨Λ, hΛ, rfl⟩
  exact (isEquilibrium_iff_of_eq_bound hθ0 hθ1 hσ hi hb).mpr
    (Or.inl ⟨rfl, ⟨(le_max_left _ _).trans hΛ.1, hΛ.2⟩, (le_max_right _ _).trans hΛ.1⟩)

/-- Nosal and Rocheteau (2011), p. 212, the boundary case `z_0 = z_c` the book omits: exactly two
equilibria, `(1, 0)` and `(0, z_c)`. -/
theorem isEquilibrium_iff_of_z0_eq (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hi : 0 < i) (hζ : 0 < ζ) (hb : ζ < σ * (1 - θ) * P.surplus P.qstar)
    (hz : zB P θ σ i 0 = zc P θ σ ζ) {Λ z : ℝ} :
    IsEquilibrium P θ σ i ζ Λ z ↔ (Λ = 1 ∧ z = 0) ∨ (Λ = 0 ∧ z = zc P θ σ ζ) := by
  have hzc := zc_spec (P := P) hθ0 hθ1 hσ hζ hb
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc0 : 0 < lamC θ σ i := (zB_pos_iff hθ0 hθ1.le hσ hi h0).mp (hz ▸ hzc.1.1)
  constructor
  · intro he
    have hz0 := he.1
    rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff hθ0 hθ1 hσ hζ hb hz0] at he
    obtain ⟨hsel, rfl⟩ := he
    rcases hsel with ⟨-, rfl⟩ | ⟨heq, hΛ⟩ | ⟨h, rfl⟩
    · exact Or.inl ⟨rfl, zB_one hθ0 hθ1.le hσ hi⟩
    · refine Or.inr ⟨?_, heq⟩
      have hl : Λ < lamC θ σ i := (zB_pos_iff hθ0 hθ1.le hσ hi hΛ).mp (heq ▸ hzc.1.1)
      exact (zB_strictAntiOn hS hθ0 hθ1.le hσ hi).injOn ⟨hΛ.1, hl.le⟩ ⟨le_rfl, hc0.le⟩
        (heq.trans hz.symm)
    · linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isEquilibrium_one_zero hθ0 hθ1 hσ hi hζ hb
    · rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff hθ0 hθ1 hσ hζ hb hzc.1.1.le]
      exact ⟨Or.inr (Or.inl ⟨rfl, h0⟩), hz.symm⟩

/-- Nosal and Rocheteau (2011), p. 212: "if `z_0 > z_c`, which happens if `i` is sufficiently
low": for `0 < ζ < σ(1 − θ)(u* − c*)`, `z_0(i) > z_c` for all small `i > 0` (`z_c` does not
depend on `i`, and `z_0(i) → z_θ(q*)`). -/
theorem eventually_zc_lt_z0 (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hζ : 0 < ζ) (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) :
    ∀ᶠ i in 𝓝[>] 0, zc P θ σ ζ < zB P θ σ i 0 := by
  have hzc := zc_spec (P := P) hθ0 hθ1 hσ hζ hb
  have hcont : ContinuousAt (zP P θ) P.qstar :=
    (zP_continuousOn θ).continuousAt (Ici_mem_nhds P.qstar_pos)
  have hlim := hcont.tendsto.comp (tendsto_qProp (P := P) hS hθ0 hσ)
  have hev := hlim.eventually_const_lt hzc.1.2
  have hpos : 0 < σ * θ / (1 - θ) := div_pos (mul_pos hσ hθ0) (by linarith)
  filter_upwards [hev, Ioo_mem_nhdsGT hpos] with i h1 h2
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc : (0 : ℝ) < lamC θ σ i := (lamC_pos_iff hθ0 hθ1 hσ).mpr h2.2
  rw [zB_eq_of_lt hS hθ0 hθ1.le hσ h2.1 h0 hc, sub_zero, mul_one]
  exact h1

/-- Nosal and Rocheteau (2011), p. 213: "provided that the increase in the inflation rate is
sufficiently large, `z_0 < z_c`": for `i ≥ σθ/(1 − θ)`, `z_0 = 0 < z_c`. -/
theorem z0_lt_zc_of_le (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) (hi : σ * θ / (1 - θ) ≤ i) :
    zB P θ σ i 0 < zc P θ σ ζ := by
  have hi0 : 0 < i := (div_pos (mul_pos hσ hθ0) (by linarith)).trans_le hi
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc : lamC θ σ i ≤ 0 := not_lt.mp fun h => absurd ((lamC_pos_iff hθ0 hθ1 hσ).mp h)
    (not_lt.mpr hi)
  rw [(zB_eq_zero_iff hθ0 hθ1.le hσ hi0 h0).mpr hc]
  exact (zc_spec hθ0 hθ1 hσ hζ hb).1.1

/-! ### Welfare -/

/-- Nosal and Rocheteau (2011), p. 213: social welfare
`W = σΛ[u(q*) − c(q*)] + σ(1 − Λ)[u(q(z)) − c(q(z))] − Λζ`. -/
noncomputable def welfare (P : DMPrefs) (θ σ ζ Λ z : ℝ) : ℝ :=
  σ * Λ * P.surplus P.qstar + σ * (1 - Λ) * P.surplus (qP P θ z) - Λ * ζ

/-- Nosal and Rocheteau (2011), p. 213: in the pure monetary equilibrium
`W_0 = σ[u(q(z_0)) − c(q(z_0))]`. -/
theorem welfare_zero (θ σ ζ z : ℝ) :
    welfare P θ σ ζ 0 z = σ * P.surplus (qP P θ z) := by
  unfold welfare
  ring

/-- Nosal and Rocheteau (2011), p. 213: in the pure credit equilibrium
`W_1 = σ[u(q*) − c(q*)] − ζ`. -/
theorem welfare_one (θ σ ζ z : ℝ) : welfare P θ σ ζ 1 z = σ * P.surplus P.qstar - ζ := by
  unfold welfare
  ring

/-- Nosal and Rocheteau (2011), p. 213, the exact version of "`ζ ≈ σ(1 − θ){…} < σ{…}`": at
`z_0 = z_c`, `ζ = σ(1 − θ)[(u* − c*) − (u − c)(q(z_0))] < σ[(u* − c*) − (u − c)(q(z_0))]` and
`W_1 − W_0 = σθ[(u* − c*) − (u − c)(q(z_0))] > 0`. -/
theorem welfare_gap_at_zc (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) :
    ζ = σ * (1 - θ) * (P.surplus P.qstar - P.surplus (qP P θ (zc P θ σ ζ))) ∧
      ζ < σ * (P.surplus P.qstar - P.surplus (qP P θ (zc P θ σ ζ))) ∧
      welfare P θ σ ζ 1 0 - welfare P θ σ ζ 0 (zc P θ σ ζ) =
        σ * θ * (P.surplus P.qstar - P.surplus (qP P θ (zc P θ σ ζ))) ∧
      0 < welfare P θ σ ζ 1 0 - welfare P θ σ ζ 0 (zc P θ σ ζ) := by
  have hzc := zc_spec (P := P) hθ0 hθ1 hσ hζ hb
  have hlt := surplus_qP_lt (P := P) hθ0.le hθ1.le hzc.1.1.le hzc.1.2
  have h1 : (1 : ℝ) - θ ≠ 0 := by linarith
  have h2 : σ ≠ 0 := hσ.ne'
  have he : ζ = σ * (1 - θ) * (P.surplus P.qstar - P.surplus (qP P θ (zc P θ σ ζ))) := by
    rw [hzc.2]
    field_simp
    ring
  have hd : 0 < P.surplus P.qstar - P.surplus (qP P θ (zc P θ σ ζ)) := sub_pos.mpr hlt
  have hgap : welfare P θ σ ζ 1 0 - welfare P θ σ ζ 0 (zc P θ σ ζ) =
      σ * θ * (P.surplus P.qstar - P.surplus (qP P θ (zc P θ σ ζ))) := by
    rw [welfare_one, welfare_zero]
    nth_rewrite 1 [he]
    ring
  refine ⟨he, ?_, hgap, ?_⟩
  · have := mul_pos (mul_pos hσ hθ0) hd
    linarith
  · rw [hgap]
    exact mul_pos (mul_pos hσ hθ0) hd

/-- Nosal and Rocheteau (2011), p. 213: "consider a case where `z_0` is greater than but close
to `z_c` … `W_1 > W_0`": for all `z_0` in a neighbourhood of `z_c`,
`σ(u − c)(q(z_0)) < σ(u* − c*) − ζ`. -/
theorem eventually_welfare_zero_lt_one (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) :
    ∀ᶠ z in 𝓝 (zc P θ σ ζ), welfare P θ σ ζ 0 z < welfare P θ σ ζ 1 0 := by
  have hgap := (welfare_gap_at_zc (P := P) hθ0 hθ1 hσ hζ hb).2.2.2
  have hcont : Continuous (fun z => welfare P θ σ ζ 0 z) := by
    simp only [welfare_zero]
    exact continuous_const.mul (surplus_qP_continuous hθ0.le hθ1.le)
  exact (hcont.tendsto _).eventually_lt_const (by linarith)

/-- Nosal and Rocheteau (2011), p. 214: "when `i` is close to zero … `W_0 ≈ σ[u(q*) − c(q*)]`":
`W_0 = σ(u − c)(q(z_0(i))) → σ(u* − c*)` as `i → 0⁺`. -/
theorem tendsto_welfare_z0 (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) :
    Tendsto (fun i => welfare P θ σ ζ 0 (zB P θ σ i 0)) (𝓝[>] 0)
      (𝓝 (σ * P.surplus P.qstar)) := by
  have hcont : ContinuousAt P.surplus P.qstar :=
    P.surplus_continuousOn.continuousAt (Ici_mem_nhds P.qstar_pos)
  have hlim := (hcont.tendsto.comp (tendsto_qProp (P := P) hS hθ0 hσ)).const_mul σ
  refine hlim.congr' ?_
  have hpos : 0 < σ * θ / (1 - θ) := div_pos (mul_pos hσ hθ0) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hpos] with i hi
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc : (0 : ℝ) < lamC θ σ i := (lamC_pos_iff hθ0 hθ1 hσ).mpr hi.2
  rw [welfare_zero, (qP_zB hS hθ0 hθ1.le hσ hi.1 h0 hc).1, sub_zero, mul_one]
  rfl

/-- Nosal and Rocheteau (2011), p. 214: "provided that `ζ > 0`, the pure monetary equilibrium
dominates the pure credit equilibrium": `W_1 < W_0` for all small `i > 0`. -/
theorem eventually_welfare_one_lt_zero (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hσ : 0 < σ) (hζ : 0 < ζ) :
    ∀ᶠ i in 𝓝[>] 0, welfare P θ σ ζ 1 0 < welfare P θ σ ζ 0 (zB P θ σ i 0) := by
  rw [welfare_one]
  exact (tendsto_welfare_z0 hS hθ0 hθ1 hσ).eventually_const_lt (by linarith)

/-- Nosal and Rocheteau (2011), p. 214: "if `ζ < σ(1 − θ)[u(q*) − c(q*)]`, agents can end up
coordinating on the inferior (credit) equilibrium": for all small `i > 0` both `(1, 0)` and
`(0, z_0)` are equilibria and `W_1 < W_0`. -/
theorem eventually_inferior_credit (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hζ : 0 < ζ) (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) :
    ∀ᶠ i in 𝓝[>] 0, IsEquilibrium P θ σ i ζ 1 0 ∧ IsEquilibrium P θ σ i ζ 0 (zB P θ σ i 0) ∧
      welfare P θ σ ζ 1 0 < welfare P θ σ ζ 0 (zB P θ σ i 0) := by
  filter_upwards [eventually_zc_lt_z0 hS hθ0 hθ1 hσ hζ hb,
    eventually_welfare_one_lt_zero hS hθ0 hθ1 hσ hζ, self_mem_nhdsWithin] with i h1 h2 hi
  exact ⟨isEquilibrium_one_zero hθ0 hθ1 hσ hi hζ hb,
    isEquilibrium_zero_z0 hθ0 hθ1 hσ hi hζ hb h1, h2⟩

/-! ### Instances: `u = 2√q`, `c = q`, `σ = 1`, `θ = 1/2` -/

namespace SqrtLinear

open NosalRocheteau.Environment.Examples

/-- Nosal and Rocheteau (2011), p. 16 functional form: with `u = 2√q`, `c = q`, the match surplus at
`q = a²` (`a ≥ 0`) is `2a − a²`. -/
theorem surplus_sq {a : ℝ} (ha : 0 ≤ a) : sqrtLinear.surplus (a ^ 2) = 2 * a - a ^ 2 := by
  change 2 * Real.sqrt (a ^ 2) - a ^ 2 = 2 * a - a ^ 2
  rw [Real.sqrt_sq ha]

/-- Nosal and Rocheteau (2011), p. 16 functional form: `u(q*) − c(q*) = 1` (`q* = 1`). -/
theorem surplus_qstar : sqrtLinear.surplus sqrtLinear.qstar = 1 := by
  rw [sqrtLinear_qstar, show (1 : ℝ) = 1 ^ 2 by norm_num, surplus_sq zero_le_one]
  norm_num

/-- Nosal and Rocheteau (2011), p. 212, with `u = 2√q`, `c = q`, `σ = 1`, `θ = 1/2`,
`i = 1/9`: the money-only quantity is `q(z_0) = (4/5)² = 16/25`. -/
theorem qP_z0 : qP sqrtLinear (1 / 2) (zB sqrtLinear (1 / 2) 1 (1 / 9) 0) = (4 / 5) ^ 2 := by
  have hc : (0 : ℝ) < lamC (1 / 2) 1 (1 / 9) := by
    unfold lamC
    norm_num
  rw [(qP_zB sqrtLinear_smooth (by norm_num) (by norm_num) one_pos (by norm_num)
    ⟨le_rfl, zero_le_one⟩ hc).1, qProp_sqrtLinear (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- Nosal and Rocheteau (2011), p. 212, with `u = 2√q`, `c = q`, `σ = 1`, `θ = 1/2`,
`i = 1/9`: the pure monetary real balances are `z_0 = 28/25`. -/
theorem z0_eq : zB sqrtLinear (1 / 2) 1 (1 / 9) 0 = 28 / 25 := by
  have hc : (0 : ℝ) < lamC (1 / 2) 1 (1 / 9) := by
    unfold lamC
    norm_num
  rw [zB_eq_of_lt sqrtLinear_smooth (by norm_num) (by norm_num) one_pos (by norm_num)
    ⟨le_rfl, zero_le_one⟩ hc, qProp_sqrtLinear (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  change 1 / 2 * _ + (1 - 1 / 2) * (2 * Real.sqrt _) = _
  change 1 / 2 * ((1 * (1 - 0) * (1 / 2) - 1 / 9 * (1 - 1 / 2)) / (1 / 2 * (1 * (1 - 0) + 1 / 9))
    : ℝ) ^ 2 + _ = _
  rw [show ((1 * (1 - 0) * (1 / 2) - 1 / 9 * (1 - 1 / 2)) / (1 / 2 * (1 * (1 - 0) + 1 / 9))
    : ℝ) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Nosal and Rocheteau (2011), p. 212, case (b), with `u = 2√q`, `c = q`, `σ = 1`, `θ = 1/2`,
`i = 1/9`, `ζ = 1/4` (so `ζ < σ(1 − θ)(u* − c*) = 1/2` and `(u − c)(q(z_0)) = 24/25 > 1/2 =
(u − c)(q(z_c))`, i.e. `z_0 > z_c`): exactly three equilibria. -/
theorem sqrtLinear_three_equilibria :
    {p : ℝ × ℝ | IsEquilibrium sqrtLinear (1 / 2) 1 (1 / 9) (1 / 4) p.1 p.2}.ncard = 3 := by
  have hb : (1 / 4 : ℝ) < 1 * (1 - 1 / 2) * sqrtLinear.surplus sqrtLinear.qstar := by
    rw [surplus_qstar]
    norm_num
  refine equilibria_ncard_three sqrtLinear_smooth (by norm_num) (by norm_num) one_pos
    (by norm_num) (by norm_num) hb ?_
  by_contra hle
  push Not at hle
  have hm := surplus_qP_monotone (P := sqrtLinear) (θ := 1 / 2) (by norm_num) (by norm_num) hle
  simp only at hm
  rw [(zc_spec (by norm_num) (by norm_num) one_pos (by norm_num) hb).2, qP_z0,
    surplus_sq (by norm_num), surplus_qstar] at hm
  norm_num at hm

/-- Nosal and Rocheteau (2011), p. 213, case (c), with `u = 2√q`, `c = q`, `σ = 1`, `θ = 1/2`,
`ζ = 1/4` and `i = 1 ≥ σθ/(1 − θ)`: the unique equilibrium is pure credit. -/
theorem sqrtLinear_unique_credit {Λ z : ℝ} :
    IsEquilibrium sqrtLinear (1 / 2) 1 1 (1 / 4) Λ z ↔ Λ = 1 ∧ z = 0 := by
  have hb : (1 / 4 : ℝ) < 1 * (1 - 1 / 2) * sqrtLinear.surplus sqrtLinear.qstar := by
    rw [surplus_qstar]
    norm_num
  exact isEquilibrium_iff_of_z0_lt (by norm_num) (by norm_num) one_pos one_pos (by norm_num) hb
    (z0_lt_zc_of_le (by norm_num) (by norm_num) one_pos (by norm_num) hb (by norm_num))

/-- Nosal and Rocheteau (2011), p. 212, case (a), with `u = 2√q`, `c = q`, `σ = 1`, `θ = 1/2`,
`i = 1/9` and `ζ = 1 > σ(1 − θ)(u* − c*) = 1/2`: the unique equilibrium is pure monetary,
`Λ = 0`, `z = 28/25`. -/
theorem sqrtLinear_unique_monetary {Λ z : ℝ} :
    IsEquilibrium sqrtLinear (1 / 2) 1 (1 / 9) 1 Λ z ↔ Λ = 0 ∧ z = 28 / 25 := by
  have hb : 1 * (1 - 1 / 2) * sqrtLinear.surplus sqrtLinear.qstar < (1 : ℝ) := by
    rw [surplus_qstar]
    norm_num
  rw [isEquilibrium_iff_of_bound_lt (by norm_num) (by norm_num) one_pos (by norm_num) hb, z0_eq]

end SqrtLinear

end NosalRocheteau.MoneyCredit.Complementarities

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Credit and the reallocation of liquidity

Nosal and Rocheteau (2011), Chapter 8, Section 8.4 "Credit and Reallocation of Liquidity",
pp. 214–219, eqs. (8.32)–(8.40).

Buyers learn whether they want to consume (probability `σ`) before a morning loan market at
nominal rate `i_ℓ`; terms of trade in the DM are take-it-or-leave-it (core `tq`, `tS`).

* **Values (8.33)–(8.35).** With the linear CM value (8.34), a borrower's value (8.33) is the
  core money-demand objective in his post-loan real balances `x = φ(m + ℓ_d)` at rate `i_ℓ` and
  `σ = 1`, and a lender's (8.35) is linear in the loan (`Vhat_borrow`, `Wb_lend`).
* **Loan demand and supply (8.36).** For `i_ℓ > 0` the borrower's optimal real balances are
  `max(z, x*(i_ℓ))`, `x*(i_ℓ) = c(q(i_ℓ))` the core take-it-or-leave-it money demand at `σ = 1`
  (`borrow_isMaxOn_iff`); with derivatives this is (8.36), `u'/c' ≤ 1 + i_ℓ` with equality if
  `ℓ_d > 0` (`eq_836`); loan demand falls with `i_ℓ` (`xStar_strictAntiOn`,
  `loanDemand_antitoneOn`); at `i_ℓ = 0` buyers borrow enough to buy `q*`
  (`borrow_zero_rate_iff`); for `i_ℓ < 0` the problem has no solution (`borrow_not_isMaxOn`).
  Lenders lend everything iff `i_ℓ > 0` (`lend_isMaxOn_iff`, `lend_nominal_isMaxOn_iff`).
* **Equilibrium (8.37)–(8.39).** A stationary monetary equilibrium (`IsLoanEq`: borrower, lender
  and CM optimality with the values (8.35) as suprema, and loan-market clearing) exists and is
  unique: `i_ℓ = i = (γ − β)/β`, `x = x*(i)`, `z = σx`, all money lent (`isLoanEq_iff`). Hence the
  loan market is active (`isLoanEq_active`, `not_isLoanEq_inactive`), the book's contradiction
  argument (`noloan_violates_836`), (8.37) holds (`eq_837`), `u'/c' = 1 + r` and `i_ℓ = r`
  under a constant money supply ((8.38)–(8.39), `eq_838`, `eq_839`), and quantities exceed those
  without a loan market for `σ < 1` (`qloan_gt_qnoloan`, against (8.32), `eq_832`).
* **Loans and prices.** `ℓ_d = (1 − σ)M/σ` (`loan_size`), `φ = σc(q)/M` (8.40) (`eq_840`),
  increasing in `σ` (`phi_strictMono_sigma`); sellers are indifferent to lending
  (`seller_lend_indifferent`); the Fisher effect `i_ℓ = (γ − β)/β` (`isLoanEq_iff`), with the
  exact form of "`≈ (γ − 1) + r`" and of the one-to-one effect (`fisher_identity`,
  `hasDerivAt_fisher`). The book's "Fischer effect" (p. 219) is a misspelling of Fisher.
* **Instance.** `u = 2√q`, `c = q`, `β = 1/2`, `γ = 1`, `σ = 1/2`: `i_ℓ = 1`, `q = 1/4`,
  `z = 1/8` versus `q = 1/9` without loans (`sqrtLinear_isLoanEq`, `sqrtLinear_qnoloan`).
-/

namespace NosalRocheteau.MoneyCredit.LoanMarket

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand

variable {P : DMPrefs}

/-! ### Values (8.33)–(8.35) -/

/-- Nosal and Rocheteau (2011), eq. (8.34), p. 215, after "Hence": the buyer's CM value is
linear, `W^b(m, ℓ) = φm + (1 + i_ℓ)φℓ + W^b(0, 0)`. -/
def Wb (φ iℓ W0 m ℓ : ℝ) : ℝ := φ * m + (1 + iℓ) * φ * ℓ + W0

/-- Nosal and Rocheteau (2011), eq. (8.33), p. 215: the value of a buyer with positive marginal
utility holding `m` after the loan market and loans `ℓ`, `u(q) − c(q) + W^b(m, ℓ)` with
take-it-or-leave-it terms `c(q) = min(c(q*), φm)`. -/
noncomputable def Vhat (P : DMPrefs) (φ iℓ W0 m ℓ : ℝ) : ℝ :=
  P.surplus (tq P (φ * m)) + Wb φ iℓ W0 m ℓ

/-- Nosal and Rocheteau (2011), eqs. (8.33)–(8.35), pp. 215–216: a borrower's value is the core
money-demand objective `−i_ℓ x + S(x)` in his real balances `x = φ(m + ℓ_d)`, plus
`(1 + i_ℓ)φm + W^b(0, 0)`. -/
theorem Vhat_borrow (φ iℓ W0 m ℓd : ℝ) :
    Vhat P φ iℓ W0 (m + ℓd) (-ℓd) =
      demandObj (tS P) 1 iℓ (φ * (m + ℓd)) + (1 + iℓ) * φ * m + W0 := by
  unfold Vhat Wb demandObj
  rw [tS_eq_surplus]
  ring

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216: a lender's value is
`W^b(m − ℓ_s, ℓ_s) = φm + i_ℓφℓ_s + W^b(0, 0)`. -/
theorem Wb_lend (φ iℓ W0 m ℓs : ℝ) : Wb φ iℓ W0 (m - ℓs) ℓs = φ * m + iℓ * φ * ℓs + W0 := by
  unfold Wb
  ring

/-! ### The borrower's problem (8.36) -/

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216, in real terms: a buyer who wants to consume,
holding real balances `z`, chooses `x ≥ z` to maximise `S(x) − i_ℓ(x − z)`. -/
noncomputable def borrowObj (P : DMPrefs) (iℓ z x : ℝ) : ℝ := tS P x - iℓ * (x - z)

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216: the borrower's objective is the core
money-demand objective at `σ = 1` plus `i_ℓ z`. -/
theorem borrowObj_eq (iℓ z x : ℝ) : borrowObj P iℓ z x = demandObj (tS P) 1 iℓ x + iℓ * z := by
  unfold borrowObj demandObj
  ring

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216: maximisers of the borrower's objective are
those of the core objective at `σ = 1`. -/
theorem isMaxOn_borrowObj_iff {iℓ z x : ℝ} {s : Set ℝ} :
    IsMaxOn (borrowObj P iℓ z) s x ↔ IsMaxOn (demandObj (tS P) 1 iℓ) s x := by
  simp only [isMaxOn_iff, borrowObj_eq, add_le_add_iff_right]

/-- Nosal and Rocheteau (2011), eq. (8.36), p. 216: `x*(i_ℓ)`, the real balances a borrower wants
in the DM, the core money demand `z(i_ℓ)` at `σ = 1`. -/
noncomputable def xStar (P : DMPrefs) (iℓ : ℝ) : ℝ := zD (tS P) 1 iℓ

/-- Nosal and Rocheteau (2011), eq. (8.36), p. 216: for `i_ℓ > 0`, `0 < x*(i_ℓ) ≤ c(q*)` and
`x*(i_ℓ)` maximises `−i_ℓ x + S(x)` on `[0, ∞)`. -/
theorem xStar_spec {iℓ : ℝ} (hi : 0 < iℓ) :
    0 < xStar P iℓ ∧ xStar P iℓ ≤ P.c P.qstar ∧
      IsMaxOn (demandObj (tS P) 1 iℓ) (Set.Ici 0) (xStar P iℓ) := by
  have h := zD_spec (σ := 1) (tS_demandShape (P := P)) hi
  exact ⟨pos_of_isMaxOn tS_demandShape one_pos h.2 h.1,
    le_zbar_of_isMaxOn tS_demandShape hi h.2, h.2⟩

/-- Nosal and Rocheteau (2011), p. 216: the objective `−i_ℓ x + S(x)` is strictly decreasing
beyond `x*(i_ℓ)`, for `i_ℓ > 0`. -/
theorem demandObj_strictAntiOn {iℓ : ℝ} (hi : 0 < iℓ) :
    StrictAntiOn (demandObj (tS P) 1 iℓ) (Set.Ici (xStar P iℓ)) := by
  obtain ⟨hx0, hxb, hmax⟩ := xStar_spec (P := P) hi
  have hconc := demandObj_strictConcaveOn (σ := 1) (i := iℓ) (tS_demandShape (P := P)) one_pos
  have hanti := strictAntiOn_of_isMaxOn_strictConcave hconc
    (hmax.on_subset Set.Icc_subset_Ici_self) ⟨hx0.le, hxb⟩
  intro w (hw : xStar P iℓ ≤ w) y (hy : xStar P iℓ ≤ y) hwy
  rcases le_or_gt y (P.c P.qstar) with hyb | hyb
  · exact hanti ⟨⟨hx0.le.trans hw, hwy.le.trans hyb⟩, hw⟩ ⟨⟨hx0.le.trans hy, hyb⟩, hy⟩ hwy
  · have h1 := demandObj_lt_of_gt (σ := 1) (tS_demandShape (P := P)) hi hyb
    rcases le_or_gt w (P.c P.qstar) with hwb | hwb
    · have h2 := hanti.antitoneOn ⟨⟨hx0.le.trans hw, hwb⟩, hw⟩
        ⟨⟨(zbar_pos P).le, le_rfl⟩, hxb⟩ hwb
      linarith
    · unfold demandObj
      rw [tS_demandShape.eq_of_le y hyb.le, tS_demandShape.eq_of_le w hwb.le]
      nlinarith

/-- Nosal and Rocheteau (2011), eqs. (8.35)–(8.36), p. 216: for `i_ℓ > 0` and real balances
`z ≥ 0`, the borrower's optimal real balances are exactly `x = max(z, x*(i_ℓ))`: he borrows
`x*(i_ℓ) − z` if `z < x*(i_ℓ)` and nothing otherwise. -/
theorem borrow_isMaxOn_iff {iℓ z x : ℝ} (hi : 0 < iℓ) (hz : 0 ≤ z) (hx : z ≤ x) :
    IsMaxOn (borrowObj P iℓ z) (Set.Ici z) x ↔ x = max z (xStar P iℓ) := by
  obtain ⟨hx0, -, hmax⟩ := xStar_spec (P := P) hi
  have hsa := demandObj_strictAntiOn (P := P) hi
  rw [isMaxOn_borrowObj_iff]
  rcases le_or_gt z (xStar P iℓ) with h | h
  · rw [max_eq_right h]
    constructor
    · intro hm
      have h1 : demandObj (tS P) 1 iℓ (xStar P iℓ) ≤ demandObj (tS P) 1 iℓ x :=
        (isMaxOn_iff.mp hm) _ h
      have hglob : IsMaxOn (demandObj (tS P) 1 iℓ) (Set.Ici 0) x :=
        isMaxOn_iff.mpr fun y hy => ((isMaxOn_iff.mp hmax) y hy).trans h1
      exact isMaxOn_unique tS_demandShape one_pos hi hglob hmax (hz.trans hx) hx0.le
    · rintro rfl
      exact isMaxOn_iff.mpr fun y (hy : z ≤ y) => (isMaxOn_iff.mp hmax) y (hz.trans hy)
  · rw [max_eq_left h.le]
    constructor
    · intro hm
      by_contra hne
      have hlt : z < x := lt_of_le_of_ne hx (Ne.symm hne)
      have h1 := hsa h.le (h.le.trans hlt.le) hlt
      have h2 : demandObj (tS P) 1 iℓ z ≤ demandObj (tS P) 1 iℓ x :=
        (isMaxOn_iff.mp hm) z (Set.mem_Ici.mpr le_rfl)
      linarith
    · rintro rfl
      refine isMaxOn_iff.mpr fun y (hy : x ≤ y) => ?_
      rcases hy.lt_or_eq with hlt | heq
      · exact (hsa h.le (h.le.trans hlt.le) hlt).le
      · rw [heq]

/-- Nosal and Rocheteau (2011), p. 217: "if `i_ℓ = 0`, then buyers will borrow enough money to
trade `q*`": the optimal real balances are exactly those `x ≥ max(z, c(q*))`. -/
theorem borrow_zero_rate_iff {z x : ℝ} (hz : 0 ≤ z) (hx : z ≤ x) :
    IsMaxOn (borrowObj P 0 z) (Set.Ici z) x ↔ P.c P.qstar ≤ x := by
  rw [isMaxOn_borrowObj_iff]
  have hg : ∀ y, 0 ≤ y → (IsMaxOn (demandObj (tS P) 1 0) (Set.Ici 0) y ↔ P.c P.qstar ≤ y) :=
    fun y hy => tioli_isMaxOn_zero_iff one_pos hy
  constructor
  · intro hm
    have hmz : P.c P.qstar ≤ max z (P.c P.qstar) := le_max_right _ _
    have h1 := (isMaxOn_iff.mp hm) _ (le_max_left z (P.c P.qstar))
    have hm' := (hg _ ((zbar_pos P).le.trans hmz)).mpr hmz
    refine (hg x (hz.trans hx)).mp (isMaxOn_iff.mpr fun y hy => ?_)
    exact ((isMaxOn_iff.mp hm') y hy).trans h1
  · intro h
    have hm := (hg x (hz.trans hx)).mpr h
    exact isMaxOn_iff.mpr fun y (hy : z ≤ y) => (isMaxOn_iff.mp hm) y (hz.trans hy)

/-- Nosal and Rocheteau (2011), p. 216: the buyer's surplus `S` is nondecreasing on `[0, ∞)`. -/
theorem tS_monotoneOn : MonotoneOn (tS P) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rw [tS_demandShape.eq_min x, tS_demandShape.eq_min y]
  exact tS_strictMonoOn.monotoneOn ⟨le_min hx (zbar_pos P).le, min_le_right _ _⟩
    ⟨le_min hy (zbar_pos P).le, min_le_right _ _⟩ (min_le_min_right _ hxy)

/-- Nosal and Rocheteau (2011), eq. (8.36), p. 216: at a negative loan rate the borrower's
problem has no solution (he would borrow without bound). -/
theorem borrow_not_isMaxOn {iℓ z x : ℝ} (hi : iℓ < 0) (hz : 0 ≤ z) (hx : z ≤ x) :
    ¬ IsMaxOn (borrowObj P iℓ z) (Set.Ici z) x := by
  intro hm
  have h1 := (isMaxOn_iff.mp hm) (x + 1) (by change z ≤ x + 1; linarith)
  have h2 := tS_monotoneOn (P := P) (hz.trans hx : (0 : ℝ) ≤ x)
    (show (0 : ℝ) ≤ x + 1 by linarith) (by linarith)
  unfold borrowObj at h1
  nlinarith

/-- Nosal and Rocheteau (2011), eq. (8.36), p. 216, with derivatives: at the borrower's optimum
`x = max(z, x*(i_ℓ))`, with `q` the take-it-or-leave-it quantity, `u'(q)/c'(q) ≤ 1 + i_ℓ`, with
equality if he borrows (`x > z`). -/
theorem eq_836 (hS : P.Smooth) {iℓ z : ℝ} (hi : 0 < iℓ) (hz : 0 ≤ z) :
    ratio P (tq P (max z (xStar P iℓ))) ≤ 1 + iℓ ∧
      (z < max z (xStar P iℓ) → ratio P (tq P (max z (xStar P iℓ))) = 1 + iℓ) := by
  have hm := zD_mem (σ := 1) tS_demandShape (tS_demandSmooth (P := P) hS) one_pos hi
  have hq := qD_mem (P := P) hS one_pos hi
  have hrq : ratio P (qD P 1 iℓ) = 1 + iℓ := by rw [ratio_qD hS one_pos hi, div_one]
  have htq : tq P (xStar P iℓ) = qD P 1 iℓ := tq_of_lt hm.2
  rcases le_or_gt z (xStar P iℓ) with h | h
  · rw [max_eq_right h, htq, hrq]
    exact ⟨le_rfl, fun _ => rfl⟩
  · rw [max_eq_left h.le]
    refine ⟨?_, fun h' => absurd h' (lt_irrefl _)⟩
    rcases le_or_gt (P.c P.qstar) z with hzb | hzb
    · rw [tq_of_le hzb]
      linarith [ratio_le_one (P := P) hS le_rfl]
    · rw [tq_of_lt hzb, ← hrq]
      have hlt : qD P 1 iℓ < P.cinv z := by
        rw [← htq, tq_of_lt (show xStar P iℓ < P.c P.qstar from hm.2)]
        exact P.cinv_strictMonoOn (Set.mem_Ici.mpr hm.1.le) (Set.mem_Ici.mpr hz) h
      exact ((ratio_strictAntiOn hS) hq.1.1 (hq.1.1.trans hlt) hlt).le

/-- Nosal and Rocheteau (2011), Fig. 8.7, p. 217: "the aggregate demand for loans is downward
sloping": with derivatives `x*(i_ℓ)` is strictly decreasing in `i_ℓ > 0`. -/
theorem xStar_strictAntiOn (hS : P.Smooth) : StrictAntiOn (xStar P) (Set.Ioi 0) :=
  zD_strictAntiOn tS_demandShape (tS_demandSmooth hS) one_pos

/-- Nosal and Rocheteau (2011), Fig. 8.7, p. 217: the aggregate demand for loans
`σ(max(z, x*(i_ℓ)) − z)` is nonincreasing in `i_ℓ > 0`. -/
theorem loanDemand_antitoneOn (hS : P.Smooth) {σ z : ℝ} (hσ : 0 ≤ σ) :
    AntitoneOn (fun iℓ => σ * (max z (xStar P iℓ) - z)) (Set.Ioi 0) := by
  intro a ha b hb hab
  have := (xStar_strictAntiOn (P := P) hS).antitoneOn ha hb hab
  exact mul_le_mul_of_nonneg_left
    (by simp only [sub_le_sub_iff_right]; exact max_le_max le_rfl this) hσ

/-! ### The lender's problem (8.35) -/

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216: "the individual supply of loans satisfies
`ℓ_s = m` whenever `i_ℓ > 0`": in real terms a lender with real balances `z ≥ 0` maximises
`i_ℓ s` over `s ∈ [0, z]` iff `s = z`. -/
theorem lend_isMaxOn_iff {iℓ z s : ℝ} (hi : 0 < iℓ) (hs : s ∈ Set.Icc 0 z) :
    IsMaxOn (fun s' => iℓ * s') (Set.Icc 0 z) s ↔ s = z := by
  constructor
  · intro hm
    have h1 : iℓ * z ≤ iℓ * s := (isMaxOn_iff.mp hm) z ⟨hs.1.trans hs.2, le_rfl⟩
    exact le_antisymm hs.2 (le_of_mul_le_mul_left h1 hi)
  · rintro rfl
    exact isMaxOn_iff.mpr fun y hy => mul_le_mul_of_nonneg_left hy.2 hi.le

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216: "`ℓ_s ≥ 0` if `i_ℓ = 0`": at a zero loan rate
every loan `s ∈ [0, z]` is optimal. -/
theorem lend_zero_rate {z s : ℝ} : IsMaxOn (fun s' => (0 : ℝ) * s') (Set.Icc 0 z) s :=
  isMaxOn_iff.mpr fun _ _ => by simp

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216, in nominal terms: for `φ, i_ℓ > 0`, a lender
holding `m ≥ 0` maximises `W^b(m − ℓ_s, ℓ_s)` over `ℓ_s ∈ [0, m]` iff `ℓ_s = m`, and then
`max W^b(m − ℓ_s, ℓ_s) = (1 + i_ℓ)φm + W^b(0, 0)`. -/
theorem lend_nominal_isMaxOn_iff {φ iℓ W0 m ℓs : ℝ} (hφ : 0 < φ) (hi : 0 < iℓ)
    (hs : ℓs ∈ Set.Icc 0 m) :
    (IsMaxOn (fun s => Wb φ iℓ W0 (m - s) s) (Set.Icc 0 m) ℓs ↔ ℓs = m) ∧
      Wb φ iℓ W0 (m - m) m = (1 + iℓ) * φ * m + W0 := by
  refine ⟨?_, by rw [Wb_lend]; ring⟩
  simp only [isMaxOn_iff, Wb_lend, add_le_add_iff_right, add_le_add_iff_left]
  have hk : 0 < iℓ * φ := mul_pos hi hφ
  constructor
  · intro hm
    exact le_antisymm hs.2 (le_of_mul_le_mul_left (hm m ⟨hs.1.trans hs.2, le_rfl⟩) hk)
  · rintro rfl y hy
    exact mul_le_mul_of_nonneg_left hy.2 hk.le

/-! ### Values as suprema and the CM problem (8.37) -/

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216: the borrower's value
`sup_{x ≥ z} [S(x) − i_ℓ(x − z)]` (net of `z + W^b(0, 0)`). -/
noncomputable def bVal (P : DMPrefs) (iℓ z : ℝ) : ℝ := sSup (borrowObj P iℓ z '' Set.Ici z)

/-- Nosal and Rocheteau (2011), eq. (8.35), p. 216: the lender's value
`sup_{s ∈ [0, z]} i_ℓ s` (net of `z + W^b(0, 0)`). -/
noncomputable def lVal (iℓ z : ℝ) : ℝ := sSup ((fun s => iℓ * s) '' Set.Icc 0 z)

/-- Nosal and Rocheteau (2011), eqs. (8.34)–(8.35) and (8.37), pp. 215–217: the CM objective in
next-period real balances `z`, `−γz + βV^b(z)` with
`V^b(z) = σ·bVal + (1 − σ)·lVal + z` (constants `T`, `W^b(0, 0)` dropped). -/
noncomputable def cmObj (P : DMPrefs) (σ β γ iℓ z : ℝ) : ℝ :=
  -γ * z + β * (σ * bVal P iℓ z + (1 - σ) * lVal iℓ z + z)

/-- Nosal and Rocheteau (2011), p. 216: for `i_ℓ > 0` the borrower's value is attained at
`max(z, x*(i_ℓ))`. -/
theorem bVal_eq {iℓ z : ℝ} (hi : 0 < iℓ) (hz : 0 ≤ z) :
    bVal P iℓ z = borrowObj P iℓ z (max z (xStar P iℓ)) := by
  have hm := (borrow_isMaxOn_iff (P := P) hi hz (le_max_left z (xStar P iℓ))).mpr rfl
  refine IsGreatest.csSup_eq ⟨⟨_, Set.mem_Ici.mpr (le_max_left _ _), rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (isMaxOn_iff.mp hm) y hy

/-- Nosal and Rocheteau (2011), p. 217: at `i_ℓ = 0` the borrower's value is `u(q*) − c(q*)`. -/
theorem bVal_zero_rate {z : ℝ} (hz : 0 ≤ z) : bVal P 0 z = P.surplus P.qstar := by
  have hm := (borrow_zero_rate_iff (P := P) hz (le_max_left z (P.c P.qstar))).mpr
    (le_max_right _ _)
  have hv : borrowObj P 0 z (max z (P.c P.qstar)) = P.surplus P.qstar := by
    unfold borrowObj
    rw [zero_mul, sub_zero, tS_of_le (le_max_right _ _)]
  rw [← hv]
  refine IsGreatest.csSup_eq ⟨⟨_, Set.mem_Ici.mpr (le_max_left _ _), rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (isMaxOn_iff.mp hm) y hy

/-- Nosal and Rocheteau (2011), p. 216: for `i_ℓ ≥ 0` the lender's value is `i_ℓ z`. -/
theorem lVal_eq {iℓ z : ℝ} (hi : 0 ≤ iℓ) (hz : 0 ≤ z) : lVal iℓ z = iℓ * z := by
  refine IsGreatest.csSup_eq ⟨⟨z, ⟨hz, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact mul_le_mul_of_nonneg_left hy.2 hi

/-! ### Equilibrium (8.37)–(8.40) -/

/-- Nosal and Rocheteau (2011), pp. 216–218: a stationary monetary equilibrium with a loan
market at rate `i_ℓ`: buyers hold real balances `z > 0` (money is valued) solving the CM problem
(8.37); a buyer who wants to consume holds `x ≥ z` after borrowing, optimally (8.35)–(8.36); a
buyer who does not lends `s ∈ [0, z]`, optimally (8.35); the loan market clears,
`σ(x − z) = (1 − σ)s`. -/
def IsLoanEq (P : DMPrefs) (σ β γ iℓ z x s : ℝ) : Prop :=
  0 < z ∧ z ≤ x ∧ IsMaxOn (borrowObj P iℓ z) (Set.Ici z) x ∧ s ∈ Set.Icc 0 z ∧
    IsMaxOn (fun s' => iℓ * s') (Set.Icc 0 z) s ∧ IsMaxOn (cmObj P σ β γ iℓ) (Set.Ici 0) z ∧
    σ * (x - z) = (1 - σ) * s

/-- Nosal and Rocheteau (2011), p. 216: for `i_ℓ > 0` and `0 ≤ w ≤ x*(i_ℓ)` the CM objective is
affine with slope `β(1 + i_ℓ) − γ`. -/
theorem cmObj_of_le {σ β γ iℓ w : ℝ} (hi : 0 < iℓ) (hw : 0 ≤ w) (hwx : w ≤ xStar P iℓ) :
    cmObj P σ β γ iℓ w = β * σ * (tS P (xStar P iℓ) - iℓ * xStar P iℓ) +
      (β * (1 + iℓ) - γ) * w := by
  rw [cmObj, bVal_eq hi hw, lVal_eq hi.le hw, max_eq_right hwx, borrowObj]
  ring

/-- Nosal and Rocheteau (2011), pp. 216–218: for `i_ℓ > 0` and `w ≥ x*(i_ℓ)` the CM objective is
`βσ[S(w) − i_ℓ w] + (β(1 + i_ℓ) − γ)w`. -/
theorem cmObj_of_ge {σ β γ iℓ w : ℝ} (hi : 0 < iℓ) (hw : 0 ≤ w) (hwx : xStar P iℓ ≤ w) :
    cmObj P σ β γ iℓ w = β * σ * (tS P w - iℓ * w) + (β * (1 + iℓ) - γ) * w := by
  rw [cmObj, bVal_eq hi hw, lVal_eq hi.le hw, max_eq_left hwx, borrowObj]
  ring

/-- Nosal and Rocheteau (2011), pp. 216–219: for `σ ∈ (0, 1)`, `β > 0` and `γ > β`
(`i = (γ − β)/β > 0`), `(i_ℓ, z, x, s)` is a stationary monetary equilibrium iff
`i_ℓ = i` ((8.39), the Fisher relation), `x = x*(i)` ((8.38)), `z = σx` ((8.40)) and all money
is lent, `s = z`. -/
theorem isLoanEq_iff {σ β γ iℓ z x s : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ : 0 < β)
    (hγ : β < γ) :
    IsLoanEq P σ β γ iℓ z x s ↔
      iℓ = (γ - β) / β ∧ x = xStar P ((γ - β) / β) ∧ z = σ * x ∧ s = z := by
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  constructor
  · rintro ⟨hz, hzx, hb, hs, hl, hcm, hclr⟩
    -- the loan rate is nonnegative
    have hi0 : 0 ≤ iℓ := by
      by_contra hneg
      exact borrow_not_isMaxOn (not_le.mp hneg) hz.le hzx hb
    -- and positive
    have hipos : 0 < iℓ := by
      rcases hi0.lt_or_eq with h | h
      · exact h
      exfalso
      subst h
      have h1 := (isMaxOn_iff.mp hcm) 0 (Set.mem_Ici.mpr le_rfl)
      simp only [cmObj, bVal_zero_rate hz.le, bVal_zero_rate (le_refl (0 : ℝ)),
        lVal_eq le_rfl hz.le, lVal_eq le_rfl (le_refl (0 : ℝ))] at h1
      nlinarith
    have hsz : s = z := (lend_isMaxOn_iff hipos hs).mp hl
    subst hsz
    have hxz : s < x := by nlinarith
    have hxmax := (borrow_isMaxOn_iff hipos hz.le hzx).mp hb
    have hxs : x = xStar P iℓ := by
      rcases le_total s (xStar P iℓ) with h | h
      · rwa [max_eq_right h] at hxmax
      · rw [max_eq_left h] at hxmax
        exact absurd hxmax hxz.ne'
    have hsx : s < xStar P iℓ := hxs ▸ hxz
    -- the CM first-order condition: the slope `β(1 + i_ℓ) − γ` vanishes
    have h0 := (isMaxOn_iff.mp hcm) 0 (Set.mem_Ici.mpr le_rfl)
    have h1 := (isMaxOn_iff.mp hcm) (xStar P iℓ) (xStar_spec hipos).1.le
    rw [cmObj_of_le hipos le_rfl (xStar_spec hipos).1.le, cmObj_of_le hipos hz.le hsx.le] at h0
    rw [cmObj_of_le hipos (xStar_spec hipos).1.le le_rfl, cmObj_of_le hipos hz.le hsx.le] at h1
    have hslope : β * (1 + iℓ) - γ = 0 := by
      rcases lt_trichotomy (β * (1 + iℓ) - γ) 0 with h | h | h
      · nlinarith
      · exact h
      · nlinarith [mul_pos h (sub_pos.mpr hsx)]
    have hil : iℓ = (γ - β) / β := by
      rw [eq_div_iff hβ.ne']
      linarith
    refine ⟨hil, hxs ▸ hil ▸ rfl, ?_, rfl⟩
    nlinarith
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨hx0, -, hmax⟩ := xStar_spec (P := P) hi
    set xs := xStar P ((γ - β) / β)
    have hzx : σ * xs ≤ xs := by nlinarith
    have hz0 : 0 < σ * xs := mul_pos hσ0 hx0
    refine ⟨hz0, hzx, (borrow_isMaxOn_iff hi hz0.le hzx).mpr (max_eq_right hzx).symm,
      ⟨hz0.le, le_rfl⟩, (lend_isMaxOn_iff hi ⟨hz0.le, le_rfl⟩).mpr rfl, ?_, by ring⟩
    have hslope : β * (1 + (γ - β) / β) - γ = 0 := by
      field_simp
      ring
    refine isMaxOn_iff.mpr fun w (hw : 0 ≤ w) => ?_
    rw [cmObj_of_le hi hz0.le hzx, hslope, zero_mul, add_zero]
    rcases le_total w xs with h | h
    · rw [cmObj_of_le hi hw h, hslope, zero_mul, add_zero]
    · rw [cmObj_of_ge hi hw h, hslope, zero_mul, add_zero]
      have := (isMaxOn_iff.mp hmax) w hw
      unfold demandObj at this
      have hβσ : 0 ≤ β * σ := (mul_pos hβ hσ0).le
      nlinarith [mul_le_mul_of_nonneg_left this hβσ]

/-- Nosal and Rocheteau (2011), p. 218: "the loan market will be active": in every monetary
equilibrium buyers who want to consume borrow (`x > z`) and the others lend (`s > 0`). -/
theorem isLoanEq_active {σ β γ iℓ z x s : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ : 0 < β)
    (hγ : β < γ) (h : IsLoanEq P σ β γ iℓ z x s) : z < x ∧ 0 < s := by
  have hz := h.1
  obtain ⟨-, -, hzx, rfl⟩ := (isLoanEq_iff hσ0 hσ1 hβ hγ).mp h
  refine ⟨?_, hz⟩
  rw [hzx] at hz ⊢
  have hx : 0 < x := pos_of_mul_pos_right hz hσ0.le
  nlinarith

/-- Nosal and Rocheteau (2011), p. 218: "suppose that instead `ℓ_s = ℓ_d = 0`": there is no
monetary equilibrium with an inactive loan market. -/
theorem not_isLoanEq_inactive {σ β γ iℓ z : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ : 0 < β)
    (hγ : β < γ) : ¬ IsLoanEq P σ β γ iℓ z z 0 := fun h =>
  absurd (isLoanEq_active hσ0 hσ1 hβ hγ h).2 (lt_irrefl 0)

/-- Nosal and Rocheteau (2011), p. 218, the book's argument: without loans, `i_ℓ = 0` and the
quantity solves (8.32), so `u'(q)/c'(q) − 1 − i_ℓ = r/σ > 0`, which violates (8.36). -/
theorem noloan_violates_836 (hS : P.Smooth) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    ratio P (qD P σ r) - 1 - 0 = r / σ ∧ 0 < ratio P (qD P σ r) - 1 - 0 := by
  rw [ratio_qD hS hσ hr]
  exact ⟨by ring, by rw [add_sub_cancel_left, sub_zero]; exact div_pos hr hσ⟩

/-- Nosal and Rocheteau (2011), eq. (8.32), p. 214: without a loan market the quantity traded
solves `u'(q)/c'(q) = 1 + r/σ` (the core money demand), and it is lower when `σ` is lower. -/
theorem eq_832 (hS : P.Smooth) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    ratio P (qD P σ r) = 1 + r / σ ∧ StrictMonoOn (fun s => qD P s r) (Set.Ioi 0) :=
  ⟨ratio_qD hS hσ hr, qD_strictMonoOn_sigma hS hr⟩

/-- Nosal and Rocheteau (2011), eqs. (8.36)–(8.38), pp. 216–218: in equilibrium the DM quantity is
`q = c⁻¹(x) = q(i)`, the core take-it-or-leave-it quantity at `σ = 1`, and
`u'(q)/c'(q) = 1 + i`. -/
theorem eq_838_general (hS : P.Smooth) {σ β γ iℓ z x s : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hβ : 0 < β) (hγ : β < γ) (h : IsLoanEq P σ β γ iℓ z x s) :
    tq P x = qD P 1 ((γ - β) / β) ∧ ratio P (tq P x) = 1 + (γ - β) / β := by
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  obtain ⟨-, rfl, -, -⟩ := (isLoanEq_iff hσ0 hσ1 hβ hγ).mp h
  have hm := zD_mem (σ := 1) tS_demandShape (tS_demandSmooth (P := P) hS) one_pos hi
  have htq : tq P (xStar P ((γ - β) / β)) = qD P 1 ((γ - β) / β) := tq_of_lt hm.2
  rw [htq, ratio_qD hS one_pos hi, div_one]
  exact ⟨rfl, rfl⟩

/-- Nosal and Rocheteau (2011), eqs. (8.38)–(8.39), p. 218: with a constant money supply
(`γ = 1`, so `i = r = 1/β − 1`), `u'(q)/c'(q) = 1 + r` and `i_ℓ = r`. -/
theorem eq_838 (hS : P.Smooth) {σ β iℓ z x s : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (h : IsLoanEq P σ β 1 iℓ z x s) :
    ratio P (tq P x) = 1 + (1 / β - 1) ∧ iℓ = 1 / β - 1 := by
  have he : (1 - β) / β = 1 / β - 1 := by field_simp
  have h1 := (eq_838_general hS hσ0 hσ1 hβ0 hβ1 h).2
  have h2 := ((isLoanEq_iff hσ0 hσ1 hβ0 hβ1).mp h).1
  rw [he] at h1 h2
  exact ⟨h1, h2⟩

/-- Nosal and Rocheteau (2011), eq. (8.39), p. 218: "the interest rate on a loan is exactly
equal to the rate of time preference": `i_ℓ = r` when `γ = 1`. -/
theorem eq_839 {σ β iℓ z x s : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (h : IsLoanEq P σ β 1 iℓ z x s) : iℓ = 1 / β - 1 := by
  have h2 := ((isLoanEq_iff hσ0 hσ1 hβ0 hβ1).mp h).1
  rw [h2]
  field_simp

/-- Nosal and Rocheteau (2011), eq. (8.37), p. 217: in equilibrium the CM first-order condition
`φ = β[σ(u'(q)/c'(q))φ + (1 − σ)(1 + i_ℓ)φ]` holds, in the form
`γ = β[σ u'(q)/c'(q) + (1 − σ)(1 + i_ℓ)]` (`γ = φ_t/φ_{t+1}`). -/
theorem eq_837 (hS : P.Smooth) {σ β γ iℓ z x s : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ : 0 < β)
    (hγ : β < γ) (h : IsLoanEq P σ β γ iℓ z x s) :
    γ = β * (σ * ratio P (tq P x) + (1 - σ) * (1 + iℓ)) := by
  rw [(eq_838_general hS hσ0 hσ1 hβ hγ h).2, ((isLoanEq_iff hσ0 hσ1 hβ hγ).mp h).1]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 218: "the quantities traded when the loan market is active are
greater than the quantities traded when there is no loan market": `q(r)` at `σ = 1` exceeds
`q(r)` at `σ < 1` (compare (8.38) with (8.32)). -/
theorem qloan_gt_qnoloan (hS : P.Smooth) {σ r : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hr : 0 < r) :
    qD P σ r < qD P 1 r :=
  qD_strictMonoOn_sigma hS hr (Set.mem_Ioi.mpr hσ0) (Set.mem_Ioi.mpr one_pos) hσ1

/-- Nosal and Rocheteau (2011), p. 219: "the size of the buyer's loan is `ℓ_d = (1 − σ)M/σ`":
with `z = φM` (`φ, M > 0`) the nominal loan `(x − z)/φ` is `(1 − σ)M/σ`. -/
theorem loan_size {σ β γ iℓ z x s φ M : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ : 0 < β)
    (hγ : β < γ) (h : IsLoanEq P σ β γ iℓ z x s) (hφ : 0 < φ) (hzM : z = φ * M) :
    (x - z) / φ = (1 - σ) * M / σ := by
  obtain ⟨-, -, hzx, -⟩ := (isLoanEq_iff hσ0 hσ1 hβ hγ).mp h
  have hx : x = φ * M / σ := by
    rw [eq_div_iff hσ0.ne', ← hzM, hzx]
    ring
  rw [hx, hzM]
  field_simp

/-- Nosal and Rocheteau (2011), eq. (8.40), p. 219: with `z = φM`, take-it-or-leave-it terms
`c(q) = φ(M + ℓ_d)` give `φ = σc(q)/M`. -/
theorem eq_840 {σ β γ iℓ z x s φ M : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ : 0 < β)
    (hγ : β < γ) (h : IsLoanEq P σ β γ iℓ z x s) (hM : 0 < M) (hzM : z = φ * M) :
    P.c (tq P x) = x ∧ φ = σ * P.c (tq P x) / M := by
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  obtain ⟨-, hx, hzx, -⟩ := (isLoanEq_iff hσ0 hσ1 hβ hγ).mp h
  obtain ⟨hx0, hxb, -⟩ := xStar_spec (P := P) hi
  have hc : P.c (tq P x) = x := by
    rw [hx]
    rcases hxb.lt_or_eq with hlt | heq
    · rw [tq_of_lt hlt, P.c_cinv hx0.le]
    · rw [heq, tq_of_le le_rfl]
  refine ⟨hc, ?_⟩
  rw [hc, eq_div_iff hM.ne', ← hzx, hzM]

/-- Nosal and Rocheteau (2011), p. 219: "as `σ` increases … the value of money increases": the
equilibrium quantity does not depend on `σ`, so for equilibria at `σ₁ < σ₂` (same `β`, `γ`, `M`)
the values of money satisfy `φ₁ < φ₂`. -/
theorem phi_strictMono_sigma {σ₁ σ₂ β γ i₁ i₂ z₁ z₂ x₁ x₂ s₁ s₂ φ₁ φ₂ M : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : σ₂ < 1) (h12 : σ₁ < σ₂) (hβ : 0 < β) (hγ : β < γ) (hM : 0 < M)
    (h₁ : IsLoanEq P σ₁ β γ i₁ z₁ x₁ s₁) (h₂ : IsLoanEq P σ₂ β γ i₂ z₂ x₂ s₂)
    (hz₁ : z₁ = φ₁ * M) (hz₂ : z₂ = φ₂ * M) : φ₁ < φ₂ := by
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  obtain ⟨-, rfl, e₁, -⟩ := (isLoanEq_iff hσ₁ (h12.trans hσ₂) hβ hγ).mp h₁
  obtain ⟨-, rfl, e₂, -⟩ := (isLoanEq_iff (hσ₁.trans h12) hσ₂ hβ hγ).mp h₂
  have hx0 := (xStar_spec (P := P) hi).1
  have : z₁ < z₂ := by rw [e₁, e₂]; exact mul_lt_mul_of_pos_right h12 hx0
  rw [hz₁, hz₂] at this
  exact lt_of_mul_lt_mul_right this hM.le

/-- Nosal and Rocheteau (2011), p. 219: sellers "are indifferent in terms of accumulating money
or not in the CM and lending it": at `i_ℓ = (γ − β)/β` the net return `−γz + β(1 + i_ℓ)z` of
carrying `z` and lending it is zero. -/
theorem seller_lend_indifferent {β γ : ℝ} (hβ : 0 < β) (z : ℝ) :
    -γ * z + β * (1 + (γ - β) / β) * z = 0 := by
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 219: the exact form of "`i_ℓ = (γ − β)/β ≈ (γ − 1) + r`":
with `r = 1/β − 1`, `(γ − β)/β = (γ − 1) + r + (γ − 1)r`. -/
theorem fisher_identity {β γ : ℝ} (hβ : 0 < β) :
    (γ - β) / β = (γ - 1) + (1 / β - 1) + (γ - 1) * (1 / β - 1) := by
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 219, the Fisher effect: `d i_ℓ/dγ = 1/β = 1 + r`, so the
effect of inflation on the loan rate is one-to-one up to the factor `1 + r`. -/
theorem hasDerivAt_fisher (β γ : ℝ) :
    HasDerivAt (fun g => (g - β) / β) (1 + (1 / β - 1)) γ := by
  have h := ((hasDerivAt_id' γ).sub_const β).div_const β
  refine h.congr_deriv ?_
  ring

/-! ### Instance: `u = 2√q`, `c = q` -/

open NosalRocheteau.Environment.Examples in
/-- Nosal and Rocheteau (2011), p. 218, with `u = 2√q`, `c = q`: `x*(1) = q(1) = 1/4`. -/
theorem sqrtLinear_xStar_one : xStar sqrtLinear 1 = 1 / 4 := by
  have h := (qD_mem sqrtLinear_smooth one_pos one_pos).2
  rw [sqrtLinear_qD one_pos one_pos] at h
  rw [xStar, ← h]
  change ((1 : ℝ) / (1 + 1)) ^ 2 = 1 / 4
  norm_num

open NosalRocheteau.Environment.Examples in
/-- Nosal and Rocheteau (2011), pp. 216–219, with `u = 2√q`, `c = q`, `β = 1/2`, `γ = 1`
(`r = 1`) and `σ = 1/2`: the equilibrium has `i_ℓ = 1`, `x = q = 1/4`, `z = 1/8`, `s = 1/8`. -/
theorem sqrtLinear_isLoanEq : IsLoanEq sqrtLinear (1 / 2) (1 / 2) 1 1 (1 / 8) (1 / 4) (1 / 8) := by
  rw [isLoanEq_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    show ((1 : ℝ) - 1 / 2) / (1 / 2) = 1 by norm_num, sqrtLinear_xStar_one]
  norm_num

open NosalRocheteau.Environment.Examples in
/-- Nosal and Rocheteau (2011), (8.32), p. 214, with `u = 2√q`, `c = q`, `σ = 1/2`, `r = 1`:
without a loan market `q = 1/9 < 1/4`. -/
theorem sqrtLinear_qnoloan : qD sqrtLinear (1 / 2) 1 = 1 / 9 ∧ qD sqrtLinear (1 / 2) 1 < 1 / 4 := by
  rw [sqrtLinear_qD (by norm_num) one_pos]
  norm_num

end NosalRocheteau.MoneyCredit.LoanMarket

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

set_option linter.style.longLine false
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.CM.Wb
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.CM.Ws
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.CM.cmValues_iff_budget
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.CM.Wb_linear
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.CM.Wb_argmax_indep
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.CM.Ws_linear
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.dm2_offer
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.tS_monotoneOn
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.tS_lt_of_lt
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.V2b
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.DM1Feasible
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.seller_ir_iff
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.dm1Obj
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.dm1_payoff_eq
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.creditOffer
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.cashOffer
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.dm1Obj_le
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.dm1_isMaxOn
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.dm1_isMaxOn_iff
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.dm1_unique_of_lt
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.dm1_cash_isMaxOn
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.kkt_89
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.kkt_810_neg_iff
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.Vb
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.Vb_eq_812
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.cm_isMaxOn_iff_813
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.eq_814
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.IsEquilibrium
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.isEquilibrium_iff
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.existsUnique_equilibrium
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.phi_ratio
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.q1_indep
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.q2_strictAntiOn
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.tendsto_q2
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.credit_and_money
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.indifferent_at_zero
#print axioms NosalRocheteau.MoneyCredit.Dichotomy.sqrtLinear_equilibrium
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.abs_slope_sub_le
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.hasDerivAt_of_supporting
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.qstarEps_of_nonpos
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.qstarEps_nonneg
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.qstarEps_monotone
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smax
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smax_of_nonpos
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.le_smax
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smax_pos
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smax_supporting
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smax_monotone
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.qstarEps_continuousAt
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.hasDerivAt_smax
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.qEps
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smon
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.Sb
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.qEps_mem
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smon_of_nonpos
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smon_isMaxOn
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smon_nonneg
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smon_le_smax
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smon_eq_smax_of_le
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smon_eq_of_ge
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smon_lt_smax
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smon_supporting
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smon_monotone
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smon_monotoneOn_z
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.hasDerivAt_smon
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.Sb_monotone
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.Sb_measurable
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.Sb_mem
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.Sb_monotoneOn_z
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smon_continuousOn_z
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.Sb_continuousOn_z
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.offerObj
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.OfferFeasible
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.offer_le_Sb
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.exists_offer_eq_Sb
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.epsBar
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.epsBar_pos
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.qstarEps_lt_cinv_iff
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.cinv_lt_qstarEps_iff
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.qstarEps_epsBar
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.epsBar_strictMonoOn
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.epsBar_c_qstarEps
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.D
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.D_of_le
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.D_of_ge
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.D_strictMonoOn
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smax_continuousOn
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.D_continuousOn
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.exists_D_pos
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.exists_root
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.epsC
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.epsC_spec
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.D_neg_iff
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.D_pos_iff
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.existsUnique_epsC
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.eq_816
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.Sb_of_le_epsC
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.Sb_of_epsC_lt
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.money_only_of_le
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.D_continuousAt_z
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.epsC_continuousAt
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.gder
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.epsC_num_den_pos
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.hasDerivAt_epsC
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.deriv_epsC_pos
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.epsC_strictMonoOn
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.credit_share_antitoneOn
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.ShockOn
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.ShockOn.mk
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.ShockOn.isProb
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.ShockOn.supp
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.ShockOn.emax_pos
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.shockOn_dirac
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.ES
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.zmax
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.Sb_integrable
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.ES_continuousOn
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.ES_monotoneOn
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.Sb_of_zmax_le
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.ES_of_zmax_le
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.cm_isMaxOn_iff_818
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.le_zmax_of_isMaxOn
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.exists_isMaxOn_818
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.le_of_lt_818
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.lt_of_isMaxOn_of_lt
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.fprime
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.g_sub_le
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.smon_sub_le
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.eventually_D_neg_epsBar
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.hasDerivAt_Sb_z
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.hasDerivAt_ES
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.integral_fprime
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.eq_819
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.lt_of_lt_818
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.credit_rises_with_i
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.epsBar_zmax
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.epsC_zmax_gt
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.ES_lt_zmax
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.tendsto_zmax
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.sqrtLinear_cinv
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.sqrtLinear_smax
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.sqrtLinear_smon
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.sqrtLinear_epsBar
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.sqrtLinear_epsC
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.sqrtLinear_epsC_gt
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.sqrtLinear_Sb_two
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.kink_counterexample
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.zero_demand_counterexample
#print axioms NosalRocheteau.MoneyCredit.RecordKeeping.standing_instance
#print axioms NosalRocheteau.MoneyCredit.Complementarities.CreditFeasible
#print axioms NosalRocheteau.MoneyCredit.Complementarities.creditFeasible_iff
#print axioms NosalRocheteau.MoneyCredit.Complementarities.credit_terms_iff
#print axioms NosalRocheteau.MoneyCredit.Complementarities.credit_terms_credit_only
#print axioms NosalRocheteau.MoneyCredit.Complementarities.nocredit_iff
#print axioms NosalRocheteau.MoneyCredit.Complementarities.nocredit_terms_iff
#print axioms NosalRocheteau.MoneyCredit.Complementarities.zP_eq_825
#print axioms NosalRocheteau.MoneyCredit.Complementarities.qP_lt_qstar
#print axioms NosalRocheteau.MoneyCredit.Complementarities.qP_zero
#print axioms NosalRocheteau.MoneyCredit.Complementarities.surplus_qP_zero
#print axioms NosalRocheteau.MoneyCredit.Complementarities.surplus_qP_monotone
#print axioms NosalRocheteau.MoneyCredit.Complementarities.surplus_qP_strictMonoOn
#print axioms NosalRocheteau.MoneyCredit.Complementarities.surplus_qP_continuous
#print axioms NosalRocheteau.MoneyCredit.Complementarities.surplus_qP_of_le
#print axioms NosalRocheteau.MoneyCredit.Complementarities.surplus_qP_lt
#print axioms NosalRocheteau.MoneyCredit.Complementarities.surplus_qP_pos
#print axioms NosalRocheteau.MoneyCredit.Complementarities.surplus_qP_nonneg
#print axioms NosalRocheteau.MoneyCredit.Complementarities.surplus_qP_le
#print axioms NosalRocheteau.MoneyCredit.Complementarities.lt_iff_surplus_qP_lt
#print axioms NosalRocheteau.MoneyCredit.Complementarities.surplus_qP_lt_of_lt
#print axioms NosalRocheteau.MoneyCredit.Complementarities.sellerNo
#print axioms NosalRocheteau.MoneyCredit.Complementarities.sellerYes
#print axioms NosalRocheteau.MoneyCredit.Complementarities.sellerNo_zero
#print axioms NosalRocheteau.MoneyCredit.Complementarities.sellerNo_monotone
#print axioms NosalRocheteau.MoneyCredit.Complementarities.sellerNo_of_le
#print axioms NosalRocheteau.MoneyCredit.Complementarities.buyer_gain_eq
#print axioms NosalRocheteau.MoneyCredit.Complementarities.zc
#print axioms NosalRocheteau.MoneyCredit.Complementarities.zc_existsUnique_iff
#print axioms NosalRocheteau.MoneyCredit.Complementarities.zc_spec
#print axioms NosalRocheteau.MoneyCredit.Complementarities.sellerYes_sub_sellerNo
#print axioms NosalRocheteau.MoneyCredit.Complementarities.sellerNo_lt_iff
#print axioms NosalRocheteau.MoneyCredit.Complementarities.sellerYes_lt_iff
#print axioms NosalRocheteau.MoneyCredit.Complementarities.SellerBR
#print axioms NosalRocheteau.MoneyCredit.Complementarities.sellerBR_iff
#print axioms NosalRocheteau.MoneyCredit.Complementarities.not_invest_dominant
#print axioms NosalRocheteau.MoneyCredit.Complementarities.sellerBR_iff_of_bound_lt
#print axioms NosalRocheteau.MoneyCredit.Complementarities.sellerBR_iff_of_eq_bound
#print axioms NosalRocheteau.MoneyCredit.Complementarities.buyerObj
#print axioms NosalRocheteau.MoneyCredit.Complementarities.buyerObj_eq
#print axioms NosalRocheteau.MoneyCredit.Complementarities.isMaxOn_buyerObj_iff
#print axioms NosalRocheteau.MoneyCredit.Complementarities.isMaxOn_buyerObj_one_iff
#print axioms NosalRocheteau.MoneyCredit.Complementarities.buyer_existsUnique
#print axioms NosalRocheteau.MoneyCredit.Complementarities.zB
#print axioms NosalRocheteau.MoneyCredit.Complementarities.zB_spec
#print axioms NosalRocheteau.MoneyCredit.Complementarities.isMaxOn_iff_eq_zB
#print axioms NosalRocheteau.MoneyCredit.Complementarities.lamC
#print axioms NosalRocheteau.MoneyCredit.Complementarities.wedge_nonpos_iff
#print axioms NosalRocheteau.MoneyCredit.Complementarities.lamC_le_one
#print axioms NosalRocheteau.MoneyCredit.Complementarities.lamC_lt_one
#print axioms NosalRocheteau.MoneyCredit.Complementarities.lamC_pos_iff
#print axioms NosalRocheteau.MoneyCredit.Complementarities.not_isMaxOn_zero
#print axioms NosalRocheteau.MoneyCredit.Complementarities.zB_eq_zero_iff
#print axioms NosalRocheteau.MoneyCredit.Complementarities.zB_pos_iff
#print axioms NosalRocheteau.MoneyCredit.Complementarities.zB_le
#print axioms NosalRocheteau.MoneyCredit.Complementarities.zB_antitoneOn
#print axioms NosalRocheteau.MoneyCredit.Complementarities.num830
#print axioms NosalRocheteau.MoneyCredit.Complementarities.den830
#print axioms NosalRocheteau.MoneyCredit.Complementarities.den830_pos
#print axioms NosalRocheteau.MoneyCredit.Complementarities.hasDerivAt_buyerObj
#print axioms NosalRocheteau.MoneyCredit.Complementarities.num830_neg
#print axioms NosalRocheteau.MoneyCredit.Complementarities.wedge_pos_of_lt
#print axioms NosalRocheteau.MoneyCredit.Complementarities.zB_eq_of_lt
#print axioms NosalRocheteau.MoneyCredit.Complementarities.qP_zB
#print axioms NosalRocheteau.MoneyCredit.Complementarities.ratio_eq_831
#print axioms NosalRocheteau.MoneyCredit.Complementarities.numerator_830_eq_zero
#print axioms NosalRocheteau.MoneyCredit.Complementarities.rhs831_strictMonoOn
#print axioms NosalRocheteau.MoneyCredit.Complementarities.zB_strictAntiOn
#print axioms NosalRocheteau.MoneyCredit.Complementarities.IsEquilibrium
#print axioms NosalRocheteau.MoneyCredit.Complementarities.isEquilibrium_iff
#print axioms NosalRocheteau.MoneyCredit.Complementarities.isEquilibrium_iff_of_bound_lt
#print axioms NosalRocheteau.MoneyCredit.Complementarities.zB_one
#print axioms NosalRocheteau.MoneyCredit.Complementarities.isEquilibrium_one_zero
#print axioms NosalRocheteau.MoneyCredit.Complementarities.isEquilibrium_zero_z0
#print axioms NosalRocheteau.MoneyCredit.Complementarities.qP_mem_Ioo
#print axioms NosalRocheteau.MoneyCredit.Complementarities.exists_zB_eq
#print axioms NosalRocheteau.MoneyCredit.Complementarities.equilibria_eq_three
#print axioms NosalRocheteau.MoneyCredit.Complementarities.equilibria_ncard_three
#print axioms NosalRocheteau.MoneyCredit.Complementarities.isEquilibrium_iff_of_z0_lt
#print axioms NosalRocheteau.MoneyCredit.Complementarities.isEquilibrium_iff_of_eq_bound
#print axioms NosalRocheteau.MoneyCredit.Complementarities.equilibria_infinite_of_eq_bound
#print axioms NosalRocheteau.MoneyCredit.Complementarities.isEquilibrium_iff_of_z0_eq
#print axioms NosalRocheteau.MoneyCredit.Complementarities.eventually_zc_lt_z0
#print axioms NosalRocheteau.MoneyCredit.Complementarities.z0_lt_zc_of_le
#print axioms NosalRocheteau.MoneyCredit.Complementarities.welfare
#print axioms NosalRocheteau.MoneyCredit.Complementarities.welfare_zero
#print axioms NosalRocheteau.MoneyCredit.Complementarities.welfare_one
#print axioms NosalRocheteau.MoneyCredit.Complementarities.welfare_gap_at_zc
#print axioms NosalRocheteau.MoneyCredit.Complementarities.eventually_welfare_zero_lt_one
#print axioms NosalRocheteau.MoneyCredit.Complementarities.tendsto_welfare_z0
#print axioms NosalRocheteau.MoneyCredit.Complementarities.eventually_welfare_one_lt_zero
#print axioms NosalRocheteau.MoneyCredit.Complementarities.eventually_inferior_credit
#print axioms NosalRocheteau.MoneyCredit.Complementarities.SqrtLinear.surplus_sq
#print axioms NosalRocheteau.MoneyCredit.Complementarities.SqrtLinear.surplus_qstar
#print axioms NosalRocheteau.MoneyCredit.Complementarities.SqrtLinear.qP_z0
#print axioms NosalRocheteau.MoneyCredit.Complementarities.SqrtLinear.z0_eq
#print axioms NosalRocheteau.MoneyCredit.Complementarities.SqrtLinear.sqrtLinear_three_equilibria
#print axioms NosalRocheteau.MoneyCredit.Complementarities.SqrtLinear.sqrtLinear_unique_credit
#print axioms NosalRocheteau.MoneyCredit.Complementarities.SqrtLinear.sqrtLinear_unique_monetary
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.Wb
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.Vhat
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.Vhat_borrow
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.Wb_lend
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.borrowObj
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.borrowObj_eq
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.isMaxOn_borrowObj_iff
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.xStar
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.xStar_spec
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.demandObj_strictAntiOn
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.borrow_isMaxOn_iff
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.borrow_zero_rate_iff
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.tS_monotoneOn
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.borrow_not_isMaxOn
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.eq_836
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.xStar_strictAntiOn
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.loanDemand_antitoneOn
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.lend_isMaxOn_iff
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.lend_zero_rate
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.lend_nominal_isMaxOn_iff
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.bVal
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.lVal
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.cmObj
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.bVal_eq
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.bVal_zero_rate
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.lVal_eq
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.IsLoanEq
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.cmObj_of_le
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.cmObj_of_ge
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.isLoanEq_iff
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.isLoanEq_active
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.not_isLoanEq_inactive
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.noloan_violates_836
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.eq_832
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.eq_838_general
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.eq_838
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.eq_839
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.eq_837
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.qloan_gt_qnoloan
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.loan_size
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.eq_840
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.phi_strictMono_sigma
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.seller_lend_indifferent
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.fisher_identity
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.hasDerivAt_fisher
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.sqrtLinear_xStar_one
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.sqrtLinear_isLoanEq
#print axioms NosalRocheteau.MoneyCredit.LoanMarket.sqrtLinear_qnoloan
#print axioms NosalRocheteau.MoneyCredit.Partnerships.LTFeasible
#print axioms NosalRocheteau.MoneyCredit.Partnerships.lt_terms_iff
#print axioms NosalRocheteau.MoneyCredit.Partnerships.lt_terms_credit_only
#print axioms NosalRocheteau.MoneyCredit.Partnerships.qstar_all_z_iff
#print axioms NosalRocheteau.MoneyCredit.Partnerships.WLs
#print axioms NosalRocheteau.MoneyCredit.Partnerships.seller_participation_iff
#print axioms NosalRocheteau.MoneyCredit.Partnerships.SellerSystem
#print axioms NosalRocheteau.MoneyCredit.Partnerships.SellerSystem.mk
#print axioms NosalRocheteau.MoneyCredit.Partnerships.SellerSystem.Wus
#print axioms NosalRocheteau.MoneyCredit.Partnerships.SellerSystem.Vus
#print axioms NosalRocheteau.MoneyCredit.Partnerships.SellerSystem.VLs
#print axioms NosalRocheteau.MoneyCredit.Partnerships.SellerSystem.VSs
#print axioms NosalRocheteau.MoneyCredit.Partnerships.SellerSystem.eq_843
#print axioms NosalRocheteau.MoneyCredit.Partnerships.SellerSystem.eq_844
#print axioms NosalRocheteau.MoneyCredit.Partnerships.SellerSystem.eq_846
#print axioms NosalRocheteau.MoneyCredit.Partnerships.SellerSystem.eq_850
#print axioms NosalRocheteau.MoneyCredit.Partnerships.cmVal
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.mk
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.Wu
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.Vu
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.VL
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.VS
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.WL
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.zu
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.zl
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.zu_nonneg
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.zl_nonneg
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.zu_max
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.zl_max
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.eq_841
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.eq_842
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.eq_845
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.eq_848
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.eq_849
#print axioms NosalRocheteau.MoneyCredit.Partnerships.SellerSystem.values_zero
#print axioms NosalRocheteau.MoneyCredit.Partnerships.exists_sellerSystem
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.Wu_linear
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.WL_linear
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.ic_iff
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.VS_eq
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.VL_eq
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.Vu_eq
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.cmVal_Vu
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.cmVal_VL
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.zl_eq_zero
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.zu_isMaxOn_854
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.c_qS
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.eq_855
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.zu_eq_zero_of_sigmaS
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.eq_858
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.eq_859
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.eq_860
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.eq_appendix_Vu
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.eq_appendix_main
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.eq_856_iff_857
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.ic_iff_mem_AR
#print axioms NosalRocheteau.MoneyCredit.Partnerships.exists_buyerSystem
#print axioms NosalRocheteau.MoneyCredit.Partnerships.mVal
#print axioms NosalRocheteau.MoneyCredit.Partnerships.rhs857
#print axioms NosalRocheteau.MoneyCredit.Partnerships.le_mVal
#print axioms NosalRocheteau.MoneyCredit.Partnerships.BuyerSystem.rhs_eq
#print axioms NosalRocheteau.MoneyCredit.Partnerships.mVal_strictMonoOn_sigma
#print axioms NosalRocheteau.MoneyCredit.Partnerships.mVal_antitoneOn_i
#print axioms NosalRocheteau.MoneyCredit.Partnerships.mVal_strictAntiOn_i
#print axioms NosalRocheteau.MoneyCredit.Partnerships.rhs857_strictAntiOn_sigmaS
#print axioms NosalRocheteau.MoneyCredit.Partnerships.rhs857_strictMonoOn_i
#print axioms NosalRocheteau.MoneyCredit.Partnerships.ic857_of_sigmaS_le
#print axioms NosalRocheteau.MoneyCredit.Partnerships.ic857_of_i_le
#print axioms NosalRocheteau.MoneyCredit.Partnerships.lt_terms_of_857
#print axioms NosalRocheteau.MoneyCredit.Partnerships.zu_strictMonoOn_sigmaS
#print axioms NosalRocheteau.MoneyCredit.Partnerships.sqrtLinear_mVal
#print axioms NosalRocheteau.MoneyCredit.Partnerships.sqrtLinear_ic857
