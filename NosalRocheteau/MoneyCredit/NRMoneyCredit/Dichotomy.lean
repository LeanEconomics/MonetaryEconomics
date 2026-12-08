/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.MoneyDemand
import NREnvironment.CentralMarket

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
