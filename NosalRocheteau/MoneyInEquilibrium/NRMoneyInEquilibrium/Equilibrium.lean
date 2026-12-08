/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.MoneyDemand
import NREnvironment.CentralMarket
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Equilibrium with divisible money

Nosal and Rocheteau (2011), Chapter 4, Section 4.1, pp. 62–69, eqs. (4.1)–(4.4), (4.11)–(4.16)
and the feasibility bound of p. 69.

* (4.1)–(4.4): the CM value function is linear, `W_t(m) = φ_t m + W_t(0)` (`cm_linear`, the core
  lemma `CentralMarket.W_money_linear`).
* (4.11)–(4.13): substituting the buyer's DM value `V_{t+1}(m) = σ S(φ_{t+1} m) + φ_{t+1} m +
  W_{t+1}(0)` into (4.3) leaves the problem `max_{m ≥ 0} −(φ_t − β φ_{t+1}) m + β σ S(φ_{t+1} m)`
  (`cm_objective_eq`), which is `β` times (4.13) and, in real balances `z = φ_{t+1} m`, `β` times
  the money-demand problem at the nominal rate `1 + i = φ_t/(β φ_{t+1})`
  (`buyerObj_eq_demandObj`). Its solutions (T4.4): none if `φ_t < β φ_{t+1}`
  (`buyerArgmax_of_lt`), all `m ≥ c(q*)/φ_{t+1}` if `φ_t = β φ_{t+1}` (`buyerArgmax_of_eq`),
  and the unique `m` solving (4.14) if `φ_t > β φ_{t+1}` (`buyerArgmax_of_gt`, `foc_eq_414`).
  The seller's problem (4.15) (`sellerArgmax_of_lt`, `sellerArgmax_of_eq`, `sellerArgmax_of_gt`).
* T4.5: the aggregate demand correspondence `M^d(φ_t)` (`aggDemand_of_eq`, `aggDemand_of_gt`)
  and market clearing `M ∈ M^d(φ_t)` iff the difference equation (4.16)
  `φ_t = β φ_{t+1} [1 + σ (u'(q)/c'(q) − 1)^+]`, `q = c⁻¹(φ_{t+1} M)` (`marketClears_iff`;
  also for `φ_{t+1} = 0`). An equilibrium is a sequence `φ : ℕ → ℝ`, `φ_t ≥ 0`, solving (4.16)
  (`IsEquilibrium`, `isEquilibrium_iff_marketClears`); it is either identically zero or
  everywhere positive (`IsEquilibrium.eq_zero_or_pos`).
* T4.6: the feasibility bound `φ_t M ≤ σ (u(q*) − c(q*))/(1 − β)` (`feasibility_bound`), from the
  book's welfare accounting, which we state as the buyer's value recursions along the path
  (bounded values, optimal holdings `M`, the option of holding no money). The difference
  equation alone does not imply the bound: paths with `φ_{t+1} M ≥ c(q*)` grow like `β^{−t}`.
-/

namespace NosalRocheteau.MoneyInEquilibrium.Equilibrium

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand

/-- Nosal and Rocheteau (2011), Ch 4, (4.1)–(4.3), p. 63 (T4.1): the buyer's CM value function is
linear in money, `W_t(m) = φ_t m + W_t(0)`, with holdings `m' ∈ ℝ₊` (core lemma
`CentralMarket.W_money_linear`). -/
theorem cm_linear {φ β : ℝ} {V : ℝ → ℝ}
    (hb : BddAbove (CentralMarket.contObj (fun m => φ * m) β V '' Set.Ici 0)) (m : ℝ) :
    CentralMarket.W (Set.Ici 0) (fun m => φ * m) β V m =
      φ * m + CentralMarket.W (Set.Ici 0) (fun m => φ * m) β V 0 :=
  CentralMarket.W_money_linear ⟨0, le_rfl⟩ hb m

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66, multiplied by `β`: the buyer's CM choice of
money `m`, `−(φ_t − β φ_{t+1}) m + β σ S(φ_{t+1} m)`. -/
noncomputable def buyerObj (P : DMPrefs) (β σ φt φt1 m : ℝ) : ℝ :=
  -(φt - β * φt1) * m + β * σ * tS P (φt1 * m)

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), Ch 4, (4.3) and (4.12)–(4.13), p. 66: with the buyer's DM value
`V_{t+1}(m) = σ S(φ_{t+1} m) + φ_{t+1} m + W_{t+1}(0)` (`Vb_tioli`), the CM objective
`−φ_t m + β V_{t+1}(m)` is `β W_{t+1}(0)` plus the objective of (4.13). -/
theorem cm_objective_eq {β σ φt φt1 : ℝ} {W : ℝ → ℝ} (hφ1 : 0 < φt1)
    (hW : ∀ m, W m = φt1 * m + W 0) (m : ℝ) :
    -(φt * m) + β * DecentralMarket.Vb σ P.u W (fun m => (offer P φt1 m).1)
      (fun m => (offer P φt1 m).2) m = β * W 0 + buyerObj P β σ φt φt1 m := by
  rw [Vb_tioli hφ1 hW m, buyerObj]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66: for `φ_{t+1} > 0`, (4.13) is `β` times the
money-demand problem in real balances `z = φ_{t+1} m` at the nominal rate
`i = φ_t/(β φ_{t+1}) − 1`. -/
theorem buyerObj_eq_demandObj {β σ φt φt1 : ℝ} (hβ : 0 < β) (hφ1 : 0 < φt1) (m : ℝ) :
    buyerObj P β σ φt φt1 m = β * demandObj (tS P) σ (φt / (β * φt1) - 1) (φt1 * m) := by
  unfold buyerObj demandObj
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: the nominal rate of (4.13) is
`i = (φ_t/φ_{t+1} − β)/β`. -/
theorem rate_eq {β φt φt1 : ℝ} (hβ : 0 < β) (hφ1 : 0 < φt1) :
    φt / (β * φt1) - 1 = (φt / φt1 - β) / β := by
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66: the buyer's optimal money holdings. -/
def buyerArgmax (P : DMPrefs) (β σ φt φt1 : ℝ) : Set ℝ :=
  {m | 0 ≤ m ∧ IsMaxOn (buyerObj P β σ φt φt1) (Set.Ici 0) m}

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66: for `φ_{t+1} > 0`, `m` solves (4.13) iff
`z = φ_{t+1} m` solves the money-demand problem. -/
theorem mem_buyerArgmax_iff {β σ φt φt1 m : ℝ} (hβ : 0 < β) (hφ1 : 0 < φt1) :
    m ∈ buyerArgmax P β σ φt φt1 ↔
      0 ≤ m ∧ IsMaxOn (demandObj (tS P) σ (φt / (β * φt1) - 1)) (Set.Ici 0) (φt1 * m) := by
  simp only [buyerArgmax, Set.mem_ofPred_eq]
  refine and_congr_right (fun _ => ⟨fun h y (hy : 0 ≤ y) => ?_, fun h y (hy : 0 ≤ y) => ?_⟩)
  · have h1 : buyerObj P β σ φt φt1 (y / φt1) ≤ buyerObj P β σ φt φt1 m :=
      h (Set.mem_Ici.mpr (div_nonneg hy hφ1.le))
    rw [buyerObj_eq_demandObj hβ hφ1, buyerObj_eq_demandObj hβ hφ1,
      mul_div_cancel₀ _ hφ1.ne'] at h1
    exact le_of_mul_le_mul_left h1 hβ
  · have h1 := h (Set.mem_Ici.mpr (mul_nonneg hφ1.le hy))
    change buyerObj P β σ φt φt1 y ≤ buyerObj P β σ φt φt1 m
    rw [buyerObj_eq_demandObj hβ hφ1, buyerObj_eq_demandObj hβ hφ1]
    exact mul_le_mul_of_nonneg_left h1 hβ.le

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 1, p. 66 (T4.4): if `φ_t/φ_{t+1} < β` the
buyer's problem has no solution. -/
theorem buyerArgmax_of_lt {β σ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) (hφ1 : 0 < φt1)
    (h : φt < β * φt1) : buyerArgmax P β σ φt φt1 = ∅ := by
  refine Set.eq_empty_of_forall_notMem (fun m hm => ?_)
  rw [mem_buyerArgmax_iff hβ hφ1] at hm
  have hi : φt / (β * φt1) - 1 < 0 := by
    rw [sub_neg, div_lt_one (mul_pos hβ hφ1)]; exact h
  exact tioli_not_exists_of_neg hσ hi ⟨_, hm.2⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 2, p. 67 (T4.4): if `φ_t/φ_{t+1} = β` the
buyer's solutions are all `m ≥ c(q*)/φ_{t+1}`. -/
theorem buyerArgmax_of_eq {β σ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hφ1 : 0 < φt1)
    (h : φt = β * φt1) : buyerArgmax P β σ φt φt1 = Set.Ici (P.c P.qstar / φt1) := by
  ext m
  rw [mem_buyerArgmax_iff hβ hφ1, h, div_self (mul_pos hβ hφ1).ne', sub_self, Set.mem_Ici,
    div_le_iff₀ hφ1]
  constructor
  · rintro ⟨hm, hmax⟩
    rw [mul_comm]
    exact (tioli_isMaxOn_zero_iff hσ (mul_nonneg hφ1.le hm)).mp hmax
  · intro hm
    have hm0 : 0 ≤ m := by
      have := zbar_pos P
      by_contra hneg
      nlinarith
    refine ⟨hm0, (tioli_isMaxOn_zero_iff hσ (mul_nonneg hφ1.le hm0)).mpr ?_⟩
    rw [mul_comm]
    exact hm

/-- Nosal and Rocheteau (2011), Ch 4, (4.13)–(4.14), case 3, p. 67 (T4.4): if
`φ_t/φ_{t+1} > β` the buyer's problem has the unique solution `m = c(q(i))/φ_{t+1}` with
`i = φ_t/(β φ_{t+1}) − 1 > 0`. -/
theorem buyerArgmax_of_gt (hS : P.Smooth) {β σ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hφ1 : 0 < φt1) (h : β * φt1 < φt) :
    buyerArgmax P β σ φt φt1 = {P.c (qD P σ (φt / (β * φt1) - 1)) / φt1} := by
  have hi : 0 < φt / (β * φt1) - 1 := by
    rw [sub_pos, one_lt_div (mul_pos hβ hφ1)]; exact h
  ext m
  rw [mem_buyerArgmax_iff hβ hφ1, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm, hmax⟩
    rw [eq_div_iff hφ1.ne', mul_comm]
    exact (tioli_isMaxOn_iff hS hσ hi (mul_nonneg hφ1.le hm)).mp hmax
  · intro hm
    have hm0 : 0 ≤ m := by
      rw [hm]; exact div_nonneg (P.c_nonneg (qD_mem hS hσ hi).1.1.le) hφ1.le
    refine ⟨hm0, (tioli_isMaxOn_iff hS hσ hi (mul_nonneg hφ1.le hm0)).mpr ?_⟩
    rw [hm, mul_div_cancel₀ _ hφ1.ne']

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: if `φ_t/φ_{t+1} > β`, the buyer's solution
`m` satisfies `u'(q)/c'(q) = 1 + (1/σ)(φ_t/φ_{t+1} − β)/β` at `q = c⁻¹(φ_{t+1} m)`, and spends
all his money, `c(q) = φ_{t+1} m < c(q*)`. -/
theorem foc_eq_414 (hS : P.Smooth) {β σ φt φt1 m : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hφ1 : 0 < φt1) (h : β * φt1 < φt) (hm : m ∈ buyerArgmax P β σ φt φt1) :
    ratio P (P.cinv (φt1 * m)) = 1 + 1 / σ * ((φt / φt1 - β) / β) ∧
      P.c (P.cinv (φt1 * m)) = φt1 * m ∧ φt1 * m < P.c P.qstar := by
  have hi : 0 < φt / (β * φt1) - 1 := by
    rw [sub_pos, one_lt_div (mul_pos hβ hφ1)]; exact h
  rw [buyerArgmax_of_gt hS hβ hσ hφ1 h, Set.mem_singleton_iff] at hm
  have hz : φt1 * m = P.c (qD P σ (φt / (β * φt1) - 1)) := by
    rw [hm, mul_div_cancel₀ _ hφ1.ne']
  have hq := qD_mem hS hσ hi
  have hc := P.c_strictMonoOn (Set.mem_Ici.mpr hq.1.1.le) (Set.mem_Ici.mpr P.qstar_pos.le) hq.1.2
  rw [hz, P.cinv_c hq.1.1.le, ratio_qD hS hσ hi, rate_eq hβ hφ1]
  rw [rate_eq hβ hφ1] at hc
  exact ⟨by ring, rfl, hc⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.15), p. 67, multiplied by `β φ_{t+1}`: the seller's
choice of money, `−(φ_t − β φ_{t+1}) m`. -/
def sellerObj (β φt φt1 m : ℝ) : ℝ := -(φt - β * φt1) * m

/-- Nosal and Rocheteau (2011), Ch 4, (4.15), p. 67: the seller's optimal money holdings. -/
def sellerArgmax (β φt φt1 : ℝ) : Set ℝ := {m | 0 ≤ m ∧ IsMaxOn (sellerObj β φt φt1) (Set.Ici 0) m}

/-- Nosal and Rocheteau (2011), Ch 4, p. 67: the seller's DM value with take-it-or-leave-it
offers is `V^s(m) = φ m + W^s(0)`: the seller has no surplus, `c(q) = φ d`. -/
theorem Vs_tioli {σ φ m z : ℝ} {Ws : ℝ → ℝ} (hφ : 0 < φ) (hW : ∀ m, Ws m = φ * m + Ws 0) :
    DecentralMarket.Vs σ P.c Ws (offer P φ z).1 (offer P φ z).2 m = φ * m + Ws 0 := by
  rw [DecentralMarket.Vs_linear hW]
  simp only [offer]
  rw [mul_div_cancel₀ _ hφ.ne']
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.15), p. 67: if `φ_t/φ_{t+1} < β` the seller's problem
has no solution. -/
theorem sellerArgmax_of_lt {β φt φt1 : ℝ} (h : φt < β * φt1) : sellerArgmax β φt φt1 = ∅ := by
  refine Set.eq_empty_of_forall_notMem (fun m ⟨hm, hmax⟩ => ?_)
  have h1 : sellerObj β φt φt1 (m + 1) ≤ sellerObj β φt φt1 m :=
    hmax (Set.mem_Ici.mpr (by linarith))
  unfold sellerObj at h1
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.15), p. 67: if `φ_t/φ_{t+1} = β` the seller is
indifferent among all `m ≥ 0`. -/
theorem sellerArgmax_of_eq {β φt φt1 : ℝ} (h : φt = β * φt1) :
    sellerArgmax β φt φt1 = Set.Ici 0 := by
  ext m
  simp only [sellerArgmax, Set.mem_ofPred_eq, Set.mem_Ici]
  refine ⟨fun h' => h'.1, fun hm => ⟨hm, fun y _ => ?_⟩⟩
  change sellerObj β φt φt1 y ≤ sellerObj β φt φt1 m
  simp [sellerObj, h]

/-- Nosal and Rocheteau (2011), Ch 4, (4.15), p. 67: if `φ_t/φ_{t+1} > β` the seller holds no
money. -/
theorem sellerArgmax_of_gt {β φt φt1 : ℝ} (h : β * φt1 < φt) : sellerArgmax β φt φt1 = {0} := by
  ext m
  simp only [sellerArgmax, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm, hmax⟩
    have h1 : sellerObj β φt φt1 0 ≤ sellerObj β φt φt1 m := hmax (Set.mem_Ici.mpr le_rfl)
    unfold sellerObj at h1
    nlinarith
  · rintro rfl
    refine ⟨le_rfl, fun y (hy : 0 ≤ y) => ?_⟩
    change sellerObj β φt φt1 y ≤ sellerObj β φt φt1 0
    unfold sellerObj
    nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 67: the aggregate money demand correspondence
`M^d(φ_t)`, the sums of the buyers' and the sellers' optimal holdings (unit measures). -/
def aggDemand (P : DMPrefs) (β σ φt φt1 : ℝ) : Set ℝ :=
  {m | ∃ mb ∈ buyerArgmax P β σ φt φt1, ∃ ms ∈ sellerArgmax β φt φt1, m = mb + ms}

/-- Nosal and Rocheteau (2011), Ch 4, p. 67, Fig. 4.3 (T4.5): if `φ_t = β φ_{t+1}`,
`M^d(φ_t) = [c(q*)/φ_{t+1}, ∞)`. -/
theorem aggDemand_of_eq {β σ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hφ1 : 0 < φt1)
    (h : φt = β * φt1) : aggDemand P β σ φt φt1 = Set.Ici (P.c P.qstar / φt1) := by
  ext m
  simp only [aggDemand, buyerArgmax_of_eq hβ hσ hφ1 h, sellerArgmax_of_eq h, Set.mem_Ici,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨mb, hmb, ms, hms, rfl⟩
    linarith
  · intro hm
    exact ⟨m, hm, 0, le_rfl, by ring⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 67, Fig. 4.3 (T4.5): if `φ_t > β φ_{t+1}`,
`M^d(φ_t) = {m}` with `m` solving (4.14). -/
theorem aggDemand_of_gt (hS : P.Smooth) {β σ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hφ1 : 0 < φt1) (h : β * φt1 < φt) :
    aggDemand P β σ φt φt1 = {P.c (qD P σ (φt / (β * φt1) - 1)) / φt1} := by
  ext m
  simp only [aggDemand, buyerArgmax_of_gt hS hβ hσ hφ1 h, sellerArgmax_of_gt h,
    Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨mb, rfl, ms, rfl, rfl⟩
    ring
  · intro hm
    exact ⟨_, rfl, 0, rfl, by rw [hm]; ring⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 67 (T4.5): if `φ_t < β φ_{t+1}`, `M^d(φ_t)` is empty. -/
theorem aggDemand_of_lt {β σ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) (hφ1 : 0 < φt1)
    (h : φt < β * φt1) : aggDemand P β σ φt φt1 = ∅ := by
  ext m
  simp only [aggDemand, buyerArgmax_of_lt hβ hσ hφ1 h, Set.mem_empty_iff_false, false_and,
    exists_false, Set.mem_ofPred_eq]

/-- Nosal and Rocheteau (2011), Ch 4, p. 68: the money market clears, `M ∈ M^d(φ_t)`. -/
def MarketClears (P : DMPrefs) (β σ M φt φt1 : ℝ) : Prop := M ∈ aggDemand P β σ φt φt1

/-- Nosal and Rocheteau (2011), Ch 4, (4.16), p. 68: the right side of the difference equation,
`Γ(φ_{t+1}) = β φ_{t+1} [1 + σ (u'(q)/c'(q) − 1)^+]` with `q = c⁻¹(φ_{t+1} M)`. -/
noncomputable def Gamma (P : DMPrefs) (β σ M x : ℝ) : ℝ :=
  β * x * (1 + σ * max (ratio P (P.cinv (x * M)) - 1) 0)

/-- Nosal and Rocheteau (2011), Ch 4, (4.16), p. 68: `Γ(0) = 0`. -/
theorem Gamma_zero {β σ M : ℝ} : Gamma P β σ M 0 = 0 := by simp [Gamma]

/-- Nosal and Rocheteau (2011), Ch 4, (4.16), p. 68: `Γ(x) ≥ β x` for `x ≥ 0`, `σ ≥ 0`, `β ≥ 0`. -/
theorem le_Gamma {β σ M x : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hx : 0 ≤ x) :
    β * x ≤ Gamma P β σ M x := by
  unfold Gamma
  have : 0 ≤ σ * max (ratio P (P.cinv (x * M)) - 1) 0 := mul_nonneg hσ (le_max_right _ _)
  have hbx : 0 ≤ β * x := mul_nonneg hβ hx
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 71: `Γ(x) = β x` when `x M ≥ c(q*)` (the liquidity factor
vanishes). -/
theorem Gamma_of_le (hS : P.Smooth) {β σ M x : ℝ} (hx : 0 ≤ x * M) (h : P.c P.qstar ≤ x * M) :
    Gamma P β σ M x = β * x := by
  have hq : P.qstar ≤ P.cinv (x * M) := by
    rw [← P.cinv_c P.qstar_pos.le]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg P.qstar_pos.le))
      (Set.mem_Ici.mpr hx) h
  have := ratio_le_one hS hq
  rw [Gamma, max_eq_right (by linarith)]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.16), p. 68, and appendix p. 93: `Γ(x) =
β x [1 + σ (u'(q)/c'(q) − 1)]` with `q = c⁻¹(x M) < q*` when `0 < x M < c(q*)`. -/
theorem Gamma_of_lt (hS : P.Smooth) {β σ M x : ℝ} (hx : 0 < x * M) (h : x * M < P.c P.qstar) :
    Gamma P β σ M x = β * x * (1 + σ * (ratio P (P.cinv (x * M)) - 1)) := by
  have hq : P.cinv (x * M) < P.qstar := (P.cinv_lt_iff hx.le P.qstar_pos.le).mpr h
  have := one_lt_ratio hS (P.cinv_pos hx) hq
  rw [Gamma, max_eq_left (by linarith)]

/-- Nosal and Rocheteau (2011), Ch 4, (4.16), p. 68 (T4.5): for `φ_t, φ_{t+1} ≥ 0`, the money
market clears iff `φ_t = Γ(φ_{t+1})`, the difference equation (4.16). -/
theorem marketClears_iff (hS : P.Smooth) {β σ M φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hM : 0 < M) (hφt : 0 ≤ φt) (hφ1 : 0 ≤ φt1) :
    MarketClears P β σ M φt φt1 ↔ φt = Gamma P β σ M φt1 := by
  rcases hφ1.lt_or_eq with hφ1 | hφ1
  · rcases lt_trichotomy φt (β * φt1) with hlt | heq | hgt
    · rw [MarketClears, aggDemand_of_lt hβ hσ.le hφ1 hlt]
      simp only [Set.mem_empty_iff_false, false_iff]
      intro he
      have := le_Gamma (P := P) (M := M) hβ.le hσ.le hφ1.le
      linarith
    · rw [MarketClears, aggDemand_of_eq hβ hσ hφ1 heq, Set.mem_Ici, div_le_iff₀ hφ1]
      constructor
      · intro hle
        rw [Gamma_of_le hS (by positivity) (by linarith), heq]
      · intro hG
        by_contra hlt
        have hlt' : φt1 * M < P.c P.qstar := by linarith
        have hpos : 0 < φt1 * M := mul_pos hφ1 hM
        rw [Gamma_of_lt hS hpos hlt'] at hG
        have h1 := one_lt_ratio hS (P.cinv_pos hpos)
          ((P.cinv_lt_iff hpos.le P.qstar_pos.le).mpr hlt')
        have : 0 < β * φt1 * (σ * (ratio P (P.cinv (φt1 * M)) - 1)) :=
          mul_pos (mul_pos hβ hφ1) (mul_pos hσ (by linarith))
        nlinarith
    · have hi : 0 < φt / (β * φt1) - 1 := by
        rw [sub_pos, one_lt_div (mul_pos hβ hφ1)]; exact hgt
      have hq := qD_mem hS hσ hi
      rw [MarketClears, aggDemand_of_gt hS hβ hσ hφ1 hgt, Set.mem_singleton_iff,
        eq_div_iff hφ1.ne']
      constructor
      · intro hMe
        have hpos : 0 < M * φt1 := mul_pos hM hφ1
        have hlt : φt1 * M < P.c P.qstar := by
          rw [mul_comm, hMe]
          exact P.c_strictMonoOn (Set.mem_Ici.mpr hq.1.1.le) (Set.mem_Ici.mpr P.qstar_pos.le)
            hq.1.2
        rw [Gamma_of_lt hS (by linarith) hlt, mul_comm φt1 M, hMe, P.cinv_c hq.1.1.le,
          ratio_qD hS hσ hi]
        field_simp
        ring
      · intro hG
        have hpos : 0 < φt1 * M := mul_pos hφ1 hM
        rcases lt_or_ge (φt1 * M) (P.c P.qstar) with hlt | hge
        · rw [Gamma_of_lt hS hpos hlt] at hG
          have hr : ratio P (P.cinv (φt1 * M)) = 1 + (φt / (β * φt1) - 1) / σ := by
            rw [hG]
            field_simp
            ring
          have := (eq_qD_iff hS hσ hi (P.cinv_pos hpos)).mp hr
          rw [← this, P.c_cinv hpos.le, mul_comm]
        · rw [Gamma_of_le hS hpos.le hge] at hG
          linarith
  · subst hφ1
    have hb : buyerObj P β σ φt 0 = fun m => -(φt - β * 0) * m := by
      funext m
      simp [buyerObj, tS, (tioli P).Sb_zero]
    rw [MarketClears, Gamma_zero]
    rcases hφt.lt_or_eq with hpos | hzero
    · constructor
      · rintro ⟨mb, ⟨hmb, hmaxb⟩, ms, ⟨hms, hmaxs⟩, hsum⟩
        have hs0 : ms = 0 := by
          have h1 : sellerObj β φt 0 0 ≤ sellerObj β φt 0 ms := hmaxs (Set.mem_Ici.mpr le_rfl)
          unfold sellerObj at h1
          nlinarith
        have hb0 : mb = 0 := by
          have h1 : buyerObj P β σ φt 0 0 ≤ buyerObj P β σ φt 0 mb :=
            hmaxb (Set.mem_Ici.mpr le_rfl)
          rw [hb] at h1
          nlinarith
        rw [hs0, hb0] at hsum
        linarith
      · intro h; linarith
    · subst hzero
      refine iff_of_true ?_ rfl
      refine ⟨M, ⟨hM.le, fun y _ => ?_⟩, 0, ⟨le_rfl, fun y _ => ?_⟩, by ring⟩
      · change buyerObj P β σ 0 0 y ≤ buyerObj P β σ 0 0 M
        rw [hb]; simp
      · change sellerObj β 0 0 y ≤ sellerObj β 0 0 0
        simp [sellerObj]

/-- Nosal and Rocheteau (2011), Ch 4, p. 69: an equilibrium of the economy with divisible money is
a sequence `φ_t ≥ 0` solving the difference equation (4.16). -/
def IsEquilibrium (P : DMPrefs) (β σ M : ℝ) (φ : ℕ → ℝ) : Prop :=
  ∀ t, 0 ≤ φ t ∧ φ t = Gamma P β σ M (φ (t + 1))

/-- Nosal and Rocheteau (2011), Ch 4, pp. 68–69 (T4.5): `φ` is an equilibrium iff the money
market clears in every period. -/
theorem isEquilibrium_iff_marketClears (hS : P.Smooth) {β σ M : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hM : 0 < M) (φ : ℕ → ℝ) :
    IsEquilibrium P β σ M φ ↔ ∀ t, 0 ≤ φ t ∧ MarketClears P β σ M (φ t) (φ (t + 1)) := by
  constructor
  · intro h t
    exact ⟨(h t).1, (marketClears_iff hS hβ hσ hM (h t).1 (h (t + 1)).1).mpr (h t).2⟩
  · intro h t
    exact ⟨(h t).1, (marketClears_iff hS hβ hσ hM (h t).1 (h (t + 1)).1).mp (h t).2⟩

/-- Nosal and Rocheteau (2011), Ch 4, pp. 69–70: in an equilibrium money is either never valued
or always valued. -/
theorem IsEquilibrium.eq_zero_or_pos {β σ M : ℝ} {φ : ℕ → ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ)
    (h : IsEquilibrium P β σ M φ) : (∀ t, φ t = 0) ∨ (∀ t, 0 < φ t) := by
  have step : ∀ t, φ t = 0 ↔ φ (t + 1) = 0 := by
    intro t
    constructor
    · intro h0
      by_contra hne
      have hpos : 0 < φ (t + 1) := lt_of_le_of_ne (h (t + 1)).1 (Ne.symm hne)
      have := le_Gamma (P := P) (M := M) hβ.le hσ (h (t + 1)).1
      rw [← (h t).2, h0] at this
      nlinarith
    · intro h1
      rw [(h t).2, h1, Gamma_zero]
  have hall : ∀ t, φ t = 0 ↔ φ 0 = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih => rw [← step n, ih]
  by_cases h0 : φ 0 = 0
  · exact Or.inl (fun t => (hall t).mpr h0)
  · exact Or.inr (fun t => lt_of_le_of_ne (h t).1 (fun he => h0 ((hall t).mp he.symm)))

/-- Nosal and Rocheteau (2011), Ch 4, p. 69 (T4.6): the feasibility bound. Let `V_t` and `W_t` be
the buyer's DM value at holdings `M` and CM value at `0` along the path `φ`, bounded, with
`V_t = σ S(φ_t M) + φ_t M + W_t` ((4.11)–(4.12)), `W_t = −φ_t M + β V_{t+1}` ((4.3) at the optimal
holdings `M`) and `β W_{t+1} ≤ W_t` (the option of holding no money, `V_{t+1}(0) = W_{t+1}`).
Then real balances never exceed the discounted maximal match surplus:
`φ_t M ≤ σ (u(q*) − c(q*))/(1 − β)`. -/
theorem feasibility_bound {β σ M : ℝ} {φ V W : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hσ : 0 ≤ σ)
    (hM : 0 ≤ M) (hφ : ∀ t, 0 ≤ φ t)
    (hV : ∀ t, V t = σ * tS P (φ t * M) + φ t * M + W t)
    (hW : ∀ t, W t = -(φ t * M) + β * V (t + 1)) (hW0 : ∀ t, β * W (t + 1) ≤ W t)
    (hB : ∃ B, ∀ t, |V t| ≤ B ∧ |W t| ≤ B) (t : ℕ) :
    φ t * M ≤ σ * P.surplus P.qstar / (1 - β) := by
  obtain ⟨B, hB⟩ := hB
  have hβpow : Tendsto (fun n : ℕ => β ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1
  -- `W_t ≥ 0`
  have hWiter : ∀ n s, β ^ n * W (s + n) ≤ W s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      have h1 := hW0 (s + n)
      have h2 := ih s
      have hp : 0 ≤ β ^ n := pow_nonneg hβ0 n
      calc β ^ (n + 1) * W (s + (n + 1)) = β ^ n * (β * W (s + n + 1)) := by
            rw [pow_succ, ← add_assoc]; ring
        _ ≤ β ^ n * W (s + n) := mul_le_mul_of_nonneg_left h1 hp
        _ ≤ W s := h2
  have hWnn : 0 ≤ W t := by
    have hlim : Tendsto (fun n : ℕ => β ^ n * (-B)) atTop (𝓝 0) := by
      simpa using hβpow.mul_const (-B)
    refine le_of_tendsto' hlim (fun n => ?_)
    have hb := (abs_le.mp (hB (t + n)).2).1
    have hp : 0 ≤ β ^ n := pow_nonneg hβ0 n
    exact (mul_le_mul_of_nonneg_left hb hp).trans (hWiter n t)
  -- `V_t ≤ σ S* / (1 − β)`
  set K := σ * P.surplus P.qstar / (1 - β) with hK
  have hKrec : K = σ * P.surplus P.qstar + β * K := by
    have h1b : (1 : ℝ) - β ≠ 0 := (by linarith : (0 : ℝ) < 1 - β).ne'
    rw [hK]; field_simp; ring
  have hVrec : ∀ s, V s = σ * tS P (φ s * M) + β * V (s + 1) := by
    intro s; rw [hV s, hW s]; ring
  have hSle : ∀ s, σ * tS P (φ s * M) ≤ σ * P.surplus P.qstar := fun s =>
    mul_le_mul_of_nonneg_left ((tioli P).Sb_le_surplus_qstar (mul_nonneg (hφ s) hM)) hσ
  have hViter : ∀ n s, V s - K ≤ β ^ n * (V (s + n) - K) := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      have h1 := ih s
      have h2 : V (s + n) - K ≤ β * (V (s + n + 1) - K) := by
        rw [hVrec (s + n)]
        linarith [hSle (s + n), hKrec]
      have hp : 0 ≤ β ^ n := pow_nonneg hβ0 n
      calc V s - K ≤ β ^ n * (V (s + n) - K) := h1
        _ ≤ β ^ n * (β * (V (s + n + 1) - K)) := mul_le_mul_of_nonneg_left h2 hp
        _ = β ^ (n + 1) * (V (s + (n + 1)) - K) := by rw [pow_succ, ← add_assoc]; ring
  have hVle : V t ≤ K := by
    have hlim : Tendsto (fun n : ℕ => β ^ n * (B + |K|)) atTop (𝓝 0) := by
      simpa using hβpow.mul_const (B + |K|)
    have : V t - K ≤ 0 := by
      refine ge_of_tendsto' hlim (fun n => ?_)
      have hb := (abs_le.mp (hB (t + n)).1).2
      have hk := neg_abs_le K
      have hp : 0 ≤ β ^ n := pow_nonneg hβ0 n
      exact (hViter n t).trans (mul_le_mul_of_nonneg_left (by linarith) hp)
    linarith
  have hS0 : 0 ≤ σ * tS P (φ t * M) :=
    mul_nonneg hσ ((tioli P).Sb_nonneg (mul_nonneg (hφ t) hM))
  have := hV t
  linarith

end NosalRocheteau.MoneyInEquilibrium.Equilibrium
