/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.SteadyState
import NREnvironment.Env
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Portability of money

Nosal and Rocheteau (2011), Chapter 5, Section 5.2, pp. 111–115, eqs. (5.19)–(5.25) (T5.9, and
the general part of T5.13).

Every agent who holds money at the start of a period pays a real carrying cost `κ` per unit.

* (5.20): the buyer's DM value is `V^b(m) = −κ m + σ S(φ m) + φ m + W^b(0)`, where
  `S(φ m) = max_{d ∈ [0, m]} [u ∘ c⁻¹(φ d) − φ d]` is the core take-it-or-leave-it surplus
  (`eq_520`, the inner problem is `TakeItOrLeaveIt.inner_isMaxOn`).
* (5.21): the CM choice of money is `max_m −(φ_t − β φ_{t+1}) m − β κ m + β σ S(φ_{t+1} m)`
  (`portObj`, `cm_objective_eq`, `portObj_eq_521`). It is the Chapter 4 problem (4.13) at the
  effective price `φ_t + β κ` (`portObj_eq_buyerObj`): carrying money costs
  `(φ_t/φ_{t+1} − β)/β + κ/φ_{t+1}` per unit of real balances (`cost_pos_iff`).
* (5.22)–(5.23): in terms of `q`, the objective is (5.22) (`portObj_eq_522`); if holding money is
  costly the buyer spends all his money and `u'(q)/c'(q) = 1 + (φ_t/φ_{t+1} − β)/(σβ) +
  κ/(σ φ_{t+1})` (`foc_523`, `portArgmax_of_gt`); otherwise the problem has no solution or a
  half-line of solutions (`portArgmax_eq_empty`, `portArgmax_of_eq`).
* (5.24): with sellers also bearing the carrying cost, the money market clears iff
  `φ_t = Γ(φ_{t+1}) − β κ` (`portMarketClears_iff`), with
  `Γ(φ_{t+1}) = β φ_{t+1} {σ [u'(q)/c'(q) − 1] + 1}`, `q = min(q*, c⁻¹(φ_{t+1} M))`
  (`Gamma_eq_524`). For `κ > 0`, `φ_t = φ_{t+1} = 0` does not solve (5.24)
  (`zero_not_isPortPath`, `not_portMarketClears_zero`), but there is the corner nonmonetary
  equilibrium in which every agent disposes of his money (`portArgmax_zero`,
  `portAggDemand_zero`).
* (5.25): a monetary steady state has `q^ss < q*` and `u'(q^ss)/c'(q^ss) = 1 + r/σ +
  κM/(σ c(q^ss))` (`steady_iff_525`).
* Commodity money, `κ < 0` (pp. 114–115): any equilibrium price is at least the fundamental value
  `−βκ/(1 − β)` (`IsPortPath.fundamental_le`), there is no nonmonetary equilibrium
  (`zero_not_isPortPath_of_neg`), and at a price below the fundamental value, e.g. zero, the
  buyer's problem has no solution (`portArgmax_eq_empty`, `portArgmax_zero_of_neg`).
-/

namespace NosalRocheteau.PropertiesOfMoney.Portability

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.Equilibrium

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), p. 112, (5.20): `S(0) = 0`, the take-it-or-leave-it surplus of a
buyer without money. -/
theorem tS_zero : tS P 0 = 0 := (tioli P).Sb_zero

/-- Nosal and Rocheteau (2011), p. 112, eq. (5.20): with a linear CM value function the buyer's DM
value with a carrying cost `κ` per unit of money is `−κ m + σ S(φ m) + φ m + W^b(0)`, where the
inner maximum over `d ∈ [0, m]` is the surplus `S(φ m)` (`TakeItOrLeaveIt.inner_isMaxOn`). -/
theorem eq_520 {σ κ φ : ℝ} {W : ℝ → ℝ} (hφ : 0 < φ) (hW : ∀ m, W m = φ * m + W 0) (m : ℝ) :
    -κ * m + DecentralMarket.Vb σ P.u W (fun m => (offer P φ m).1) (fun m => (offer P φ m).2) m =
      -κ * m + σ * tS P (φ * m) + φ * m + W 0 := by
  rw [Vb_tioli hφ hW m]
  ring

/-- Nosal and Rocheteau (2011), p. 112, eq. (5.21) multiplied by `β`: the buyer's CM objective in
money holdings `m` with a carrying cost, `−(φ_t − β φ_{t+1}) m − β κ m + β σ S(φ_{t+1} m)`. -/
noncomputable def portObj (P : DMPrefs) (β σ κ φt φt1 m : ℝ) : ℝ :=
  -(φt - β * φt1) * m - β * κ * m + β * σ * tS P (φt1 * m)

/-- Nosal and Rocheteau (2011), p. 112, eqs. (5.19)–(5.21): substituting (5.20) into (5.19), the
CM objective `−φ_t m + β V^b_{t+1}(m)` is `β W^b_{t+1}(0)` plus `portObj`. -/
theorem cm_objective_eq {β σ κ φt φt1 : ℝ} {W : ℝ → ℝ} (hφ1 : 0 < φt1)
    (hW : ∀ m, W m = φt1 * m + W 0) (m : ℝ) :
    -(φt * m) + β * (-κ * m + DecentralMarket.Vb σ P.u W (fun m => (offer P φt1 m).1)
      (fun m => (offer P φt1 m).2) m) = β * W 0 + portObj P β σ κ φt φt1 m := by
  rw [eq_520 hφ1 hW m, portObj]
  ring

/-- Nosal and Rocheteau (2011), p. 112, eq. (5.21): for `β, φ_{t+1} > 0`, `portObj` is `β` times
the printed objective `−((φ_t/φ_{t+1})/β − 1) φ_{t+1} m − κ m + σ S(φ_{t+1} m)`. -/
theorem portObj_eq_521 {β σ κ φt φt1 : ℝ} (hβ : 0 < β) (hφ1 : 0 < φt1) (m : ℝ) :
    portObj P β σ κ φt φt1 m =
      β * (-((φt / φt1) / β - 1) * φt1 * m - κ * m + σ * tS P (φt1 * m)) := by
  unfold portObj
  field_simp

/-- Nosal and Rocheteau (2011), p. 112, (5.21): the problem with carrying cost `κ` is the
Chapter 4 problem (4.13) at the effective price `φ_t + β κ`. -/
theorem portObj_eq_buyerObj (β σ κ φt φt1 : ℝ) :
    portObj P β σ κ φt φt1 = buyerObj P β σ (φt + β * κ) φt1 := by
  funext m
  unfold portObj buyerObj
  ring

/-- Nosal and Rocheteau (2011), p. 112: with `κ = 0`, (5.21) is the Chapter 4 problem (4.13)
("(5.24) generalizes (4.16)"). -/
theorem portObj_zero_kappa (β σ φt φt1 : ℝ) :
    portObj P β σ 0 φt φt1 = buyerObj P β σ φt φt1 := by
  rw [portObj_eq_buyerObj, mul_zero, add_zero]

/-- Nosal and Rocheteau (2011), p. 112, (5.21): the buyer's optimal money holdings. -/
def portArgmax (P : DMPrefs) (β σ κ φt φt1 : ℝ) : Set ℝ :=
  {m | 0 ≤ m ∧ IsMaxOn (portObj P β σ κ φt φt1) (Set.Ici 0) m}

/-- Nosal and Rocheteau (2011), p. 112, (5.21): the optimal holdings are those of (4.13) at the
effective price `φ_t + β κ`. -/
theorem portArgmax_eq (β σ κ φt φt1 : ℝ) :
    portArgmax P β σ κ φt φt1 = buyerArgmax P β σ (φt + β * κ) φt1 := by
  simp only [portArgmax, buyerArgmax, portObj_eq_buyerObj]

/-- Nosal and Rocheteau (2011), p. 112: the cost of holding real balances `φ_{t+1} m` is
`(φ_t/φ_{t+1} − β)/β + κ/φ_{t+1}`; it is positive iff `β φ_{t+1} < φ_t + β κ`. -/
theorem cost_pos_iff {β κ φt φt1 : ℝ} (hβ : 0 < β) (hφ1 : 0 < φt1) :
    0 < (φt / φt1 - β) / β + κ / φt1 ↔ β * φt1 < φt + β * κ := by
  have h : (φt / φt1 - β) / β + κ / φt1 = (φt + β * κ - β * φt1) / (β * φt1) := by
    field_simp
    ring
  rw [h, div_pos_iff_of_pos_right (mul_pos hβ hφ1), sub_pos]

/-- Nosal and Rocheteau (2011), p. 112, eq. (5.22): spending all money, `c(q) = φ_{t+1} m` with
`q ≤ q*`, the objective (5.21) becomes `β` times
`−((φ_t/φ_{t+1})/β − 1 + κ/φ_{t+1}) c(q) + σ [u(q) − c(q)]`. -/
theorem portObj_eq_522 {β σ κ φt φt1 q : ℝ} (hβ : 0 < β) (hφ1 : 0 < φt1) (hq : 0 ≤ q)
    (hqs : q ≤ P.qstar) :
    portObj P β σ κ φt φt1 (P.c q / φt1) =
      β * (-((φt / φt1) / β - 1 + κ / φt1) * P.c q + σ * (P.u q - P.c q)) := by
  have hcq : P.c q ≤ P.c P.qstar :=
    P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr P.qstar_pos.le) hqs
  rw [portObj_eq_521 hβ hφ1, mul_div_cancel₀ _ hφ1.ne', tS_eq_g (P.c_nonneg hq) hcq, g_c hq,
    DMPrefs.surplus]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 112, (5.21)–(5.22): if holding money is costless at the margin,
`φ_t + β κ < β φ_{t+1}`, the buyer's problem has no solution (also when `φ_{t+1} = 0`). -/
theorem portArgmax_eq_empty {β σ κ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) (hφ1 : 0 ≤ φt1)
    (h : φt + β * κ < β * φt1) : portArgmax P β σ κ φt φt1 = ∅ := by
  rcases hφ1.lt_or_eq with hφ1 | hφ1
  · rw [portArgmax_eq]
    exact buyerArgmax_of_lt hβ hσ hφ1 h
  · subst hφ1
    refine Set.eq_empty_of_forall_notMem (fun m hm => ?_)
    have h1 : portObj P β σ κ φt 0 (m + 1) ≤ portObj P β σ κ φt 0 m :=
      hm.2 (Set.mem_Ici.mpr (by linarith [hm.1]))
    simp only [portObj, zero_mul, tS_zero, mul_zero, add_zero] at h1
    nlinarith

/-- Nosal and Rocheteau (2011), p. 112, (5.21): if `φ_t + β κ = β φ_{t+1}` the solutions are all
`m ≥ c(q*)/φ_{t+1}`. -/
theorem portArgmax_of_eq {β σ κ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hφ1 : 0 < φt1)
    (h : φt + β * κ = β * φt1) : portArgmax P β σ κ φt φt1 = Set.Ici (P.c P.qstar / φt1) := by
  rw [portArgmax_eq]
  exact buyerArgmax_of_eq hβ hσ hφ1 h

/-- Nosal and Rocheteau (2011), p. 112, (5.21)–(5.23): if holding money is costly,
`β φ_{t+1} < φ_t + β κ`, the buyer's problem has a unique solution. -/
theorem portArgmax_of_gt (hS : P.Smooth) {β σ κ φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hφ1 : 0 < φt1) (h : β * φt1 < φt + β * κ) :
    portArgmax P β σ κ φt φt1 = {P.c (qD P σ ((φt + β * κ) / (β * φt1) - 1)) / φt1} := by
  rw [portArgmax_eq]
  exact buyerArgmax_of_gt hS hβ hσ hφ1 h

/-- Nosal and Rocheteau (2011), p. 112, eq. (5.23): if holding money is costly, the buyer spends
all his money, `c(q) = φ_{t+1} m < c(q*)` (`d = m`), and
`u'(q)/c'(q) = 1 + (φ_t/φ_{t+1} − β)/(σβ) + κ/(σ φ_{t+1})` at `q = c⁻¹(φ_{t+1} m)`. -/
theorem foc_523 (hS : P.Smooth) {β σ κ φt φt1 m : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hφ1 : 0 < φt1)
    (h : β * φt1 < φt + β * κ) (hm : m ∈ portArgmax P β σ κ φt φt1) :
    ratio P (P.cinv (φt1 * m)) = 1 + (φt / φt1 - β) / (σ * β) + κ / (σ * φt1) ∧
      P.c (P.cinv (φt1 * m)) = φt1 * m ∧ φt1 * m < P.c P.qstar := by
  rw [portArgmax_eq] at hm
  obtain ⟨h1, h2, h3⟩ := foc_eq_414 hS hβ hσ hφ1 h hm
  refine ⟨?_, h2, h3⟩
  rw [h1]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 112: market clearing with a carrying cost. Every agent who
holds money pays `κ` per unit, buyers and sellers alike, so both face the effective price
`φ_t + β κ`; the money market clears if `M` is in the aggregate demand at that price. -/
def PortMarketClears (P : DMPrefs) (β σ κ M φt φt1 : ℝ) : Prop :=
  MarketClears P β σ M (φt + β * κ) φt1

/-- Nosal and Rocheteau (2011), p. 112, eq. (5.24): for `φ_{t+1} ≥ 0` and `φ_t + β κ ≥ 0`, the
money market clears iff `φ_t = Γ(φ_{t+1}) − β κ`, with `Γ` the right side of (4.16). -/
theorem portMarketClears_iff (hS : P.Smooth) {β σ κ M φt φt1 : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hM : 0 < M) (hφt : 0 ≤ φt + β * κ) (hφ1 : 0 ≤ φt1) :
    PortMarketClears P β σ κ M φt φt1 ↔ φt = Gamma P β σ M φt1 - β * κ := by
  rw [PortMarketClears, marketClears_iff hS hβ hσ hM hφt hφ1]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 112, eq. (5.24): the printed form,
`Γ(φ_{t+1}) − β κ = β φ_{t+1} {σ [u'(q)/c'(q) − 1] + 1} − β κ` with
`q = min(q*, c⁻¹(φ_{t+1} M))` (`TakeItOrLeaveIt.tq`). -/
theorem Gamma_eq_524 (hS : P.Smooth) {β σ κ M x : ℝ} (hM : 0 < M) (hx : 0 ≤ x) :
    Gamma P β σ M x - β * κ =
      β * x * (σ * (ratio P (tq P (x * M)) - 1) + 1) - β * κ := by
  congr 1
  have hxM : 0 ≤ x * M := mul_nonneg hx hM.le
  rcases lt_or_ge (x * M) (P.c P.qstar) with hlt | hge
  · rw [tq_of_lt hlt]
    rcases hxM.lt_or_eq with hpos | hzero
    · rw [Gamma_of_lt hS hpos hlt]
      ring
    · have hx0 : x = 0 := by
        rcases (mul_eq_zero.mp hzero.symm) with h | h
        · exact h
        · exact absurd h hM.ne'
      subst hx0
      simp [Gamma]
  · rw [tq_of_le hge, Gamma_of_le hS hxM hge, MoneyInEquilibrium.SteadyState.ratio_qstar hS]
    ring

/-- Nosal and Rocheteau (2011), p. 113: an equilibrium with a carrying cost is a sequence
`φ_t ≥ 0` solving the difference equation (5.24). -/
def IsPortPath (P : DMPrefs) (β σ κ M : ℝ) (φ : ℕ → ℝ) : Prop :=
  ∀ t, 0 ≤ φ t ∧ φ t = Gamma P β σ M (φ (t + 1)) - β * κ

/-- Nosal and Rocheteau (2011), pp. 112–113: for `κ ≥ 0`, `φ` solves (5.24) iff the money market
clears in every period. -/
theorem isPortPath_iff (hS : P.Smooth) {β σ κ M : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hM : 0 < M)
    (hκ : 0 ≤ κ) (φ : ℕ → ℝ) :
    IsPortPath P β σ κ M φ ↔ ∀ t, 0 ≤ φ t ∧ PortMarketClears P β σ κ M (φ t) (φ (t + 1)) := by
  have hb : 0 ≤ β * κ := mul_nonneg hβ.le hκ
  constructor
  · intro h t
    exact ⟨(h t).1, (portMarketClears_iff hS hβ hσ hM (by linarith [(h t).1])
      (h (t + 1)).1).mpr (h t).2⟩
  · intro h t
    exact ⟨(h t).1, (portMarketClears_iff hS hβ hσ hM (by linarith [(h t).1])
      (h (t + 1)).1).mp (h t).2⟩

/-- Nosal and Rocheteau (2011), p. 112: for `κ > 0`, `φ_t = φ_{t+1} = 0` does not solve (5.24). -/
theorem zero_not_solves_524 {β σ κ M : ℝ} (hβ : 0 < β) (hκ : 0 < κ) :
    (0 : ℝ) ≠ Gamma P β σ M 0 - β * κ := by
  rw [Gamma_zero]
  have := mul_pos hβ hκ
  intro h
  linarith

/-- Nosal and Rocheteau (2011), p. 112: for `κ > 0`, the constant sequence `0` is not a solution
of (5.24). -/
theorem zero_not_isPortPath {β σ κ M : ℝ} (hβ : 0 < β) (hκ : 0 < κ) :
    ¬ IsPortPath P β σ κ M (fun _ => 0) :=
  fun h => zero_not_solves_524 hβ hκ (h 0).2

/-- Nosal and Rocheteau (2011), p. 112: for `κ > 0` and `M > 0`, the money market does not clear
at `φ_t = φ_{t+1} = 0`. -/
theorem not_portMarketClears_zero (hS : P.Smooth) {β σ κ M : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hM : 0 < M) (hκ : 0 < κ) : ¬ PortMarketClears P β σ κ M 0 0 := by
  rw [portMarketClears_iff hS hβ hσ hM (by positivity) le_rfl]
  exact zero_not_solves_524 hβ hκ

/-- Nosal and Rocheteau (2011), p. 112 (the corner nonmonetary equilibrium): for `κ > 0`, if
money has no value, `φ_t = φ_{t+1} = 0`, the unique solution of the buyer's problem (5.21)–(5.22)
is the corner `m = 0`: agents dispose of their money. -/
theorem portArgmax_zero {β σ κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ) :
    portArgmax P β σ κ 0 0 = {0} := by
  have hobj : ∀ m, portObj P β σ κ 0 0 m = -(β * κ) * m := by
    intro m
    simp only [portObj, zero_mul, tS_zero, mul_zero]
    ring
  have hb := mul_pos hβ hκ
  ext m
  simp only [portArgmax, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm, hmax⟩
    have h1 : portObj P β σ κ 0 0 0 ≤ portObj P β σ κ 0 0 m := hmax (Set.mem_Ici.mpr le_rfl)
    rw [hobj, hobj] at h1
    nlinarith
  · rintro rfl
    refine ⟨le_rfl, fun y (hy : 0 ≤ y) => ?_⟩
    change portObj P β σ κ 0 0 y ≤ portObj P β σ κ 0 0 0
    rw [hobj, hobj]
    nlinarith

/-- Nosal and Rocheteau (2011), p. 112 (the corner nonmonetary equilibrium): for `κ > 0` and
`φ_t = φ_{t+1} = 0`, the aggregate demand for money, buyers' and sellers' alike, is `{0}`: with
valueless money and free disposal every agent holds none. -/
theorem portAggDemand_zero {β σ κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ) :
    aggDemand P β σ (0 + β * κ) 0 = {0} := by
  have hb := mul_pos hβ hκ
  have hbuy : buyerArgmax P β σ (0 + β * κ) 0 = {0} := by
    rw [← portArgmax_eq]
    exact portArgmax_zero hβ hκ
  have hsell : sellerArgmax β (0 + β * κ) 0 = {0} :=
    sellerArgmax_of_gt (by linarith)
  ext m
  simp only [aggDemand, hbuy, hsell, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨mb, rfl, ms, rfl, rfl⟩
    ring
  · rintro rfl
    exact ⟨0, rfl, 0, rfl, by ring⟩

/-- Nosal and Rocheteau (2011), p. 113, eq. (5.25): for `κ ≥ 0`, `φ > 0` is a steady state of
(5.24) iff `φ M < c(q*)` (so `q^ss = c⁻¹(φ M) < q*`) and
`u'(q^ss)/c'(q^ss) = 1 + r/σ + κ M/(σ c(q^ss))`, with `r = β⁻¹ − 1`. -/
theorem steady_iff_525 (hS : P.Smooth) {β σ κ M φ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ)
    (hM : 0 < M) (hκ : 0 ≤ κ) (hφ : 0 < φ) :
    φ = Gamma P β σ M φ - β * κ ↔
      φ * M < P.c P.qstar ∧ ratio P (P.cinv (φ * M)) =
        1 + Env.rate β / σ + κ * M / (σ * P.c (P.cinv (φ * M))) := by
  have hpos : 0 < φ * M := mul_pos hφ hM
  have hcc : P.c (P.cinv (φ * M)) = φ * M := P.c_cinv hpos.le
  constructor
  · intro h
    rcases lt_or_ge (φ * M) (P.c P.qstar) with hlt | hge
    · refine ⟨hlt, ?_⟩
      rw [Gamma_of_lt hS hpos hlt] at h
      rw [hcc, Env.rate]
      field_simp
      nlinarith [h]
    · rw [Gamma_of_le hS hpos.le hge] at h
      have : 0 ≤ β * κ := mul_nonneg hβ0.le hκ
      nlinarith
  · rintro ⟨hlt, hr⟩
    rw [Gamma_of_lt hS hpos hlt, hr, hcc, Env.rate]
    field_simp
    ring

/-- Nosal and Rocheteau (2011), pp. 114–115 (commodity money): if `β ∈ (0, 1)` and a nonnegative
sequence satisfies `β φ_{t+1} − β κ ≤ φ_t` for all `t`, then `φ_t ≥ −β κ/(1 − β)` for all `t`. -/
theorem fundamental_le_of_le {β κ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {φ : ℕ → ℝ}
    (hnn : ∀ t, 0 ≤ φ t) (h : ∀ t, β * φ (t + 1) - β * κ ≤ φ t) (t : ℕ) :
    -β * κ / (1 - β) ≤ φ t := by
  have hb1 : 0 < 1 - β := by linarith
  have key : ∀ n t, -β * κ * (1 - β ^ n) / (1 - β) + β ^ n * φ (t + n) ≤ φ t := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have h1 := ih (t + 1)
      have h2 := h t
      have hbn : 0 ≤ β ^ n := pow_nonneg hβ0.le n
      have heq : t + 1 + n = t + (n + 1) := by ring
      rw [heq] at h1
      have : -β * κ * (1 - β ^ (n + 1)) / (1 - β) + β ^ (n + 1) * φ (t + (n + 1)) =
          -β * κ + β * (-β * κ * (1 - β ^ n) / (1 - β) + β ^ n * φ (t + (n + 1))) := by
        field_simp
        ring
      rw [this]
      nlinarith
  have hlim : Tendsto (fun n : ℕ => -β * κ * (1 - β ^ n) / (1 - β)) atTop
      (𝓝 (-β * κ * (1 - 0) / (1 - β))) :=
    ((tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1)).const_mul
      (-β * κ)).div_const (1 - β)
  rw [sub_zero, mul_one] at hlim
  refine le_of_tendsto' hlim (fun n => ?_)
  have := key n t
  have : 0 ≤ β ^ n * φ (t + n) := mul_nonneg (pow_nonneg hβ0.le n) (hnn _)
  linarith

/-- Nosal and Rocheteau (2011), pp. 114–115 (commodity money, `κ < 0`): in any equilibrium the
value of money is at least its fundamental value `−β κ/(1 − β)`. -/
theorem IsPortPath.fundamental_le {β σ κ M : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 ≤ σ)
    {φ : ℕ → ℝ} (h : IsPortPath P β σ κ M φ) (t : ℕ) : -β * κ / (1 - β) ≤ φ t := by
  refine fundamental_le_of_le hβ0 hβ1 (fun t => (h t).1) (fun t => ?_) t
  have := le_Gamma (P := P) (M := M) hβ0.le hσ (h (t + 1)).1
  rw [(h t).2]
  linarith

/-- Nosal and Rocheteau (2011), p. 114 (commodity money, `κ < 0`): the fundamental value
`−β κ/(1 − β)` is positive. -/
theorem fundamental_pos {β κ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : κ < 0) :
    0 < -β * κ / (1 - β) :=
  div_pos (by nlinarith) (by linarith)

/-- Nosal and Rocheteau (2011), p. 114 (commodity money): for `κ < 0` a nonmonetary equilibrium
no longer exists. -/
theorem zero_not_isPortPath_of_neg {β σ κ M : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 ≤ σ)
    (hκ : κ < 0) : ¬ IsPortPath P β σ κ M (fun _ => 0) := by
  intro h
  have := h.fundamental_le hβ0 hβ1 hσ 0
  have := fundamental_pos hβ0 hβ1 hκ
  linarith

/-- Nosal and Rocheteau (2011), p. 115 (commodity money): for `κ < 0`, at a zero price of money
(below its fundamental value) the buyer's problem (5.22) has no solution: he would demand an
infinite amount of money to enjoy its real dividend. -/
theorem portArgmax_zero_of_neg {β σ κ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) (hκ : κ < 0) :
    portArgmax P β σ κ 0 0 = ∅ :=
  portArgmax_eq_empty hβ hσ le_rfl (by nlinarith)

end NosalRocheteau.PropertiesOfMoney.Portability
