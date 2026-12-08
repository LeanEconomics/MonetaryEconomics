/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.SteadyState
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Competitive price posting with Leontief matching

Nosal and Rocheteau (2011), Chapter 4, Section 4.4, pp. 86–91, eqs. (4.49)–(4.53), Figs.
4.11–4.12 (T4.19).

Sellers post terms of trade `(q, d)` for the next DM; a submarket is identified by its posted terms
and has `n` buyers per seller. Matching is Leontief, `σ min(B, S)`, so a buyer matches with
probability `σ min(1, 1/n)` and a seller with probability `σ min(n, 1)`. We write `z = φ d` for
the real payment. Buyers have market utility `U`: in every active submarket (4.49)
`−r z + σ min(1, 1/n) [u(q) − z] = U` (`postBuyer`, `PostFeasible`), and a seller solves (4.50)
`max σ min(1, n) [−c(q) + z]` subject to (4.49) (`postSeller`, `IsPostingSol`).

The upper bound (p. 88) `Ū^b = max_q {−r c(q) + σ [u(q) − c(q)]}` (`ubarObj`, `Ubar`) exists, is
positive, and its maximiser is unique and equal to the take-it-or-leave-it steady-state quantity
`q^ss`, which solves (4.52) `u'/c' = 1 + r/σ` (`ubarObj_isMaxOn_iff`, `Ubar_pos`); it is the
buyer's payoff when the seller is paid his cost and the buyer is on the short side
(`postBuyer_c_one`). The four cases of p. 89, with every case proved:
1. `U > Ū^b`: every feasible post gives the seller a strictly negative payoff
   (`postSeller_neg_of_gt`);
2. `U = Ū^b`: the solutions of (4.50) are exactly `q = q^ss`, `z = c(q^ss)`, `0 < n ≤ 1`, with
   seller payoff `0` (`isPostingSol_Ubar_iff`);
3. and 4. `0 ≤ U < Ū^b`: the solution of (4.50) is unique, `q = q^ss`, `n = 1`,
   `z = (σ u(q^ss) − U)/(r + σ)` (`zPost`), with seller payoff `σ (Ū^b − U)/(r + σ) > 0`
   (`isPostingSol_iff_of_lt`); for `n ≤ 1` the payoff is (4.51) (`postSeller_eq_451`), and
   `U > 0` forces `u(q) − z > 0` (`u_sub_pos_of_feasible`). At `U = 0`, `z = σ u(q)/(r + σ)`.

Equilibrium (4.53) (`IsPostingEq`): a unit measure of sellers, modelled by a probability measure
`μ` on a type `J` of sellers, with posts `(q j, z j)` and queue lengths `n j ≥ 0` (`n j = 0` is
not making a market), and a measure `N > 0` of buyers of whom `n₀` stay in the inactive
submarket. Active sellers solve (4.50) with a nonnegative payoff, inactive sellers have no
profitable post, buyers participate when `U > 0`, and `∫ n dμ = N − n₀`. Then (Fig. 4.12):
`U ≤ Ū^b` (`IsPostingEq.U_le_Ubar`); if `N > 1`, `U = 0`, `n₀ = N − 1`, all sellers post
`q^ss` with `φ d = σ u(q^ss)/(r + σ)` and `n = 1` (`IsPostingEq.of_one_lt`); if `N < 1`,
`U = Ū^b`, `n₀ = 0`, `n ≤ 1` and active sellers post `φ d = c(q^ss)` (the take-it-or-leave-it
outcome, `IsPostingEq.of_lt_one`); if `N = 1`, `U ∈ [0, Ū^b]`, `n = 1` almost everywhere, and
`φ d ∈ [c(q^ss), σ u(q^ss)/(r + σ)]` (`IsPostingEq.of_eq_one`). Each case has an equilibrium
(`isPostingEq_of_one_lt`, `isPostingEq_of_lt_one`, `isPostingEq_of_eq_one`), and for `N = 1` the
equilibrium buyer utilities are exactly `[0, Ū^b]` and the real payments exactly
`[c(q^ss), σ u(q^ss)/(r + σ)]`, a nondegenerate interval: the value of money is indeterminate
(`setOf_U_eq_one`, `setOf_zPost_eq_one`). Example `u = 2√q`, `c = q`: `Ū^b = σ²/(σ + r)`
(`sqrtLinear_Ubar`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.CompetitivePosting

open Filter Topology MeasureTheory NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.SteadyState

/-- Nosal and Rocheteau (2011), Ch 4, (4.49), p. 88: a buyer's expected DM surplus net of the cost
of real balances in a submarket with terms `(q, z)` (`z = φ d`) and `n` buyers per seller. -/
noncomputable def postBuyer (P : DMPrefs) (σ r q z n : ℝ) : ℝ :=
  -r * z + σ * min 1 (1 / n) * (P.u q - z)

/-- Nosal and Rocheteau (2011), Ch 4, (4.50), p. 88: a seller's expected DM payoff
`σ min(1, n) [−c(q) + z]`. -/
noncomputable def postSeller (P : DMPrefs) (σ q z n : ℝ) : ℝ := σ * min 1 n * (-P.c q + z)

/-- Nosal and Rocheteau (2011), Ch 4, (4.49)–(4.50), p. 88: a post `(q, z)` with queue `n > 0`
satisfies the market-utility constraint (4.49) at `U`. -/
def PostFeasible (P : DMPrefs) (σ r U q z n : ℝ) : Prop :=
  0 ≤ q ∧ 0 ≤ z ∧ 0 < n ∧ postBuyer P σ r q z n = U

/-- Nosal and Rocheteau (2011), Ch 4, (4.50), p. 88: `(q, z, n)` solves the seller's posting
problem at market utility `U`. -/
def IsPostingSol (P : DMPrefs) (σ r U q z n : ℝ) : Prop :=
  PostFeasible P σ r U q z n ∧
    ∀ q' z' n', PostFeasible P σ r U q' z' n' → postSeller P σ q' z' n' ≤ postSeller P σ q z n

/-- Nosal and Rocheteau (2011), Ch 4, p. 88: the objective defining the upper bound,
`−r c(q) + σ [u(q) − c(q)]`. -/
def ubarObj (P : DMPrefs) (σ r q : ℝ) : ℝ := -r * P.c q + σ * (P.u q - P.c q)

/-- Nosal and Rocheteau (2011), Ch 4, p. 88: the upper bound `Ū^b` of the buyer's expected utility,
attained at `q^ss` (`ubarObj_isMaxOn_iff`). -/
noncomputable def Ubar (P : DMPrefs) (σ r : ℝ) : ℝ := ubarObj P σ r (qss P σ r)

/-- Nosal and Rocheteau (2011), Ch 4, (4.49) with `n = 1`, p. 89: the real payment
`φ d = (σ u(q^ss) − U)/(r + σ)` that delivers market utility `U`. -/
noncomputable def zPost (P : DMPrefs) (σ r U : ℝ) : ℝ := (σ * P.u (qss P σ r) - U) / (r + σ)

/-- Nosal and Rocheteau (2011), Ch 4, (4.53), pp. 89–90: a competitive-posting equilibrium with a
unit measure of sellers `j ∈ J` (probability `μ`) posting `(q j, z j)` with queues `n j ≥ 0`
(`n j = 0`: no market), a measure `N` of buyers of whom `n₀` are inactive, and market utility `U`.
Buyers: `U ≥ 0` (the inactive option), `0 ≤ n₀ ≤ N`, and all participate if `U > 0`. Active
sellers solve (4.50) with nonnegative payoff; inactive sellers have no post with positive payoff.
Clearing (4.53): `N^d = ∫ n dμ = N − n₀ = N^s`. -/
def IsPostingEq {J : Type*} [MeasurableSpace J] (P : DMPrefs) (σ r N U n0 : ℝ) (μ : Measure J)
    (q z n : J → ℝ) : Prop :=
  0 ≤ U ∧ 0 ≤ n0 ∧ n0 ≤ N ∧ (0 < U → n0 = 0) ∧ (∀ j, 0 ≤ n j) ∧
    (∀ j, 0 < n j → IsPostingSol P σ r U (q j) (z j) (n j) ∧
      0 ≤ postSeller P σ (q j) (z j) (n j)) ∧
    (∀ j, n j = 0 → ∀ q' z' n', PostFeasible P σ r U q' z' n' → postSeller P σ q' z' n' ≤ 0) ∧
    ∫ j, n j ∂μ = N - n0

variable {P : DMPrefs} {σ r : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, p. 89: on the buyers' short side, `0 < n ≤ 1`,
`min(1, 1/n) = 1` and `min(1, n) = n`. -/
theorem min_of_le_one {n : ℝ} (hn : 0 < n) (hn1 : n ≤ 1) : min 1 (1 / n) = 1 ∧ min 1 n = n :=
  ⟨min_eq_left (by rw [le_div_iff₀ hn]; linarith), min_eq_right hn1⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 89: with congestion of buyers, `n > 1`,
`min(1, 1/n) = 1/n` and `min(1, n) = 1`. -/
theorem min_of_one_lt {n : ℝ} (hn : 1 < n) : min 1 (1 / n) = 1 / n ∧ min 1 n = 1 :=
  ⟨min_eq_right (by rw [div_le_one (by linarith)]; linarith), min_eq_left hn.le⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 88: the constrained form of `Ū^b`: with `φ d = c(q)`
(seller paid his cost) and `n = 1`, the buyer's payoff (4.49) is `−r c(q) + σ [u(q) − c(q)]`. -/
theorem postBuyer_c_one (q : ℝ) : postBuyer P σ r q (P.c q) 1 = ubarObj P σ r q := by
  simp [postBuyer, ubarObj]

/-- Nosal and Rocheteau (2011), Ch 4, p. 88 and (4.17): for `0 ≤ q ≤ q*`, the `Ū^b` objective is the
take-it-or-leave-it money-demand objective at `z = c(q)` and `i = r`. -/
theorem demandObj_c {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ P.qstar) :
    demandObj (tS P) σ r (P.c q) = ubarObj P σ r q := by
  have hcq : P.c q ≤ P.c P.qstar := by
    rcases hq.lt_or_eq with h | h
    · exact (P.c_strictMonoOn (Set.mem_Ici.mpr hq0) (Set.mem_Ici.mpr P.qstar_pos.le) h).le
    · rw [h]
  rw [demandObj, tS_eq_g (P.c_nonneg hq0) hcq, g_c hq0, ubarObj, DMPrefs.surplus]

/-- Nosal and Rocheteau (2011), Ch 4, p. 88: beyond `q*` the `Ū^b` objective is strictly below its
value at `q*` (`r > 0`). -/
theorem ubarObj_lt_qstar (hσ : 0 < σ) (hr : 0 < r) {q : ℝ} (hq : P.qstar < q) :
    ubarObj P σ r q < ubarObj P σ r P.qstar := by
  have hs := P.surplus_lt_qstar (P.qstar_pos.le.trans hq.le) hq.ne'
  have hc := P.c_strictMonoOn (Set.mem_Ici.mpr P.qstar_pos.le)
    (Set.mem_Ici.mpr (P.qstar_pos.le.trans hq.le)) hq
  unfold ubarObj
  unfold DMPrefs.surplus at hs
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 88 and (4.52), p. 89 (T4.19): for `σ, r > 0` the
maximisation defining `Ū^b` has a unique solution on `[0, ∞)`, the take-it-or-leave-it
steady-state quantity `q^ss`, which solves (4.52) (`SteadyState.ratio_qss`). -/
theorem ubarObj_isMaxOn_iff (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q) :
    IsMaxOn (ubarObj P σ r) (Set.Ici 0) q ↔ q = qss P σ r := by
  have hqs := qss_mem (P := P) hS hσ hr
  have hmaxD : IsMaxOn (demandObj (tS P) σ r) (Set.Ici 0) (P.c (qss P σ r)) :=
    (tioli_isMaxOn_iff hS hσ hr (P.c_nonneg hqs.1.le)).mpr rfl
  have hval : ∀ y, 0 ≤ y → y ≤ P.qstar → ubarObj P σ r y ≤ ubarObj P σ r (qss P σ r) := by
    intro y hy0 hy
    rw [← demandObj_c hy0 hy, ← demandObj_c hqs.1.le hqs.2.le]
    exact hmaxD (Set.mem_Ici.mpr (P.c_nonneg hy0))
  constructor
  · intro hmax
    have hqq : q ≤ P.qstar := by
      by_contra hlt
      have h1 := ubarObj_lt_qstar (P := P) hσ hr (not_le.mp hlt)
      have h2 : ubarObj P σ r P.qstar ≤ ubarObj P σ r q := hmax (Set.mem_Ici.mpr P.qstar_pos.le)
      linarith
    have hmaxc : IsMaxOn (demandObj (tS P) σ r) (Set.Ici 0) (P.c q) := by
      intro z (hz : 0 ≤ z)
      change demandObj (tS P) σ r z ≤ demandObj (tS P) σ r (P.c q)
      rw [demandObj_c hq hqq]
      rcases le_or_gt z (P.c P.qstar) with hzq | hzq
      · have hy : P.cinv z ≤ P.qstar := by
          by_contra hlt
          have := (P.lt_cinv_iff hz P.qstar_pos.le).mp (not_le.mp hlt)
          linarith
        have := P.c_cinv hz
        rw [← this, demandObj_c (P.cinv_nonneg z) hy]
        exact hmax (Set.mem_Ici.mpr (P.cinv_nonneg z))
      · have h1 : demandObj (tS P) σ r z < demandObj (tS P) σ r (P.c P.qstar) := by
          rw [demandObj, demandObj, tS_of_le hzq.le, tS_of_le le_rfl]
          nlinarith
        rw [demandObj_c P.qstar_pos.le le_rfl] at h1
        have h2 : ubarObj P σ r P.qstar ≤ ubarObj P σ r q := hmax (Set.mem_Ici.mpr P.qstar_pos.le)
        linarith
    have hcq := (tioli_isMaxOn_iff hS hσ hr (P.c_nonneg hq)).mp hmaxc
    have := congrArg P.cinv hcq
    rwa [P.cinv_c hq, P.cinv_c (qD_mem hS hσ hr).1.1.le] at this
  · rintro rfl
    intro y (hy : 0 ≤ y)
    change ubarObj P σ r y ≤ ubarObj P σ r (qss P σ r)
    rcases le_or_gt y P.qstar with hyq | hyq
    · exact hval y hy hyq
    · exact (ubarObj_lt_qstar hσ hr hyq).le.trans (hval _ P.qstar_pos.le le_rfl)

/-- Nosal and Rocheteau (2011), Ch 4, p. 88: `−r c(q) + σ [u(q) − c(q)] ≤ Ū^b` for all `q ≥ 0`. -/
theorem ubarObj_le_Ubar (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q) :
    ubarObj P σ r q ≤ Ubar P σ r :=
  (ubarObj_isMaxOn_iff hS hσ hr (qss_mem hS hσ hr).1.le).mpr rfl (Set.mem_Ici.mpr hq)

/-- Nosal and Rocheteau (2011), Ch 4, p. 88: a `q ≥ 0` attaining `Ū^b` is `q^ss`. -/
theorem eq_qss_of_Ubar_le (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q)
    (h : Ubar P σ r ≤ ubarObj P σ r q) : q = qss P σ r :=
  (ubarObj_isMaxOn_iff hS hσ hr hq).mp fun _ hy =>
    (ubarObj_le_Ubar hS hσ hr (Set.mem_Ici.mp hy)).trans h

/-- Nosal and Rocheteau (2011), Ch 4, p. 88 (Fig. 4.12): the upper bound is positive, `Ū^b > 0`. -/
theorem Ubar_pos (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) : 0 < Ubar P σ r := by
  have h0 : ubarObj P σ r 0 = 0 := by simp [ubarObj, P.u_zero, P.c_zero]
  rcases (ubarObj_le_Ubar hS hσ hr le_rfl).lt_or_eq with h | h
  · rwa [h0] at h
  · have := eq_qss_of_Ubar_le hS hσ hr le_rfl h.symm.le
    exact absurd this.symm (qss_mem hS hσ hr).1.ne'

/-- Nosal and Rocheteau (2011), Ch 4, p. 88: `Ū^b = σ u(q^ss) − (r + σ) c(q^ss)`. -/
theorem Ubar_eq : Ubar P σ r = σ * P.u (qss P σ r) - (r + σ) * P.c (qss P σ r) := by
  rw [Ubar, ubarObj]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.49), p. 88: `z(U) − c(q^ss) = (Ū^b − U)/(r + σ)`. -/
theorem zPost_sub_c (hr : 0 < r) (hσ : 0 < σ) (U : ℝ) :
    zPost P σ r U - P.c (qss P σ r) = (Ubar P σ r - U) / (r + σ) := by
  rw [zPost, Ubar_eq]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.49), p. 89: the payment `z(U)` gives the buyer exactly
`U` in a submarket with `n = 1`. -/
theorem postBuyer_zPost (hr : 0 < r) (hσ : 0 < σ) (U : ℝ) :
    postBuyer P σ r (qss P σ r) (zPost P σ r U) 1 = U := by
  simp only [postBuyer, zPost, div_one, min_self, mul_one]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 88: the key inequality behind the four cases: for any post
with `q ≥ 0` and `n > 0`, `U ≤ Ū^b + (r + σ min(1, 1/n)) (c(q) − z)`. -/
theorem postBuyer_le (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {q z n : ℝ} (hq : 0 ≤ q)
    (hn : 0 < n) :
    postBuyer P σ r q z n ≤ Ubar P σ r + (r + σ * min 1 (1 / n)) * (P.c q - z) := by
  have hm0 : 0 < min 1 (1 / n) := lt_min one_pos (by positivity)
  have hm1 : min 1 (1 / n) ≤ 1 := min_le_left _ _
  have hU := ubarObj_le_Ubar hS hσ hr hq
  have hUp := Ubar_pos hS hσ hr
  have hc := P.c_nonneg hq
  have hb : -r * P.c q + σ * min 1 (1 / n) * (P.u q - P.c q) ≤ Ubar P σ r := by
    rcases le_or_gt 0 (P.u q - P.c q) with hs | hs
    · have : σ * min 1 (1 / n) * (P.u q - P.c q) ≤ σ * (P.u q - P.c q) := by
        have := mul_le_mul_of_nonneg_right hm1 hs
        nlinarith
      unfold ubarObj at hU
      linarith
    · have : σ * min 1 (1 / n) * (P.u q - P.c q) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hσ hm0) hs
      nlinarith
  have he : postBuyer P σ r q z n = -r * P.c q + σ * min 1 (1 / n) * (P.u q - P.c q) +
      (r + σ * min 1 (1 / n)) * (P.c q - z) := by
    unfold postBuyer
    ring
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 89, case 3: if `U > 0` then in any feasible submarket the
buyer's match surplus is positive, `u(q) − φ d > 0`. -/
theorem u_sub_pos_of_feasible (hσ : 0 < σ) (hr : 0 < r) {U q z n : ℝ}
    (h : PostFeasible P σ r U q z n) (hU : 0 < U) : 0 < P.u q - z := by
  obtain ⟨_, hz, hn, hb⟩ := h
  have hm0 : 0 < min 1 (1 / n) := lt_min one_pos (by positivity)
  unfold postBuyer at hb
  by_contra hle
  have : σ * min 1 (1 / n) * (P.u q - z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hσ hm0).le (not_lt.mp hle)
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 88, case 1 (T4.19): if `U > Ū^b`, every post satisfying
(4.49) gives the seller a strictly negative payoff, so no seller makes a market. -/
theorem postSeller_neg_of_gt (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {U q z n : ℝ}
    (hU : Ubar P σ r < U) (h : PostFeasible P σ r U q z n) : postSeller P σ q z n < 0 := by
  obtain ⟨hq, _, hn, hb⟩ := h
  have hle := postBuyer_le (z := z) hS hσ hr hq hn
  have hm0 : 0 < min 1 (1 / n) := lt_min one_pos (by positivity)
  have hk : 0 < r + σ * min 1 (1 / n) := by positivity
  have hzc : z < P.c q := by
    by_contra hge
    have : (r + σ * min 1 (1 / n)) * (P.c q - z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith [not_lt.mp hge])
    linarith
  have hs0 : 0 < σ * min 1 n := mul_pos hσ (lt_min one_pos hn)
  unfold postSeller
  exact mul_neg_of_pos_of_neg hs0 (by linarith)

/-- Nosal and Rocheteau (2011), Ch 4, p. 89: if `U ≥ Ū^b`, every feasible post pays the seller at
most `0` (`φ d ≤ c(q)`). -/
theorem postSeller_nonpos_of_le (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {U q z n : ℝ}
    (hU : Ubar P σ r ≤ U) (h : PostFeasible P σ r U q z n) :
    z ≤ P.c q ∧ postSeller P σ q z n ≤ 0 := by
  obtain ⟨hq, _, hn, hb⟩ := h
  have hle := postBuyer_le (z := z) hS hσ hr hq hn
  have hm0 : 0 < min 1 (1 / n) := lt_min one_pos (by positivity)
  have hk : 0 < r + σ * min 1 (1 / n) := by positivity
  have hzc : z ≤ P.c q := by
    by_contra hge
    have : (r + σ * min 1 (1 / n)) * (P.c q - z) < 0 :=
      mul_neg_of_pos_of_neg hk (by linarith [not_le.mp hge])
    linarith
  have hs0 : 0 < σ * min 1 n := mul_pos hσ (lt_min one_pos hn)
  refine ⟨hzc, ?_⟩
  unfold postSeller
  exact mul_nonpos_of_nonneg_of_nonpos hs0.le (by linarith)

/-- Nosal and Rocheteau (2011), Ch 4, p. 89, case 2 (T4.19): at `U = Ū^b` the solutions of (4.50)
are exactly `q = q^ss`, `φ d = c(q^ss)` (the buyer gets the whole surplus) and `0 < n ≤ 1` (buyers
on the short side); the seller's payoff is `0`. -/
theorem isPostingSol_Ubar_iff (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {q z n : ℝ} :
    IsPostingSol P σ r (Ubar P σ r) q z n ↔
      q = qss P σ r ∧ z = P.c (qss P σ r) ∧ 0 < n ∧ n ≤ 1 := by
  have hqs := (qss_mem (P := P) hS hσ hr).1
  have hfeas1 : ∀ n', 0 < n' → n' ≤ 1 →
      PostFeasible P σ r (Ubar P σ r) (qss P σ r) (P.c (qss P σ r)) n' := by
    intro n' hn' hn1
    refine ⟨hqs.le, P.c_nonneg hqs.le, hn', ?_⟩
    rw [postBuyer, (min_of_le_one hn' hn1).1, mul_one, Ubar, ubarObj]
  have hval0 : ∀ n', postSeller P σ (qss P σ r) (P.c (qss P σ r)) n' = 0 := by
    intro n'
    simp [postSeller]
  constructor
  · rintro ⟨hf, hmax⟩
    have hge : 0 ≤ postSeller P σ q z n := by
      have := hmax _ _ _ (hfeas1 1 one_pos le_rfl)
      rwa [hval0] at this
    obtain ⟨hzc, _⟩ := postSeller_nonpos_of_le hS hσ hr le_rfl hf
    obtain ⟨hq, hz, hn, hb⟩ := hf
    have hs0 : 0 < σ * min 1 n := mul_pos hσ (lt_min one_pos hn)
    have hzc' : z = P.c q := by
      by_contra hne
      have hlt : -P.c q + z < 0 := by
        rcases lt_or_gt_of_ne hne with h | h
        · linarith
        · exact absurd h (not_lt.mpr hzc)
      have := mul_neg_of_pos_of_neg hs0 hlt
      unfold postSeller at hge
      linarith
    subst hzc'
    have hm0 : 0 < min 1 (1 / n) := lt_min one_pos (by positivity)
    have hm1 : min 1 (1 / n) ≤ 1 := min_le_left _ _
    have hU := ubarObj_le_Ubar hS hσ hr hq
    have hUp := Ubar_pos hS hσ hr
    unfold postBuyer at hb
    have hsur : 0 < P.u q - P.c q := by
      by_contra hle
      have : σ * min 1 (1 / n) * (P.u q - P.c q) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_pos hσ hm0).le (not_lt.mp hle)
      nlinarith [P.c_nonneg hq]
    have hm : min 1 (1 / n) = 1 := by
      by_contra hne
      have hlt : min 1 (1 / n) < 1 := lt_of_le_of_ne hm1 hne
      have : σ * min 1 (1 / n) * (P.u q - P.c q) < σ * (P.u q - P.c q) := by
        have := mul_lt_mul_of_pos_right hlt hsur
        nlinarith
      unfold ubarObj at hU
      linarith
    have hn1 : n ≤ 1 := by
      have : 1 ≤ 1 / n := by
        have := min_le_right (1 : ℝ) (1 / n)
        rwa [hm] at this
      rw [le_div_iff₀ hn] at this
      linarith
    have hqe : q = qss P σ r := by
      refine eq_qss_of_Ubar_le hS hσ hr hq ?_
      rw [hm, mul_one] at hb
      unfold ubarObj
      linarith
    exact ⟨hqe, by rw [hqe], hn, hn1⟩
  · rintro ⟨rfl, rfl, hn, hn1⟩
    refine ⟨hfeas1 n hn hn1, fun q' z' n' hf' => ?_⟩
    rw [hval0]
    exact (postSeller_nonpos_of_le hS hσ hr le_rfl hf').2

/-- Nosal and Rocheteau (2011), Ch 4, (4.51), p. 89: on the short side (`0 < n ≤ 1`), substituting
`φ d` from (4.49) the seller's payoff is `σ n [−r c(q) + σ (u(q) − c(q)) − U]/(r + σ)`. -/
theorem postSeller_eq_451 (hσ : 0 < σ) (hr : 0 < r) {U q z n : ℝ} (hn : 0 < n) (hn1 : n ≤ 1)
    (h : postBuyer P σ r q z n = U) :
    postSeller P σ q z n = σ * n * ((ubarObj P σ r q - U) / (r + σ)) := by
  obtain ⟨hm, hm'⟩ := min_of_le_one hn hn1
  rw [postBuyer, hm, mul_one] at h
  rw [postSeller, hm', ubarObj, ← h]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 89, cases 3–4: for `U ≥ 0`, every post satisfying (4.49)
pays the seller at most `σ (Ū^b − U)/(r + σ)` (in the form `· (r + σ) ≤ σ (Ū^b − U)`), and if it
attains this bound when `U < Ū^b` then it is `q = q^ss`, `n = 1`, `z = z(U)`. -/
theorem postSeller_le (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {U q z n : ℝ} (hU0 : 0 ≤ U)
    (hUb : U ≤ Ubar P σ r) (h : PostFeasible P σ r U q z n) :
    postSeller P σ q z n * (r + σ) ≤ σ * (Ubar P σ r - U) ∧
      (U < Ubar P σ r → σ * (Ubar P σ r - U) ≤ postSeller P σ q z n * (r + σ) →
        q = qss P σ r ∧ n = 1 ∧ z = zPost P σ r U) := by
  obtain ⟨hq, hz, hn, hb⟩ := h
  have hU := ubarObj_le_Ubar hS hσ hr hq
  have hrs : 0 < r + σ := by linarith
  rcases le_or_gt n 1 with hn1 | hn1
  · -- short side: (4.51)
    have he := postSeller_eq_451 hσ hr hn hn1 hb
    have hval : postSeller P σ q z n * (r + σ) = σ * n * (ubarObj P σ r q - U) := by
      rw [he]
      field_simp
    rw [hval]
    refine ⟨?_, fun hlt hge => ?_⟩
    · rcases le_or_gt (ubarObj P σ r q - U) 0 with hB | hB
      · have : σ * n * (ubarObj P σ r q - U) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_pos hσ hn).le hB
        nlinarith
      · have : σ * n * (ubarObj P σ r q - U) ≤ σ * (ubarObj P σ r q - U) := by
          have := mul_le_mul_of_nonneg_right hn1 hB.le
          nlinarith
        nlinarith
    · have hB : 0 < ubarObj P σ r q - U := by
        by_contra hB
        have : σ * n * (ubarObj P σ r q - U) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_pos hσ hn).le (not_lt.mp hB)
        nlinarith
      have h1 : σ * n * (ubarObj P σ r q - U) ≤ σ * (ubarObj P σ r q - U) := by
        have := mul_le_mul_of_nonneg_right hn1 hB.le
        nlinarith
      have hFq : Ubar P σ r ≤ ubarObj P σ r q := by nlinarith
      have hqe := eq_qss_of_Ubar_le hS hσ hr hq hFq
      have hFe : ubarObj P σ r q = Ubar P σ r := le_antisymm hU hFq
      have hn' : n = 1 := by
        rw [hFe] at hge
        have hpos : 0 < σ * (Ubar P σ r - U) := mul_pos hσ (by linarith)
        nlinarith
      refine ⟨hqe, hn', ?_⟩
      rw [postBuyer, (min_of_le_one hn hn1).1, mul_one] at hb
      rw [zPost, ← hqe, eq_div_iff hrs.ne']
      linarith
  · -- congestion `n > 1`
    obtain ⟨hm, hm'⟩ := min_of_one_lt hn1
    have hn0 : 0 < n := by linarith
    rw [postBuyer, hm] at hb
    have hz' : z * (n * r + σ) = σ * P.u q - n * U := by
      field_simp at hb
      linarith
    have hnr : 0 < n * r + σ := by positivity
    have hkey : (z * (r + σ) - (σ * P.u q - U)) * (n * r + σ) =
        -(σ * (n - 1) * (P.u q * r + U)) := by
      linear_combination (r + σ) * hz'
    have hu0 := P.u_nonneg hq
    have hzle : z * (r + σ) ≤ σ * P.u q - U := by
      by_contra hgt
      have := mul_pos (sub_pos.mpr (not_le.mp hgt)) hnr
      have : 0 ≤ σ * (n - 1) * (P.u q * r + U) := by
        have := mul_pos hσ (sub_pos.mpr hn1)
        positivity
      linarith
    have hval : postSeller P σ q z n * (r + σ) = σ * (z * (r + σ) - P.c q * (r + σ)) := by
      rw [postSeller, hm']
      ring
    have hFq' : ubarObj P σ r q = σ * P.u q - (r + σ) * P.c q := by unfold ubarObj; ring
    rw [hval]
    refine ⟨?_, fun hlt hge => ?_⟩
    · nlinarith
    · exfalso
      have hFq : Ubar P σ r ≤ ubarObj P σ r q := by nlinarith
      have hqe := eq_qss_of_Ubar_le hS hσ hr hq hFq
      have hupos : 0 < P.u q := P.u_pos (hqe ▸ (qss_mem hS hσ hr).1)
      have hzlt : z * (r + σ) < σ * P.u q - U := by
        by_contra hgt
        have h1 := mul_nonneg (sub_nonneg.mpr (not_lt.mp hgt)) hnr.le
        have : 0 < σ * (n - 1) * (P.u q * r + U) := by
          have := mul_pos hσ (sub_pos.mpr hn1)
          have : 0 < P.u q * r + U := by nlinarith
          positivity
        linarith
      nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 89, cases 3 and 4 (T4.19): for `0 ≤ U < Ū^b` the seller's
problem (4.50) has the unique solution `q = q^ss` (so (4.52) holds), `n = 1` and
`φ d = (σ u(q^ss) − U)/(r + σ)`; at `U = 0` this is `φ d = σ u(q^ss)/(r + σ)`. -/
theorem isPostingSol_iff_of_lt (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {U q z n : ℝ}
    (hU0 : 0 ≤ U) (hU : U < Ubar P σ r) :
    IsPostingSol P σ r U q z n ↔ q = qss P σ r ∧ n = 1 ∧ z = zPost P σ r U := by
  have hqs := (qss_mem (P := P) hS hσ hr).1
  have hrs : 0 < r + σ := by linarith
  have hzc := zPost_sub_c (P := P) hr hσ U
  have hfeas : PostFeasible P σ r U (qss P σ r) (zPost P σ r U) 1 := by
    refine ⟨hqs.le, ?_, one_pos, postBuyer_zPost hr hσ U⟩
    have : 0 ≤ (Ubar P σ r - U) / (r + σ) := div_nonneg (by linarith) hrs.le
    linarith [P.c_nonneg hqs.le]
  have hval : postSeller P σ (qss P σ r) (zPost P σ r U) 1 * (r + σ) = σ * (Ubar P σ r - U) := by
    rw [postSeller, min_self, mul_one, show -P.c (qss P σ r) + zPost P σ r U =
      (Ubar P σ r - U) / (r + σ) by linarith]
    field_simp
  constructor
  · rintro ⟨hf, hmax⟩
    have h1 := hmax _ _ _ hfeas
    have h2 : σ * (Ubar P σ r - U) ≤ postSeller P σ q z n * (r + σ) := by
      rw [← hval]
      exact mul_le_mul_of_nonneg_right h1 hrs.le
    exact (postSeller_le hS hσ hr hU0 hU.le hf).2 hU h2
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨hfeas, fun q' z' n' hf' => ?_⟩
    have h1 := (postSeller_le hS hσ hr hU0 hU.le hf').1
    rw [← hval] at h1
    exact le_of_mul_le_mul_right h1 hrs

/-- Nosal and Rocheteau (2011), Ch 4, p. 89: for `0 ≤ U < Ū^b` the optimal seller payoff
`σ (Ū^b − U)/(r + σ)` is strictly positive. -/
theorem postSeller_zPost_pos (hσ : 0 < σ) (hr : 0 < r) {U : ℝ}
    (hU : U < Ubar P σ r) : 0 < postSeller P σ (qss P σ r) (zPost P σ r U) 1 := by
  have hzc := zPost_sub_c (P := P) hr hσ U
  rw [postSeller, min_self, mul_one, show -P.c (qss P σ r) + zPost P σ r U =
    (Ubar P σ r - U) / (r + σ) by linarith]
  exact mul_pos hσ (div_pos (by linarith) (by linarith))

/-- Nosal and Rocheteau (2011), Ch 4, p. 91: `z(Ū^b) = c(q^ss)` and `z(0) = σ u(q^ss)/(r + σ)`. -/
theorem zPost_Ubar_zero (hσ : 0 < σ) (hr : 0 < r) :
    zPost P σ r (Ubar P σ r) = P.c (qss P σ r) ∧
      zPost P σ r 0 = σ * P.u (qss P σ r) / (r + σ) := by
  have h := zPost_sub_c (P := P) hr hσ (Ubar P σ r)
  rw [sub_self, zero_div, sub_eq_zero] at h
  exact ⟨h, by rw [zPost, sub_zero]⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 91: for `U ∈ [0, Ū^b]`,
`z(U) ∈ [c(q^ss), σ u(q^ss)/(r + σ)]`, and `z` is strictly decreasing in `U`. -/
theorem zPost_mem (hσ : 0 < σ) (hr : 0 < r) {U : ℝ} (hU : U ∈ Set.Icc 0 (Ubar P σ r)) :
    zPost P σ r U ∈ Set.Icc (P.c (qss P σ r)) (σ * P.u (qss P σ r) / (r + σ)) := by
  have hrs : 0 < r + σ := by linarith
  have hzc := zPost_sub_c (P := P) hr hσ U
  refine ⟨?_, ?_⟩
  · have : 0 ≤ (Ubar P σ r - U) / (r + σ) := div_nonneg (by linarith [hU.2]) hrs.le
    linarith
  · rw [zPost]
    exact div_le_div_of_nonneg_right (by linarith [hU.1]) hrs.le

namespace IsPostingEq

variable {J : Type*} [MeasurableSpace J] {μ : Measure J} [IsProbabilityMeasure μ]
  {N U n0 : ℝ} {q z n : J → ℝ}

omit [IsProbabilityMeasure μ] in
/-- Nosal and Rocheteau (2011), Ch 4, p. 88, case 1 (T4.19): in any posting equilibrium with
`N > 0` buyers, `U ≤ Ū^b` (`U > Ū^b` is inconsistent with an equilibrium). -/
theorem U_le_Ubar (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) (hN : 0 < N)
    (h : IsPostingEq P σ r N U n0 μ q z n) : U ≤ Ubar P σ r := by
  obtain ⟨_, _, _, hbuy, hn0, hact, _, hclr⟩ := h
  by_contra hgt
  have hgt' := not_le.mp hgt
  have hzero : ∀ j, n j = 0 := by
    intro j
    rcases (hn0 j).lt_or_eq with hpos | heq
    · obtain ⟨⟨hf, _⟩, hge⟩ := hact j hpos
      exact absurd hge (not_le.mpr (postSeller_neg_of_gt hS hσ hr hgt' hf))
    · exact heq.symm
  have hint : ∫ j, n j ∂μ = 0 := by simp [hzero]
  have := hbuy ((Ubar_pos hS hσ hr).trans hgt')
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, pp. 89–90 (points 3–4): if `U < Ū^b`, every seller makes a
market with `n j = 1`, posts `q^ss` and `z(U)`, and `N^d = ∫ n dμ = 1`. -/
theorem of_lt_Ubar (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r)
    (h : IsPostingEq P σ r N U n0 μ q z n) (hU : U < Ubar P σ r) :
    (∀ j, n j = 1 ∧ q j = qss P σ r ∧ z j = zPost P σ r U) ∧ ∫ j, n j ∂μ = 1 := by
  obtain ⟨hU0, _, _, _, hn0, hact, hinact, _⟩ := h
  have hall : ∀ j, n j = 1 ∧ q j = qss P σ r ∧ z j = zPost P σ r U := by
    intro j
    rcases (hn0 j).lt_or_eq with hpos | heq
    · obtain ⟨hq, hn, hz⟩ := (isPostingSol_iff_of_lt hS hσ hr hU0 hU).mp (hact j hpos).1
      exact ⟨hn, hq, hz⟩
    · exfalso
      have hfe := ((isPostingSol_iff_of_lt (P := P) (q := qss P σ r) (z := zPost P σ r U)
        (n := 1) hS hσ hr hU0 hU).mpr ⟨rfl, rfl, rfl⟩).1
      have := hinact j heq.symm _ _ _ hfe
      exact absurd this (not_le.mpr (postSeller_zPost_pos hσ hr hU))
  refine ⟨hall, ?_⟩
  have : n = fun _ => 1 := funext fun j => (hall j).1
  simp [this]

/-- Nosal and Rocheteau (2011), Ch 4, p. 90 (point 2): if `U = Ū^b`, every seller has
`0 ≤ n j ≤ 1`, active sellers post `q^ss` and `z = c(q^ss)`, and `0 ≤ ∫ n dμ ≤ 1`. -/
theorem of_eq_Ubar (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r)
    (h : IsPostingEq P σ r N (Ubar P σ r) n0 μ q z n) :
    (∀ j, 0 ≤ n j ∧ n j ≤ 1) ∧ (∀ j, 0 < n j → q j = qss P σ r ∧ z j = P.c (qss P σ r)) ∧
      ∫ j, n j ∂μ ≤ 1 := by
  obtain ⟨_, _, _, _, hn0, hact, _, _⟩ := h
  have hle : ∀ j, 0 ≤ n j ∧ n j ≤ 1 := by
    intro j
    rcases (hn0 j).lt_or_eq with hpos | heq
    · exact ⟨hn0 j, ((isPostingSol_Ubar_iff hS hσ hr).mp (hact j hpos).1).2.2.2⟩
    · rw [← heq]
      exact ⟨le_rfl, zero_le_one⟩
  refine ⟨hle, fun j hj => ?_, ?_⟩
  · obtain ⟨hq, hz, _⟩ := (isPostingSol_Ubar_iff hS hσ hr).mp (hact j hj).1
    exact ⟨hq, hz⟩
  · have := integral_mono_of_nonneg (μ := μ) (f := n) (g := fun _ => (1 : ℝ))
      (ae_of_all _ fun j => (hle j).1) (integrable_const 1) (ae_of_all _ fun j => (hle j).2)
    simpa using this

/-- Nosal and Rocheteau (2011), Ch 4, p. 90 (T4.19, `N > 1`): `U = 0`, a measure `N − 1` of buyers
is inactive, every seller has `n j = 1` and posts `q^ss` with `φ d = σ u(q^ss)/(r + σ)`. -/
theorem of_one_lt (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) (hN : 1 < N)
    (h : IsPostingEq P σ r N U n0 μ q z n) :
    U = 0 ∧ n0 = N - 1 ∧
      ∀ j, n j = 1 ∧ q j = qss P σ r ∧ z j = σ * P.u (qss P σ r) / (r + σ) := by
  have hUle := h.U_le_Ubar hS hσ hr (by linarith)
  have hclr := h.2.2.2.2.2.2.2
  have hbuy := h.2.2.2.1
  have hU0 := h.1
  rcases hUle.lt_or_eq with hlt | heq
  · obtain ⟨hall, hint⟩ := h.of_lt_Ubar hS hσ hr hlt
    have hn0 : n0 = N - 1 := by linarith
    have hU : U = 0 := by
      rcases hU0.lt_or_eq with hpos | hz
      · have := hbuy hpos
        linarith
      · exact hz.symm
    refine ⟨hU, hn0, fun j => ⟨(hall j).1, (hall j).2.1, ?_⟩⟩
    rw [(hall j).2.2, hU, (zPost_Ubar_zero hσ hr).2]
  · exfalso
    subst heq
    have hint := (h.of_eq_Ubar hS hσ hr).2.2
    have := hbuy (Ubar_pos hS hσ hr)
    linarith

/-- Nosal and Rocheteau (2011), Ch 4, pp. 90–91 (T4.19, `N < 1`): `U = Ū^b`, all buyers are
active, every `n j ≤ 1`, and active sellers post `q^ss` with `φ d = c(q^ss)` (the
take-it-or-leave-it outcome, `φ d = φ^ss M`). -/
theorem of_lt_one (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) (hN0 : 0 < N) (hN : N < 1)
    (h : IsPostingEq P σ r N U n0 μ q z n) :
    U = Ubar P σ r ∧ n0 = 0 ∧ (∀ j, n j ≤ 1) ∧
      ∀ j, 0 < n j → q j = qss P σ r ∧ z j = P.c (qss P σ r) := by
  have hclr := h.2.2.2.2.2.2.2
  have hn00 := h.2.1
  have hUe : U = Ubar P σ r := by
    rcases (h.U_le_Ubar hS hσ hr hN0).lt_or_eq with hlt | heq
    · have := (h.of_lt_Ubar hS hσ hr hlt).2
      linarith
    · exact heq
  subst hUe
  have hn0 := h.2.2.2.1 (Ubar_pos hS hσ hr)
  obtain ⟨hle, hact, _⟩ := h.of_eq_Ubar hS hσ hr
  exact ⟨rfl, hn0, fun j => (hle j).2, hact⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 91 (T4.19, `N = 1`): `U ∈ [0, Ū^b]`, all buyers are
active, `n j = 1` for almost every seller, and active sellers post `q^ss` (so (4.52) holds) with
`φ d = z(U) ∈ [c(q^ss), σ u(q^ss)/(r + σ)]`. -/
theorem of_eq_one (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) (hN : N = 1)
    (h : IsPostingEq P σ r N U n0 μ q z n) :
    U ∈ Set.Icc 0 (Ubar P σ r) ∧ n0 = 0 ∧ (n =ᵐ[μ] fun _ => 1) ∧
      ∀ j, 0 < n j → q j = qss P σ r ∧ z j = zPost P σ r U ∧
        z j ∈ Set.Icc (P.c (qss P σ r)) (σ * P.u (qss P σ r) / (r + σ)) := by
  have hclr := h.2.2.2.2.2.2.2
  have hU0 := h.1
  have hUle := h.U_le_Ubar hS hσ hr (by rw [hN]; exact one_pos)
  have hmem : U ∈ Set.Icc 0 (Ubar P σ r) := ⟨hU0, hUle⟩
  rcases hUle.lt_or_eq with hlt | heq
  · obtain ⟨hall, hint⟩ := h.of_lt_Ubar hS hσ hr hlt
    refine ⟨hmem, by linarith, ae_of_all _ fun j => (hall j).1, fun j _ => ?_⟩
    refine ⟨(hall j).2.1, (hall j).2.2, ?_⟩
    rw [(hall j).2.2]
    exact zPost_mem hσ hr hmem
  · subst heq
    have hn0 := h.2.2.2.1 (Ubar_pos hS hσ hr)
    obtain ⟨hle, hact, _⟩ := h.of_eq_Ubar hS hσ hr
    have hint : ∫ j, n j ∂μ = 1 := by rw [hclr, hN, hn0, sub_zero]
    have hni : Integrable n μ := by
      by_contra hni
      rw [integral_undef hni] at hint
      exact zero_ne_one hint
    have hae : n =ᵐ[μ] fun _ => 1 := by
      refine (integral_eq_iff_of_ae_le hni (integrable_const 1)
        (ae_of_all _ fun j => (hle j).2)).mp ?_
      simpa using hint
    refine ⟨hmem, hn0, hae, fun j hj => ?_⟩
    obtain ⟨hq, hz⟩ := hact j hj
    have hzU := (zPost_Ubar_zero (P := P) hσ hr).1
    refine ⟨hq, by rw [hz, hzU], ?_⟩
    rw [hz]
    exact ⟨le_rfl, by rw [← hzU]; exact (zPost_mem hσ hr hmem).2⟩

end IsPostingEq

variable {J : Type*} [MeasurableSpace J] (μ : Measure J) [IsProbabilityMeasure μ] {N : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, p. 90 (T4.19, existence for `N > 1`): `U = 0`, `n₀ = N − 1`,
every seller posts `q^ss`, `φ d = z(0) = σ u(q^ss)/(r + σ)` with `n = 1`, is an equilibrium. -/
theorem isPostingEq_of_one_lt (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) (hN : 1 < N) :
    IsPostingEq P σ r N 0 (N - 1) μ (fun _ => qss P σ r) (fun _ => zPost P σ r 0)
      (fun _ => 1) := by
  have hUb := Ubar_pos (P := P) hS hσ hr
  refine ⟨le_rfl, by linarith, by linarith, fun h => absurd h (lt_irrefl 0), fun _ => zero_le_one,
    fun _ _ => ⟨(isPostingSol_iff_of_lt hS hσ hr le_rfl hUb).mpr ⟨rfl, rfl, rfl⟩,
      (postSeller_zPost_pos hσ hr hUb).le⟩, fun _ h => absurd h one_ne_zero, ?_⟩
  simp

/-- Nosal and Rocheteau (2011), Ch 4, pp. 90–91 (T4.19, existence for `0 < N < 1`): `U = Ū^b`,
`n₀ = 0`, every seller posts `q^ss`, `φ d = c(q^ss)` with `n = N`, is an equilibrium. -/
theorem isPostingEq_of_lt_one (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) (hN0 : 0 < N)
    (hN : N < 1) :
    IsPostingEq P σ r N (Ubar P σ r) 0 μ (fun _ => qss P σ r) (fun _ => P.c (qss P σ r))
      (fun _ => N) := by
  have hUb := Ubar_pos (P := P) hS hσ hr
  refine ⟨hUb.le, le_rfl, hN0.le, fun _ => rfl, fun _ => hN0.le,
    fun _ _ => ⟨(isPostingSol_Ubar_iff hS hσ hr).mpr ⟨rfl, rfl, hN0, hN.le⟩, ?_⟩,
    fun _ h => absurd h hN0.ne', ?_⟩
  · simp [postSeller]
  · simp

/-- Nosal and Rocheteau (2011), Ch 4, p. 91 (T4.19, existence for `N = 1`): for every
`U ∈ [0, Ū^b]`, every seller posting `q^ss`, `φ d = z(U)` with `n = 1` and no inactive buyers is
an equilibrium. -/
theorem isPostingEq_of_eq_one (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {U : ℝ}
    (hU : U ∈ Set.Icc 0 (Ubar P σ r)) :
    IsPostingEq P σ r 1 U 0 μ (fun _ => qss P σ r) (fun _ => zPost P σ r U) (fun _ => 1) := by
  have hzc := zPost_sub_c (P := P) hr hσ U
  have hsol : IsPostingSol P σ r U (qss P σ r) (zPost P σ r U) 1 := by
    rcases hU.2.lt_or_eq with hlt | heq
    · exact (isPostingSol_iff_of_lt hS hσ hr hU.1 hlt).mpr ⟨rfl, rfl, rfl⟩
    · subst heq
      exact (isPostingSol_Ubar_iff hS hσ hr).mpr
        ⟨rfl, (zPost_Ubar_zero hσ hr).1, one_pos, le_rfl⟩
  have hval : 0 ≤ postSeller P σ (qss P σ r) (zPost P σ r U) 1 := by
    rw [postSeller, min_self, mul_one, show -P.c (qss P σ r) + zPost P σ r U =
      (Ubar P σ r - U) / (r + σ) by linarith]
    exact mul_nonneg hσ.le (div_nonneg (by linarith [hU.2]) (by linarith))
  refine ⟨hU.1, le_rfl, zero_le_one, fun _ => rfl, fun _ => zero_le_one,
    fun _ _ => ⟨hsol, hval⟩, fun _ h => absurd h one_ne_zero, ?_⟩
  simp

/-- Nosal and Rocheteau (2011), Ch 4, p. 91 (T4.19, indeterminacy for `N = 1`): the equilibrium
buyer utilities are exactly `[0, Ū^b]`. -/
theorem setOf_U_eq_one (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) :
    {U | ∃ (n0 : ℝ) (q z n : J → ℝ), IsPostingEq P σ r 1 U n0 μ q z n} =
      Set.Icc 0 (Ubar P σ r) := by
  ext U
  constructor
  · rintro ⟨n0, q, z, n, h⟩
    exact (h.of_eq_one hS hσ hr rfl).1
  · intro hU
    exact ⟨0, _, _, _, isPostingEq_of_eq_one μ hS hσ hr hU⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 91 (T4.19, `N = 1`): the equilibrium real payments
`φ d = z(U)`, `U ∈ [0, Ū^b]`, fill the nondegenerate interval `[c(q^ss), σ u(q^ss)/(r + σ)]`,
so the value of money `φ = φ d / M` is indeterminate. -/
theorem setOf_zPost_eq_one (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) :
    zPost P σ r '' Set.Icc 0 (Ubar P σ r) =
        Set.Icc (P.c (qss P σ r)) (σ * P.u (qss P σ r) / (r + σ)) ∧
      P.c (qss P σ r) < σ * P.u (qss P σ r) / (r + σ) := by
  have hrs : 0 < r + σ := by linarith
  have hUb := Ubar_pos (P := P) hS hσ hr
  have hUe := Ubar_eq (P := P) (σ := σ) (r := r)
  refine ⟨Set.Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact zPost_mem hσ hr hU
  · intro w hw
    have h1 := hw.1
    have h2 := (le_div_iff₀ hrs).mp hw.2
    refine ⟨σ * P.u (qss P σ r) - (r + σ) * w, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [zPost]
    field_simp
    ring
  · rw [lt_div_iff₀ hrs]
    nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, pp. 88–91, example `u = 2√q`, `c = q` (non-vacuity):
`Ū^b = σ²/(σ + r)`, and the posted payments range from `c(q^ss) = σ²/(σ + r)²` (`N < 1`) to
`z(0) = 2σ²/(σ + r)²` (`N > 1`). -/
theorem sqrtLinear_Ubar (hσ : 0 < σ) (hr : 0 < r) :
    Ubar Examples.sqrtLinear σ r = σ ^ 2 / (σ + r) ∧
      Examples.sqrtLinear.c (qss Examples.sqrtLinear σ r) = σ ^ 2 / (σ + r) ^ 2 ∧
      zPost Examples.sqrtLinear σ r 0 = 2 * σ ^ 2 / (σ + r) ^ 2 := by
  have hq := (sqrtLinear_qss hσ hr (M := 1)).1
  have hsr : 0 < σ + r := by linarith
  have hu : Examples.sqrtLinear.u (qss Examples.sqrtLinear σ r) = 2 * (σ / (σ + r)) := by
    rw [hq]
    change 2 * Real.sqrt ((σ / (σ + r)) ^ 2) = _
    rw [Real.sqrt_sq (div_pos hσ hsr).le]
  have hc : Examples.sqrtLinear.c (qss Examples.sqrtLinear σ r) = (σ / (σ + r)) ^ 2 := hq
  refine ⟨?_, ?_, ?_⟩
  · rw [Ubar_eq, hu, hc]
    field_simp
    ring
  · rw [hc, div_pow]
  · rw [zPost, hu]
    field_simp
    ring

end NosalRocheteau.MoneyInEquilibrium.CompetitivePosting
