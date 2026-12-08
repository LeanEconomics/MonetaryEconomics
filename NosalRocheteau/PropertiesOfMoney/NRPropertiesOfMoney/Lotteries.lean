/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRPropertiesOfMoney.Reservation
import NRMoneyInEquilibrium.TakeItOrLeaveIt
import Mathlib.Analysis.Convex.Continuous

/-!
# Indivisible money and lotteries

Nosal and Rocheteau (2011), Chapter 5 "Properties of Money", Section 5.1.2 "Indivisible Money and
Lotteries", eqs. (5.10)–(5.14), pp. 107–109.

A buyer with one indivisible unit of money offers `(q_ε, ς_ε)`: the seller produces `q_ε` and
receives the unit with probability `ς_ε`. The offer problem (5.10) is the take-it-or-leave-it
problem of Ch 4 for the preferences `(ε u, c)` (`Planner.epsPrefs`) with real balances `φ`, so its
solution is `q_ε = min(q*_ε, c⁻¹(φ))`, `ς_ε = c(q_ε)/φ` (`lottery_isMaxOn`, `lottery_unique`):
buyers trade in every match and never too much (`lotQ_pos`, `lotQ_le_qstarEps`).

The match surplus `S(ε, φ) = ε u(q_ε) − c(q_ε)` is nondecreasing in `ε`, nondecreasing and concave
in `φ`; its expectation `L(φ) = ∫ S(ε, φ) dF(ε)` is the right side of (5.12). Throughout,
`AllRoots P` (every `k > 0` is a value of `c/u`, true for `u = 2√q`, `c = q`) makes `q*_ε` exist
for every `ε > 0`.

Main results: (5.11) ⇔ (5.12) (`eq511_iff_eq512`); the split (5.13) at the satiation set
`{ε : c(q*_ε) ≤ φ}`, a lower set of shocks (`L_eq_split`, `isLowerSet_satiated`); `L` is
nondecreasing, concave and continuous, with `L(φ)/φ → ∞` at `0⁺` (`L_monotoneOn`, `L_concaveOn`,
`L_continuousOn`, `tendsto_L_div`); (5.13) has a unique solution `φ > 0` (`existsUnique_eq512`);
and with `ε ≡ 1`, (5.14) holds and `q = q*` iff `c(q*) ≤ σ/(r+σ) u(q*)` (`eq514_iff`,
`lotQ_eq_qstar_iff`).

Correction. The book says the right side of (5.13) is strictly increasing in `φ`. It is
nondecreasing and concave (which is all the uniqueness argument needs) but not strictly
increasing when the support of `F` is bounded: with `ε ≡ 1`, `u = 2√q`, `c = q` it is constant
for `φ ≥ c(q*) = 1`, as Figure 5.4 itself shows (`L_not_strictMono`).
-/

namespace NosalRocheteau.PropertiesOfMoney.Lotteries

open MeasureTheory Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.PropertiesOfMoney.Reservation
open NosalRocheteau.PropertiesOfMoney.Reservation.Rule
open NosalRocheteau.PropertiesOfMoney.Reservation.Shock
open NosalRocheteau.PropertiesOfMoney.Reservation.Value
open NosalRocheteau.PropertiesOfMoney.Reservation.Planner

/-! ### The lottery offer (5.10) -/

namespace Offer

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), p. 107: the quantity of the lottery offer,
`q_ε = min(q*_ε, c⁻¹(φ))`. -/
noncomputable def lotQ (ε φ : ℝ) : ℝ := min (qstarEps P ε) (P.cinv φ)

/-- Nosal and Rocheteau (2011), p. 107: the probability of transferring the unit of money,
`ς_ε = c(q_ε)/φ`. -/
noncomputable def lotProb (ε φ : ℝ) : ℝ := P.c (lotQ P ε φ) / φ

/-- Nosal and Rocheteau (2011), eq. (5.10), p. 107: the constraints of the lottery offer
`(q, ς)`: `q ≥ 0`, `−c(q) + ςφ = 0`, `0 ≤ ς ≤ 1`. -/
def LotFeasible (φ : ℝ) (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ P.c p.1 = p.2 * φ

/-- Nosal and Rocheteau (2011), eq. (5.10), p. 107: the buyer's expected surplus
`ε u(q) − ςφ`. -/
def lotObj (ε φ : ℝ) (p : ℝ × ℝ) : ℝ := ε * P.u p.1 - p.2 * φ

variable {P}

/-- Nosal and Rocheteau (2011), p. 107: the inverse cost of `(ε u, c)` is `c⁻¹`. -/
theorem epsPrefs_cinv {ε : ℝ} (h : HasRoot P ε) : (epsPrefs P ε h).cinv = P.cinv := rfl

/-- Nosal and Rocheteau (2011), p. 107: `q_ε` is the take-it-or-leave-it quantity of `(ε u, c)`
at real balances `φ`. -/
theorem lotQ_eq_tq {ε φ : ℝ} (h : HasRoot P ε) (hφ : 0 ≤ φ) :
    lotQ P ε φ = tq (epsPrefs P ε h) φ := by
  rw [tq_eq_min hφ, epsPrefs_cinv, lotQ, qstarEps_eq h]

/-- Nosal and Rocheteau (2011), eq. (5.10), p. 107: `(q_ε, ς_ε)` solves the lottery offer problem
(5.10). -/
theorem lottery_isMaxOn {ε φ : ℝ} (h : HasRoot P ε) (hφ : 0 < φ) :
    LotFeasible P φ (lotQ P ε φ, lotProb P ε φ) ∧
      IsMaxOn (lotObj P ε φ) {p | LotFeasible P φ p} (lotQ P ε φ, lotProb P ε φ) := by
  set Q := epsPrefs P ε h
  obtain ⟨hfe, hmax⟩ := tioli_isMaxOn (P := Q) hφ.le
  rw [← lotQ_eq_tq h hφ.le] at hfe hmax
  have hc : P.c (lotQ P ε φ) = lotProb P ε φ * φ := by
    rw [lotProb, div_mul_cancel₀ _ hφ.ne']
  refine ⟨⟨hfe.1, div_nonneg (P.c_nonneg hfe.1) hφ.le,
    (div_le_one hφ).mpr hfe.2.2, hc⟩, fun p hp => ?_⟩
  obtain ⟨hq, hs0, hs1, hcp⟩ := hp
  have hfeas : Feasible (P := Q) φ (p.1, p.2 * φ) :=
    ⟨hq, hcp.le, by nlinarith⟩
  have := hmax hfeas
  simp only [Set.mem_ofPred_eq] at this
  change ε * P.u p.1 - p.2 * φ ≤ ε * P.u (lotQ P ε φ) - lotProb P ε φ * φ
  rw [← hc]
  exact this

/-- Nosal and Rocheteau (2011), eq. (5.10), p. 107: the solution of (5.10) is unique. -/
theorem lottery_unique {ε φ : ℝ} (h : HasRoot P ε) (hφ : 0 < φ) {p : ℝ × ℝ}
    (hp : LotFeasible P φ p) (hge : lotObj P ε φ (lotQ P ε φ, lotProb P ε φ) ≤ lotObj P ε φ p) :
    p = (lotQ P ε φ, lotProb P ε φ) := by
  set Q := epsPrefs P ε h
  obtain ⟨hq, hs0, hs1, hcp⟩ := hp
  have hc : P.c (lotQ P ε φ) = lotProb P ε φ * φ := by
    rw [lotProb, div_mul_cancel₀ _ hφ.ne']
  have hfeas : Feasible (P := Q) φ (p.1, p.2 * φ) := ⟨hq, hcp.le, by nlinarith⟩
  have key := tioli_unique (P := Q) hφ.le hfeas (by
    rw [← lotQ_eq_tq h hφ.le]
    change ε * P.u (lotQ P ε φ) - P.c (lotQ P ε φ) ≤ ε * P.u p.1 - p.2 * φ
    rw [hc]
    exact hge)
  rw [← lotQ_eq_tq h hφ.le] at key
  simp only [Prod.mk.injEq] at key
  ext
  · exact key.1
  · change p.2 = P.c (lotQ P ε φ) / φ
    rw [eq_div_iff hφ.ne']
    exact key.2

/-- Nosal and Rocheteau (2011), p. 107: if `c(q*_ε) ≤ φ`, then `q_ε = q*_ε` and
`ς_ε = c(q*_ε)/φ`. -/
theorem lotQ_of_le {ε φ : ℝ} (h : HasRoot P ε) (hle : P.c (qstarEps P ε) ≤ φ) :
    lotQ P ε φ = qstarEps P ε ∧ lotProb P ε φ = P.c (qstarEps P ε) / φ := by
  have hq : qstarEps P ε ≤ P.cinv φ := by
    rw [← P.cinv_c (qstarEps_pos h).le]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg (qstarEps_pos h).le))
      (Set.mem_Ici.mpr ((P.c_nonneg (qstarEps_pos h).le).trans hle)) hle
  have he : lotQ P ε φ = qstarEps P ε := min_eq_left hq
  exact ⟨he, by rw [lotProb, he]⟩

/-- Nosal and Rocheteau (2011), p. 107: if `c(q*_ε) > φ`, then `q_ε = c⁻¹(φ)` and `ς_ε = 1`. -/
theorem lotQ_of_lt {ε φ : ℝ} (h : HasRoot P ε) (hφ : 0 < φ) (hlt : φ < P.c (qstarEps P ε)) :
    lotQ P ε φ = P.cinv φ ∧ lotProb P ε φ = 1 := by
  have hq : P.cinv φ < qstarEps P ε := (P.cinv_lt_iff hφ.le (qstarEps_pos h).le).mpr hlt
  have he : lotQ P ε φ = P.cinv φ := min_eq_right hq.le
  exact ⟨he, by rw [lotProb, he, P.c_cinv hφ.le, div_self hφ.ne']⟩

/-- Nosal and Rocheteau (2011), p. 107: with lotteries buyers trade in all matches (`ε_R = 0`). -/
theorem lotQ_pos {ε φ : ℝ} (h : HasRoot P ε) (hφ : 0 < φ) : 0 < lotQ P ε φ :=
  lt_min (qstarEps_pos h) (P.cinv_pos hφ)

/-- Nosal and Rocheteau (2011), p. 107: with lotteries buyers never trade too much,
`q_ε ≤ q*_ε`. -/
theorem lotQ_le_qstarEps (ε φ : ℝ) : lotQ P ε φ ≤ qstarEps P ε := min_le_left _ _

end Offer

open NosalRocheteau.PropertiesOfMoney.Lotteries.Offer

/-! ### The match surplus and its expectation -/

namespace Surplus

variable (P : DMPrefs) (μ : Measure ℝ)

/-- Nosal and Rocheteau (2011), eq. (5.12), p. 108: the match surplus
`S(ε, φ) = ε u(q_ε) − c(q_ε)`. -/
noncomputable def lotS (ε φ : ℝ) : ℝ := ε * P.u (lotQ P ε φ) - P.c (lotQ P ε φ)

/-- Nosal and Rocheteau (2011), eq. (5.12), p. 108: the expected match surplus
`L(φ) = ∫_0^∞ [ε u(q_ε) − c(q_ε)] dF(ε)`. -/
noncomputable def L (φ : ℝ) : ℝ := ∫ ε, lotS P ε φ ∂μ

variable {P μ}

/-- Nosal and Rocheteau (2011), p. 105: `q*_ε = 0` when `HasRoot P ε` fails (e.g. `ε ≤ 0`). -/
theorem qstarEps_of_not {ε : ℝ} (h : ¬ HasRoot P ε) : qstarEps P ε = 0 := by
  unfold qstarEps
  split_ifs
  rfl

/-- Nosal and Rocheteau (2011), p. 105: `q*_ε ≥ 0`. -/
theorem qstarEps_nonneg (ε : ℝ) : 0 ≤ qstarEps P ε := by
  by_cases h : HasRoot P ε
  · exact (qstarEps_pos h).le
  · rw [qstarEps_of_not h]

/-- Nosal and Rocheteau (2011), p. 107: `q_ε ≥ 0`. -/
theorem lotQ_nonneg (ε φ : ℝ) : 0 ≤ lotQ P ε φ :=
  le_min (qstarEps_nonneg ε) (P.cinv_nonneg φ)

/-- Nosal and Rocheteau (2011), p. 108: for `ε ≤ 0` the match surplus is `0`. -/
theorem lotS_of_nonpos {ε φ : ℝ} (hε : ε ≤ 0) : lotS P ε φ = 0 := by
  have h0 : qstarEps P ε = 0 := qstarEps_of_not fun h => absurd h.1 (not_lt.mpr hε)
  have hq : lotQ P ε φ = 0 := by rw [lotQ, h0]; exact min_eq_left (P.cinv_nonneg φ)
  rw [lotS, hq, P.u_zero, P.c_zero]; ring

/-- Nosal and Rocheteau (2011), p. 108: the match surplus is the take-it-or-leave-it surplus of
`(ε u, c)` at real balances `φ ≥ 0`. -/
theorem lotS_eq_tS {ε φ : ℝ} (h : HasRoot P ε) (hφ : 0 ≤ φ) :
    lotS P ε φ = tS (epsPrefs P ε h) φ := by
  rw [tS_eq_surplus, ← lotQ_eq_tq h hφ]; rfl

/-- Nosal and Rocheteau (2011), p. 108: for `ε > 0` with a root, the offer `(c⁻¹(φ), 1)` is
feasible, so `S(ε, φ) ≥ ε u∘c⁻¹(φ) − φ`. -/
theorem lotS_ge_of_hasRoot {ε φ : ℝ} (h : HasRoot P ε) (hφ : 0 ≤ φ) :
    ε * ucinv P φ - φ ≤ lotS P ε φ := by
  set Q := epsPrefs P ε h
  have hmax := (tioli_isMaxOn (P := Q) hφ).2
    (show Feasible (P := Q) φ (P.cinv φ, φ) from ⟨P.cinv_nonneg φ, (P.c_cinv hφ).le, le_rfl⟩)
  simp only [Set.mem_ofPred_eq] at hmax
  rw [lotS, lotQ_eq_tq h hφ]
  exact hmax

/-- Nosal and Rocheteau (2011), p. 108: `S(ε, φ) ≥ 0` for `φ ≥ 0`. -/
theorem lotS_nonneg (ε : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : 0 ≤ lotS P ε φ := by
  by_cases h : HasRoot P ε
  · set Q := epsPrefs P ε h
    have hmax := (tioli_isMaxOn (P := Q) hφ).2
      (show Feasible (P := Q) φ (0, 0) from ⟨le_rfl, by change P.c 0 ≤ 0; rw [P.c_zero], hφ⟩)
    simp only [Set.mem_ofPred_eq] at hmax
    rw [lotS, lotQ_eq_tq h hφ]
    change Q.u 0 - 0 ≤ ε * P.u (tq Q φ) - P.c (tq Q φ) at hmax
    rw [Q.u_zero] at hmax
    linarith
  · have h0 : qstarEps P ε = 0 := qstarEps_of_not h
    have hq : lotQ P ε φ = 0 := by rw [lotQ, h0]; exact min_eq_left (P.cinv_nonneg φ)
    rw [lotS, hq, P.u_zero, P.c_zero]; simp

/-- Nosal and Rocheteau (2011), p. 108: `S(ε, φ) ≤ ε u∘c⁻¹(φ)` for `ε ≥ 0`. -/
theorem lotS_le {ε φ : ℝ} (hε : 0 ≤ ε) : lotS P ε φ ≤ ε * ucinv P φ := by
  have hq0 : 0 ≤ lotQ P ε φ := lotQ_nonneg ε φ
  have hu : P.u (lotQ P ε φ) ≤ ucinv P φ :=
    P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq0) (Set.mem_Ici.mpr (P.cinv_nonneg φ))
      (min_le_right _ _)
  have := P.c_nonneg hq0
  rw [lotS]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 108: under `AllRoots`, `S(ε, φ) ≥ ε u∘c⁻¹(φ) − φ` for every
`ε` and `φ ≥ 0`. -/
theorem lotS_ge (hA : AllRoots P) (ε : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    ε * ucinv P φ - φ ≤ lotS P ε φ := by
  rcases le_or_gt ε 0 with hε | hε
  · rw [lotS_of_nonpos hε]
    have := P.u_nonneg (P.cinv_nonneg φ)
    change ε * P.u (P.cinv φ) - φ ≤ 0
    nlinarith
  · exact lotS_ge_of_hasRoot (hasRoot_of_allRoots hA hε) hφ

/-- Nosal and Rocheteau (2011), p. 108: under `AllRoots`, `S(ε, φ)` is nondecreasing in `ε`. -/
theorem lotS_mono_eps (hA : AllRoots P) {φ : ℝ} (hφ : 0 ≤ φ) :
    Monotone fun ε => lotS P ε φ := by
  intro ε₁ ε₂ hle
  rcases le_or_gt ε₁ 0 with h₁ | h₁
  · simp only [lotS_of_nonpos h₁]; exact lotS_nonneg ε₂ hφ
  · have hr₂ := hasRoot_of_allRoots hA (h₁.trans_le hle)
    set Q := epsPrefs P ε₂ hr₂
    have hq0 : 0 ≤ lotQ P ε₁ φ := lotQ_nonneg ε₁ φ
    have hfe : Feasible (P := Q) φ (lotQ P ε₁ φ, P.c (lotQ P ε₁ φ)) := by
      refine ⟨hq0, le_rfl, ?_⟩
      have : lotQ P ε₁ φ ≤ P.cinv φ := min_le_right _ _
      exact (P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq0)
        (Set.mem_Ici.mpr (P.cinv_nonneg φ)) this).trans (P.c_cinv hφ).le
    have hmax := (tioli_isMaxOn (P := Q) hφ).2 hfe
    simp only [Set.mem_ofPred_eq] at hmax
    change ε₂ * P.u (lotQ P ε₁ φ) - P.c (lotQ P ε₁ φ) ≤
      ε₂ * P.u (tq Q φ) - P.c (tq Q φ) at hmax
    rw [← lotQ_eq_tq hr₂ hφ] at hmax
    have hu := P.u_nonneg hq0
    simp only [lotS]
    nlinarith

/-- Nosal and Rocheteau (2011), p. 108: without a root (`ε ≤ 0`) there is no surplus. -/
theorem lotS_of_not {ε φ : ℝ} (h : ¬ HasRoot P ε) : lotS P ε φ = 0 := by
  have hq : lotQ P ε φ = 0 := by
    rw [lotQ, qstarEps_of_not h]; exact min_eq_left (P.cinv_nonneg φ)
  rw [lotS, hq, P.u_zero, P.c_zero]; ring

/-- Nosal and Rocheteau (2011), p. 108: `S(ε, 0) = 0`. -/
theorem lotS_zero (ε : ℝ) : lotS P ε 0 = 0 := by
  have hq : lotQ P ε 0 = 0 := by
    rw [lotQ, P.cinv_zero]; exact min_eq_right (qstarEps_nonneg ε)
  rw [lotS, hq, P.u_zero, P.c_zero]; ring

/-- Nosal and Rocheteau (2011), p. 108 (Figure 5.4): `S(ε, φ)` is nondecreasing in `φ ≥ 0`. -/
theorem lotS_monotoneOn (ε : ℝ) : MonotoneOn (lotS P ε) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  by_cases h : HasRoot P ε
  · set Q := epsPrefs P ε h
    have hfe : Feasible (P := Q) y (tq Q x, Q.c (tq Q x)) :=
      ⟨tq_nonneg x, le_rfl, (c_tq_le (P := Q) hx).trans hxy⟩
    have hmax := (tioli_isMaxOn (P := Q) hy).2 hfe
    simp only [Set.mem_ofPred_eq] at hmax
    rw [lotS_eq_tS h hx, lotS_eq_tS h hy, tS_eq_surplus, tS_eq_surplus]
    exact hmax
  · rw [lotS_of_not h, lotS_of_not h]

/-- Nosal and Rocheteau (2011), p. 108 (T5.7): `S(ε, φ)` is concave in `φ ≥ 0` (Ch 4,
`tS_concaveOn`). -/
theorem lotS_concaveOn (ε : ℝ) : ConcaveOn ℝ (Set.Ici 0) (lotS P ε) := by
  by_cases h : HasRoot P ε
  · exact (tS_concaveOn (P := epsPrefs P ε h)).congr fun φ hφ => (lotS_eq_tS h hφ).symm
  · exact (concaveOn_const (c := (0 : ℝ)) (convex_Ici 0)).congr fun φ _ => (lotS_of_not h).symm

/-- Nosal and Rocheteau (2011), p. 108: `ε ↦ S(ε, φ)` is measurable (it is monotone). -/
theorem lotS_measurable (hA : AllRoots P) {φ : ℝ} (hφ : 0 ≤ φ) :
    Measurable fun ε => lotS P ε φ :=
  (lotS_mono_eps hA hφ).measurable

/-- Nosal and Rocheteau (2011), eq. (5.12), p. 108: `S(·, φ)` is integrable
(`0 ≤ S(ε, φ) ≤ ε u∘c⁻¹(φ)`). -/
theorem integrable_lotS (F : ShockDist μ) (hA : AllRoots P) {φ : ℝ} (hφ : 0 ≤ φ) :
    Integrable (fun ε => lotS P ε φ) μ := by
  refine Integrable.mono' (F.integrable.abs.mul_const (ucinv P φ))
    (lotS_measurable hA hφ).aestronglyMeasurable ?_
  filter_upwards [F.nonneg] with ε hε
  rw [Real.norm_eq_abs, abs_of_nonneg (lotS_nonneg ε hφ), abs_of_nonneg hε]
  exact lotS_le hε

/-- Nosal and Rocheteau (2011), p. 108 (Figure 5.4): `L(0) = 0`. -/
theorem L_zero : L P μ 0 = 0 := by simp [L, lotS_zero]

/-- Nosal and Rocheteau (2011), p. 108: `L(φ) ≥ 0`. -/
theorem L_nonneg {φ : ℝ} (hφ : 0 ≤ φ) : 0 ≤ L P μ φ :=
  integral_nonneg fun ε => lotS_nonneg ε hφ

/-- Nosal and Rocheteau (2011), p. 108: `L(φ) ≤ ε^e u∘c⁻¹(φ)`. -/
theorem L_le (F : ShockDist μ) (hA : AllRoots P) {φ : ℝ} (hφ : 0 ≤ φ) :
    L P μ φ ≤ (∫ ε, ε ∂μ) * ucinv P φ := by
  rw [← integral_mul_const]
  refine integral_mono_ae (integrable_lotS F hA hφ) (F.integrable.mul_const _) ?_
  filter_upwards [F.nonneg] with ε hε
  exact lotS_le hε

/-- Nosal and Rocheteau (2011), p. 108: `L(φ) ≥ ε^e u∘c⁻¹(φ) − φ` (offer `(c⁻¹(φ), 1)` in every
match). -/
theorem L_ge (F : ShockDist μ) (hA : AllRoots P) {φ : ℝ} (hφ : 0 ≤ φ) :
    (∫ ε, ε ∂μ) * ucinv P φ - φ ≤ L P μ φ := by
  have := F.isProb
  have hi : Integrable (fun ε => ε * ucinv P φ - φ) μ :=
    (F.integrable.mul_const _).sub (integrable_const φ)
  have h := integral_mono hi (integrable_lotS F hA hφ) fun ε => lotS_ge hA ε hφ
  rwa [integral_sub (F.integrable.mul_const _) (integrable_const φ), integral_mul_const,
    integral_const, probReal_univ, one_smul] at h

/-- Nosal and Rocheteau (2011), p. 108 (T5.7): the right side of (5.13) is nondecreasing in
`φ`. -/
theorem L_monotoneOn (F : ShockDist μ) (hA : AllRoots P) : MonotoneOn (L P μ) (Set.Ici 0) :=
  fun _ hx _ hy hxy => integral_mono (integrable_lotS F hA hx) (integrable_lotS F hA hy)
    fun ε => lotS_monotoneOn ε hx hy hxy

/-- Nosal and Rocheteau (2011), p. 108 (T5.7): the right side of (5.13) is concave in `φ`. -/
theorem L_concaveOn (F : ShockDist μ) (hA : AllRoots P) : ConcaveOn ℝ (Set.Ici 0) (L P μ) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hm : a • x + b • y ∈ Set.Ici (0 : ℝ) := convex_Ici 0 hx hy ha hb hab
  simp only [smul_eq_mul, L]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_lotS F hA hx).const_mul a) ((integrable_lotS F hA hy).const_mul b)]
  refine integral_mono (((integrable_lotS F hA hx).const_mul a).add
    ((integrable_lotS F hA hy).const_mul b)) (integrable_lotS F hA hm) fun ε => ?_
  have := (lotS_concaveOn (P := P) ε).2 hx hy ha hb hab
  simpa only [smul_eq_mul] using this

/-- Nosal and Rocheteau (2011), p. 108: `L` is continuous on `(0, ∞)` (it is concave). -/
theorem L_continuousOn_Ioi (F : ShockDist μ) (hA : AllRoots P) :
    ContinuousOn (L P μ) (Set.Ioi 0) := by
  have h := (L_concaveOn F hA).continuousOn_interior
  rwa [interior_Ici] at h

/-- Nosal and Rocheteau (2011), p. 108 (Figure 5.4): `L` is continuous on `[0, ∞)`. -/
theorem L_continuousOn (F : ShockDist μ) (hA : AllRoots P) :
    ContinuousOn (L P μ) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x)
  rcases hx.lt_or_eq with hx | hx
  · exact ((L_continuousOn_Ioi F hA).continuousAt (Ioi_mem_nhds hx)).continuousWithinAt
  · subst hx
    have hg : ContinuousWithinAt (ucinv P) (Set.Ici 0) 0 :=
      P.u_continuousOn.comp P.cinv_continuousOn (fun y _ => Set.mem_Ici.mpr (P.cinv_nonneg y))
        0 (Set.mem_Ici.mpr le_rfl)
    have hup : Tendsto (fun φ => (∫ ε, ε ∂μ) * ucinv P φ) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
      have := hg.tendsto.const_mul (∫ ε, ε ∂μ)
      rwa [ucinv_zero, mul_zero] at this
    change Tendsto (L P μ) (𝓝[Set.Ici 0] 0) (𝓝 (L P μ 0))
    rw [L_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 ≤ φ) using L_nonneg hφ
    · filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 ≤ φ) using L_le F hA hφ

/-- Nosal and Rocheteau (2011), p. 108 (Figure 5.4): `L(φ)/φ → ∞` as `φ → 0⁺` (the right side
of (5.13) has infinite slope at `0`). -/
theorem tendsto_L_div (F : ShockDist μ) (hA : AllRoots P) :
    Tendsto (fun φ => L P μ φ / φ) (𝓝[>] 0) atTop := by
  have h := tendsto_atTop_add_const_right _ (-1)
    (P.tendsto_u_cinv_div.const_mul_atTop F.mean_pos)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [self_mem_nhdsWithin] with φ (hφ : 0 < φ)
  have hge := L_ge F hA hφ.le
  have key : (∫ ε, ε ∂μ) * (P.u (P.cinv φ) / φ) + -1 =
      ((∫ ε, ε ∂μ) * ucinv P φ - φ) / φ := by
    rw [ucinv]; field_simp; ring
  rw [key]
  exact div_le_div_of_nonneg_right hge hφ.le

/-- Nosal and Rocheteau (2011), p. 108: under `AllRoots`, `K u∘c⁻¹(φ) < φ` for some `φ > 0`
(`u∘c⁻¹(φ)/φ → 0`). -/
theorem exists_gt_mul_ucinv (hA : AllRoots P) {K : ℝ} (hK : 0 < K) :
    ∃ φ, 0 < φ ∧ K * ucinv P φ < φ := by
  have hroot := hA K hK
  have hpos := (P.qhat_spec hroot).1
  set q := P.qhat K + 1
  have hq : 0 < q := by positivity
  have hlt : ¬ P.c q ≤ K * P.u q := by
    rw [P.c_le_mul_u_iff_le_qhat hq hroot]; linarith
  refine ⟨P.c q, P.c_pos hq, ?_⟩
  rw [ucinv, P.cinv_c hq.le]
  exact not_le.mp hlt

end Surplus

open NosalRocheteau.PropertiesOfMoney.Lotteries.Surplus

/-! ### The value of money with lotteries: (5.11)–(5.14) -/

namespace Equilibrium

variable (P : DMPrefs) (μ : Measure ℝ)

/-- Nosal and Rocheteau (2011), eq. (5.11), p. 107: `rφ = σ ∫_0^∞ [ε u(q_ε) − ς_ε φ] dF(ε)`. -/
def Eq511 (r σ φ : ℝ) : Prop :=
  r * φ = σ * ∫ ε, (ε * P.u (lotQ P ε φ) - lotProb P ε φ * φ) ∂μ

/-- Nosal and Rocheteau (2011), eq. (5.12), p. 108: `rφ = σ ∫_0^∞ [ε u(q_ε) − c(q_ε)] dF(ε)`. -/
def Eq512 (r σ φ : ℝ) : Prop := r * φ = σ * L P μ φ

/-- Nosal and Rocheteau (2011), eq. (5.13), p. 108: the shocks at which the efficient quantity
is traded, `{ε : c(q*_ε) ≤ φ}` (the book's `ε ≤ ε̃`). -/
def satSet (φ : ℝ) : Set ℝ := {ε | P.c (qstarEps P ε) ≤ φ}

variable {P μ}

/-- Nosal and Rocheteau (2011), eqs. (5.11)–(5.12), p. 108: by the seller's participation
constraint `ς_ε φ = c(q_ε)`, (5.11) and (5.12) are the same equation. -/
theorem eq511_iff_eq512 {r σ φ : ℝ} (hφ : 0 < φ) : Eq511 P μ r σ φ ↔ Eq512 P μ r σ φ := by
  have h : (fun ε => ε * P.u (lotQ P ε φ) - lotProb P ε φ * φ) = fun ε => lotS P ε φ := by
    funext ε; rw [lotProb, div_mul_cancel₀ _ hφ.ne', lotS]
  rw [Eq511, Eq512, h, L]

/-- Nosal and Rocheteau (2011), eq. (5.13), p. 108: pointwise, `S(ε, φ)` is the efficient
surplus when `c(q*_ε) ≤ φ` and `ε u∘c⁻¹(φ) − φ` otherwise. -/
theorem lotS_eq_ite (ε : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    lotS P ε φ = if P.c (qstarEps P ε) ≤ φ then ε * P.u (qstarEps P ε) - P.c (qstarEps P ε)
      else ε * ucinv P φ - φ := by
  have h0 := qstarEps_nonneg (P := P) ε
  split_ifs with h
  · have hq : qstarEps P ε ≤ P.cinv φ := by
      rw [← P.cinv_c h0]
      exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg h0))
        (Set.mem_Ici.mpr hφ) h
    rw [lotS, lotQ, min_eq_left hq]
  · have hq : P.cinv φ < qstarEps P ε := (P.cinv_lt_iff hφ h0).mpr (not_le.mp h)
    rw [lotS, lotQ, min_eq_right hq.le, P.c_cinv hφ, ucinv]

/-- Nosal and Rocheteau (2011), p. 108 (Figure 5.3): under `AllRoots`, `q*_ε` is nondecreasing
on all of `ℝ`. -/
theorem qstarEps_monotone (hA : AllRoots P) : Monotone (qstarEps P) := by
  intro ε₁ ε₂ hle
  by_cases h₁ : HasRoot P ε₁
  · exact qstarEps_mono h₁ (hasRoot_of_allRoots hA (h₁.1.trans_le hle)) hle
  · rw [qstarEps_of_not h₁]; exact qstarEps_nonneg ε₂

/-- Nosal and Rocheteau (2011), p. 108: under `AllRoots`, `c(q*_ε)` is nondecreasing in `ε`. -/
theorem c_qstarEps_monotone (hA : AllRoots P) : Monotone fun ε => P.c (qstarEps P ε) :=
  fun _ _ hle => P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (qstarEps_nonneg _))
    (Set.mem_Ici.mpr (qstarEps_nonneg _)) (qstarEps_monotone hA hle)

/-- Nosal and Rocheteau (2011), p. 108: the efficient-trade shocks form a lower set, the book's
`[0, ε̃]`. -/
theorem isLowerSet_satiated (hA : AllRoots P) (φ : ℝ) : IsLowerSet (satSet P φ) :=
  fun _ _ hle h => (c_qstarEps_monotone hA hle).trans h

/-- Nosal and Rocheteau (2011), p. 108: the efficient-trade set is measurable. -/
theorem measurableSet_satSet (hA : AllRoots P) (φ : ℝ) : MeasurableSet (satSet P φ) :=
  measurableSet_le (c_qstarEps_monotone hA).measurable measurable_const

/-- Nosal and Rocheteau (2011), eq. (5.13), p. 108: the right side of (5.12) splits into the
efficient surplus on `{ε : c(q*_ε) ≤ φ}` and `ε u∘c⁻¹(φ) − φ` on its complement. -/
theorem L_eq_split (F : ShockDist μ) (hA : AllRoots P) {φ : ℝ} (hφ : 0 ≤ φ) :
    L P μ φ = (∫ ε in satSet P φ, (ε * P.u (qstarEps P ε) - P.c (qstarEps P ε)) ∂μ) +
      ∫ ε in (satSet P φ)ᶜ, (ε * ucinv P φ - φ) ∂μ := by
  rw [L, ← integral_add_compl (measurableSet_satSet hA φ) (integrable_lotS F hA hφ)]
  congr 1
  · refine setIntegral_congr_fun (measurableSet_satSet hA φ) fun ε hε => ?_
    have hε' : P.c (qstarEps P ε) ≤ φ := hε
    simp only [lotS_eq_ite ε hφ, hε', ↓reduceIte]
  · refine setIntegral_congr_fun (measurableSet_satSet hA φ).compl fun ε hε => ?_
    have hε' : ¬ P.c (qstarEps P ε) ≤ φ := hε
    simp only [lotS_eq_ite ε hφ, hε', ↓reduceIte]

/-- Nosal and Rocheteau (2011), p. 108 (T5.7): "(5.13) determines a unique `φ > 0`": the left
side is linear, the right side nondecreasing, concave, with infinite slope at `0` and slope
below `r/σ` for large `φ`. -/
theorem existsUnique_eq512 (F : ShockDist μ) (hA : AllRoots P) {r σ : ℝ} (hr : 0 < r)
    (hσ : 0 < σ) : ∃! φ, 0 < φ ∧ Eq512 P μ r σ φ := by
  set H : ℝ → ℝ := fun φ => σ * L P μ φ - r * φ with hH
  have hm := F.mean_pos
  have hsmall : ∀ᶠ φ in 𝓝[>] 0, 0 < H φ := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_L_div F hA).eventually_gt_atTop (r / σ)]
      with φ (hφ : 0 < φ) h
    rw [div_lt_div_iff₀ hσ hφ] at h
    simp only [hH]
    linarith
  obtain ⟨φ₁, hφ₁, hlt⟩ := exists_gt_mul_ucinv hA (K := σ * (∫ ε, ε ∂μ) / r) (by positivity)
  have hH₁ : H φ₁ < 0 := by
    have hle := L_le F hA hφ₁.le
    have h2 : σ * ((∫ ε, ε ∂μ) * ucinv P φ₁) < r * φ₁ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hr] at hlt
      linarith
    simp only [hH]
    nlinarith
  have hroot_exists : ∃ φ, 0 < φ ∧ H φ = 0 := by
    obtain ⟨φs, ⟨hs0, hs1⟩, hHs⟩ :=
      ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hφ₁)).and hsmall).exists
    have hcont : ContinuousOn H (Set.Icc φs φ₁) :=
      ((continuousOn_const.mul ((L_continuousOn_Ioi F hA).mono fun x hx =>
        Set.mem_Ioi.mpr (hs0.trans_le hx.1))).sub (continuousOn_const.mul continuousOn_id))
    obtain ⟨φ, hφ, hφ0⟩ := intermediate_value_Icc' hs1.le hcont ⟨hH₁.le, hHs.le⟩
    exact ⟨φ, hs0.trans_le hφ.1, hφ0⟩
  have hiff : ∀ φ, Eq512 P μ r σ φ ↔ H φ = 0 := fun φ => by
    simp only [Eq512, hH]; constructor <;> intro h <;> linarith
  simp_rw [hiff]
  obtain ⟨φ, hφ, hφ0⟩ := hroot_exists
  refine ⟨φ, ⟨hφ, hφ0⟩, ?_⟩
  -- uniqueness by concavity of `H` and `H > 0` near `0`
  have huniq : ∀ a b, 0 < a → a < b → H a = 0 → H b = 0 → False := by
    intro a b ha hab hHa hHb
    obtain ⟨s, ⟨hs0, hs1⟩, hHs⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ha)).and hsmall).exists
    set t := (b - a) / (b - s)
    have hbs : 0 < b - s := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hbs
    have ht1 : 0 < 1 - t := by
      have : t < 1 := (div_lt_one hbs).mpr (by linarith)
      linarith
    have hpt : t * s + (1 - t) * b = a := by
      simp only [t]; field_simp; ring
    have hconc := (L_concaveOn F hA).2 (Set.mem_Ici.mpr hs0.le)
      (Set.mem_Ici.mpr (ha.trans hab).le) ht0.le ht1.le (by ring)
    simp only [smul_eq_mul, hpt] at hconc
    simp only [hH] at hHa hHb hHs
    have : t * (σ * L P μ s - r * s) ≤ 0 := by nlinarith
    nlinarith [mul_pos ht0 hHs]
  intro ψ ⟨hψ, hψ0⟩
  rcases lt_trichotomy ψ φ with h | h | h
  · exact (huniq ψ φ hψ h hψ0 hφ0).elim
  · exact h
  · exact (huniq φ ψ hφ h hφ0 hψ0).elim

/-- Nosal and Rocheteau (2011), p. 108 (correction): the right side of (5.13) is not strictly
increasing: with `ε ≡ 1`, `u = 2√q`, `c = q`, `L(1) = L(2) = 1` (Figure 5.4 is flat beyond
`c(q*) = 1`). -/
theorem L_not_strictMono :
    L Examples.sqrtLinear (Measure.dirac (1 : ℝ)) 1 = 1 ∧
      L Examples.sqrtLinear (Measure.dirac (1 : ℝ)) 2 = 1 ∧
      ¬ StrictMonoOn (L Examples.sqrtLinear (Measure.dirac (1 : ℝ))) (Set.Ioi 0) := by
  have hq : qstarEps Examples.sqrtLinear 1 = 1 := by
    rw [Instances.sqrtLinear_qstarEps one_pos]; norm_num
  have hval : ∀ φ : ℝ, 1 ≤ φ → L Examples.sqrtLinear (Measure.dirac (1 : ℝ)) φ = 1 := by
    intro φ hφ
    rw [L, integral_dirac, lotS_eq_ite 1 (by linarith), hq]
    have hc : Examples.sqrtLinear.c 1 = 1 := rfl
    simp only [hc, hφ, ↓reduceIte]
    change 1 * (2 * Real.sqrt 1) - 1 = 1
    rw [Real.sqrt_one]; norm_num
  refine ⟨hval 1 le_rfl, hval 2 (by norm_num), fun hmono => ?_⟩
  have := hmono (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr two_pos) one_lt_two
  rw [hval 1 le_rfl, hval 2 (by norm_num)] at this
  exact lt_irrefl _ this

/-- Nosal and Rocheteau (2011), p. 109: `HasRoot P 1` (the crossing `q̄`). -/
theorem hasRoot_one : HasRoot P 1 := ⟨one_pos, P.qbar, P.qbar_pos, by rw [one_mul, P.c_qbar]⟩

/-- Nosal and Rocheteau (2011), p. 109: `q*_1 = q*`. -/
theorem qstarEps_one : qstarEps P 1 = P.qstar :=
  (eq_qstarEps hasRoot_one P.qstar_pos.le fun q hq => by
    have := P.qstar_isMaxOn hq
    change P.surplus q ≤ P.surplus P.qstar at this
    change 1 * P.u q - P.c q ≤ 1 * P.u P.qstar - P.c P.qstar
    simp only [one_mul]
    exact this).symm

/-- Nosal and Rocheteau (2011), eq. (5.14), p. 109: with `ε ≡ 1`, (5.13) reads
`rφ = σ[u(q*) − c(q*)]` if `φ ≥ c(q*)` and `rφ = σ[u∘c⁻¹(φ) − φ]` otherwise. -/
theorem eq514_iff {r σ φ : ℝ} (hφ : 0 ≤ φ) :
    Eq512 P (Measure.dirac (1 : ℝ)) r σ φ ↔
      r * φ = σ * (if P.c P.qstar ≤ φ then P.u P.qstar - P.c P.qstar else ucinv P φ - φ) := by
  rw [Eq512, L, integral_dirac, lotS_eq_ite 1 hφ, qstarEps_one]
  simp only [one_mul]

/-- Nosal and Rocheteau (2011), p. 109 (T5.7): with `ε ≡ 1` and lotteries, at the solution of
(5.14) `q = q*` iff `c(q*) ≤ σ/(r+σ) u(q*)` (the condition of Ch 3 (3.29)). -/
theorem lotQ_eq_qstar_iff {r σ φ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hφ : 0 < φ)
    (h : Eq512 P (Measure.dirac (1 : ℝ)) r σ φ) :
    lotQ P 1 φ = P.qstar ↔ P.c P.qstar ≤ σ / (r + σ) * P.u P.qstar := by
  rw [eq514_iff hφ.le] at h
  have hq0 := P.qstar_pos
  have hle_iff : P.qstar ≤ P.cinv φ ↔ P.c P.qstar ≤ φ := by
    rw [← not_lt, ← not_lt, P.cinv_lt_iff hφ.le hq0.le]
  have hlot : lotQ P 1 φ = P.qstar ↔ P.c P.qstar ≤ φ := by
    rw [lotQ, qstarEps_one, ← hle_iff]
    exact ⟨fun e => e ▸ min_le_right _ _, fun hle => min_eq_left hle⟩
  rw [hlot, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  constructor
  · intro hc
    simp only [hc, ↓reduceIte] at h
    nlinarith
  · intro hc
    by_contra hlt
    simp only [hlt, ↓reduceIte] at h
    have h57 : Reservation.Degenerate.Eq57 P r σ φ :=
      (Reservation.Degenerate.eq56_iff_eq57 hr.le hσ).mp h
    rw [Reservation.Degenerate.eq57_iff hr hσ hφ, Reservation.Degenerate.phi57] at h57
    have hroot := P.exists_root_of_le_one (Env.sigma_div_pos hr.le hσ)
      (Env.sigma_div_lt_one hr hσ).le
    have hk : P.c P.qstar ≤ σ / (r + σ) * P.u P.qstar := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; exact hc
    have hqq := (P.qstar_le_qhat_iff hroot).mpr hk
    have := P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq0.le)
      (Set.mem_Ici.mpr (P.qhat_spec hroot).1.le) hqq
    rw [← h57] at this
    exact hlt this

end Equilibrium

end NosalRocheteau.PropertiesOfMoney.Lotteries
