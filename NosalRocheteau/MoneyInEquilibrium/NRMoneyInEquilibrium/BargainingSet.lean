/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.TakeItOrLeaveIt

/-!
# The bargaining set with a liquidity constraint

Nosal and Rocheteau (2011), Chapter 4, Section 4.2.1 "Bargaining Set", pp. 77–79, eq. (4.25)
and Fig. 4.8.

A buyer holding money meets a seller holding none. An agreement is `(q, d)` with `q ≥ 0` and
`d ∈ [0, τ]`; with linear CM values the payoffs are `u^b = u(q) − φ d + u^b_0` and
`u^s = φ d − c(q) + u^s_0`. The bargaining set `S(τ)` (`bargainingSet`) collects these payoff
pairs.

**Pareto frontier (4.25).** For a required seller surplus `s = u^s − u^s_0 ≥ 0` and the real
spending limit `t = φ τ`, the Pareto program `max u(q) − φ d` subject to `φ d − c(q) ≥ s`,
`0 ≤ d ≤ τ`, `q ≥ 0` has value `frontierB t s`:
* if `t ≥ c(q*) + s`: the unique solution is `q = q*`, `φ d = c(q*) + s`, value
  `u(q*) − c(q*) − s` (`pareto_sat`);
* if `s ≤ t < c(q*) + s`: the unique solution is `q = c⁻¹(t − s)`, `d = τ`, value
  `u(c⁻¹(t − s)) − t` (`pareto_unsat`).
Both cases are `frontierB t s = S_TIOLI(t − s) − s` (`frontierB_eq_tS`), where `S_TIOLI` is the
take-it-or-leave-it surplus `TakeItOrLeaveIt.tS`. The book writes the frontier as `u^s` in terms
of `u^b`: on the second branch `u^s − u^s_0 = t − c(q)` with `u(q) = u^b − u^b_0 + t`, i.e.
`t − c(u⁻¹(u^b − u^b_0 + t))` (`frontier_eq_425`).

**Shape.** The frontier is linear (slope `−1`) where `q = q*` (`frontierB_of_sat`), strictly
concave where `q < q*` (`frontierB_strictConcaveOn`), concave and strictly decreasing overall
(`frontierB_concaveOn`, `frontierB_strictAntiOn`). The book states the curvature as
`d²u^s/(du^b)² = 0` resp. `< 0`; we state it for the buyer's frontier value as a function of the
seller's surplus (the graph of a strictly decreasing function is the same curve; concavity of a
strictly decreasing function and of its inverse are equivalent). With a spending limit
`φ τ < c(q*)`, every individually rational point of `S(τ)` has a match surplus below
`Δ* = u(q*) − c(q*)` (`surplus_lt_of_lt`).

**Monotonicity.** `S(τ₁) ⊆ S(τ₂)` for `τ₁ ≤ τ₂`, strictly for `τ₁ < τ₂` (`bargainingSet_mono`,
`bargainingSet_ssubset`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.BargainingSet

open NosalRocheteau.Environment.Prefs NosalRocheteau.MoneyInEquilibrium.Protocol
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), Ch 4, Section 4.2.1, p. 77: the bargaining set `S(τ)` of payoff
pairs `(u(q) − φ d + u^b_0, φ d − c(q) + u^s_0)` with `q ≥ 0` and `d ∈ [0, τ]`. -/
def bargainingSet (φ τ ub0 us0 : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ q d, 0 ≤ q ∧ 0 ≤ d ∧ d ≤ τ ∧ p = (P.u q - φ * d + ub0, φ * d - P.c q + us0)}

/-- Nosal and Rocheteau (2011), Ch 4, Section 4.2.1, p. 77: the constraints of the Pareto
program: `q ≥ 0`, `d ∈ [0, τ]` and seller surplus `φ d − c(q) ≥ s`. -/
def ParetoFeasible (φ τ s q d : ℝ) : Prop := 0 ≤ q ∧ 0 ≤ d ∧ d ≤ τ ∧ s ≤ φ * d - P.c q

open Classical in
/-- Nosal and Rocheteau (2011), Ch 4, (4.25), p. 78: the buyer's surplus on the Pareto frontier
for real spending limit `t = φ τ` and seller surplus `s`. -/
noncomputable def frontierB (t s : ℝ) : ℝ :=
  if P.c P.qstar + s ≤ t then P.surplus P.qstar - s else P.u (P.cinv (t - s)) - t

variable {P}

/-- Nosal and Rocheteau (2011), Ch 4, (4.25), p. 78: on the satiated region `t ≥ c(q*) + s` the
frontier is linear, `u^b − u^b_0 = u(q*) − c(q*) − s`. -/
theorem frontierB_of_sat {t s : ℝ} (h : P.c P.qstar + s ≤ t) :
    frontierB P t s = P.surplus P.qstar - s := by
  simp only [frontierB, h, ↓reduceIte]

/-- Nosal and Rocheteau (2011), Ch 4, (4.25), p. 78: off the satiated region the frontier is
`u(c⁻¹(t − s)) − t`. -/
theorem frontierB_of_unsat {t s : ℝ} (h : t < P.c P.qstar + s) :
    frontierB P t s = P.u (P.cinv (t - s)) - t := by
  simp only [frontierB, not_le.mpr h, ↓reduceIte]

/-- Nosal and Rocheteau (2011), Ch 4, (4.25), p. 78, and (4.12), p. 66: for `s ≤ t` the frontier
is the take-it-or-leave-it surplus of the spendable balance `t − s`, net of `s`. -/
theorem frontierB_eq_tS {t s : ℝ} (hs : s ≤ t) : frontierB P t s = tS P (t - s) - s := by
  by_cases h : P.c P.qstar + s ≤ t
  · rw [frontierB_of_sat h, tS_of_le (by linarith)]
  · rw [frontierB_of_unsat (not_le.mp h), tS_eq_g (by linarith) (by linarith), g]
    ring

/-- Nosal and Rocheteau (2011), Ch 4, Section 4.2.1, p. 77: a feasible agreement gives the
buyer at most the frontier value. -/
theorem pareto_le {φ τ s q d : ℝ} (hf : ParetoFeasible P φ τ s q d) (hφ : 0 < φ) :
    P.u q - φ * d ≤ frontierB P (φ * τ) s := by
  obtain ⟨hq, hd, hdτ, hs⟩ := hf
  have hx : φ * d ≤ φ * τ := mul_le_mul_of_nonneg_left hdτ hφ.le
  have hcq := P.c_nonneg hq
  have hy0 : 0 ≤ φ * d - s := by linarith
  have hcy : P.c q ≤ φ * d - s := by linarith
  have hqle : q ≤ P.cinv (φ * d - s) := by
    rw [← P.cinv_c hq]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hcq) (Set.mem_Ici.mpr hy0) hcy
  have hu : P.u q ≤ P.u (P.cinv (φ * d - s)) :=
    P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr (P.cinv_nonneg _)) hqle
  rw [frontierB_eq_tS (by linarith)]
  have hT : tS P (φ * d - s) ≤ tS P (φ * τ - s) := by
    rw [tS_demandShape.eq_min (φ * d - s), tS_demandShape.eq_min (φ * τ - s)]
    exact tS_strictMonoOn.monotoneOn ⟨le_min hy0 (zbar_pos P).le, min_le_right _ _⟩
      ⟨le_min (by linarith) (zbar_pos P).le, min_le_right _ _⟩ (min_le_min (by linarith) le_rfl)
  have hg : P.u (P.cinv (φ * d - s)) - (φ * d - s) ≤ tS P (φ * d - s) := by
    rcases le_or_gt (φ * d - s) (P.c P.qstar) with h | h
    · rw [tS_eq_g hy0 h, g]
    · rw [tS_of_le h.le]
      exact g_le hy0
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, Section 4.2.1, p. 77 (first case): if
`φ τ ≥ c(q*) + s` the Pareto program is solved by `q = q*`, `φ d = c(q*) + s`, with buyer
surplus `u(q*) − c(q*) − s`, and this solution is unique. -/
theorem pareto_sat {φ τ s : ℝ} (hφ : 0 < φ) (hs : 0 ≤ s) (h : P.c P.qstar + s ≤ φ * τ) :
    ParetoFeasible P φ τ s P.qstar ((P.c P.qstar + s) / φ) ∧
      P.u P.qstar - φ * ((P.c P.qstar + s) / φ) = frontierB P (φ * τ) s ∧
      ∀ q d, ParetoFeasible P φ τ s q d →
        (P.u q - φ * d = frontierB P (φ * τ) s ↔ q = P.qstar ∧ φ * d = P.c P.qstar + s) := by
  have hc := zbar_pos P
  have hmul : φ * ((P.c P.qstar + s) / φ) = P.c P.qstar + s := by field_simp
  refine ⟨⟨P.qstar_pos.le, by positivity, ?_, by rw [hmul]; linarith⟩, ?_, ?_⟩
  · rw [div_le_iff₀ hφ]
    linarith
  · rw [hmul, frontierB_of_sat h, DMPrefs.surplus]
    ring
  · intro q d hf
    rw [frontierB_of_sat h]
    obtain ⟨hq, _, _, hsd⟩ := hf
    constructor
    · intro he
      have hqq : q = P.qstar := by
        by_contra hne
        have := P.surplus_lt_qstar hq hne
        unfold DMPrefs.surplus at this he
        linarith
      subst hqq
      refine ⟨rfl, ?_⟩
      unfold DMPrefs.surplus at he
      linarith
    · rintro ⟨rfl, hd⟩
      rw [hd, DMPrefs.surplus]
      ring

/-- Nosal and Rocheteau (2011), Ch 4, Section 4.2.1, p. 77 (second case): if
`s ≤ φ τ < c(q*) + s` the Pareto program is solved by `q = c⁻¹(φ τ − s)`, `d = τ` (the buyer
spends all he may), with buyer surplus `u(c⁻¹(φ τ − s)) − φ τ`, and this solution is unique. -/
theorem pareto_unsat {φ τ s : ℝ} (hφ : 0 < φ) (hs : 0 ≤ s) (hst : s ≤ φ * τ)
    (h : φ * τ < P.c P.qstar + s) :
    ParetoFeasible P φ τ s (P.cinv (φ * τ - s)) τ ∧
      P.u (P.cinv (φ * τ - s)) - φ * τ = frontierB P (φ * τ) s ∧
      ∀ q d, ParetoFeasible P φ τ s q d →
        (P.u q - φ * d = frontierB P (φ * τ) s ↔ q = P.cinv (φ * τ - s) ∧ d = τ) := by
  have hτ : 0 ≤ τ := by
    by_contra hneg
    have : φ * τ < 0 := mul_neg_of_pos_of_neg hφ (not_le.mp hneg)
    linarith
  have hy0 : 0 ≤ φ * τ - s := by linarith
  refine ⟨⟨P.cinv_nonneg _, hτ, le_rfl, by rw [P.c_cinv hy0]; linarith⟩,
    (frontierB_of_unsat h).symm, fun q d hf => ⟨fun he => ?_, ?_⟩⟩
  · obtain ⟨hq, hd, hdτ, hsd⟩ := hf
    rw [frontierB_of_unsat h] at he
    have hx : φ * d ≤ φ * τ := mul_le_mul_of_nonneg_left hdτ hφ.le
    have hcq := P.c_nonneg hq
    have hz0 : 0 ≤ φ * d - s := by linarith
    have hqle : q ≤ P.cinv (φ * d - s) := by
      rw [← P.cinv_c hq]
      exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hcq) (Set.mem_Ici.mpr hz0)
        (by linarith)
    have hu : P.u q ≤ P.u (P.cinv (φ * d - s)) :=
      P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr (P.cinv_nonneg _)) hqle
    -- `g` is strictly increasing on `[0, c(q*)]`
    have hdeq : φ * d = φ * τ := by
      by_contra hne
      have hlt : φ * d - s < φ * τ - s := by
        have := lt_of_le_of_ne hx hne
        linarith
      have hgm := tS_strictMonoOn (P := P) ⟨hz0, by linarith⟩ ⟨hy0, by linarith⟩ hlt
      rw [tS_eq_g hz0 (by linarith), tS_eq_g hy0 (by linarith), g, g] at hgm
      linarith
    have hd' : d = τ := by
      have := mul_left_cancel₀ hφ.ne' hdeq
      exact this
    subst hd'
    refine ⟨?_, rfl⟩
    have hqq : P.u q = P.u (P.cinv (φ * d - s)) := by linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := P.u_strictMonoOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr (P.cinv_nonneg _)) hlt
      linarith
    · linarith [hqle]
  · rintro ⟨rfl, rfl⟩
    exact (frontierB_of_unsat h).symm

/-- Nosal and Rocheteau (2011), Ch 4, Section 4.2.1, p. 77: no agreement gives the seller a
surplus above the real spending limit, so the frontier is defined for `0 ≤ s ≤ φ τ`. -/
theorem not_paretoFeasible {φ τ s q d : ℝ} (hφ : 0 < φ) (hs : φ * τ < s) :
    ¬ ParetoFeasible P φ τ s q d := by
  rintro ⟨hq, _, hdτ, hsd⟩
  have hx : φ * d ≤ φ * τ := mul_le_mul_of_nonneg_left hdτ hφ.le
  have := P.c_nonneg hq
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.25), p. 78: for `0 ≤ s ≤ φ τ` the frontier value is the
maximum of the Pareto program. -/
theorem frontierB_isGreatest {φ τ s : ℝ} (hφ : 0 < φ) (hs : 0 ≤ s) (hst : s ≤ φ * τ) :
    IsGreatest {b | ∃ q d, ParetoFeasible P φ τ s q d ∧ b = P.u q - φ * d}
      (frontierB P (φ * τ) s) := by
  refine ⟨?_, fun b ⟨q, d, hf, hb⟩ => hb ▸ pareto_le hf hφ⟩
  by_cases h : P.c P.qstar + s ≤ φ * τ
  · obtain ⟨hf, he, _⟩ := pareto_sat hφ hs h
    exact ⟨_, _, hf, he.symm⟩
  · obtain ⟨hf, he, _⟩ := pareto_unsat hφ hs hst (not_le.mp h)
    exact ⟨_, _, hf, he.symm⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.25), p. 78, in the book's form `u^s` as a function of
`u^b`: with `b = u^b − u^b_0` the frontier value at seller surplus `s ≤ t`, either
`t ≥ c(q*) + s` and `s = u(q*) − c(q*) − b`, or `t < c(q*) + s` and `s = t − c(q)` where `q ≥ 0`
solves `u(q) = b + t` (`q = u⁻¹(b + t)`). -/
theorem frontier_eq_425 {t s : ℝ} (hst : s ≤ t) :
    (P.c P.qstar + s ≤ t ∧ s = P.surplus P.qstar - frontierB P t s) ∨
      (t < P.c P.qstar + s ∧ ∃ q, 0 ≤ q ∧ P.u q = frontierB P t s + t ∧ s = t - P.c q) := by
  by_cases h : P.c P.qstar + s ≤ t
  · left
    rw [frontierB_of_sat h]
    exact ⟨h, by ring⟩
  · right
    refine ⟨not_le.mp h, P.cinv (t - s), P.cinv_nonneg _, ?_, ?_⟩
    · rw [frontierB_of_unsat (not_le.mp h)]
      ring
    · rw [P.c_cinv (by linarith)]
      ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 78: on the satiated region the buyer and seller split
the maximal match surplus, `(u^b − u^b_0) + (u^s − u^s_0) = u(q*) − c(q*)`. -/
theorem frontierB_add_of_sat {t s : ℝ} (h : P.c P.qstar + s ≤ t) :
    frontierB P t s + s = P.surplus P.qstar := by
  rw [frontierB_of_sat h]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 78: where `q < q*` (`s ≥ t − c(q*)`) the frontier is
strictly concave. -/
theorem frontierB_strictConcaveOn (t : ℝ) :
    StrictConcaveOn ℝ (Set.Icc (t - P.c P.qstar) t) (frontierB P t) := by
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hm := (convex_Icc (t - P.c P.qstar) t) hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at hm ⊢
  rw [frontierB_eq_tS hx.2, frontierB_eq_tS hy.2, frontierB_eq_tS hm.2]
  have hx' : t - x ∈ Set.Icc 0 (P.c P.qstar) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : t - y ∈ Set.Icc 0 (P.c P.qstar) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hne : t - x ≠ t - y := fun h => hxy (by linarith)
  have hc := tS_strictConcaveOn.2 hx' hy' hne ha hb hab
  simp only [smul_eq_mul] at hc
  have he : a * (t - x) + b * (t - y) = t - (a * x + b * y) := by
    rw [← sub_eq_zero]
    have : a * (t - x) + b * (t - y) - (t - (a * x + b * y)) = (a + b - 1) * t := by ring
    rw [this, hab]
    ring
  rw [he] at hc
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 78, Fig. 4.8: the frontier is concave on all of
`s ≤ t` (the linear piece and the strictly concave piece join with slope `−1`). -/
theorem frontierB_concaveOn (t : ℝ) : ConcaveOn ℝ (Set.Iic t) (frontierB P t) := by
  refine ⟨convex_Iic t, fun x (hx : x ≤ t) y (hy : y ≤ t) a b ha hb hab => ?_⟩
  have hm : a * x + b * y ≤ t := by
    have := mul_le_mul_of_nonneg_left hx ha
    have := mul_le_mul_of_nonneg_left hy hb
    have : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
    linarith
  simp only [smul_eq_mul]
  rw [frontierB_eq_tS hx, frontierB_eq_tS hy, frontierB_eq_tS hm]
  have hc := (tS_concaveOn (P := P)).2 (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ t - x))
    (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ t - y)) ha hb hab
  simp only [smul_eq_mul] at hc
  have he : a * (t - x) + b * (t - y) = t - (a * x + b * y) := by
    rw [← sub_eq_zero]
    have : a * (t - x) + b * (t - y) - (t - (a * x + b * y)) = (a + b - 1) * t := by ring
    rw [this, hab]
    ring
  rw [he] at hc
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.8, p. 78: the frontier is strictly decreasing: a
larger seller surplus means a smaller buyer surplus. -/
theorem frontierB_strictAntiOn (t : ℝ) : StrictAntiOn (frontierB P t) (Set.Iic t) := by
  intro x (hx : x ≤ t) y (hy : y ≤ t) hxy
  rw [frontierB_eq_tS hx, frontierB_eq_tS hy]
  have hT : tS P (t - y) ≤ tS P (t - x) := by
    rw [tS_demandShape.eq_min (t - y), tS_demandShape.eq_min (t - x)]
    exact tS_strictMonoOn.monotoneOn ⟨le_min (by linarith) (zbar_pos P).le, min_le_right _ _⟩
      ⟨le_min (by linarith) (zbar_pos P).le, min_le_right _ _⟩ (min_le_min (by linarith) le_rfl)
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 79: the bargaining set expands with the spending limit,
`S(τ₁) ⊆ S(τ₂)` for `τ₁ ≤ τ₂`. -/
theorem bargainingSet_mono {φ τ₁ τ₂ ub0 us0 : ℝ} (h : τ₁ ≤ τ₂) :
    bargainingSet P φ τ₁ ub0 us0 ⊆ bargainingSet P φ τ₂ ub0 us0 := by
  rintro p ⟨q, d, hq, hd, hdτ, rfl⟩
  exact ⟨q, d, hq, hd, hdτ.trans h, rfl⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 79, Fig. 4.8: `S(τ₁) ⊂ S(τ₂)` strictly for
`0 ≤ τ₁ < τ₂` (`φ > 0`): spending `τ₂` with `q = 0` gives the seller more than any agreement
in `S(τ₁)`. -/
theorem bargainingSet_ssubset {φ τ₁ τ₂ ub0 us0 : ℝ} (hφ : 0 < φ) (h0 : 0 ≤ τ₁) (h : τ₁ < τ₂) :
    bargainingSet P φ τ₁ ub0 us0 ⊂ bargainingSet P φ τ₂ ub0 us0 := by
  refine (Set.ssubset_iff_of_subset (bargainingSet_mono h.le)).mpr
    ⟨(P.u 0 - φ * τ₂ + ub0, φ * τ₂ - P.c 0 + us0), ⟨0, τ₂, le_rfl, by linarith, le_rfl, rfl⟩, ?_⟩
  rintro ⟨q, d, hq, _, hdτ, he⟩
  have h2 := congrArg Prod.snd he
  simp only at h2
  have hx : φ * d ≤ φ * τ₁ := mul_le_mul_of_nonneg_left hdτ hφ.le
  have hlt : φ * τ₁ < φ * τ₂ := mul_lt_mul_of_pos_left h hφ
  have := P.c_nonneg hq
  rw [P.c_zero] at h2
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, pp. 78–79, Fig. 4.8 (`S(τ₁)`): if `φ τ < c(q*)`, every
individually rational point of `S(τ)` (seller surplus `≥ 0`) has match surplus strictly below
`Δ* = u(q*) − c(q*)`: all its allocations have `q < q*`. -/
theorem surplus_lt_of_lt {φ τ ub0 us0 : ℝ} (hφ : 0 < φ) (h : φ * τ < P.c P.qstar) {p : ℝ × ℝ}
    (hp : p ∈ bargainingSet P φ τ ub0 us0) (hir : us0 ≤ p.2) :
    (p.1 - ub0) + (p.2 - us0) < P.surplus P.qstar := by
  obtain ⟨q, d, hq, _, hdτ, rfl⟩ := hp
  simp only at hir ⊢
  have hx : φ * d ≤ φ * τ := mul_le_mul_of_nonneg_left hdτ hφ.le
  have hcq : P.c q < P.c P.qstar := by linarith
  have hne : q ≠ P.qstar := fun he => by rw [he] at hcq; exact lt_irrefl _ hcq
  have := P.surplus_lt_qstar hq hne
  unfold DMPrefs.surplus at this ⊢
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.25), p. 78: the frontier point `(u^b_0 + frontierB,
u^s_0 + s)` belongs to `S(τ)`, for `0 ≤ s ≤ φ τ`. -/
theorem frontier_mem {φ τ s ub0 us0 : ℝ} (hφ : 0 < φ) (hs : 0 ≤ s) (hst : s ≤ φ * τ) :
    ∃ q d, ParetoFeasible P φ τ s q d ∧ s = φ * d - P.c q ∧
      (ub0 + frontierB P (φ * τ) s, us0 + s) ∈ bargainingSet P φ τ ub0 us0 := by
  by_cases h : P.c P.qstar + s ≤ φ * τ
  · obtain ⟨hf, he, _⟩ := pareto_sat hφ hs h
    have hmul : φ * ((P.c P.qstar + s) / φ) = P.c P.qstar + s := by field_simp
    refine ⟨_, _, hf, by rw [hmul]; ring, _, _, hf.1, hf.2.1, hf.2.2.1, ?_⟩
    rw [← he, hmul]
    ext <;> simp only <;> ring
  · obtain ⟨hf, he, _⟩ := pareto_unsat hφ hs hst (not_le.mp h)
    have hc : P.c (P.cinv (φ * τ - s)) = φ * τ - s := P.c_cinv (by linarith)
    refine ⟨_, _, hf, by rw [hc]; ring, _, _, hf.1, hf.2.1, hf.2.2.1, ?_⟩
    rw [← he, hc]
    ext <;> simp only <;> ring

end NosalRocheteau.MoneyInEquilibrium.BargainingSet
