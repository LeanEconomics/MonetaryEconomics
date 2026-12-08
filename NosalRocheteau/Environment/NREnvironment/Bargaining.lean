/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NREnvironment.Prefs
import Mathlib.Analysis.MeanInequalities

/-!
# Bilateral bargaining with transferable utility

Nosal and Rocheteau (2011), Ch 1 pp. 17–18 (linear CM utility makes the bargaining problem one
with transferable utility), Ch 2 (2.6)–(2.8), p. 26, and its appendix (2.48)–(2.49), p. 45; the
buyer take-it-or-leave-it offer of Ch 2 (2.26)–(2.28) and Ch 3 (3.16)–(3.18) without a liquidity
constraint; the proportional (Kalai) solution used from Ch 4 on. A buyer and a seller bargain over
output `q ≥ 0` and a transfer `y` of general good; the participation constraints are
`u(q) − y ≥ 0` and `y − c(q) ≥ 0`.

Main results: for every `θ ∈ [0, 1]` the generalised Nash product `(u(q) − y)^θ (y − c(q))^(1−θ)`
has the unique maximiser `q = q*`, `y = (1 − θ) u(q*) + θ c(q*)` (Ch 2 p. 26). The book's appendix
derives this from logarithmic first-order conditions, which require `θ ∈ (0, 1)` and an interior
solution; the proof here is a surplus-splitting argument (weighted AM–GM) valid on all of
`[0, 1]`, including `θ = 0, 1` and the corners where the product vanishes. The buyer's
take-it-or-leave-it offer is `θ = 1`; the proportional solution gives the same allocation. The
liquidity-constrained versions belong to Chapter 4.
-/

namespace NosalRocheteau.Environment.Bargaining

open NosalRocheteau.Environment.Prefs

/-- Nosal and Rocheteau (2011), Ch 2 appendix p. 45: the constant `θ^θ (1 − θ)^(1−θ)` of the
maximised Nash product per unit of surplus. -/
noncomputable def nashConst (θ : ℝ) : ℝ := θ ^ θ * (1 - θ) ^ (1 - θ)

/-- Nosal and Rocheteau (2011), Ch 2 appendix p. 45: `θ^θ (1 − θ)^(1−θ) > 0` for `θ ∈ [0, 1]`. -/
theorem nashConst_pos {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : 0 < nashConst θ := by
  unfold nashConst
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · exact mul_pos (Real.rpow_pos_of_pos h0 _) (Real.rpow_pos_of_pos (by linarith) _)
    · subst h1; simp
  · subst h0; simp

/-- Nosal and Rocheteau (2011), Ch 2 p. 26 and appendix p. 45 (surplus splitting): for
`θ ∈ [0, 1]` and `0 ≤ s ≤ S`, `s^θ (S − s)^(1−θ) ≤ θ^θ (1 − θ)^(1−θ) S`, with equality iff
`s = θ S`. -/
theorem split_le_and_eq_iff {θ s S : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hs : 0 ≤ s) (hsS : s ≤ S) :
    s ^ θ * (S - s) ^ (1 - θ) ≤ nashConst θ * S ∧
      (s ^ θ * (S - s) ^ (1 - θ) = nashConst θ * S ↔ s = θ * S) := by
  rcases h0.lt_or_eq with h0' | h0'
  · rcases h1.lt_or_eq with h1' | h1'
    · have hθ1 : 0 < 1 - θ := by linarith
      have hp1 : 0 ≤ s / θ := div_nonneg hs h0
      have hp2 : 0 ≤ (S - s) / (1 - θ) := div_nonneg (by linarith) hθ1.le
      have hL : s ^ θ * (S - s) ^ (1 - θ) =
          nashConst θ * ((s / θ) ^ θ * ((S - s) / (1 - θ)) ^ (1 - θ)) := by
        calc s ^ θ * (S - s) ^ (1 - θ)
            = (θ * (s / θ)) ^ θ * ((1 - θ) * ((S - s) / (1 - θ))) ^ (1 - θ) := by
              rw [mul_div_cancel₀ s h0'.ne', mul_div_cancel₀ (S - s) hθ1.ne']
          _ = nashConst θ * ((s / θ) ^ θ * ((S - s) / (1 - θ)) ^ (1 - θ)) := by
              rw [Real.mul_rpow h0 hp1, Real.mul_rpow hθ1.le hp2]
              unfold nashConst
              ring
      have hA : θ * (s / θ) + (1 - θ) * ((S - s) / (1 - θ)) = S := by
        rw [mul_div_cancel₀ s h0'.ne', mul_div_cancel₀ (S - s) hθ1.ne']
        ring
      have hamgm := Real.geom_mean_le_arith_mean2_weighted h0 hθ1.le hp1 hp2 (by ring)
      rw [hA] at hamgm
      have hK := nashConst_pos h0 h1
      refine ⟨?_, ?_⟩
      · rw [hL]
        exact mul_le_mul_of_nonneg_left hamgm hK.le
      · rw [hL]
        constructor
        · intro h
          have h' : (s / θ) ^ θ * ((S - s) / (1 - θ)) ^ (1 - θ) = S :=
            mul_left_cancel₀ hK.ne' h
          have heq := (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos h0' hθ1 hp1 hp2
            (by ring)).mp (h'.trans hA.symm)
          rw [div_eq_div_iff h0'.ne' hθ1.ne'] at heq
          linarith
        · intro h
          have heq : s / θ = (S - s) / (1 - θ) := by
            rw [div_eq_div_iff h0'.ne' hθ1.ne', h]
            ring
          have h' := (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos h0' hθ1 hp1 hp2
            (by ring)).mpr heq
          rw [h', hA]
    · subst h1'
      simp only [sub_self, Real.rpow_zero, Real.rpow_one, mul_one, nashConst, one_mul]
      refine ⟨hsS, ?_⟩
      simp
  · subst h0'
    simp only [sub_zero, Real.rpow_zero, Real.rpow_one, one_mul, nashConst, zero_mul]
    refine ⟨by linarith, ?_⟩
    constructor <;> intro h <;> linarith

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), Ch 2 (2.6): the generalised Nash product
`(u(q) − y)^θ (y − c(q))^(1−θ)` with buyer's bargaining power `θ`. -/
noncomputable def nashProduct (θ q y : ℝ) : ℝ := (P.u q - y) ^ θ * (y - P.c q) ^ (1 - θ)

/-- Nosal and Rocheteau (2011), Ch 2 (2.7)–(2.8): the participation constraints
`u(q) − y ≥ 0`, `y − c(q) ≥ 0`, with `q ≥ 0`. -/
def IRFeasible (q y : ℝ) : Prop := 0 ≤ q ∧ y ≤ P.u q ∧ P.c q ≤ y

/-- Nosal and Rocheteau (2011), Ch 2 p. 26: the Nash payment `(1 − θ) u(q*) + θ c(q*)`. -/
noncomputable def nashPayment (θ : ℝ) : ℝ := (1 - θ) * P.u P.qstar + θ * P.c P.qstar

/-- Nosal and Rocheteau (2011), Ch 2 p. 26: the Nash payment is `u(q*) − θ (u(q*) − c(q*))`. -/
theorem nashPayment_eq (θ : ℝ) : nashPayment P θ = P.u P.qstar - θ * P.surplus P.qstar := by
  unfold nashPayment DMPrefs.surplus
  ring

/-- Nosal and Rocheteau (2011), Ch 2 p. 26: for `θ ∈ [0, 1]`, `(q*, (1 − θ)u(q*) + θc(q*))`
satisfies both participation constraints. -/
theorem nashPayment_feasible {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    IRFeasible P P.qstar (nashPayment P θ) := by
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  refine ⟨P.qstar_pos.le, ?_, ?_⟩ <;> unfold nashPayment <;> nlinarith

/-- Nosal and Rocheteau (2011), Ch 2 (2.6): the Nash product written as a split of the match
surplus `S = u(q) − c(q)`, with buyer share `s = u(q) − y`. -/
theorem nashProduct_eq_split (θ q y : ℝ) :
    nashProduct P θ q y = (P.u q - y) ^ θ * (P.surplus q - (P.u q - y)) ^ (1 - θ) := by
  unfold nashProduct DMPrefs.surplus
  congr 2
  ring

/-- Nosal and Rocheteau (2011), Ch 2 (2.6): the Nash product at the Nash solution equals
`θ^θ (1 − θ)^(1−θ) (u(q*) − c(q*))`. -/
theorem nashProduct_solution {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    nashProduct P θ P.qstar (nashPayment P θ) = nashConst θ * P.surplus P.qstar := by
  have hS := P.surplus_qstar_pos
  rw [nashProduct_eq_split]
  have hs : P.u P.qstar - nashPayment P θ = θ * P.surplus P.qstar := by
    rw [nashPayment_eq]; ring
  rw [hs]
  exact ((split_le_and_eq_iff h0 h1 (by positivity) (by nlinarith)).2).mpr rfl

/-- Nosal and Rocheteau (2011), Ch 2 (2.6)–(2.8), p. 26: for `θ ∈ [0, 1]`, the Nash solution
`(q*, (1 − θ)u(q*) + θc(q*))` maximises the Nash product over the participation set. -/
theorem nashProduct_le {θ q y : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hf : IRFeasible P q y) :
    nashProduct P θ q y ≤ nashProduct P θ P.qstar (nashPayment P θ) := by
  obtain ⟨hq, hyu, hcy⟩ := hf
  rw [nashProduct_solution P h0 h1, nashProduct_eq_split]
  have hs0 : 0 ≤ P.u q - y := by linarith
  have hsS : P.u q - y ≤ P.surplus q := by unfold DMPrefs.surplus; linarith
  have hle := (split_le_and_eq_iff h0 h1 hs0 hsS).1
  have hSq : P.surplus q ≤ P.surplus P.qstar := P.qstar_isMaxOn (Set.mem_Ici.mpr hq)
  exact hle.trans (mul_le_mul_of_nonneg_left hSq (nashConst_pos h0 h1).le)

/-- Nosal and Rocheteau (2011), Ch 2 (2.6)–(2.8), p. 26: uniqueness: a participation-feasible
`(q, y)` attains the maximal Nash product iff `q = q*` and `y = (1 − θ)u(q*) + θc(q*)`, for every
`θ ∈ [0, 1]` (including `θ = 0, 1` not covered by the appendix's log first-order conditions). -/
theorem nashProduct_eq_max_iff {θ q y : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hf : IRFeasible P q y) :
    nashProduct P θ q y = nashProduct P θ P.qstar (nashPayment P θ) ↔
      q = P.qstar ∧ y = nashPayment P θ := by
  constructor
  · intro h
    obtain ⟨hq, hyu, hcy⟩ := hf
    rw [nashProduct_solution P h0 h1, nashProduct_eq_split] at h
    have hs0 : 0 ≤ P.u q - y := by linarith
    have hsS : P.u q - y ≤ P.surplus q := by unfold DMPrefs.surplus; linarith
    have hsplit := split_le_and_eq_iff h0 h1 hs0 hsS
    have hK := nashConst_pos h0 h1
    have hSq : P.surplus q ≤ P.surplus P.qstar := P.qstar_isMaxOn (Set.mem_Ici.mpr hq)
    have hSeq : P.surplus q = P.surplus P.qstar := by
      by_contra hne
      have hlt : P.surplus q < P.surplus P.qstar := lt_of_le_of_ne hSq hne
      have := mul_lt_mul_of_pos_left hlt hK
      linarith [hsplit.1]
    have hqq : q = P.qstar := by
      by_contra hne
      exact absurd hSeq (P.surplus_lt_qstar hq hne).ne
    refine ⟨hqq, ?_⟩
    rw [← hSeq] at h
    have hs := hsplit.2.mp h
    rw [hqq] at hs
    rw [nashPayment_eq]
    linarith
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Nosal and Rocheteau (2011), Ch 2 (2.6)–(2.8), p. 26: existence and uniqueness of the
generalised Nash solution for every `θ ∈ [0, 1]`. -/
theorem nash_existsUnique {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∃! x : ℝ × ℝ, IRFeasible P x.1 x.2 ∧
      ∀ x' : ℝ × ℝ, IRFeasible P x'.1 x'.2 →
        nashProduct P θ x'.1 x'.2 ≤ nashProduct P θ x.1 x.2 := by
  refine ⟨(P.qstar, nashPayment P θ), ⟨nashPayment_feasible P h0 h1,
    fun x' hx' => nashProduct_le P h0 h1 hx'⟩, ?_⟩
  rintro ⟨q, y⟩ ⟨hf, hmax⟩
  have hle := hmax (P.qstar, nashPayment P θ) (nashPayment_feasible P h0 h1)
  have hge := nashProduct_le P h0 h1 hf
  obtain ⟨hq, hy⟩ := (nashProduct_eq_max_iff P h0 h1 hf).mp (le_antisymm hge hle)
  simp only [Prod.mk.injEq]
  exact ⟨hq, hy⟩

/-- Nosal and Rocheteau (2011), Ch 2 p. 26: the Nash payment is strictly decreasing in the
buyer's bargaining power `θ`. -/
theorem nashPayment_strictAnti : StrictAnti (nashPayment P) := by
  intro a b hab
  rw [nashPayment_eq, nashPayment_eq]
  have := P.surplus_qstar_pos
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 2 p. 26: as `θ` ranges over `[0, 1]` the Nash payments are
exactly `[c(q*), u(q*)]`. -/
theorem nashPayment_image :
    nashPayment P '' Set.Icc 0 1 = Set.Icc (P.c P.qstar) (P.u P.qstar) := by
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    unfold nashPayment
    constructor <;> nlinarith
  · rintro ⟨hc, hu⟩
    refine ⟨(P.u P.qstar - y) / (P.u P.qstar - P.c P.qstar),
      ⟨div_nonneg (by linarith) hS.le, (div_le_one hS).mpr (by linarith)⟩, ?_⟩
    unfold nashPayment
    field_simp
    ring

/-- Nosal and Rocheteau (2011), Ch 2 (2.26)–(2.28) and Ch 3 (3.16)–(3.18) without a liquidity
constraint: a buyer's take-it-or-leave-it offer `(q, y)` with `q ≥ 0` and `y ≥ c(q)` gives the
buyer at most `u(q*) − c(q*)`. -/
theorem tioli_le {q y : ℝ} (hq : 0 ≤ q) (hc : P.c q ≤ y) :
    P.u q - y ≤ P.u P.qstar - P.c P.qstar := by
  have h : P.surplus q ≤ P.surplus P.qstar := P.qstar_isMaxOn (Set.mem_Ici.mpr hq)
  unfold DMPrefs.surplus at h
  linarith

/-- Nosal and Rocheteau (2011), Ch 2 (2.26)–(2.28) and Ch 3 (3.16)–(3.18): the buyer's
take-it-or-leave-it offer is unique: `q = q*`, `y = c(q*)`, the Nash solution with `θ = 1`. -/
theorem tioli_eq_iff {q y : ℝ} (hq : 0 ≤ q) (hc : P.c q ≤ y) :
    P.u q - y = P.u P.qstar - P.c P.qstar ↔ q = P.qstar ∧ y = P.c P.qstar := by
  constructor
  · intro h
    have hqq : q = P.qstar := by
      by_contra hne
      have := P.surplus_lt_qstar hq hne
      unfold DMPrefs.surplus at this
      linarith
    subst hqq
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Nosal and Rocheteau (2011), Ch 2 p. 36: the take-it-or-leave-it payment is the Nash payment
at `θ = 1`. -/
theorem nashPayment_one : nashPayment P 1 = P.c P.qstar := by
  unfold nashPayment
  ring

/-- Nosal and Rocheteau (2011), Ch 4 (proportional bargaining): the split constraint
`(1 − θ)(u(q) − y) = θ (y − c(q))`. -/
def propConstraint (θ q y : ℝ) : Prop := (1 - θ) * (P.u q - y) = θ * (y - P.c q)

/-- Nosal and Rocheteau (2011), Ch 4 (proportional bargaining): the split constraint holds iff
`y = (1 − θ) u(q) + θ c(q)`; then the buyer's surplus is `θ (u(q) − c(q))`. -/
theorem propConstraint_iff (θ q y : ℝ) :
    propConstraint P θ q y ↔ y = (1 - θ) * P.u q + θ * P.c q := by
  unfold propConstraint
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), Ch 4 (proportional bargaining): under the split constraint the
buyer gets the share `θ` of the match surplus. -/
theorem propConstraint_buyer_surplus {θ q y : ℝ} (h : propConstraint P θ q y) :
    P.u q - y = θ * P.surplus q := by
  rw [propConstraint_iff] at h
  rw [h]
  unfold DMPrefs.surplus
  ring

/-- Nosal and Rocheteau (2011), Ch 4 (proportional bargaining, no liquidity constraint): for
`θ ∈ (0, 1]`, `(q, y)` maximises the buyer's surplus subject to the split constraint iff
`q = q*` and `y = (1 − θ)u(q*) + θc(q*)`: the same allocation as Nash bargaining. -/
theorem proportional_iff {θ q y : ℝ} (hθ : 0 < θ) :
    (0 ≤ q ∧ propConstraint P θ q y ∧
      ∀ q' y', 0 ≤ q' → propConstraint P θ q' y' → P.u q' - y' ≤ P.u q - y) ↔
      q = P.qstar ∧ y = nashPayment P θ := by
  constructor
  · rintro ⟨hq, hc, hmax⟩
    have hn : propConstraint P θ P.qstar (nashPayment P θ) :=
      (propConstraint_iff P θ _ _).mpr rfl
    have h1 := hmax P.qstar (nashPayment P θ) P.qstar_pos.le hn
    rw [propConstraint_buyer_surplus P hn, propConstraint_buyer_surplus P hc] at h1
    have h2 : P.surplus P.qstar ≤ P.surplus q := le_of_mul_le_mul_left h1 hθ
    have hqq : q = P.qstar := by
      by_contra hne
      have := P.surplus_lt_qstar hq hne
      linarith
    subst hqq
    exact ⟨rfl, (propConstraint_iff P θ _ _).mp hc⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨P.qstar_pos.le, (propConstraint_iff P θ _ _).mpr rfl, fun q' y' hq' hc' => ?_⟩
    have hn : propConstraint P θ P.qstar (nashPayment P θ) :=
      (propConstraint_iff P θ _ _).mpr rfl
    rw [propConstraint_buyer_surplus P hc', propConstraint_buyer_surplus P hn]
    exact mul_le_mul_of_nonneg_left (P.qstar_isMaxOn (Set.mem_Ici.mpr hq')) hθ.le

end NosalRocheteau.Environment.Bargaining
