/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NREnvironment.Prefs

/-!
# Incentive-feasible allocation sets

Nosal and Rocheteau (2011): the sets `{(q, y) ∈ ℝ²₊ : c(q) ≤ y ≤ k u(q)}` that recur as the
incentive-feasible sets `A^C` (Ch 2 (2.5), `k = 1`), `A^PR` (Ch 2 (2.24), `k = σ/(r + σ)`),
`A^R` (Ch 2 (2.46), `k = β(1 − λ)(1 − σ)`) and `A^M` (Ch 3 (3.8), `k = σ/(r + σ)`), built on the
preferences of Chapter 1, p. 16. General facts: monotone in `k`; contain an allocation with
`q = q*` iff `c(q*) ≤ k u(q*)`; strictly larger than autarky `{(0, 0)}` iff `k > 0`; contain
allocations strictly preferred to autarky by both parties when `0 < k ≤ 1`.
-/

namespace NosalRocheteau.Environment.Allocations

open NosalRocheteau.Environment.Prefs

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), Ch 2 (2.5), (2.24), (2.46) and Ch 3 (3.8): the allocation set
`{(q, y) : q ≥ 0, c(q) ≤ y ≤ k u(q)}`. -/
def allocSet (k : ℝ) : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ P.c x.1 ≤ x.2 ∧ x.2 ≤ k * P.u x.1}

/-- Nosal and Rocheteau (2011), Ch 2 p. 35 (comparative statics of `A^PR`): the allocation set
is monotone in `k ≥ 0`. -/
theorem allocSet_mono {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) : allocSet P k₁ ⊆ allocSet P k₂ := by
  rintro ⟨q, y⟩ ⟨hq, hc, hu⟩
  exact ⟨hq, hc, hu.trans (mul_le_mul_of_nonneg_right hk (P.u_nonneg hq))⟩

/-- Nosal and Rocheteau (2011), Ch 2 p. 23 and Ch 3 p. 51: autarky `(0, 0)` is always in the
allocation set. -/
theorem zero_mem_allocSet (k : ℝ) : ((0 : ℝ), (0 : ℝ)) ∈ allocSet P k := by
  refine ⟨le_rfl, ?_, ?_⟩ <;> simp [P.c_zero, P.u_zero]

/-- Nosal and Rocheteau (2011), Ch 2 (2.25), (2.47) and Ch 3 (3.29): the set contains an
allocation with `q = q*` iff `c(q*) ≤ k u(q*)`. -/
theorem exists_qstar_mem_iff (k : ℝ) :
    (∃ y, (P.qstar, y) ∈ allocSet P k) ↔ P.c P.qstar ≤ k * P.u P.qstar := by
  constructor
  · rintro ⟨y, _, hc, hu⟩
    exact hc.trans hu
  · intro h
    exact ⟨P.c P.qstar, P.qstar_pos.le, le_rfl, h⟩

/-- Nosal and Rocheteau (2011), Ch 2 p. 25: with `k = 1` (`A^C`), `{q*} × [c(q*), u(q*)]` is
contained in the allocation set. -/
theorem qstar_mem_allocSet_one {y : ℝ} (h1 : P.c P.qstar ≤ y) (h2 : y ≤ P.u P.qstar) :
    (P.qstar, y) ∈ allocSet P 1 :=
  ⟨P.qstar_pos.le, h1, by rwa [one_mul]⟩

/-- Nosal and Rocheteau (2011), Ch 2 p. 42 and Ch 3 p. 51: for `k ≤ 0` the allocation set is
autarky `{(0, 0)}`. -/
theorem allocSet_eq_singleton {k : ℝ} (hk : k ≤ 0) : allocSet P k = {((0 : ℝ), (0 : ℝ))} := by
  ext ⟨q, y⟩
  simp only [Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hq, hc, hu⟩
    have h1 : k * P.u q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk (P.u_nonneg hq)
    have hy : y = 0 := le_antisymm (hu.trans h1) ((P.c_nonneg hq).trans hc)
    have hcq : P.c q ≤ 0 := hy ▸ hc
    have hq0 : q = 0 := by
      by_contra hne
      exact absurd hcq (not_le.mpr (P.c_pos (lt_of_le_of_ne hq (Ne.symm hne))))
    exact ⟨hq0, hy⟩
  · rintro ⟨rfl, rfl⟩
    exact zero_mem_allocSet P k

/-- Nosal and Rocheteau (2011), Ch 3 p. 51 ("money is essential"): the allocation set strictly
contains autarky iff `k > 0`. -/
theorem singleton_ssubset_allocSet_iff (k : ℝ) :
    {((0 : ℝ), (0 : ℝ))} ⊂ allocSet P k ↔ 0 < k := by
  constructor
  · intro h
    by_contra hk
    push Not at hk
    rw [allocSet_eq_singleton P hk] at h
    exact h.ne rfl
  · intro hk
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.singleton_subset_iff.mpr (zero_mem_allocSet P k),
      fun h => ?_⟩
    obtain ⟨q, hq, hlt⟩ := P.exists_c_lt_mul_u hk
    have hmem : (q, P.c q) ∈ allocSet P k := ⟨hq.le, le_rfl, hlt.le⟩
    rw [← h] at hmem
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    exact hq.ne' hmem.1

/-- Nosal and Rocheteau (2011), Ch 3 p. 51: for `0 < k ≤ 1` the allocation set contains an
allocation that both the buyer (`u(q) − y > 0`) and the seller (`y − c(q) > 0`) strictly prefer
to autarky. -/
theorem exists_pareto_improving {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    ∃ x ∈ allocSet P k, 0 < P.u x.1 - x.2 ∧ 0 < x.2 - P.c x.1 := by
  obtain ⟨q, hq, hlt⟩ := P.exists_c_lt_mul_u hk
  have hu := P.u_pos hq
  refine ⟨(q, (P.c q + k * P.u q) / 2), ⟨hq.le, by simp only; linarith, by simp only; linarith⟩,
    ?_, ?_⟩
  · simp only
    nlinarith
  · simp only
    linarith

/-- Nosal and Rocheteau (2011), Ch 2 (2.24) and Ch 3 (3.8): when `c = k u` has a positive root,
the quantities supported by the allocation set are exactly `[0, q̂(k)]`. -/
theorem fst_image_allocSet {k : ℝ} (h : ∃ q, 0 < q ∧ P.c q = k * P.u q) :
    Prod.fst '' allocSet P k = Set.Icc 0 (P.qhat k) := by
  rw [← P.setOf_c_le_mul_u h]
  ext q
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨q', y⟩, ⟨hq, hc, hu⟩, rfl⟩
    exact ⟨hq, hc.trans hu⟩
  · rintro ⟨hq, hle⟩
    exact ⟨(q, P.c q), ⟨hq, le_rfl, hle⟩, rfl⟩

end NosalRocheteau.Environment.Allocations
