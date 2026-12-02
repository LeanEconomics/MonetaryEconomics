/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBRANKCross.KeynesianCross
import KeynesianStickyPrices.ForwardSolution

/-!
# The forward guidance puzzle

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 2, "The Forward Guidance Puzzle", pp. 10–12.
With the static Phillips curve `π_t = κ c_t` and an exogenous nominal rate (a peg), the Euler-IS
equation becomes `c_t = v₀ E_t c_{t+1} - σ i_t` with `v₀ = 1 + κσ ≥ 1`. Iterating `T` periods,
`c_t = v₀ᵀ E_t c_{t+T} - σ ∑_{j<T} v₀ʲ E_t i_{t+j}`, so a rate cut announced for date `t+T`
raises `c_t` by `σ v₀ᵀ` per unit: more, the further away the cut, whenever `κσ > 0`.
Expectations are the `ExpectationSystem` of the Cochrane `KeynesianStickyPrices` project.

## Main results

* `fg_one_le_v0` (p. 11): `v₀ = 1 + κσ ≥ 1`.
* `fg_euler_is` (p. 11): the static Phillips curve turns the Euler equation into
  `c_t = v₀ E_t c_{t+1} - σ i_t`; `fg_adapted`: its solutions are adapted.
* `fg_iterate` (p. 11): the `T`-step forward iteration.
* `fg_response` (p. 11): the effect of a cut `ε` in `i_{t+T}` on `c_t` is `σ v₀ᵀ ε`.
* `fg_effect_strictMono_iff` (p. 11): that effect is strictly increasing in the horizon `T` iff
  `κσ > 0` (the book: "when `v₀ > 1`"); `fg_effect_const` (p. 12): constant when `κ = 0`.
* `fg_unit_rule_euler`, `fg_unit_rule_response`, `fg_peg_ne_unit_rule` (p. 11, correction):
  under a Taylor rule with a unit coefficient on expected inflation the coefficient on
  `E_t c_{t+1}` is one, not `v₀`, and the response to an announced cut is `σ ε` at every
  horizon; it differs from the peg's `σ v₀ᵀ ε` whenever `κσ > 0` and `T ≥ 1`.
* `fg_peg_scalarEq_iff`, `fg_peg_not_determinate` (p. 11, context): the peg's Euler-IS equation
  is a scalar forward equation with coefficient `v₀ ≥ 1`, so by the Cochrane project's
  `scalar_determinate_iff` it does not have a unique bounded solution for every bounded forcing:
  the iteration needs the terminal expectation `E_t c_{t+T}`.

## Departures

* p. 11 calls the peg "a Taylor rule with a unit coefficient on expected inflation"; such a rule
  fixes the real rate and gives coefficient one on `E_t c_{t+1}` (`fg_unit_rule_euler`).
* p. 11 writes "the elasticity of intertemporal substitution δ"; it is `σ`.
-/

namespace Bilbiie.RANKCross

open Cochrane.KeynesianStickyPrices

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 2, p. 11: the elasticity of consumption to expected future consumption under a
peg, `v₀ = 1 + κσ`. -/
def fg_v0 (κ σ : ℝ) : ℝ := 1 + κ * σ

/-- Bilbiie, Ch 2, p. 11: `v₀ ≥ 1` since `κ, σ ≥ 0`. -/
theorem fg_one_le_v0 {κ σ : ℝ} (hκ : 0 ≤ κ) (hσ : 0 ≤ σ) : 1 ≤ fg_v0 κ σ := by
  unfold fg_v0; nlinarith [mul_nonneg hκ hσ]

/-- Bilbiie, Ch 2, p. 11: substituting the static Phillips curve `π_t = κ c_t` into the
Euler-IS equation `c_t = E_t c_{t+1} - σ(i_t - E_t π_{t+1})` gives
`c_t = v₀ E_t c_{t+1} - σ i_t`. -/
theorem fg_euler_is {κ σ : ℝ} {c π i : ℕ → Ω → ℝ} (hpc : ∀ t, π t = κ • c t)
    (heu : ∀ t, c t = 𝔼.E t (c (t + 1)) - σ • (i t - 𝔼.E t (π (t + 1)))) (t : ℕ) :
    c t = fg_v0 κ σ • 𝔼.E t (c (t + 1)) - σ • i t := by
  rw [heu t, hpc (t + 1), map_smul, fg_v0]
  module

/-- Bilbiie, Ch 2, p. 11: solutions of `c_t = v₀ E_t c_{t+1} - σ i_t` with an adapted rate are
adapted. -/
theorem fg_adapted {v σ : ℝ} {c i : ℕ → Ω → ℝ} (hi : 𝔼.Adapted i)
    (hc : ∀ t, c t = v • 𝔼.E t (c (t + 1)) - σ • i t) : 𝔼.Adapted c := by
  intro t
  conv_lhs => rw [hc t]
  rw [map_sub, map_smul, 𝔼.E_E_self, map_smul, hi t, ← hc t]

/-- Bilbiie, Ch 2, p. 11: iterating the Euler-IS equation forward `T` periods,
`c_t = v₀ᵀ E_t c_{t+T} - σ ∑_{j<T} v₀ʲ E_t i_{t+j}`. -/
theorem fg_iterate {v σ : ℝ} {c i : ℕ → Ω → ℝ} (hi : 𝔼.Adapted i)
    (hc : ∀ t, c t = v • 𝔼.E t (c (t + 1)) - σ • i t) (t T : ℕ) :
    c t = v ^ T • 𝔼.E t (c (t + T)) -
      σ • ∑ j ∈ Finset.range T, v ^ j • 𝔼.E t (i (t + j)) := by
  induction T with
  | zero =>
    rw [pow_zero, one_smul, add_zero, fg_adapted 𝔼 hi hc t]
    simp
  | succ T ih =>
    have h1 : 𝔼.E t (c (t + T)) =
        v • 𝔼.E t (c (t + T + 1)) - σ • 𝔼.E t (i (t + T)) := by
      conv_lhs => rw [hc (t + T)]
      rw [map_sub, map_smul, map_smul, 𝔼.tower (Nat.le_add_right t T)]
    rw [ih, h1, Finset.sum_range_succ, show t + (T + 1) = t + T + 1 by omega, pow_succ]
    module

/-- Bilbiie, Ch 2, p. 11: the effect of forward guidance. If two rate paths differ only by a cut
of `ε` at date `t+T` (within the horizon `N > T`) and the expected consumption at `t+N` is the
same, then the cut raises `c_t` by `σ v₀ᵀ ε`. -/
theorem fg_response {v σ ε : ℝ} {c c' i i' : ℕ → Ω → ℝ} (hi : 𝔼.Adapted i)
    (hi' : 𝔼.Adapted i') (hc : ∀ t, c t = v • 𝔼.E t (c (t + 1)) - σ • i t)
    (hc' : ∀ t, c' t = v • 𝔼.E t (c' (t + 1)) - σ • i' t) {t T N : ℕ} (hTN : T < N)
    (hcut : ∀ j < N, i' (t + j) = i (t + j) - fun _ => if j = T then ε else 0)
    (hterm : 𝔼.E t (c' (t + N)) = 𝔼.E t (c (t + N))) :
    c' t - c t = fun _ => σ * v ^ T * ε := by
  rw [fg_iterate 𝔼 hi' hc' t N, fg_iterate 𝔼 hi hc t N, hterm]
  have hsum : ∑ j ∈ Finset.range N, v ^ j • 𝔼.E t (i' (t + j)) =
      ∑ j ∈ Finset.range N, v ^ j • 𝔼.E t (i (t + j)) -
        ∑ j ∈ Finset.range N, v ^ j • (fun _ : Ω => if j = T then ε else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hcut j (Finset.mem_range.mp hj), map_sub, 𝔼.const, smul_sub]
  have hone : ∑ j ∈ Finset.range N, v ^ j • (fun _ : Ω => if j = T then ε else 0) =
      fun _ => v ^ T * ε := by
    rw [Finset.sum_eq_single T (fun j _ hj => by funext ω; simp [hj])
      (fun h => absurd (Finset.mem_range.mpr hTN) h)]
    funext ω
    simp
  rw [hsum, hone]
  funext ω
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Bilbiie, Ch 2, p. 11: for `σ > 0`, `ε > 0` and `κ ≥ 0`, the effect `σ v₀ᵀ ε` of a cut
announced for date `t+T` is strictly increasing in the horizon `T` if and only if `κσ > 0`
(i.e. `v₀ > 1`): the forward guidance puzzle. -/
theorem fg_effect_strictMono_iff {κ σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hκ : 0 ≤ κ) :
    StrictMono (fun T : ℕ => σ * fg_v0 κ σ ^ T * ε) ↔ 0 < κ * σ := by
  constructor
  · intro h
    by_contra hc
    have h0 : κ * σ = 0 := le_antisymm (not_lt.mp hc) (mul_nonneg hκ hσ.le)
    have := h (Nat.lt_succ_self 0)
    simp [fg_v0, h0] at this
  · intro h
    have hv : 1 < fg_v0 κ σ := by unfold fg_v0; linarith
    intro m n hmn
    have := pow_lt_pow_right₀ hv hmn
    have hσε : 0 < σ * ε := mul_pos hσ hε
    simp only
    nlinarith

/-- Bilbiie, Ch 2, p. 12: with fixed prices (`κ = 0`), `v₀ = 1` and forward guidance has the
same effect `σ ε` whatever the horizon. -/
theorem fg_effect_const (σ ε : ℝ) (T : ℕ) : σ * fg_v0 0 σ ^ T * ε = σ * ε := by
  simp [fg_v0]

/-- Bilbiie, Ch 2, p. 11 (correction): under a Taylor rule with a unit coefficient on expected
inflation, `i_t = E_t π_{t+1} + ν_t`, the real rate is `ν_t` and the Euler-IS equation is
`c_t = E_t c_{t+1} - σ ν_t`: the coefficient on `E_t c_{t+1}` is `1 = v₀|_{κ=0}`, not `v₀`,
whatever the Phillips curve. -/
theorem fg_unit_rule_euler {σ : ℝ} {c π i ν : ℕ → Ω → ℝ}
    (heu : ∀ t, c t = 𝔼.E t (c (t + 1)) - σ • (i t - 𝔼.E t (π (t + 1))))
    (hrule : ∀ t, i t = 𝔼.E t (π (t + 1)) + ν t) (t : ℕ) :
    c t = fg_v0 0 σ • 𝔼.E t (c (t + 1)) - σ • ν t := by
  rw [heu t, hrule t, fg_v0, zero_mul, add_zero, one_smul]
  congr 2
  abel

/-- Bilbiie, Ch 2, p. 11 (correction): under the unit-coefficient rule, a cut `ε` in the rule's
intercept at date `t+T` raises `c_t` by `σ ε`, whatever the horizon `T`. -/
theorem fg_unit_rule_response {σ ε : ℝ} {c c' ν ν' : ℕ → Ω → ℝ} (hν : 𝔼.Adapted ν)
    (hν' : 𝔼.Adapted ν') (hc : ∀ t, c t = fg_v0 0 σ • 𝔼.E t (c (t + 1)) - σ • ν t)
    (hc' : ∀ t, c' t = fg_v0 0 σ • 𝔼.E t (c' (t + 1)) - σ • ν' t) {t T N : ℕ} (hTN : T < N)
    (hcut : ∀ j < N, ν' (t + j) = ν (t + j) - fun _ => if j = T then ε else 0)
    (hterm : 𝔼.E t (c' (t + N)) = 𝔼.E t (c (t + N))) :
    c' t - c t = fun _ => σ * ε := by
  rw [fg_response 𝔼 hν hν' hc hc' hTN hcut hterm, fg_effect_const]

/-- Bilbiie, Ch 2, p. 11 (correction): the peg's forward-guidance effect `σ v₀ᵀ ε` differs from
the unit-coefficient rule's `σ ε` whenever `κσ > 0`, `σ ≠ 0`, `ε ≠ 0` and `T ≥ 1`, so the two
policies are not the same experiment. -/
theorem fg_peg_ne_unit_rule {κ σ ε : ℝ} (hκσ : 0 < κ * σ) (hσ : σ ≠ 0) (hε : ε ≠ 0) {T : ℕ}
    (hT : 1 ≤ T) : σ * fg_v0 κ σ ^ T * ε ≠ σ * ε := by
  have hv : 1 < fg_v0 κ σ := by unfold fg_v0; linarith
  have hpow : 1 < fg_v0 κ σ ^ T := one_lt_pow₀ hv (by omega)
  intro h
  have : σ * ε * (fg_v0 κ σ ^ T - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h0 | h0
  · exact mul_ne_zero hσ hε h0
  · linarith

/-- Bilbiie, Ch 2, p. 11 (context): the peg's Euler-IS equation `c_t = v₀ E_t c_{t+1} - σ i_t`
is the scalar forward equation `1 · c_t = v₀ E_t c_{t+1} + f_t` with `f_t = -σ i_t` of the
Cochrane project. -/
theorem fg_peg_scalarEq_iff {v σ : ℝ} {c i : ℕ → Ω → ℝ} :
    ForwardSolution.ScalarEq 𝔼 1 v (fun t => -(σ • i t)) c ↔
      ∀ t, c t = v • 𝔼.E t (c (t + 1)) - σ • i t := by
  simp only [ForwardSolution.ScalarEq, one_smul, ← sub_eq_add_neg]

/-- Bilbiie, Ch 2, p. 11 (context): since `v₀ ≥ 1`, the peg's Euler-IS equation does not have a
unique bounded solution for every bounded adapted forcing (Cochrane project,
`scalar_determinate_iff`); the forward iteration therefore keeps the terminal term
`v₀ᵀ E_t c_{t+T}`. -/
theorem fg_peg_not_determinate [Nonempty Ω] {κ σ : ℝ} (hκ : 0 ≤ κ) (hσ : 0 ≤ σ) :
    ¬ ∀ f : ℕ → Ω → ℝ, BoundedProc f → 𝔼.Adapted f →
      ∃! z, BoundedProc z ∧ ForwardSolution.ScalarEq 𝔼 1 (fg_v0 κ σ) f z := by
  rw [ForwardSolution.scalar_determinate_iff 𝔼 (Or.inl one_ne_zero), abs_one, not_lt]
  exact (fg_one_le_v0 hκ hσ).trans (le_abs_self _)

end Bilbiie.RANKCross
