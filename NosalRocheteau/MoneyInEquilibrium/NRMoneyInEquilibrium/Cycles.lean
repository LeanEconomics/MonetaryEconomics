/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.LocalStability

/-!
# Two-period cycles of the backward map and the 2-cycle of example (4.20)

Nosal and Rocheteau (2011), Chapter 4, Section 4.1.2, p. 74, Fig. 4.7 (bottom right) (T4.12).

**Toolkit.** A two-period cycle of `φ_t = Γ(φ_{t+1})` is a pair `(φ_L, φ_H)` with
`Γ(φ_H) = φ_L` and `Γ(φ_L) = φ_H` (`IsTwoCycle`): the intersection of the phase line with its
mirror image; the alternating sequence `φ_L, φ_H, φ_L, …` then solves the difference equation
(`isPath_alternating`).

**Example (4.20)** (`σ = 1`, `c = q`; `Example420.eq420`). Let `φ_L = (β^(2/a) − b)/M` and
`φ_H = φ_L/β` (`phiL`, `phiH`). If `φ_L > 0` and `φ_H M ≥ 1 − b > φ_L M`, then `(φ_L, φ_H)` is a
two-cycle (`eq420_twoCycle`): in the high state the phase line is linear, `Γ(φ_H) = β φ_H = φ_L`,
and `(φ_L M + b)^a = β²` gives `Γ(φ_L) = φ_L/β = φ_H`. It is the only two-cycle with
`H M ≥ 1 − b > L M` (`eq_of_twoCycle`). DM output is `q_L = φ_L M` and `q_H = q* = 1 − b`
(`qL_eq`, `qH_eq`), and buyers carry more than they need for `q*` in the high state when
`φ_H M > 1 − b`. Money held from the low state into the high state earns gross return
`φ_H/φ_L = 1 + r` (`phiH_div_phiL`).

**The book's instance** (`b = r = 0.1`, so `β = 10/11`, `a = 4`, `M = 1`): `φ_L = √(10/11) − 0.1`
and `φ_H = 1.1 φ_L` form a two-cycle (`fig47_twoCycle`), with
`0.8534 < φ_L < 0.8535` (`fig47_phiL_bounds`, book "`φ_L ≈ 0.85`", correct) and
`0.9387 < φ_H < 0.9389` (`fig47_phiH_bounds`). **Printed error (p. 74):** the book's
"`φ_H ≈ 0.95`" is wrong: `φ_H < 0.945`, so `φ_H ≈ 0.94` (`fig47_phiH_ne`). The quantities
`q_L ≈ 0.85` and `q_H = q* = 0.9` are correct.
-/

namespace NosalRocheteau.MoneyInEquilibrium.Cycles

open Filter Topology NosalRocheteau.Environment NosalRocheteau.MoneyInEquilibrium.PhaseLine
open NosalRocheteau.MoneyInEquilibrium.Example420

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: `(φ_L, φ_H)` is a two-period cycle of
`φ_t = Γ(φ_{t+1})`: `Γ(φ_H) = φ_L` and `Γ(φ_L) = φ_H`. -/
def IsTwoCycle (Γ : ℝ → ℝ) (φL φH : ℝ) : Prop := Γ φH = φL ∧ Γ φL = φH

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: the value of money alternating between `φ_L`
(even periods) and `φ_H` (odd periods). -/
noncomputable def alternating (φL φH : ℝ) (t : ℕ) : ℝ := if Even t then φL else φH

/-- Nosal and Rocheteau (2011), Ch 4, p. 74 (T4.12): a two-cycle gives a solution of
`φ_t = Γ(φ_{t+1})` alternating between `φ_L` and `φ_H`. -/
theorem isPath_alternating {Γ : ℝ → ℝ} {φL φH : ℝ} (h : IsTwoCycle Γ φL φH) :
    IsPath Γ (alternating φL φH) := by
  intro t
  unfold alternating
  rcases Nat.even_or_odd t with he | ho
  · have : ¬ Even (t + 1) := Nat.not_even_iff_odd.mpr he.add_one
    simp only [he, this, ↓reduceIte, h.1]
  · have he1 : Even (t + 1) := ho.add_one
    have : ¬ Even t := Nat.not_even_iff_odd.mpr ho
    simp only [he1, this, ↓reduceIte, h.2]

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: the low value of money of the two-cycle of (4.20),
`φ_L = (β^(2/a) − b)/M`. -/
noncomputable def phiL (a β M b : ℝ) : ℝ := (β ^ (2 / a) - b) / M

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: the high value of money, `φ_H = φ_L/β`. -/
noncomputable def phiH (a β M b : ℝ) : ℝ := phiL a β M b / β

variable {a b β M : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: `φ_L M + b = β^(2/a)`. -/
theorem phiL_mul_add (hM : 0 < M) : phiL a β M b * M + b = β ^ (2 / a) := by
  rw [phiL, div_mul_cancel₀ _ hM.ne']; ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: money held from the low into the high state earns
the gross return `φ_H/φ_L = 1/β = 1 + r`. -/
theorem phiH_div_phiL (hβ : 0 < β) (hL : 0 < phiL a β M b) :
    phiH a β M b / phiL a β M b = 1 + Env.rate β := by
  rw [phiH, Env.rate]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 74 (T4.12): for `a > 0`, `β > 0`, `M > 0`, if
`φ_L > 0` and `φ_H M ≥ 1 − b > φ_L M`, then `(φ_L, φ_H)` is a two-cycle of (4.20). -/
theorem eq420_twoCycle (ha : 0 < a) (hβ : 0 < β) (hM : 0 < M) (hL : 0 < phiL a β M b)
    (hHM : 1 - b ≤ phiH a β M b * M) (hLM : phiL a β M b * M < 1 - b) :
    IsTwoCycle (eq420 a β M b) (phiL a β M b) (phiH a β M b) := by
  have hH : ¬ phiH a β M b * M < 1 - b := not_lt.mpr hHM
  constructor
  · unfold eq420
    simp only [hH, ↓reduceIte]
    rw [phiH]
    field_simp
  · unfold eq420
    simp only [hLM, ↓reduceIte]
    rw [phiL_mul_add hM, ← Real.rpow_mul hβ.le, div_mul_cancel₀ _ ha.ne', phiH]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp

/-- Nosal and Rocheteau (2011), Ch 4, p. 74 (T4.12, uniqueness): for `a > 0`, `0 < β < 1`,
`M > 0`, every two-cycle `(L, H)` of (4.20) with `L > 0` and `H M ≥ 1 − b > L M` is
`(φ_L, φ_H)`. -/
theorem eq_of_twoCycle (ha : 0 < a) (hβ : 0 < β) (hM : 0 < M) {L H : ℝ} (hL : 0 < L)
    (hHM : 1 - b ≤ H * M) (hLM : L * M < 1 - b) (hb : 0 ≤ b)
    (h : IsTwoCycle (eq420 a β M b) L H) : L = phiL a β M b ∧ H = phiH a β M b := by
  obtain ⟨h1, h2⟩ := h
  unfold eq420 at h1 h2
  simp only [not_lt.mpr hHM, ↓reduceIte] at h1
  simp only [hLM, ↓reduceIte] at h2
  have hy : 0 < L * M + b := by have := mul_pos hL hM; linarith
  have hpow : (L * M + b) ^ a = β ^ 2 := by
    have hp0 := Real.rpow_pos_of_pos hy a
    rw [div_eq_iff hp0.ne'] at h2
    have e : L * (L * M + b) ^ a = L * β ^ 2 := by
      calc L * (L * M + b) ^ a = β * (H * (L * M + b) ^ a) := by rw [← h1]; ring
        _ = L * β ^ 2 := by rw [← h2]; ring
    exact mul_left_cancel₀ hL.ne' e
  have hLb : L * M + b = β ^ (2 / a) := by
    have e1 : L * M + b = ((L * M + b) ^ a) ^ (1 / a) := by
      rw [← Real.rpow_mul hy.le, mul_one_div_cancel ha.ne', Real.rpow_one]
    rw [e1, hpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
    congr 1
    push_cast
    ring
  have hL' : L = phiL a β M b := by
    rw [phiL, ← hLb]; field_simp; ring
  refine ⟨hL', ?_⟩
  rw [phiH, ← hL', ← h1]
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: DM output in the low state is `q_L = φ_L M` when
`φ_L M < q* = 1 − b`. -/
theorem qL_eq (hLM : phiL a β M b * M < 1 - b) :
    min (phiL a β M b * M) (1 - b) = phiL a β M b * M := min_eq_left hLM.le

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: DM output in the high state is `q_H = q* = 1 − b`
when `φ_H M ≥ 1 − b`. -/
theorem qH_eq (hHM : 1 - b ≤ phiH a β M b * M) : min (phiH a β M b * M) (1 - b) = 1 - b :=
  min_eq_right hHM

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: `0.9534 < √(10/11) < 0.9535`. -/
theorem sqrt_bounds : (0.9534 : ℝ) < Real.sqrt (10 / 11) ∧ Real.sqrt (10 / 11) < 0.9535 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Nosal and Rocheteau (2011), Ch 4, p. 74: for `a = 4`, `β = 10/11`, `M = 1`, `b = 0.1`,
`φ_L = √(10/11) − 0.1`. -/
theorem fig47_phiL : phiL 4 (10 / 11) 1 0.1 = Real.sqrt (10 / 11) - 0.1 := by
  rw [phiL, div_one, Real.sqrt_eq_rpow]
  norm_num

/-- Nosal and Rocheteau (2011), Ch 4, p. 74, Fig. 4.7: `0.8534 < φ_L < 0.8535` (book:
`φ_L ≈ 0.85`). -/
theorem fig47_phiL_bounds :
    (0.8534 : ℝ) < phiL 4 (10 / 11) 1 0.1 ∧ phiL 4 (10 / 11) 1 0.1 < 0.8535 := by
  rw [fig47_phiL]
  obtain ⟨h1, h2⟩ := sqrt_bounds
  constructor <;> linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 74, Fig. 4.7: `0.9387 < φ_H < 0.9389`. -/
theorem fig47_phiH_bounds :
    (0.9387 : ℝ) < phiH 4 (10 / 11) 1 0.1 ∧ phiH 4 (10 / 11) 1 0.1 < 0.9389 := by
  rw [phiH, fig47_phiL]
  obtain ⟨h1, h2⟩ := sqrt_bounds
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 10 / 11)]; linarith
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 10 / 11)]; linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 74 (printed error): the book reports `φ_H ≈ 0.95`, but
`φ_H < 0.945`: to two decimals `φ_H ≈ 0.94`. -/
theorem fig47_phiH_ne : phiH 4 (10 / 11) 1 0.1 < 0.945 := by
  linarith [fig47_phiH_bounds.2]

/-- Nosal and Rocheteau (2011), Ch 4, p. 74, Fig. 4.7 (T4.12): for `b = r = 0.1`, `a = 4`,
`σ = M = 1`, `(φ_L, φ_H)` is a two-cycle of (4.20), with `φ_H M > 1 − b > φ_L M`, and output
alternates between `q_L = φ_L ∈ (0.8534, 0.8535)` and `q_H = q* = 0.9`. -/
theorem fig47_twoCycle :
    IsTwoCycle (eq420 4 (10 / 11) 1 0.1) (phiL 4 (10 / 11) 1 0.1) (phiH 4 (10 / 11) 1 0.1) ∧
      1 - 0.1 < phiH 4 (10 / 11) 1 0.1 * 1 ∧ phiL 4 (10 / 11) 1 0.1 * 1 < 1 - 0.1 ∧
      min (phiH 4 (10 / 11) 1 0.1 * 1) (1 - 0.1) = (0.9 : ℝ) := by
  obtain ⟨hL1, hL2⟩ := fig47_phiL_bounds
  obtain ⟨hH1, -⟩ := fig47_phiH_bounds
  have hHM : (1 : ℝ) - 0.1 < phiH 4 (10 / 11) 1 0.1 * 1 := by norm_num; linarith
  have hLM : phiL 4 (10 / 11) 1 0.1 * 1 < 1 - 0.1 := by norm_num; linarith
  refine ⟨eq420_twoCycle (by norm_num) (by norm_num) one_pos (by linarith) hHM.le hLM, hHM, hLM,
    ?_⟩
  rw [qH_eq hHM.le]; norm_num

end NosalRocheteau.MoneyInEquilibrium.Cycles
