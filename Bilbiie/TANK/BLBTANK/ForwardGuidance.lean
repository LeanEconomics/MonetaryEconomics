/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBTANK.StickyPrices
import BLBRANKCross.ForwardGuidance

/-!
# Forward guidance in TANK: still a puzzle

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 3, "Forward Guidance: Still a puzzle", p. 19.
The TANK aggregate Euler equation `c_t = E_t c_{t+1} - a r_t`, `a = σ(1-λ)/(1-λχ)`, still has a
unit coefficient on `E_t c_{t+1}`. The forward-guidance results of Ch 2 (`BLBRANKCross`,
`fg_iterate`, `fg_response`, `fg_euler_is`, `fg_effect_strictMono_iff`) therefore apply with `σ`
replaced by `a`. With a given real-rate path an announced cut at `t+T` moves `c_t` by `aε`
whatever `T`; with the static Phillips curve `π = κc` and a nominal peg the coefficient becomes
`1 + κa`, and the effect `a(1+κa)ᵀε` grows with the horizon — the puzzle — exactly when
`κa > 0`, i.e. under the maintained `λχ < 1`.

## Main results

* `tfg_iterate`, `tfg_response` (p. 19): the `T`-step iteration; a cut `ε` in `r_{t+T}` raises
  `c_t` by `aε` for every `T`.
* `tfg_peg_euler`, `tfg_peg_coef` (p. 19): under a peg the coefficient on `E_t c_{t+1}` is
  `1 + κa`, the sticky-price coefficient of `StickyPrices` at `φ = 0`.
* `tfg_puzzle` (p. 19): for `λχ < 1`, `σ > 0`, `ε > 0`, `κ ≥ 0`, the effect is strictly
  increasing in `T` iff `κa > 0`.
* `tfg_inverted_decay` (p. 19, qualification): with inverted logic (`λχ > 1`) and
  `-1 < κa < 0`, the size of the effect strictly falls with the horizon.

## Departures

* p. 19 states the puzzle for TANK without restriction; it is a statement for the region
  `λχ < 1` maintained since p. 8, fn 4. In the inverted region the effect decays with the
  horizon (`tfg_inverted_decay`).
-/

namespace Bilbiie.TANK

open Cochrane.KeynesianStickyPrices

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 3, p. 19: iterating the TANK aggregate Euler equation `T` periods,
`c_t = E_t c_{t+T} - a ∑_{j<T} E_t r_{t+j}` (Ch 2 `fg_iterate` with unit coefficient). -/
theorem tfg_iterate {σ lam χ : ℝ} {c r : ℕ → Ω → ℝ} (hr : 𝔼.Adapted r)
    (hc : ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t) (t T : ℕ) :
    c t = 𝔼.E t (c (t + T)) - eulerCoef σ lam χ • ∑ j ∈ Finset.range T, 𝔼.E t (r (t + j)) := by
  have h := RANKCross.fg_iterate 𝔼 (v := 1) hr (fun t => by rw [one_smul]; exact hc t) t T
  simpa only [one_pow, one_smul] using h

/-- Bilbiie, Ch 3, p. 19: with a given real-rate path, a cut `ε` in `r_{t+T}` (horizon `N > T`,
same terminal expectation) raises `c_t` by `aε`, `a = σ(1-λ)/(1-λχ)`, whatever the horizon `T`.
-/
theorem tfg_response {σ lam χ ε : ℝ} {c c' r r' : ℕ → Ω → ℝ} (hr : 𝔼.Adapted r)
    (hr' : 𝔼.Adapted r') (hc : ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t)
    (hc' : ∀ t, c' t = 𝔼.E t (c' (t + 1)) - eulerCoef σ lam χ • r' t) {t T N : ℕ}
    (hTN : T < N) (hcut : ∀ j < N, r' (t + j) = r (t + j) - fun _ => if j = T then ε else 0)
    (hterm : 𝔼.E t (c' (t + N)) = 𝔼.E t (c (t + N))) :
    c' t - c t = fun _ => eulerCoef σ lam χ * ε := by
  have h := RANKCross.fg_response 𝔼 (v := 1) hr hr' (fun t => by rw [one_smul]; exact hc t)
    (fun t => by rw [one_smul]; exact hc' t) hTN hcut hterm
  simpa only [one_pow, mul_one] using h

/-- Bilbiie, Ch 3, p. 19 (with the Ch 2 peg experiment): with `π_t = κc_t` and the Euler-IS
`c_t = E_t c_{t+1} - a(i_t - E_t π_{t+1})`, `c_t = (1 + κa) E_t c_{t+1} - a i_t`. -/
theorem tfg_peg_euler {σ lam χ κ : ℝ} {c π i : ℕ → Ω → ℝ} (hpc : ∀ t, π t = κ • c t)
    (heu : ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • (i t - 𝔼.E t (π (t + 1))))
    (t : ℕ) :
    c t = RANKCross.fg_v0 κ (eulerCoef σ lam χ) • 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • i t :=
  RANKCross.fg_euler_is 𝔼 hpc heu t

/-- Bilbiie, Ch 3, pp. 18–19: a peg is the rule `φ = 0`: the sticky-price coefficient
`1 - aκ(φ-1)` at `φ = 0` is the peg coefficient `1 + κa`. -/
theorem tfg_peg_coef (σ lam χ κ : ℝ) :
    stickyCoef σ lam χ κ 0 = RANKCross.fg_v0 κ (eulerCoef σ lam χ) := by
  unfold stickyCoef RANKCross.fg_v0
  ring

/-- Bilbiie, Ch 3, p. 19: forward guidance is still a puzzle: for `σ > 0`, `λ < 1`, `λχ < 1`,
`ε > 0` and `κ ≥ 0`, the effect `a(1+κa)ᵀε` of a cut announced for `t+T` is strictly increasing
in the horizon iff `κa > 0` (Ch 2 `fg_effect_strictMono_iff` with `σ` replaced by `a`). -/
theorem tfg_puzzle {σ lam χ κ ε : ℝ} (hσ : 0 < σ) (hlam : lam < 1) (hlc : lam * χ < 1)
    (hε : 0 < ε) (hκ : 0 ≤ κ) :
    StrictMono (fun T : ℕ => eulerCoef σ lam χ * RANKCross.fg_v0 κ (eulerCoef σ lam χ) ^ T * ε) ↔
      0 < κ * eulerCoef σ lam χ :=
  RANKCross.fg_effect_strictMono_iff ((core_eulerCoef_pos_iff hσ hlam).mpr hlc) hε hκ

/-- Bilbiie, Ch 3, p. 19 (qualification): with inverted aggregate-demand logic (`σ > 0`,
`λ < 1`, `λχ > 1`), `κ > 0` and `κa > -1`, the size `|a(1+κa)ᵀε|` of the forward-guidance
effect strictly falls with the horizon `T` (for `ε ≠ 0`): no puzzle there. -/
theorem tfg_inverted_decay {σ lam χ κ ε : ℝ} (hσ : 0 < σ) (hlam : lam < 1) (hlc : 1 < lam * χ)
    (hκ : 0 < κ) (hv : -1 < κ * eulerCoef σ lam χ) (hε : ε ≠ 0) :
    StrictAnti
      (fun T : ℕ => |eulerCoef σ lam χ * RANKCross.fg_v0 κ (eulerCoef σ lam χ) ^ T * ε|) := by
  have ha : eulerCoef σ lam χ < 0 := (core_eulerCoef_neg_iff hσ hlam).mpr hlc
  have hv0 : 0 < RANKCross.fg_v0 κ (eulerCoef σ lam χ) := by
    unfold RANKCross.fg_v0; linarith
  have hv1 : RANKCross.fg_v0 κ (eulerCoef σ lam χ) < 1 := by
    unfold RANKCross.fg_v0; nlinarith
  have hK : 0 < |eulerCoef σ lam χ| * |ε| := mul_pos (abs_pos.mpr ha.ne) (abs_pos.mpr hε)
  intro m n hmn
  simp only [abs_mul, abs_pow, abs_of_pos hv0]
  have := pow_lt_pow_right_of_lt_one₀ hv0 hv1 hmn
  nlinarith

end Bilbiie.TANK
