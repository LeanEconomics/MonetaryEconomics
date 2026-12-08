/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NREnvironment.CentralMarket
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# DM value functions given the terms of trade

Nosal and Rocheteau (2011), Ch 1 p. 15 (a buyer meets a seller with probability `σ`), used from
Ch 3 (3.19)–(3.23), pp. 55–56, and Ch 4 (4.5)–(4.10) on. Given any trading mechanism that assigns
to a buyer with money `m` the terms of trade `(q(m), d(m))` (output and payment in money), the
buyer's DM value is `V^b(m) = σ [u(q(m)) + W^b(m − d(m))] + (1 − σ) W^b(m)`; with the linear CM
value `W(m) = φ m + W(0)` (`CentralMarket.W_money_linear`) this is
`σ [u(q(m)) − φ d(m)] + φ m + W(0)` (Ch 3 (3.20)). The seller's value against a buyer offering
`(q, d)` is analogous (Ch 3 (3.21)–(3.23)). The bargaining constraints simplify the same way
(Ch 3 (3.13)–(3.17)).
-/

namespace NosalRocheteau.Environment.DecentralMarket

/-- Nosal and Rocheteau (2011), Ch 3 (3.19) and Ch 4 (4.5): the buyer's DM value given terms of
trade `q, d : ℝ → ℝ` (functions of the buyer's money holdings). -/
def Vb (σ : ℝ) (u W q d : ℝ → ℝ) (m : ℝ) : ℝ := σ * (u (q m) + W (m - d m)) + (1 - σ) * W m

/-- Nosal and Rocheteau (2011), Ch 3 (3.20) and Ch 4 (4.6): with a linear CM value function
`W(m) = φ m + W(0)`, `V^b(m) = σ [u(q(m)) − φ d(m)] + φ m + W(0)`. -/
theorem Vb_linear {σ φ : ℝ} {u W q d : ℝ → ℝ} (hW : ∀ m, W m = φ * m + W 0) (m : ℝ) :
    Vb σ u W q d m = σ * (u (q m) - φ * d m) + φ * m + W 0 := by
  unfold Vb
  rw [hW (m - d m), hW m]
  ring

/-- Nosal and Rocheteau (2011), Ch 3 (3.21) and Ch 4 (4.7): the seller's DM value with money
`m` when matched (probability `σ`) with a buyer whose terms of trade are `(q, d)`. -/
def Vs (σ : ℝ) (c Ws : ℝ → ℝ) (q d m : ℝ) : ℝ := σ * (-c q + Ws (m + d)) + (1 - σ) * Ws m

/-- Nosal and Rocheteau (2011), Ch 3 (3.22)–(3.23) and Ch 4 (4.8): with a linear CM value
`W^s(m) = φ m + W^s(0)`, `V^s(m) = σ [−c(q) + φ d] + φ m + W^s(0)`. -/
theorem Vs_linear {σ φ : ℝ} {c Ws : ℝ → ℝ} (hW : ∀ m, Ws m = φ * m + Ws 0) (q d m : ℝ) :
    Vs σ c Ws q d m = σ * (-c q + φ * d) + φ * m + Ws 0 := by
  unfold Vs
  rw [hW (m + d), hW m]
  ring

/-- Nosal and Rocheteau (2011), Ch 3 (3.14) ⇔ (3.17): with a linear seller CM value, the
seller's participation constraint `−c(q) + W^s(m_s + d) ≥ W^s(m_s)` is `φ d ≥ c(q)`,
independent of the seller's holdings. -/
theorem seller_pc_iff {φ : ℝ} {c Ws : ℝ → ℝ} (hW : ∀ m, Ws m = φ * m + Ws 0) (q d ms : ℝ) :
    Ws ms ≤ -c q + Ws (ms + d) ↔ c q ≤ φ * d := by
  rw [hW (ms + d), hW ms]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), Ch 3 (3.13) ⇔ (3.16): with a linear buyer CM value, the buyer's
bargaining objective `u(q) + W^b(m_b − d)` equals `u(q) − φ d + W^b(m_b)`, so its maximisers
do not depend on `W^b(m_b)`. -/
theorem buyer_objective_eq {φ : ℝ} {u W : ℝ → ℝ} (hW : ∀ m, W m = φ * m + W 0) (q d mb : ℝ) :
    u q + W (mb - d) = (u q - φ * d) + W mb := by
  rw [hW (mb - d), hW mb]
  ring

/-- Nosal and Rocheteau (2011), Ch 3 (3.19)–(3.20): the gain from DM trade is the buyer's
match surplus weighted by `σ`: `V^b(m) − W^b(m) = σ [u(q(m)) − φ d(m)]`. -/
theorem Vb_sub_W {σ φ : ℝ} {u W q d : ℝ → ℝ} (hW : ∀ m, W m = φ * m + W 0) (m : ℝ) :
    Vb σ u W q d m - W m = σ * (u (q m) - φ * d m) := by
  rw [Vb_linear hW m, hW m]
  ring

end NosalRocheteau.Environment.DecentralMarket
