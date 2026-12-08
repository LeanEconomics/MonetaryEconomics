/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRRoleOfMoney.Mechanism
import NRPureCredit.PublicRecord

/-!
# Money is memory

Nosal and Rocheteau (2011), Chapter 3 "The Role of Money", Section 3.1, pp. 51–52.

The incentive-feasible set of the monetary economy equals the incentive-feasible set of the
credit economy with a public record of Chapter 2, `A^M = A^PR` (`AM_eq_APR`): money is
equivalent to a public record-keeping technology. The equivalence is complete when the public
record does not punish rejections in the DM: the value functions coincide (`vb_one_eq`,
`vsVal_eq`), the participation constraints (3.3)–(3.4) are Chapter 2's (2.3)–(2.4), the
buyer's incentive constraint (3.5) is (2.21), and the remaining monetary constraint (3.6) is
`y ≥ 0`, implied by the others (`IC_iff_PR_constraints`, `constraints_identical`). Against
Chapter 2's constraints (2.19)–(2.21), which punish rejections with autarky, the sets still
coincide (`mem_AM_iff_PR_autarky`).
-/

namespace NosalRocheteau.RoleOfMoney.MoneyIsMemory

open NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.PureCredit.Commitment NosalRocheteau.PureCredit.PublicRecord
open NosalRocheteau.RoleOfMoney.Mechanism

variable (P : DMPrefs) (E : Env.EnvParams)

/-- Nosal and Rocheteau (2011), p. 51 ("money is memory"): `A^M = A^PR`, the incentive-feasible
set of Chapter 2 (2.24) at the same `r` and `σ`. -/
theorem AM_eq_APR : AM P E = APR P E.r E.sigma := by
  rw [AM_eq_allocSet]
  rfl

/-- Nosal and Rocheteau (2011), pp. 50–52: the buyer's value of one unit of money (3.1) is the
stationary buyer value (2.1) of the public-record economy. -/
theorem vb_one_eq (q y : ℝ) : vb P E q y 1 = buyerValue P E.beta E.sigma q y := by
  simp [vb, buyerValue]

/-- Nosal and Rocheteau (2011), pp. 50–52: the seller's value (3.2) is the stationary seller
value (2.2) of the public-record economy. -/
theorem vsVal_eq (q y : ℝ) : vsVal P E q y = sellerValue P E.beta E.sigma q y := rfl

/-- Nosal and Rocheteau (2011), p. 52 ("all of the comparable incentive constraints are
identical"): (3.3) is (2.3), (3.4) is (2.4), (3.5) is (2.21), and (3.6) is `y ≥ 0`. -/
theorem IC_iff_PR_constraints (q y : ℝ) :
    IC P E (vb P E q y) (fun _ => vsVal P E q y) q y ↔
      buyerPC P E.beta (buyerValue P E.beta E.sigma q y) q y ∧
        sellerPC P E.beta (sellerValue P E.beta E.sigma q y) q y ∧
        buyerIC E.beta (buyerValue P E.beta E.sigma q y) y ∧ 0 ≤ y := by
  have h0 : vb P E q y 0 = 0 := by simp [vb]
  simp only [IC, buyerPC, sellerPC, buyerIC, h0, vb_one_eq, vsVal_eq, mul_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, by linarith, by linarith⟩

/-- Nosal and Rocheteau (2011), p. 52 (complete equivalence): for `q ≥ 0`, the monetary
constraints (3.3)–(3.6) hold iff the public-record constraints (2.3), (2.4), (2.21) hold (the
public record not punishing DM rejections). -/
theorem constraints_identical {q : ℝ} (hq : 0 ≤ q) (y : ℝ) :
    IC P E (vb P E q y) (fun _ => vsVal P E q y) q y ↔
      buyerPC P E.beta (buyerValue P E.beta E.sigma q y) q y ∧
        sellerPC P E.beta (sellerValue P E.beta E.sigma q y) q y ∧
        buyerIC E.beta (buyerValue P E.beta E.sigma q y) y := by
  rw [IC_iff_PR_constraints]
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, h3, ?_⟩
    unfold sellerPC at h2
    linarith [P.c_nonneg hq]

/-- Nosal and Rocheteau (2011), pp. 51–52: an allocation is incentive feasible with money iff it
satisfies Chapter 2's public-record constraints (2.19)–(2.21), where rejecting is punished by
autarky. -/
theorem mem_AM_iff_PR_autarky (q y : ℝ) :
    (q, y) ∈ AM P E ↔
      0 ≤ q ∧ sellerPartPR P E.beta (sellerValue P E.beta E.sigma q y) q y ∧
        buyerPartPR P E.beta (buyerValue P E.beta E.sigma q y) q y ∧
        buyerIC E.beta (buyerValue P E.beta E.sigma q y) y := by
  rw [mem_APR_iff P E.beta_pos E.beta_lt_one E.sigma_pos, AM_eq_APR]
  rfl

/-- Nosal and Rocheteau (2011), p. 52: an allocation is incentive feasible with money iff it
satisfies the public-record constraints that do not punish rejections ((2.3), (2.4), (2.21)). -/
theorem mem_AM_iff_PR_commitment (q y : ℝ) :
    (q, y) ∈ AM P E ↔
      0 ≤ q ∧ buyerPC P E.beta (buyerValue P E.beta E.sigma q y) q y ∧
        sellerPC P E.beta (sellerValue P E.beta E.sigma q y) q y ∧
        buyerIC E.beta (buyerValue P E.beta E.sigma q y) y := by
  rw [mem_APR_iff_commitment_pc P E.beta_pos E.beta_lt_one E.sigma_pos, AM_eq_APR]
  rfl

end NosalRocheteau.RoleOfMoney.MoneyIsMemory
