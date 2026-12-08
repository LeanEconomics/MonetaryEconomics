import NREnvironment.Allocations
import NREnvironment.Env
import NREnvironment.Examples
import Mathlib.Tactic.LinearCombination
import NREnvironment.CentralMarket
import NREnvironment.DecentralMarket
import NREnvironment.DiscreteConcave
import NRMoneyInEquilibrium.TakeItOrLeaveIt
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import NRPureCredit.PublicRecord
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Money is memory: the incentive-feasible set of a monetary mechanism

Nosal and Rocheteau (2011), Chapter 3 "The Role of Money", Section 3.1 "Money Is Memory",
pp. 48–52, eqs. (3.1)–(3.8).

Buyers and sellers cannot commit and there is no record keeping. Each buyer is endowed with one
unit of indivisible fiat money. A mechanism maps the holdings `(m_b, m_s) ∈ ℕ²` of a match into
an allocation `[(q, d^am), (y, d^pm)]`: the seller produces `q` in the day for `d^am` units of
money, the buyer produces `y` at night for `d^pm` units. The transfers must be feasible,
`−m_s ≤ d^am ≤ m_b` and `−m_b + d^am ≤ d^pm ≤ m_s + d^am` (p. 49), which says exactly that no
agent ever holds negative money (`transferFeasible_iff`); transfers are integers, not naturals,
because `d^am` may be negative (printed error, `transferFeasible_neg`).

The mechanism proposing `[(q, 1), (y, 1)]` to buyers with money (and no trade otherwise) has the
value functions (3.1)–(3.2), whose solutions are the closed forms `V^b(m) = σ(u(q) − y)/(1 − β)`
for `m ≥ 1`, `V^b(0) = 0`, and `V^s(m) = σ(−c(q) + y)/(1 − β)` (`buyerBellman_iff`,
`sellerBellman_iff`). The printed (3.2) has the buyer's value `V^b` in the seller's
continuation; with it the printed closed form is not a solution (`printed_eq_3_2_fails`).

Incentive feasibility (3.3)–(3.6) reduces to (3.4) and (3.7), so the incentive-feasible set is
`A^M = {(q, y) : c(q) ≤ y ≤ σ/(r + σ) · u(q)}` (3.8) (`AM_eq_allocSet`). Without money the
incentive-feasible set is autarky `{(0, 0)}` (`noMoneySet_eq`), so money is essential: `A^M`
strictly contains it and contains allocations that both buyers and sellers strictly prefer to
autarky (`money_essential`). Two parameter instances with `u = 2√q`, `c = q` are provided, one
with `σ/(r + σ) = 2/3` and one with `σ/(r + σ) = 1/3`.

The identification `A^M = A^PR` with the public-record set of Chapter 2 ("money is memory",
p. 51) is not stated here.
-/

namespace NosalRocheteau.RoleOfMoney.Mechanism

open NosalRocheteau.Environment NosalRocheteau.Environment.Prefs

/-- Nosal and Rocheteau (2011), p. 49: the transfers `d^am, d^pm ∈ ℤ` of an allocation
`[(q, d^am), (y, d^pm)]` proposed to a match with holdings `(m_b, m_s)` are feasible when
`−m_s ≤ d^am ≤ m_b` and `−m_b + d^am ≤ d^pm ≤ m_s + d^am`. -/
def TransferFeasible (mb ms : ℕ) (dam dpm : ℤ) : Prop :=
  -(ms : ℤ) ≤ dam ∧ dam ≤ mb ∧ -(mb : ℤ) + dam ≤ dpm ∧ dpm ≤ ms + dam

/-- Nosal and Rocheteau (2011), p. 49 ("agents cannot be asked to transfer more money than they
hold"): the transfers are feasible iff both agents hold nonnegative money after the day trade
and after the night trade. -/
theorem transferFeasible_iff (mb ms : ℕ) (dam dpm : ℤ) :
    TransferFeasible mb ms dam dpm ↔
      0 ≤ (mb : ℤ) - dam ∧ 0 ≤ (ms : ℤ) + dam ∧ 0 ≤ (mb : ℤ) - dam + dpm ∧
        0 ≤ (ms : ℤ) + dam - dpm := by
  unfold TransferFeasible
  omega

/-- Nosal and Rocheteau (2011), p. 49: the allocation `[(q, 1), (y, 1)]` is feasible for a buyer
holding `m_b ≥ 1`, whatever the seller holds. -/
theorem transferFeasible_one_one {mb : ℕ} (ms : ℕ) (h : 1 ≤ mb) : TransferFeasible mb ms 1 1 := by
  unfold TransferFeasible
  omega

/-- Nosal and Rocheteau (2011), p. 49: the no-trade allocation `[(0, 0), (0, 0)]` is always
feasible. -/
theorem transferFeasible_zero (mb ms : ℕ) : TransferFeasible mb ms 0 0 := by
  unfold TransferFeasible
  omega

/-- Nosal and Rocheteau (2011), p. 49 (printed error: "`d^am ∈ ℕ`"): the feasibility constraint
admits negative transfers; with `m_b = 0`, `m_s = 1` the transfers `d^am = d^pm = −1` are
feasible, so the transfers must range over `ℤ`. -/
theorem transferFeasible_neg : TransferFeasible 0 1 (-1) (-1) ∧ (-1 : ℤ) < 0 := by
  unfold TransferFeasible
  omega

/-- Nosal and Rocheteau (2011), p. 49 (Figure 3.1): under `[(q, 1), (y, 1)]` the buyer's holdings
are the same at the end of the period, `m − 1 + 1 = m`. -/
theorem holdings_restored {m : ℕ} (h : 1 ≤ m) : m - 1 + 1 = m := Nat.sub_add_cancel h

variable (P : DMPrefs) (E : Env.EnvParams)

/-- Nosal and Rocheteau (2011), eq. (3.1), p. 49: `V` solves the buyer's Bellman equation of the
mechanism proposing `[(q, 1), (y, 1)]` to buyers with money and no trade to buyers without:
`V(0) = σ[u(0) − 0 + βV(0)] + (1 − σ)βV(0)` and, for `m ≥ 1`,
`V(m) = σ[u(q) − y + βV(m − 1 + 1)] + (1 − σ)βV(m)`. -/
def BuyerBellman (q y : ℝ) (V : ℕ → ℝ) : Prop :=
  V 0 = E.sigma * (P.u 0 - 0 + E.beta * V 0) + (1 - E.sigma) * E.beta * V 0 ∧
    ∀ m : ℕ, 1 ≤ m →
      V m = E.sigma * (P.u q - y + E.beta * V (m - 1 + 1)) + (1 - E.sigma) * E.beta * V m

/-- Nosal and Rocheteau (2011), eq. (3.2), p. 50, corrected (the continuation of a seller is
`V^s`, not `V^b`): `V(m) = σ[−c(q) + y + βV(m + 1 − 1)] + (1 − σ)βV(m)` for all `m`. -/
def SellerBellman (q y : ℝ) (V : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, V m = E.sigma * (-P.c q + y + E.beta * V (m + 1 - 1)) + (1 - E.sigma) * E.beta * V m

/-- Nosal and Rocheteau (2011), eq. (3.2) as printed, p. 50: the seller's continuation is
written with the buyer's value `V^b`. -/
def PrintedSellerBellman (q y : ℝ) (Vb Vs : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, Vs m = E.sigma * (-P.c q + y + E.beta * Vb (m + 1 - 1)) + (1 - E.sigma) * E.beta * Vs m

/-- Nosal and Rocheteau (2011), p. 50: the closed-form buyer value, `V^b(0) = 0` and
`V^b(m) = σ(u(q) − y)/(1 − β)` for `m ≥ 1`. -/
noncomputable def vb (q y : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else E.sigma * (P.u q - y) / (1 - E.beta)

/-- Nosal and Rocheteau (2011), p. 50: the closed-form seller value `σ(−c(q) + y)/(1 − β)`, the
same for all holdings. -/
noncomputable def vsVal (q y : ℝ) : ℝ := E.sigma * (-P.c q + y) / (1 - E.beta)

/-- Nosal and Rocheteau (2011), (3.1)–(3.2), p. 50: the stationary recursion
`V = σ(s + βV) + (1 − σ)βV` holds iff `V = σ s/(1 − β)`. -/
theorem stationary_iff (s V : ℝ) :
    V = E.sigma * (s + E.beta * V) + (1 - E.sigma) * E.beta * V ↔
      V = E.sigma * s / (1 - E.beta) := by
  have hne : (1 : ℝ) - E.beta ≠ 0 := by linarith [E.beta_lt_one]
  rw [eq_div_iff hne]
  constructor <;> intro h <;> linear_combination h

/-- Nosal and Rocheteau (2011), eq. (3.1), p. 50: the buyer's Bellman equation has exactly one
solution, the closed form `V^b(m) = σ(u(q) − y)/(1 − β)` for `m ≥ 1` and `V^b(0) = 0` (a buyer
without money is in autarky forever). -/
theorem buyerBellman_iff (q y : ℝ) (V : ℕ → ℝ) :
    BuyerBellman P E q y V ↔ ∀ m, V m = vb P E q y m := by
  unfold BuyerBellman vb
  constructor
  · rintro ⟨h0, h⟩ m
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have := (stationary_iff E 0 (V 0)).mp (by rw [P.u_zero] at h0; simpa using h0)
      simpa using this
    · have h1 := h m hm
      rw [Nat.sub_add_cancel hm] at h1
      simp only [hm.ne', ↓reduceIte]
      exact (stationary_iff E _ _).mp h1
  · intro h
    refine ⟨?_, fun m hm => ?_⟩
    · rw [h 0, P.u_zero]
      simp
    · rw [Nat.sub_add_cancel hm]
      have := h m
      simp only [show m ≠ 0 by omega, ↓reduceIte] at this
      exact (stationary_iff E _ _).mpr this

/-- Nosal and Rocheteau (2011), eq. (3.2) (corrected), p. 50: the seller's Bellman equation has
exactly one solution, the constant `V^s(m) = σ(−c(q) + y)/(1 − β)`. -/
theorem sellerBellman_iff (q y : ℝ) (V : ℕ → ℝ) :
    SellerBellman P E q y V ↔ ∀ m, V m = vsVal P E q y := by
  unfold SellerBellman vsVal
  refine forall_congr' fun m => ?_
  rw [Nat.add_sub_cancel]
  exact stationary_iff E _ _

/-- Nosal and Rocheteau (2011), eq. (3.2) as printed, p. 50 (counterexample): with `u = 2√q`,
`c = q`, `β = σ = 1/2` and `q = y = 1`, the printed closed forms `V^b(1) = σ(u(q) − y)/(1 − β)`
and `V^s = σ(−c(q) + y)/(1 − β)` do not solve the printed seller equation (which uses `V^b` in the
seller's continuation). -/
theorem printed_eq_3_2_fails (E' : Env.EnvParams) (hβ : E'.beta = 1 / 2) (hσ : E'.sigma = 1 / 2) :
    ¬ PrintedSellerBellman Examples.sqrtLinear E' 1 1 (vb Examples.sqrtLinear E' 1 1)
      (fun _ => vsVal Examples.sqrtLinear E' 1 1) := by
  intro h
  have h1 := h 1
  have hu : Examples.sqrtLinear.u 1 = 2 := by
    change 2 * Real.sqrt 1 = 2
    simp
  have hc : Examples.sqrtLinear.c 1 = 1 := rfl
  simp only [vb, vsVal, hu, hc, hβ, hσ] at h1
  norm_num at h1

/-- Nosal and Rocheteau (2011), eqs. (3.3)–(3.6), pp. 50–51: the participation constraints
(3.3)–(3.4) and incentive-compatibility constraints (3.5)–(3.6) of `[(q, 1), (y, 1)]` given value
functions `V^b`, `V^s`. -/
def IC (Vb Vs : ℕ → ℝ) (q y : ℝ) : Prop :=
  E.beta * Vb 1 ≤ P.u q - y + E.beta * Vb 1 ∧
    E.beta * Vs 0 ≤ -P.c q + y + E.beta * Vs 0 ∧
    E.beta * Vb 0 ≤ -y + E.beta * Vb 1 ∧
    E.beta * Vs 1 ≤ y + E.beta * Vs 0

/-- Nosal and Rocheteau (2011), eq. (3.8), p. 51: the incentive-feasible allocations of the
monetary economy, `(q, y) ∈ ℝ²₊` satisfying (3.3)–(3.6) with the value functions (3.1)–(3.2). -/
def AM : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ IC P E (vb P E x.1 x.2) (fun _ => vsVal P E x.1 x.2) x.1 x.2}

/-- Nosal and Rocheteau (2011), pp. 50–51: the constraints (3.3)–(3.6) evaluated at any
solutions of the Bellman equations (3.1)–(3.2) are those evaluated at the closed forms. -/
theorem IC_iff_of_bellman {q y : ℝ} {Vb Vs : ℕ → ℝ} (hb : BuyerBellman P E q y Vb)
    (hs : SellerBellman P E q y Vs) :
    IC P E Vb Vs q y ↔ IC P E (vb P E q y) (fun _ => vsVal P E q y) q y := by
  have e1 : Vb = vb P E q y := funext ((buyerBellman_iff P E q y Vb).mp hb)
  have e2 : Vs = fun _ => vsVal P E q y := funext ((sellerBellman_iff P E q y Vs).mp hs)
  rw [e1, e2]

/-- Nosal and Rocheteau (2011), eq. (3.3), p. 50: the buyer accepts iff `y ≤ u(q)`. -/
theorem eq_3_3_iff (v q y : ℝ) :
    E.beta * v ≤ P.u q - y + E.beta * v ↔ y ≤ P.u q := by
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), eq. (3.4), p. 50: the seller accepts iff `c(q) ≤ y`. -/
theorem eq_3_4_iff (v q y : ℝ) :
    E.beta * v ≤ -P.c q + y + E.beta * v ↔ P.c q ≤ y := by
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 51: the participation constraints (3.3)–(3.4) imply
`c(q) ≤ y ≤ u(q)` (nonnegative surpluses). -/
theorem c_le_le_u_of_pc {Vb Vs : ℕ → ℝ} {q y : ℝ} (h : IC P E Vb Vs q y) :
    P.c q ≤ y ∧ y ≤ P.u q :=
  ⟨(eq_3_4_iff P E _ q y).mp h.2.1, (eq_3_3_iff P E _ q y).mp h.1⟩

/-- Nosal and Rocheteau (2011), eq. (3.6), p. 51: with the constant seller value (3.2), the seller
gives up his unit of money at night iff `y ≥ 0`. -/
theorem eq_3_6_iff (q y : ℝ) :
    E.beta * vsVal P E q y ≤ y + E.beta * vsVal P E q y ↔ 0 ≤ y := by
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 51: (3.6) holds whenever (3.4) holds (`q ≥ 0`). -/
theorem eq_3_6_of_eq_3_4 {q y : ℝ} (hq : 0 ≤ q)
    (h : E.beta * vsVal P E q y ≤ -P.c q + y + E.beta * vsVal P E q y) :
    E.beta * vsVal P E q y ≤ y + E.beta * vsVal P E q y := by
  have := P.c_nonneg hq
  linarith

/-- Nosal and Rocheteau (2011), eq. (3.7), p. 51: with the value function (3.1), the buyer's
incentive constraint (3.5), `−y + βV^b(1) ≥ βV^b(0) = 0`, is `y ≤ σ/(r + σ) · u(q)`. -/
theorem eq_3_7 (q y : ℝ) :
    E.beta * vb P E q y 0 ≤ -y + E.beta * vb P E q y 1 ↔ y ≤ E.kPR * P.u q := by
  have h := Env.le_beta_value_iff (s := P.u q) (y := y) E.beta_pos E.beta_lt_one E.sigma_pos
  simp only [vb, ↓reduceIte, one_ne_zero, mul_zero]
  rw [Env.EnvParams.kPR, Env.EnvParams.r, ← h]
  constructor <;> intro h' <;> linarith

/-- Nosal and Rocheteau (2011), p. 51: (3.3) holds whenever (3.5) holds (`q ≥ 0`). -/
theorem eq_3_3_of_eq_3_5 {q y : ℝ} (hq : 0 ≤ q)
    (h : E.beta * vb P E q y 0 ≤ -y + E.beta * vb P E q y 1) :
    E.beta * vb P E q y 1 ≤ P.u q - y + E.beta * vb P E q y 1 := by
  rw [eq_3_7] at h
  rw [eq_3_3_iff]
  have hk := E.kPR_mem_Ioo
  have hu := P.u_nonneg hq
  nlinarith [hk.2]

/-- Nosal and Rocheteau (2011), eq. (3.8), p. 51: the incentive-feasible set of the monetary
economy is `A^M = {(q, y) ∈ ℝ²₊ : c(q) ≤ y ≤ σ/(r + σ) · u(q)}`. -/
theorem AM_eq_allocSet : AM P E = Allocations.allocSet P E.kPR := by
  ext ⟨q, y⟩
  simp only [AM, IC, Allocations.allocSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hq, _, _, h4, h5, _⟩
    exact ⟨hq, (eq_3_4_iff P E _ q y).mp h4, (eq_3_7 P E q y).mp h5⟩
  · rintro ⟨hq, hc, hk⟩
    have hy : 0 ≤ y := (P.c_nonneg hq).trans hc
    have h5 := (eq_3_7 P E q y).mpr hk
    exact ⟨hq, hy, eq_3_3_of_eq_3_5 P E hq h5, (eq_3_4_iff P E _ q y).mpr hc, h5,
      (eq_3_6_iff P E q y).mpr hy⟩

/-- Nosal and Rocheteau (2011), p. 51: `A^M` is described by (3.4) and (3.5) alone. -/
theorem mem_AM_iff (q y : ℝ) :
    (q, y) ∈ AM P E ↔ 0 ≤ q ∧ E.beta * vsVal P E q y ≤ -P.c q + y + E.beta * vsVal P E q y ∧
      E.beta * vb P E q y 0 ≤ -y + E.beta * vb P E q y 1 := by
  rw [AM_eq_allocSet]
  simp only [Allocations.allocSet, Set.mem_ofPred_eq, eq_3_4_iff,
    eq_3_7]

/-- Nosal and Rocheteau (2011), p. 51 (no money): without commitment and record keeping the
continuation values `V^b`, `V^s` do not depend on the current trade; the constraints of an
allocation `(q, y)`: the two participation constraints and the night incentive constraints. -/
def NoMoneyIF (Vb Vs q y : ℝ) : Prop :=
  0 ≤ q ∧ E.beta * Vb ≤ P.u q - y + E.beta * Vb ∧ E.beta * Vs ≤ -P.c q + y + E.beta * Vs ∧
    E.beta * Vb ≤ -y + E.beta * Vb ∧ E.beta * Vs ≤ y + E.beta * Vs

/-- Nosal and Rocheteau (2011), p. 51: the incentive-feasible set without money. -/
def noMoneySet (Vb Vs : ℝ) : Set (ℝ × ℝ) := {x | NoMoneyIF P E Vb Vs x.1 x.2}

/-- Nosal and Rocheteau (2011), p. 51: without money, commitment or record keeping, the only
incentive-feasible allocation is autarky: the buyer reneges on any `y > 0`, and then the seller
produces nothing. -/
theorem noMoneySet_eq (Vb Vs : ℝ) : noMoneySet P E Vb Vs = {((0 : ℝ), (0 : ℝ))} := by
  ext ⟨q, y⟩
  simp only [noMoneySet, NoMoneyIF, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hq, _, hs, hb, _⟩
    have hy : y ≤ 0 := by linarith
    have hc : P.c q ≤ 0 := by linarith
    have hq0 : q = 0 := by
      by_contra hne
      exact absurd hc (not_le.mpr (P.c_pos (lt_of_le_of_ne hq (Ne.symm hne))))
    subst hq0
    have : 0 ≤ y := by rw [P.c_zero] at hc; linarith
    exact ⟨rfl, le_antisymm hy this⟩
  · rintro ⟨rfl, rfl⟩
    simp [P.u_zero, P.c_zero]

/-- Nosal and Rocheteau (2011), p. 51 ("money is essential"): the set of incentive-feasible
allocations with money strictly contains the set without money, and contains an allocation that
gives both the buyer and the seller a strictly positive surplus per match and lifetime value
strictly above autarky (`0`). -/
theorem money_essential (Vb Vs : ℝ) :
    noMoneySet P E Vb Vs ⊂ AM P E ∧
      ∃ x ∈ AM P E, 0 < P.u x.1 - x.2 ∧ 0 < x.2 - P.c x.1 ∧
        0 < vb P E x.1 x.2 1 ∧ 0 < vsVal P E x.1 x.2 := by
  have hk := E.kPR_mem_Ioo
  refine ⟨?_, ?_⟩
  · rw [noMoneySet_eq, AM_eq_allocSet]
    exact (Allocations.singleton_ssubset_allocSet_iff P _).mpr hk.1
  · obtain ⟨x, hx, hb, hs⟩ := Allocations.exists_pareto_improving P hk.1 hk.2.le
    have h1 : 0 < 1 - E.beta := by linarith [E.beta_lt_one]
    have hσ := E.sigma_pos
    refine ⟨x, by rw [AM_eq_allocSet]; exact hx, hb, hs, ?_, ?_⟩
    · simp only [vb, one_ne_zero, ↓reduceIte]
      positivity
    · simp only [vsVal]
      have : 0 < -P.c x.1 + x.2 := by linarith
      positivity

/-- Nosal and Rocheteau (2011), Ch 3 parameters: `β = 2/3`, `σ = 1`, so `r = 1/2` and
`σ/(r + σ) = 2/3`. -/
noncomputable def envPatient : Env.EnvParams where
  beta := 2 / 3
  sigma := 1
  beta_pos := by norm_num
  beta_lt_one := by norm_num
  sigma_pos := by norm_num
  sigma_le_one := le_rfl

/-- Nosal and Rocheteau (2011), Ch 3 parameters: `β = 1/2`, `σ = 1/2`, so `r = 1` and
`σ/(r + σ) = 1/3`. -/
noncomputable def envImpatient : Env.EnvParams where
  beta := 1 / 2
  sigma := 1 / 2
  beta_pos := by norm_num
  beta_lt_one := by norm_num
  sigma_pos := by norm_num
  sigma_le_one := by norm_num

/-- Nosal and Rocheteau (2011), (3.8): for `envPatient`, `r = 1/2` and `σ/(r + σ) = 2/3`. -/
theorem envPatient_kPR : envPatient.r = 1 / 2 ∧ envPatient.kPR = 2 / 3 := by
  simp only [Env.EnvParams.kPR, Env.EnvParams.r, Env.rate, envPatient]
  norm_num

/-- Nosal and Rocheteau (2011), (3.8): for `envImpatient`, `r = 1` and `σ/(r + σ) = 1/3`. -/
theorem envImpatient_kPR : envImpatient.r = 1 ∧ envImpatient.kPR = 1 / 3 := by
  simp only [Env.EnvParams.kPR, Env.EnvParams.r, Env.rate, envImpatient]
  norm_num

/-- Nosal and Rocheteau (2011), (3.8) and p. 59: with `u = 2√q`, `c = q` and
`σ/(r + σ) = 2/3`, the efficient allocation `q* = 1` is incentive feasible, e.g. `(1, 1) ∈ A^M`. -/
theorem qstar_mem_AM_envPatient : (Examples.sqrtLinear.qstar, (1 : ℝ)) ∈ AM Examples.sqrtLinear
    envPatient := by
  rw [AM_eq_allocSet, Examples.sqrtLinear_qstar, envPatient_kPR.2]
  refine ⟨zero_le_one, le_rfl, ?_⟩
  change (1 : ℝ) ≤ 2 / 3 * (2 * Real.sqrt 1)
  norm_num

/-- Nosal and Rocheteau (2011), (3.8) and p. 59: with `u = 2√q`, `c = q` and
`σ/(r + σ) = 1/3`, no allocation with `q = q* = 1` is incentive feasible. -/
theorem qstar_not_mem_AM_envImpatient (y : ℝ) :
    (Examples.sqrtLinear.qstar, y) ∉ AM Examples.sqrtLinear envImpatient := by
  rw [AM_eq_allocSet, Examples.sqrtLinear_qstar, envImpatient_kPR.2]
  rintro ⟨_, hc, hu⟩
  change (1 : ℝ) ≤ y at hc
  change y ≤ 1 / 3 * (2 * Real.sqrt 1) at hu
  norm_num at hu
  linarith

end NosalRocheteau.RoleOfMoney.Mechanism

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Decentralising allocations with indivisible money

Nosal and Rocheteau (2011), Chapter 3 "The Role of Money", Section 3.2 "Decentralizing
Allocations", pp. 52–57, eqs. (3.9)–(3.26).

Money is indivisible: holdings are in `ℕ`, embedded in `ℝ` as `natH` so that the Environment
core (`CentralMarket`, `DecentralMarket`) applies directly. In the competitive night market at
price `φ` the CM value functions are linear, `W(m) = φ m + W(0)`, and the choice of `m'` does
not depend on `m` (3.11)–(3.12) (`W_linear_nat`, `cmArgmax_indep_nat`, attained by
`exists_cm_choice_nat`).

The buyer's take-it-or-leave-it offer (3.13)–(3.15), with integer transfers
`−m_s ≤ d ≤ m_b`, is equivalent to the reduced problem (3.16)–(3.18) (`isOffer_iff`); the seller's
participation constraint binds (`pc_binds`). When `φ > 0`, `d ≥ 0` (`d_nonneg`), the offers are
exactly `(c⁻¹(φ d), d)` with `d ∈ {0, …, m_b}` maximising `u ∘ c⁻¹(φ d) − φ d`, and they do not
depend on the seller's money (`isROffer_iff`, `isROffer_indep_ms`). At `φ = 0` the printed claim
"`d < 0` is impossible" fails (`isOffer_neg_phi_zero`).

The DM value of a buyer is (3.20) `V^b(m) = σ S(m) + φ m + W^b(0)` with
`S(m) = max_{d ≤ m} [u ∘ c⁻¹(φ d) − φ d]` (`eq_3_20`); a seller facing any finitely supported
distribution of buyers gets (3.22)–(3.23) `V^s(m) = φ m + W^s(0)` (`eq_3_22`, `eq_3_23`).
Sellers hold no money (3.24), uniquely when `φ > 0` (`seller_isMaxOn_iff`), and then
`V^s(0) = W^s(0) = 0` (`seller_values_zero`). The buyer's choice is (3.25)
(`buyer_isMaxOn_iff`); he spends all his money (`spend_all`), so (3.25) and (3.26) have the
same solutions (`obj_isMax_iff_G`). The objective `G(m) = −rφ m + σ[u ∘ c⁻¹(φ m) − φ m]` is
strictly concave on `ℝ₊` with a unique maximiser `m* > 0` (`G_strictConcaveOn`,
`existsUnique_mstar`, `mstar_pos`), and every integer solution is `⌊m*⌋` or `⌊m*⌋ + 1`
(`nat_maximiser_mem_floor`).
-/

namespace NosalRocheteau.RoleOfMoney.Decentralised

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.Environment.CentralMarket NosalRocheteau.MoneyInEquilibrium

/-- Nosal and Rocheteau (2011), p. 52: indivisible money holdings `ℕ`, as a subset of `ℝ`. -/
def natH : Set ℝ := Set.range (Nat.cast : ℕ → ℝ)

/-- Nosal and Rocheteau (2011), p. 52: `0 ∈ ℕ`, so the holdings set is nonempty. -/
theorem natH_nonempty : natH.Nonempty := ⟨0, 0, Nat.cast_zero⟩

/-- Nosal and Rocheteau (2011), eqs. (3.11)–(3.12), pp. 53–55: with holdings in `ℕ`, if the
continuation objective `−φ m' + β V(m')` is bounded above, the CM value is linear,
`W(m) = φ m + W(0)`. -/
theorem W_linear_nat {φ β : ℝ} {V : ℝ → ℝ} (hb : BddAbove (contObj (fun m => φ * m) β V '' natH))
    (m : ℝ) : W natH (fun m => φ * m) β V m = φ * m + W natH (fun m => φ * m) β V 0 :=
  W_money_linear natH_nonempty hb m

/-- Nosal and Rocheteau (2011), p. 53: the optimal CM holdings `m' ∈ ℕ` are the same whatever
money `m` the agent brings into the CM. -/
theorem cmArgmax_indep_nat {φ β : ℝ} {V : ℝ → ℝ}
    (hb : BddAbove (contObj (fun m => φ * m) β V '' natH)) (a b : ℝ) :
    cmArgmax natH (fun m => φ * m) β V a = cmArgmax natH (fun m => φ * m) β V b :=
  cmArgmax_indep natH_nonempty hb a b

/-- Nosal and Rocheteau (2011), (3.11), p. 53: if `φ > 0`, `β ≥ 0` and `V` is bounded above on
`ℕ`, the CM choice over `m' ∈ ℕ` is attained, and every agent's optimal set is nonempty. -/
theorem exists_cm_choice_nat {φ β B : ℝ} {V : ℝ → ℝ} (hφ : 0 < φ) (hβ : 0 ≤ β)
    (hV : ∀ n : ℕ, V n ≤ B) (a : ℝ) : (cmArgmax natH (fun m => φ * m) β V a).Nonempty := by
  obtain ⟨n, hn⟩ := exists_isMaxOn_nat hφ hβ hV
  have hb : BddAbove (contObj (fun m => φ * m) β V '' natH) := by
    refine ⟨contObj (fun m => φ * m) β V n, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hn hx
  rw [cmArgmax_eq natH_nonempty hb a]
  exact ⟨n, ⟨n, rfl⟩, hn⟩

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), eqs. (3.14)–(3.15), p. 55: an offer `(q, d) ∈ ℝ × ℤ` of a buyer
with `m_b` units to a seller with `m_s` units is feasible when `q ≥ 0`, `−m_s ≤ d ≤ m_b` and the
seller accepts, `−c(q) + W^s(m_s + d) ≥ W^s(m_s)`. -/
def Feasible (Ws : ℝ → ℝ) (mb ms : ℕ) (o : ℝ × ℤ) : Prop :=
  0 ≤ o.1 ∧ -(ms : ℤ) ≤ o.2 ∧ o.2 ≤ mb ∧ Ws ms ≤ -P.c o.1 + Ws ((ms : ℝ) + (o.2 : ℝ))

/-- Nosal and Rocheteau (2011), eqs. (3.13)–(3.15), p. 55: `o` solves the buyer's
take-it-or-leave-it problem `max u(q) + W^b(m_b − d)` over feasible offers. -/
def IsOffer (Wb Ws : ℝ → ℝ) (mb ms : ℕ) (o : ℝ × ℤ) : Prop :=
  Feasible P Ws mb ms o ∧ ∀ o', Feasible P Ws mb ms o' →
    P.u o'.1 + Wb ((mb : ℝ) - (o'.2 : ℝ)) ≤ P.u o.1 + Wb ((mb : ℝ) - (o.2 : ℝ))

/-- Nosal and Rocheteau (2011), eqs. (3.17)–(3.18), p. 55: an offer of the reduced problem:
`q ≥ 0`, `−m_s ≤ d ≤ m_b` and `−c(q) + φ d = 0`. -/
def RFeasible (φ : ℝ) (mb ms : ℕ) (o : ℝ × ℤ) : Prop :=
  0 ≤ o.1 ∧ -(ms : ℤ) ≤ o.2 ∧ o.2 ≤ mb ∧ -P.c o.1 + φ * (o.2 : ℝ) = 0

/-- Nosal and Rocheteau (2011), eqs. (3.16)–(3.18), p. 55: `o` solves the reduced problem
`max u(q) − φ d` subject to `−c(q) + φ d = 0` and `−m_s ≤ d ≤ m_b`. -/
def IsROffer (φ : ℝ) (mb ms : ℕ) (o : ℝ × ℤ) : Prop :=
  RFeasible P φ mb ms o ∧ ∀ o', RFeasible P φ mb ms o' →
    P.u o'.1 - φ * (o'.2 : ℝ) ≤ P.u o.1 - φ * (o.2 : ℝ)

variable {P}

/-- Nosal and Rocheteau (2011), eq. (3.14) ⇔ (3.17), p. 55: with a linear seller CM value the
participation constraint is `c(q) ≤ φ d`. -/
theorem feasible_iff {φ : ℝ} {Ws : ℝ → ℝ} (hWs : ∀ m, Ws m = φ * m + Ws 0) (mb ms : ℕ)
    (o : ℝ × ℤ) : Feasible P Ws mb ms o ↔
      0 ≤ o.1 ∧ -(ms : ℤ) ≤ o.2 ∧ o.2 ≤ mb ∧ P.c o.1 ≤ φ * (o.2 : ℝ) := by
  unfold Feasible
  rw [DecentralMarket.seller_pc_iff hWs]

/-- Nosal and Rocheteau (2011), p. 55 ("an optimal offer is such that this constraint holds at
equality"): at a solution of (3.13)–(3.15) the seller's participation constraint binds,
`c(q) = φ d`. -/
theorem pc_binds {φ : ℝ} {Wb Ws : ℝ → ℝ} (hWs : ∀ m, Ws m = φ * m + Ws 0) {mb ms : ℕ}
    {o : ℝ × ℤ} (h : IsOffer P Wb Ws mb ms o) : P.c o.1 = φ * (o.2 : ℝ) := by
  obtain ⟨hf, hopt⟩ := h
  obtain ⟨hq, h1, h2, hpc⟩ := (feasible_iff hWs mb ms o).mp hf
  by_contra hne
  have hlt : P.c o.1 < φ * (o.2 : ℝ) := lt_of_le_of_ne hpc hne
  have hz : 0 ≤ φ * (o.2 : ℝ) := (P.c_nonneg hq).trans hpc
  have hq' : o.1 < P.cinv (φ * (o.2 : ℝ)) := (P.lt_cinv_iff hz hq).mpr hlt
  have hf' : Feasible P Ws mb ms (P.cinv (φ * (o.2 : ℝ)), o.2) :=
    (feasible_iff hWs mb ms _).mpr ⟨P.cinv_nonneg _, h1, h2, (P.c_cinv hz).le⟩
  have h3 := hopt _ hf'
  have hu := P.u_strictMonoOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr (P.cinv_nonneg _)) hq'
  simp only at h3
  linarith

/-- Nosal and Rocheteau (2011), eqs. (3.13)–(3.15) ⇔ (3.16)–(3.18), p. 55: with linear CM
values the buyer's take-it-or-leave-it problem and the reduced problem have the same solutions. -/
theorem isOffer_iff {φ : ℝ} {Wb Ws : ℝ → ℝ} (hWb : ∀ m, Wb m = φ * m + Wb 0)
    (hWs : ∀ m, Ws m = φ * m + Ws 0) (mb ms : ℕ) (o : ℝ × ℤ) :
    IsOffer P Wb Ws mb ms o ↔ IsROffer P φ mb ms o := by
  constructor
  · intro h
    have hb := pc_binds hWs h
    obtain ⟨hf, hopt⟩ := h
    obtain ⟨hq, h1, h2, -⟩ := (feasible_iff hWs mb ms o).mp hf
    refine ⟨⟨hq, h1, h2, by linarith⟩, fun o' ⟨hq', h1', h2', hb'⟩ => ?_⟩
    have hf' : Feasible P Ws mb ms o' :=
      (feasible_iff hWs mb ms o').mpr ⟨hq', h1', h2', by linarith⟩
    have h3 := hopt o' hf'
    rw [DecentralMarket.buyer_objective_eq hWb, DecentralMarket.buyer_objective_eq hWb] at h3
    linarith
  · rintro ⟨⟨hq, h1, h2, hb⟩, hopt⟩
    refine ⟨(feasible_iff hWs mb ms o).mpr ⟨hq, h1, h2, by linarith⟩, fun o' hf' => ?_⟩
    obtain ⟨hq', h1', h2', hpc'⟩ := (feasible_iff hWs mb ms o').mp hf'
    have hz : 0 ≤ φ * (o'.2 : ℝ) := (P.c_nonneg hq').trans hpc'
    have hle : o'.1 ≤ P.cinv (φ * (o'.2 : ℝ)) := by
      by_contra hlt
      push Not at hlt
      have := (P.cinv_lt_iff hz hq').mp hlt
      linarith
    have hu := P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq')
      (Set.mem_Ici.mpr (P.cinv_nonneg _)) hle
    have hr := hopt (P.cinv (φ * (o'.2 : ℝ)), o'.2)
      ⟨P.cinv_nonneg _, h1', h2', by simp only; rw [P.c_cinv hz]; ring⟩
    simp only at hr
    rw [DecentralMarket.buyer_objective_eq hWb, DecentralMarket.buyer_objective_eq hWb]
    linarith

/-- Nosal and Rocheteau (2011), p. 55 (with the missing hypothesis `φ > 0`): any offer
satisfying (3.17) has `d ≥ 0`. -/
theorem d_nonneg {φ : ℝ} (hφ : 0 < φ) {mb ms : ℕ} {o : ℝ × ℤ} (h : RFeasible P φ mb ms o) :
    0 ≤ o.2 := by
  obtain ⟨hq, -, -, hb⟩ := h
  have h1 : 0 ≤ φ * (o.2 : ℝ) := by linarith [P.c_nonneg hq]
  have h2 : (0 : ℝ) ≤ (o.2 : ℝ) := (mul_nonneg_iff_of_pos_left hφ).mp h1
  exact_mod_cast h2

/-- Nosal and Rocheteau (2011), p. 55 ("a solution … cannot be such that `d < 0`", printed
without `φ > 0`; counterexample): at `φ = 0`, with `W^b = W^s = 0` (linear at `φ = 0`), a buyer
with no money facing a seller with one unit has the solution `(q, d) = (0, −1)`. -/
theorem isOffer_neg_phi_zero :
    (∀ m : ℝ, (fun _ : ℝ => (0 : ℝ)) m = 0 * m + (fun _ : ℝ => (0 : ℝ)) 0) ∧
      IsOffer P (fun _ => 0) (fun _ => 0) 0 1 (0, -1) ∧ ((0, -1) : ℝ × ℤ).2 < 0 := by
  refine ⟨fun m => by ring, ⟨⟨le_rfl, by norm_num, by norm_num, by simp [P.c_zero]⟩, ?_⟩,
    by norm_num⟩
  rintro ⟨q, d⟩ ⟨hq, -, -, hpc⟩
  simp only at hq hpc ⊢
  have hc : P.c q ≤ 0 := by linarith
  have hq0 : q = 0 := by
    by_contra hne
    exact absurd hc (not_le.mpr (P.c_pos (lt_of_le_of_ne hq (Ne.symm hne))))
  rw [hq0]

variable (P)

/-- Nosal and Rocheteau (2011), eq. (3.20), p. 56: the buyer's surplus from transferring `d`
units, `u ∘ c⁻¹(φ d) − φ d`. -/
noncomputable def hval (φ : ℝ) (d : ℕ) : ℝ := TakeItOrLeaveIt.g P (φ * d)

/-- Nosal and Rocheteau (2011), eq. (3.20), p. 56: the buyer's maximal surplus with `m` units,
`S(m) = max_{d ∈ {0, …, m}} [u ∘ c⁻¹(φ d) − φ d]`. -/
noncomputable def S (φ : ℝ) (m : ℕ) : ℝ :=
  (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one (hval P φ)

/-- Nosal and Rocheteau (2011), (3.16)–(3.18), p. 55: the offer that transfers `d` units and
asks for `c⁻¹(φ d)` units of the search good. -/
noncomputable def canon (φ : ℝ) (d : ℕ) : ℝ × ℤ := (P.cinv (φ * d), (d : ℤ))

variable {P}

/-- Nosal and Rocheteau (2011), (3.20), p. 56: `u ∘ c⁻¹(φ d) − φ d ≤ S(m)` for `d ≤ m`. -/
theorem hval_le_S {φ : ℝ} {d m : ℕ} (h : d ≤ m) : hval P φ d ≤ S P φ m :=
  (Finset.le_sup'_iff _).mpr ⟨d, Finset.mem_range.mpr (by omega), le_rfl⟩

/-- Nosal and Rocheteau (2011), (3.20), p. 56: the maximum `S(m)` is attained at some
`d ∈ {0, …, m}`. -/
theorem exists_hval_eq_S (φ : ℝ) (m : ℕ) : ∃ d, d ≤ m ∧ hval P φ d = S P φ m := by
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one (hval P φ)
  exact ⟨d, by have := Finset.mem_range.mp hd; omega, he.symm⟩

/-- Nosal and Rocheteau (2011), (3.20), p. 56: `S` is nondecreasing in the buyer's holdings. -/
theorem S_mono {φ : ℝ} {m n : ℕ} (h : m ≤ n) : S P φ m ≤ S P φ n := by
  obtain ⟨d, hd, he⟩ := exists_hval_eq_S (P := P) φ m
  rw [← he]
  exact hval_le_S (hd.trans h)

/-- Nosal and Rocheteau (2011), (3.20) and p. 59: `S(m) ≤ u(q*) − c(q*)` when `φ ≥ 0`. -/
theorem S_le_surplus {φ : ℝ} (hφ : 0 ≤ φ) (m : ℕ) : S P φ m ≤ P.surplus P.qstar :=
  (Finset.sup'_le_iff _ _).mpr fun d _ =>
    TakeItOrLeaveIt.g_le (mul_nonneg hφ (Nat.cast_nonneg d))

/-- Nosal and Rocheteau (2011), (3.20): with worthless money (`φ = 0`) every surplus is `0`. -/
theorem hval_phi_zero (d : ℕ) : hval P 0 d = 0 := by
  simp [hval, TakeItOrLeaveIt.g, P.cinv_zero, P.u_zero]

/-- Nosal and Rocheteau (2011), (3.20): with worthless money (`φ = 0`), `S(m) = 0`. -/
theorem S_phi_zero (m : ℕ) : S P 0 m = 0 := by
  have : hval P 0 = fun _ => 0 := funext hval_phi_zero
  rw [S, this, Finset.sup'_const]

/-- Nosal and Rocheteau (2011), (3.16)–(3.18): the canonical offer `(c⁻¹(φ d), d)` gives the
buyer `u ∘ c⁻¹(φ d) − φ d`. -/
theorem value_canon (φ : ℝ) (d : ℕ) :
    P.u (canon P φ d).1 - φ * ((canon P φ d).2 : ℝ) = hval P φ d := by
  simp [canon, hval, TakeItOrLeaveIt.g]

/-- Nosal and Rocheteau (2011), (3.17)–(3.18): for `φ ≥ 0` and `d ≤ m_b` the canonical offer is
feasible in the reduced problem. -/
theorem rfeasible_canon {φ : ℝ} (hφ : 0 ≤ φ) {mb : ℕ} (ms : ℕ) {d : ℕ} (hd : d ≤ mb) :
    RFeasible P φ mb ms (canon P φ d) := by
  have hz : 0 ≤ φ * (d : ℝ) := mul_nonneg hφ (Nat.cast_nonneg d)
  refine ⟨P.cinv_nonneg _, by simp [canon], by simpa [canon] using hd, ?_⟩
  simp only [canon, Int.cast_natCast]
  rw [P.c_cinv hz]
  ring

/-- Nosal and Rocheteau (2011), p. 55: when `φ > 0`, every offer satisfying (3.17)–(3.18) is a
canonical offer `(c⁻¹(φ d), d)` with `d ∈ {0, …, m_b}`. -/
theorem eq_canon_of_rfeasible {φ : ℝ} (hφ : 0 < φ) {mb ms : ℕ} {o : ℝ × ℤ}
    (h : RFeasible P φ mb ms o) : ∃ d : ℕ, o = canon P φ d ∧ d ≤ mb := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (d_nonneg hφ h)
  obtain ⟨hq, -, h2, hb⟩ := h
  refine ⟨n, ?_, by omega⟩
  have hc : P.c o.1 = φ * (n : ℝ) := by
    rw [hn] at hb
    push_cast at hb
    linarith
  refine Prod.ext ?_ hn
  simp only [canon]
  rw [← hc, P.cinv_c hq]

/-- Nosal and Rocheteau (2011), eqs. (3.16)–(3.20), pp. 55–56: for `φ ≥ 0` the value of any
solution of the reduced problem is `S(m_b)`. -/
theorem isROffer_value {φ : ℝ} (hφ : 0 ≤ φ) {mb ms : ℕ} {o : ℝ × ℤ}
    (h : IsROffer P φ mb ms o) : P.u o.1 - φ * (o.2 : ℝ) = S P φ mb := by
  refine le_antisymm ?_ ?_
  · obtain ⟨n, hn, he⟩ : ∃ n, n ≤ mb ∧ P.u o.1 - φ * (o.2 : ℝ) = hval P φ n := by
      rcases hφ.lt_or_eq with hφ' | hφ'
      · obtain ⟨d, rfl, hd⟩ := eq_canon_of_rfeasible hφ' h.1
        exact ⟨d, hd, value_canon φ d⟩
      · subst hφ'
        obtain ⟨hq, -, -, hb⟩ := h.1
        have hc : P.c o.1 ≤ 0 := by linarith
        have hq0 : o.1 = 0 := by
          by_contra hne
          exact absurd hc (not_le.mpr (P.c_pos (lt_of_le_of_ne hq (Ne.symm hne))))
        refine ⟨0, Nat.zero_le _, ?_⟩
        rw [hq0, hval_phi_zero, P.u_zero]
        ring
    rw [he]
    exact hval_le_S hn
  · refine (Finset.sup'_le_iff _ _).mpr fun d hd => ?_
    have hd' : d ≤ mb := by have := Finset.mem_range.mp hd; omega
    rw [← value_canon φ d]
    exact h.2 _ (rfeasible_canon hφ ms hd')

/-- Nosal and Rocheteau (2011), pp. 55–56: when `φ > 0`, the solutions of (3.16)–(3.18) are
exactly the offers `(c⁻¹(φ d), d)` with `d ∈ {0, …, m_b}` maximising `u ∘ c⁻¹(φ d) − φ d`. -/
theorem isROffer_iff {φ : ℝ} (hφ : 0 < φ) (mb ms : ℕ) (o : ℝ × ℤ) :
    IsROffer P φ mb ms o ↔ ∃ d : ℕ, o = canon P φ d ∧ d ≤ mb ∧ hval P φ d = S P φ mb := by
  constructor
  · intro h
    obtain ⟨d, rfl, hd⟩ := eq_canon_of_rfeasible hφ h.1
    exact ⟨d, rfl, hd, (value_canon φ d).symm.trans (isROffer_value hφ.le h)⟩
  · rintro ⟨d, rfl, hd, he⟩
    refine ⟨rfeasible_canon hφ.le ms hd, fun o' h' => ?_⟩
    obtain ⟨d', rfl, hd'⟩ := eq_canon_of_rfeasible hφ h'
    rw [value_canon, value_canon, he]
    exact hval_le_S hd'

/-- Nosal and Rocheteau (2011), p. 55 ("the terms of trade only depend on the buyer's money
holdings"): when `φ > 0` the solutions do not depend on the seller's holdings. -/
theorem isROffer_indep_ms {φ : ℝ} (hφ : 0 < φ) (mb ms ms' : ℕ) (o : ℝ × ℤ) :
    IsROffer P φ mb ms o ↔ IsROffer P φ mb ms' o := by
  rw [isROffer_iff hφ, isROffer_iff hφ]

/-- Nosal and Rocheteau (2011), pp. 55–56: when `φ > 0` the buyer's problem has a solution. -/
theorem exists_isROffer {φ : ℝ} (hφ : 0 < φ) (mb ms : ℕ) : ∃ o, IsROffer P φ mb ms o := by
  obtain ⟨d, hd, he⟩ := exists_hval_eq_S (P := P) φ mb
  exact ⟨canon P φ d, (isROffer_iff hφ mb ms _).mpr ⟨d, rfl, hd, he⟩⟩

/-- Nosal and Rocheteau (2011), p. 56 ("his surplus … is equal to the entire surplus of the
match"): at a solution, `u(q) − φ d = u(q) − c(q)`. -/
theorem isROffer_surplus {φ : ℝ} {mb ms : ℕ} {o : ℝ × ℤ} (h : IsROffer P φ mb ms o) :
    P.u o.1 - φ * (o.2 : ℝ) = P.surplus o.1 := by
  have := h.1.2.2.2
  simp only [DMPrefs.surplus]
  linarith

/-- Nosal and Rocheteau (2011), eqs. (3.19)–(3.20), pp. 55–56: if the terms of trade `(q(m), d(m))`
solve the buyer's take-it-or-leave-it problem at each `m ∈ ℕ` and the CM values are linear, the
buyer's DM value (3.19) is `V^b(m) = σ max_{d ≤ m} [u ∘ c⁻¹(φ d) − φ d] + φ m + W^b(0)`. -/
theorem eq_3_20 {σ φ : ℝ} (hφ : 0 ≤ φ) {Wb Ws : ℝ → ℝ} (hWb : ∀ m, Wb m = φ * m + Wb 0)
    (hWs : ∀ m, Ws m = φ * m + Ws 0) {qf df : ℝ → ℝ} {ms : ℕ}
    (hto : ∀ n : ℕ, ∃ d : ℤ, df n = d ∧ IsOffer P Wb Ws n ms (qf n, d)) (n : ℕ) :
    DecentralMarket.Vb σ P.u Wb qf df n = σ * S P φ n + φ * n + Wb 0 := by
  obtain ⟨d, hd, ho⟩ := hto n
  rw [DecentralMarket.Vb_linear hWb, hd]
  have := isROffer_value hφ ((isOffer_iff hWb hWs n ms _).mp ho)
  simp only at this
  rw [this]

variable (P)

/-- Nosal and Rocheteau (2011), eq. (3.21), p. 56: the DM value of a seller with `m_s` units
when buyers' holdings have the finitely supported distribution `w` on `s` and a buyer with `n`
units makes the offer `(q(n), d(n))`. -/
noncomputable def VsDist (σ : ℝ) (Ws : ℝ → ℝ) (s : Finset ℕ) (w : ℕ → ℝ) (qf df : ℝ → ℝ)
    (ms : ℝ) : ℝ :=
  σ * ∑ n ∈ s, w n * (-P.c (qf n) + Ws (ms + df n)) + (1 - σ) * Ws ms

variable {P}

/-- Nosal and Rocheteau (2011), eq. (3.22), p. 56: with a linear seller CM value, the seller's DM
value is `σ ∑ w(n)[−c(q(n)) + φ d(n)] + φ m_s + W^s(0)`, linear in his own money. -/
theorem eq_3_22 {σ φ : ℝ} {Ws : ℝ → ℝ} (hWs : ∀ m, Ws m = φ * m + Ws 0) {s : Finset ℕ}
    {w : ℕ → ℝ} (hw : ∑ n ∈ s, w n = 1) (qf df : ℝ → ℝ) (ms : ℝ) :
    VsDist P σ Ws s w qf df ms =
      σ * ∑ n ∈ s, w n * (-P.c (qf n) + φ * df n) + φ * ms + Ws 0 := by
  have hsum : ∑ n ∈ s, w n * (-P.c (qf n) + Ws (ms + df n)) =
      ∑ n ∈ s, w n * (-P.c (qf n) + φ * df n) + (φ * ms + Ws 0) * ∑ n ∈ s, w n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hWs (ms + df n)]
    ring
  unfold VsDist
  rw [hsum, hw, hWs ms]
  ring

/-- Nosal and Rocheteau (2011), eq. (3.23), p. 56: since every buyer's offer makes the seller's
participation constraint bind, `c(q(n)) = φ d(n)`, the seller's DM value is
`V^s(m_s) = φ m_s + W^s(0)`, whatever the distribution of buyers' money. -/
theorem eq_3_23 {σ φ : ℝ} {Ws : ℝ → ℝ} (hWs : ∀ m, Ws m = φ * m + Ws 0) {s : Finset ℕ}
    {w : ℕ → ℝ} (hw : ∑ n ∈ s, w n = 1) {qf df : ℝ → ℝ}
    (hpc : ∀ n ∈ s, P.c (qf n) = φ * df n) (ms : ℝ) :
    VsDist P σ Ws s w qf df ms = φ * ms + Ws 0 := by
  rw [eq_3_22 hWs hw]
  have : ∑ n ∈ s, w n * (-P.c (qf n) + φ * df n) = 0 :=
    Finset.sum_eq_zero fun n hn => by rw [hpc n hn]; ring
  rw [this]
  ring

/-- Nosal and Rocheteau (2011), eq. (3.24), p. 57: with `V^s(m) = φ m + W^s(0)` the seller's CM
objective is `−φ m' + β V^s(m') = −(1 − β) φ m' + β W^s(0)`. -/
theorem seller_contObj {φ β : ℝ} {Vs Ws : ℝ → ℝ} (hV : ∀ n : ℕ, Vs n = φ * n + Ws 0) (n : ℕ) :
    contObj (fun m => φ * m) β Vs n = -(1 - β) * φ * n + β * Ws 0 := by
  simp only [contObj, hV n]
  ring

/-- Nosal and Rocheteau (2011), eq. (3.24), p. 57: when `φ > 0` and `β < 1`, the seller's unique
optimal CM holdings are `m' = 0`. -/
theorem seller_isMaxOn_iff {φ β : ℝ} (hφ : 0 < φ) (hβ : β < 1) {Vs Ws : ℝ → ℝ}
    (hV : ∀ n : ℕ, Vs n = φ * n + Ws 0) (n : ℕ) :
    IsMaxOn (contObj (fun m => φ * m) β Vs) natH n ↔ n = 0 := by
  rw [isMaxOn_iff]
  constructor
  · intro h
    have h0 := h 0 ⟨0, Nat.cast_zero⟩
    have e0 := seller_contObj (β := β) hV 0
    push_cast at e0
    rw [e0, seller_contObj hV n] at h0
    have hpos : 0 < (1 - β) * φ := mul_pos (by linarith) hφ
    have : (n : ℝ) ≤ 0 := by nlinarith
    exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le n)
  · rintro rfl _ ⟨k, rfl⟩
    have e0 := seller_contObj (β := β) hV 0
    push_cast at e0 ⊢
    rw [e0, seller_contObj hV k]
    have : 0 ≤ (1 - β) * φ * k := by
      have : 0 ≤ (1 - β) * φ := mul_nonneg (by linarith) hφ.le
      positivity
    linarith

/-- Nosal and Rocheteau (2011), eq. (3.24), p. 57 (with worthless money): if `φ = 0` every
`m' ∈ ℕ` is optimal for the seller; "clearly `m' = 0`" needs `φ > 0`. -/
theorem seller_isMaxOn_phi_zero {β : ℝ} {Vs Ws : ℝ → ℝ} (hV : ∀ n : ℕ, Vs n = 0 * n + Ws 0)
    (n : ℕ) : IsMaxOn (contObj (fun m => 0 * m) β Vs) natH n := by
  rw [isMaxOn_iff]
  rintro _ ⟨k, rfl⟩
  rw [seller_contObj hV k, seller_contObj hV n]
  simp

/-- Nosal and Rocheteau (2011), eq. (3.24), p. 57: the seller's CM objective is bounded above by
`β W^s(0)` when `φ ≥ 0` and `β ≤ 1`. -/
theorem seller_bddAbove {φ β : ℝ} (hφ : 0 ≤ φ) (hβ : β ≤ 1) {Vs Ws : ℝ → ℝ}
    (hV : ∀ n : ℕ, Vs n = φ * n + Ws 0) :
    BddAbove (contObj (fun m => φ * m) β Vs '' natH) := by
  refine ⟨β * Ws 0, ?_⟩
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  rw [seller_contObj hV k]
  have : 0 ≤ (1 - β) * φ * k := by
    have : 0 ≤ (1 - β) * φ := mul_nonneg (by linarith) hφ
    positivity
  linarith

/-- Nosal and Rocheteau (2011), p. 57: if the seller's CM and DM values satisfy (3.12) and (3.23)
with `φ ≥ 0` and `β < 1`, then `V^s(0) = W^s(0) = 0`. -/
theorem seller_values_zero {φ β : ℝ} (hφ : 0 ≤ φ) (hβ : β < 1) {Vs Ws : ℝ → ℝ}
    (hV : ∀ n : ℕ, Vs n = φ * n + Ws 0) (hW : Ws 0 = W natH (fun m => φ * m) β Vs 0) :
    Ws 0 = 0 ∧ Vs 0 = 0 := by
  have hb := seller_bddAbove hφ hβ.le hV
  rw [W_eq natH_nonempty hb 0] at hW
  have hs : sSup (contObj (fun m => φ * m) β Vs '' natH) = β * Ws 0 := by
    refine IsGreatest.csSup_eq ⟨⟨0, ⟨0, Nat.cast_zero⟩, ?_⟩, ?_⟩
    · have := seller_contObj (β := β) hV 0
      push_cast at this
      rw [this]
      ring
    · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      rw [seller_contObj hV k]
      have : 0 ≤ (1 - β) * φ * k := by
        have : 0 ≤ (1 - β) * φ := mul_nonneg (by linarith) hφ
        positivity
      linarith
  rw [hs] at hW
  have h0 : Ws 0 = 0 := by
    have : (1 - β) * Ws 0 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  refine ⟨h0, ?_⟩
  have := hV 0
  push_cast at this
  rw [this, h0]
  ring

/-- Nosal and Rocheteau (2011), (3.12), (3.23) (non-vacuity): `W^s(m) = V^s(m) = φ m` solve the
seller's CM and DM equations for `φ ≥ 0` and `0 ≤ β < 1`. -/
theorem seller_values_exist {φ β : ℝ} (hφ : 0 ≤ φ) (hβ : β < 1) :
    (∀ n : ℕ, (fun m : ℝ => φ * m) n = φ * n + (fun m : ℝ => φ * m) 0) ∧
      ∀ a, (fun m : ℝ => φ * m) a = W natH (fun m => φ * m) β (fun m => φ * m) a := by
  have hV : ∀ n : ℕ, (fun m : ℝ => φ * m) n = φ * n + (fun m : ℝ => φ * m) 0 := fun n => by
    simp
  refine ⟨hV, fun a => ?_⟩
  have hb := seller_bddAbove hφ hβ.le hV
  rw [W_eq natH_nonempty hb a]
  have hs : sSup (contObj (fun m => φ * m) β (fun m : ℝ => φ * m) '' natH) = 0 := by
    refine IsGreatest.csSup_eq ⟨⟨0, ⟨0, Nat.cast_zero⟩, by simp [contObj]⟩, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [seller_contObj hV k]
    have : 0 ≤ (1 - β) * φ * k := by
      have : 0 ≤ (1 - β) * φ := mul_nonneg (by linarith) hφ
      positivity
    simp only [mul_zero, add_zero]
    linarith
  rw [hs]
  ring

variable (P) (E : Env.EnvParams)

/-- Nosal and Rocheteau (2011), eq. (3.25), p. 57: the buyer's money-holdings objective
`−rφ m + σ max_{d ≤ m} [u ∘ c⁻¹(φ d) − φ d]`. -/
noncomputable def obj (φ : ℝ) (m : ℕ) : ℝ := -E.r * φ * m + E.sigma * S P φ m

/-- Nosal and Rocheteau (2011), eq. (3.26) and Figure 3.4, pp. 57–58: the buyer's net payoff
`G(m) = −rφ m + σ [u ∘ c⁻¹(φ m) − φ m]` for real `m ≥ 0`. -/
noncomputable def G (φ x : ℝ) : ℝ := -E.r * φ * x + E.sigma * TakeItOrLeaveIt.g P (φ * x)

variable {P}

/-- Nosal and Rocheteau (2011), p. 57: `β r = 1 − β`. -/
theorem beta_mul_r : E.beta * E.r = 1 - E.beta := by
  simp only [Env.EnvParams.r, Env.rate]
  rw [mul_sub, mul_inv_cancel₀ E.beta_pos.ne', mul_one]

/-- Nosal and Rocheteau (2011), eq. (3.26): on `ℕ`, `G(m) = −rφ m + σ [u ∘ c⁻¹(φ m) − φ m]`. -/
theorem G_nat (φ : ℝ) (n : ℕ) : G P E φ n = -E.r * φ * n + E.sigma * hval P φ n := rfl

/-- Nosal and Rocheteau (2011), Figure 3.4: `G(0) = 0`. -/
theorem G_zero (φ : ℝ) : G P E φ 0 = 0 := by
  simp [G, TakeItOrLeaveIt.g, P.cinv_zero, P.u_zero]

/-- Nosal and Rocheteau (2011), eq. (3.25), p. 57: with `V^b(m) = σ S(m) + φ m + W^b(0)` (3.20),
the buyer's CM objective is `−φ m' + β V^b(m') = β [−rφ m' + σ S(m')] + β W^b(0)`. -/
theorem buyer_contObj {φ : ℝ} {Vb Wb : ℝ → ℝ}
    (hV : ∀ n : ℕ, Vb n = E.sigma * S P φ n + φ * n + Wb 0) (n : ℕ) :
    contObj (fun m => φ * m) E.beta Vb n = E.beta * obj P E φ n + E.beta * Wb 0 := by
  simp only [contObj, obj, hV n]
  linear_combination (φ * n) * beta_mul_r E

/-- Nosal and Rocheteau (2011), eq. (3.25), p. 57: a buyer's CM holdings `n ∈ ℕ` are optimal iff
they maximise `−rφ m + σ S(m)` over `ℕ`. -/
theorem buyer_isMaxOn_iff {φ : ℝ} {Vb Wb : ℝ → ℝ}
    (hV : ∀ n : ℕ, Vb n = E.sigma * S P φ n + φ * n + Wb 0) (n : ℕ) :
    IsMaxOn (contObj (fun m => φ * m) E.beta Vb) natH n ↔ ∀ k : ℕ, obj P E φ k ≤ obj P E φ n := by
  rw [isMaxOn_iff]
  constructor
  · intro h k
    have := h k ⟨k, rfl⟩
    rw [buyer_contObj E hV, buyer_contObj E hV] at this
    exact le_of_mul_le_mul_left (by linarith) E.beta_pos
  · rintro h _ ⟨k, rfl⟩
    rw [buyer_contObj E hV, buyer_contObj E hV]
    have := mul_le_mul_of_nonneg_left (h k) E.beta_pos.le
    linarith

/-- Nosal and Rocheteau (2011), p. 57 ("buyers will hold no more money than they expect to
spend"): if `φ > 0` and `m` solves (3.25), then every surplus-maximising transfer `d ≤ m` is
`d = m`. -/
theorem spend_all {φ : ℝ} (hφ : 0 < φ) {m : ℕ} (hmax : ∀ k : ℕ, obj P E φ k ≤ obj P E φ m)
    {d : ℕ} (hd : d ≤ m) (hS : hval P φ d = S P φ m) : d = m := by
  by_contra hne
  have hlt : d < m := lt_of_le_of_ne hd hne
  have h1 := hmax d
  have h2 : hval P φ d ≤ S P φ d := hval_le_S le_rfl
  have hlt' : (d : ℝ) < m := by exact_mod_cast hlt
  have hr : 0 < E.r * φ := mul_pos E.r_pos hφ
  simp only [obj] at h1
  have := mul_le_mul_of_nonneg_left h2 E.sigma_pos.le
  rw [hS] at this
  nlinarith

/-- Nosal and Rocheteau (2011), p. 57: at a solution `m` of (3.25) with `φ > 0`,
`S(m) = u ∘ c⁻¹(φ m) − φ m`, i.e. `d = m` and `c(q) = φ m`. -/
theorem S_eq_hval_of_max {φ : ℝ} (hφ : 0 < φ) {m : ℕ}
    (hmax : ∀ k : ℕ, obj P E φ k ≤ obj P E φ m) : S P φ m = hval P φ m := by
  obtain ⟨d, hd, he⟩ := exists_hval_eq_S (P := P) φ m
  rw [← he, spend_all E hφ hmax hd he]

/-- Nosal and Rocheteau (2011), eqs. (3.25)–(3.26), p. 57: for `φ ≥ 0`, `m ∈ ℕ` solves (3.25)
iff it solves (3.26), `max_{m ∈ ℕ} −rφ m + σ [u ∘ c⁻¹(φ m) − φ m]`. -/
theorem obj_isMax_iff_G {φ : ℝ} (hφ : 0 ≤ φ) (m : ℕ) :
    (∀ k : ℕ, obj P E φ k ≤ obj P E φ m) ↔ ∀ k : ℕ, G P E φ k ≤ G P E φ m := by
  constructor
  · intro h k
    rcases hφ.lt_or_eq with hφ' | hφ'
    · have he := S_eq_hval_of_max E hφ' h
      have hk : hval P φ k ≤ S P φ k := hval_le_S le_rfl
      have h1 := h k
      simp only [obj] at h1
      rw [G_nat, G_nat, ← he]
      nlinarith [mul_le_mul_of_nonneg_left hk E.sigma_pos.le]
    · subst hφ'
      rw [G_nat, G_nat, hval_phi_zero, hval_phi_zero]
      simp
  · intro h k
    obtain ⟨d, hd, he⟩ := exists_hval_eq_S (P := P) φ k
    have h1 := h d
    have hm : hval P φ m ≤ S P φ m := hval_le_S le_rfl
    have hdk : (d : ℝ) ≤ k := by exact_mod_cast hd
    have hr : 0 ≤ E.r * φ := mul_nonneg E.r_pos.le hφ
    rw [G_nat, G_nat] at h1
    simp only [obj]
    rw [← he]
    nlinarith [mul_le_mul_of_nonneg_left hm E.sigma_pos.le, mul_le_mul_of_nonneg_left hdk hr]

/-- Nosal and Rocheteau (2011), p. 57 ("since `u ∘ c⁻¹` is strictly concave"): for `φ > 0`, `G`
is strictly concave on `ℝ₊`. -/
theorem G_strictConcaveOn {φ : ℝ} (hφ : 0 < φ) : StrictConcaveOn ℝ (Set.Ici 0) (G P E φ) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hx' : 0 ≤ φ * x := mul_nonneg hφ.le (Set.mem_Ici.mp hx)
  have hy' : 0 ≤ φ * y := mul_nonneg hφ.le (Set.mem_Ici.mp hy)
  have hne : φ * x ≠ φ * y := fun h => hxy (mul_left_cancel₀ hφ.ne' h)
  have key := P.u_cinv_strictConcaveOn.2 (Set.mem_Ici.mpr hx') (Set.mem_Ici.mpr hy') hne ha hb hab
  simp only [smul_eq_mul] at key ⊢
  have hlin : φ * (a * x + b * y) = a * (φ * x) + b * (φ * y) := by ring
  simp only [G, TakeItOrLeaveIt.g]
  rw [hlin]
  nlinarith [mul_lt_mul_of_pos_left key E.sigma_pos]

/-- Nosal and Rocheteau (2011), p. 57: for `φ ≥ 0`, `G` is concave on `ℝ₊` (constant `0` at
`φ = 0`). -/
theorem G_concaveOn {φ : ℝ} (hφ : 0 ≤ φ) : ConcaveOn ℝ (Set.Ici 0) (G P E φ) := by
  rcases hφ.lt_or_eq with hφ' | hφ'
  · exact (G_strictConcaveOn E hφ').concaveOn
  · subst hφ'
    have : G P E 0 = fun _ => 0 := by
      funext x
      simp [G, TakeItOrLeaveIt.g, P.cinv_zero, P.u_zero]
    rw [this]
    exact concaveOn_const 0 (convex_Ici 0)

/-- Nosal and Rocheteau (2011), p. 57: the restriction of `G` to `ℕ` is discretely concave. -/
theorem G_discConcave {φ : ℝ} (hφ : 0 ≤ φ) :
    DiscreteConcave.DiscConcave (fun n : ℕ => G P E φ n) :=
  DiscreteConcave.discConcave_of_concaveOn (G_concaveOn E hφ)

/-- Nosal and Rocheteau (2011), Figure 3.4: for `φ > 0`, `G(x) > 0` for some `x > 0` (from the
Inada condition `u(c⁻¹(y))/y → ∞`). -/
theorem exists_G_pos {φ : ℝ} (hφ : 0 < φ) : ∃ x, 0 < x ∧ 0 < G P E φ x := by
  have hσ := E.sigma_pos
  have hr := E.r_pos
  obtain ⟨y, hy1, hy0⟩ := ((P.tendsto_u_cinv_div.eventually
    (eventually_gt_atTop ((E.r + E.sigma) / E.sigma))).and self_mem_nhdsWithin).exists
  have hy0' : 0 < y := hy0
  rw [div_lt_div_iff₀ hσ hy0'] at hy1
  refine ⟨y / φ, div_pos hy0' hφ, ?_⟩
  have e1 : φ * (y / φ) = y := by field_simp
  have e2 : -E.r * φ * (y / φ) = -E.r * y := by field_simp
  simp only [G, TakeItOrLeaveIt.g, e1, e2]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 57: for `φ > 0`, `G` has a unique maximiser `m* ∈ ℝ₊` ("a unique
solution if money was perfectly divisible"). -/
theorem existsUnique_mstar {φ : ℝ} (hφ : 0 < φ) :
    ∃! mstar, 0 ≤ mstar ∧ IsMaxOn (G P E φ) (Set.Ici 0) mstar := by
  have hcφ : ContinuousOn (fun x : ℝ => φ * x) (Set.Ici 0) :=
    (continuous_const.mul continuous_id).continuousOn
  have h2 : ContinuousOn (fun x => P.cinv (φ * x)) (Set.Ici 0) :=
    P.cinv_continuousOn.comp hcφ fun x hx => Set.mem_Ici.mpr (mul_nonneg hφ.le hx)
  have h3 : ContinuousOn (fun x => P.u (P.cinv (φ * x))) (Set.Ici 0) :=
    P.u_continuousOn.comp h2 fun _ _ => Set.mem_Ici.mpr (P.cinv_nonneg _)
  have hcont : ContinuousOn (fun x => TakeItOrLeaveIt.g P (φ * x)) (Set.Ici 0) := h3.sub hcφ
  obtain ⟨m, hm, hmax⟩ := exists_isMaxOn_Ici (φ := E.r * φ) (β := E.sigma)
    (B := P.surplus P.qstar) (V := fun x => TakeItOrLeaveIt.g P (φ * x)) (mul_pos E.r_pos hφ)
    E.sigma_pos.le (fun x hx => TakeItOrLeaveIt.g_le (mul_nonneg hφ.le hx)) hcont
  have hfun : contObj (fun m => E.r * φ * m) E.sigma (fun x => TakeItOrLeaveIt.g P (φ * x)) =
      G P E φ := by
    funext x
    simp only [contObj, G]
    ring
  rw [hfun] at hmax
  refine ⟨m, ⟨hm, hmax⟩, fun m' ⟨hm', hmax'⟩ => ?_⟩
  by_contra hne
  have := lt_of_isMaxOn_strictConcave (G_strictConcaveOn E hφ) hmax (Set.mem_Ici.mpr hm)
    (Set.mem_Ici.mpr hm') hne
  have h2 : G P E φ m ≤ G P E φ m' := hmax' (Set.mem_Ici.mpr hm)
  linarith

/-- Nosal and Rocheteau (2011), Figure 3.4: for `φ > 0` the maximiser `m*` of `G` is strictly
positive. -/
theorem mstar_pos {φ : ℝ} (hφ : 0 < φ) {mstar : ℝ} (hm : 0 ≤ mstar)
    (hmax : IsMaxOn (G P E φ) (Set.Ici 0) mstar) : 0 < mstar := by
  rcases hm.lt_or_eq with h | h
  · exact h
  · obtain ⟨x, hx, hGx⟩ := exists_G_pos E hφ
    have := hmax (Set.mem_Ici.mpr hx.le)
    rw [← h, G_zero] at this
    exact absurd this (not_le.mpr hGx)

/-- Nosal and Rocheteau (2011), p. 57 ("(3.26) has at most two solutions, `[m*]` and
`[m*] + 1`"): for `φ > 0`, every solution `n ∈ ℕ` of (3.26) is `⌊m*⌋` or `⌊m*⌋ + 1`, and one of
them is a solution. -/
theorem nat_maximiser_mem_floor {φ : ℝ} (hφ : 0 < φ) {mstar : ℝ} (hm : 0 ≤ mstar)
    (hmax : IsMaxOn (G P E φ) (Set.Ici 0) mstar) :
    (∀ n : ℕ, (∀ k : ℕ, G P E φ k ≤ G P E φ n) → n = ⌊mstar⌋₊ ∨ n = ⌊mstar⌋₊ + 1) ∧
      ∃ n : ℕ, (n = ⌊mstar⌋₊ ∨ n = ⌊mstar⌋₊ + 1) ∧ ∀ k : ℕ, G P E φ k ≤ G P E φ n :=
  ⟨fun _ hn => DiscreteConcave.nat_maximiser_mem (G_strictConcaveOn E hφ) hm hmax hn,
    DiscreteConcave.exists_nat_maximiser (G_strictConcaveOn E hφ) hm hmax⟩

/-- Nosal and Rocheteau (2011), eq. (3.25), p. 57: for `φ ≥ 0` the buyer's problem (3.25) has a
solution in `ℕ`. -/
theorem exists_obj_max {φ : ℝ} (hφ : 0 ≤ φ) : ∃ n : ℕ, ∀ k : ℕ, obj P E φ k ≤ obj P E φ n := by
  rcases hφ.lt_or_eq with hφ' | hφ'
  · obtain ⟨m, ⟨hm, hmax⟩, -⟩ := existsUnique_mstar E hφ'
    obtain ⟨n, -, hn⟩ := (nat_maximiser_mem_floor E hφ' hm hmax).2
    exact ⟨n, (obj_isMax_iff_G E hφ n).mpr hn⟩
  · subst hφ'
    exact ⟨0, fun k => by simp [obj, S_phi_zero]⟩

/-- Nosal and Rocheteau (2011), (3.25): with (3.20) and `φ ≥ 0`, the buyer's CM objective is
bounded above on `ℕ`. -/
theorem buyer_bddAbove {φ : ℝ} (hφ : 0 ≤ φ) {Vb Wb : ℝ → ℝ}
    (hV : ∀ n : ℕ, Vb n = E.sigma * S P φ n + φ * n + Wb 0) :
    BddAbove (contObj (fun m => φ * m) E.beta Vb '' natH) := by
  obtain ⟨n, hn⟩ := exists_obj_max (P := P) E hφ
  refine ⟨contObj (fun m => φ * m) E.beta Vb n, ?_⟩
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact (buyer_isMaxOn_iff E hV n).mpr hn ⟨k, rfl⟩

/-- Nosal and Rocheteau (2011), (3.11) and (3.25)–(3.26), pp. 53–57: for `φ ≥ 0`, whatever money
`a` a buyer brings into the CM, his optimal holdings are the solutions of (3.26) in `ℕ`. -/
theorem buyer_cmArgmax {φ : ℝ} (hφ : 0 ≤ φ) {Vb Wb : ℝ → ℝ}
    (hV : ∀ n : ℕ, Vb n = E.sigma * S P φ n + φ * n + Wb 0) (a x : ℝ) :
    x ∈ cmArgmax natH (fun m => φ * m) E.beta Vb a ↔
      ∃ n : ℕ, x = n ∧ ∀ k : ℕ, G P E φ k ≤ G P E φ n := by
  rw [cmArgmax_eq natH_nonempty (buyer_bddAbove E hφ hV) a]
  constructor
  · rintro ⟨⟨n, rfl⟩, h⟩
    exact ⟨n, rfl, (obj_isMax_iff_G E hφ n).mp ((buyer_isMaxOn_iff E hV n).mp h)⟩
  · rintro ⟨n, rfl, h⟩
    exact ⟨⟨n, rfl⟩, (buyer_isMaxOn_iff E hV n).mpr ((obj_isMax_iff_G E hφ n).mpr h)⟩

/-- Nosal and Rocheteau (2011), (3.11), (3.20), (3.25): if `W^b` solves (3.9)–(3.11) given
`V^b(m) = σ S(m) + φ m + W^b(0)` and `n` solves (3.25), then `W^b(0) = [−rφ n + σ S(n)]/r`. -/
theorem Wb_zero_eq {φ : ℝ} (hφ : 0 ≤ φ) {Vb Wb : ℝ → ℝ}
    (hV : ∀ n : ℕ, Vb n = E.sigma * S P φ n + φ * n + Wb 0)
    (hW : Wb 0 = W natH (fun m => φ * m) E.beta Vb 0) {n : ℕ}
    (hn : ∀ k : ℕ, obj P E φ k ≤ obj P E φ n) : Wb 0 = obj P E φ n / E.r := by
  rw [W_eq natH_nonempty (buyer_bddAbove E hφ hV) 0] at hW
  have hs : sSup (contObj (fun m => φ * m) E.beta Vb '' natH) =
      E.beta * obj P E φ n + E.beta * Wb 0 := by
    rw [← buyer_contObj E hV n]
    refine IsGreatest.csSup_eq ⟨⟨n, ⟨n, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (buyer_isMaxOn_iff E hV n).mpr hn ⟨k, rfl⟩
  rw [hs] at hW
  rw [eq_div_iff E.r_pos.ne']
  have h1 : E.beta * (Wb 0 * E.r) = E.beta * obj P E φ n := by
    linear_combination Wb 0 * beta_mul_r E + hW
  exact mul_left_cancel₀ E.beta_pos.ne' h1

/-- Nosal and Rocheteau (2011), (3.11), (3.20) (non-vacuity): for `φ ≥ 0` and `n` solving (3.25),
there are buyer values solving the CM equation (3.9)–(3.11) and (3.20) on `ℕ`, namely
`W^b(a) = φ a + w₀` and `V^b(x) = σ S(⌊x⌋) + φ x + w₀` with `w₀ = [−rφ n + σ S(n)]/r`. -/
theorem buyer_values_exist {φ : ℝ} (hφ : 0 ≤ φ) {n : ℕ}
    (hn : ∀ k : ℕ, obj P E φ k ≤ obj P E φ n) :
    ∃ Vb Wb : ℝ → ℝ, (∀ k : ℕ, Vb k = E.sigma * S P φ k + φ * k + Wb 0) ∧
      (∀ a, Wb a = W natH (fun m => φ * m) E.beta Vb a) ∧ Wb 0 = obj P E φ n / E.r := by
  set w0 := obj P E φ n / E.r with hw0
  set Vb : ℝ → ℝ := fun x => E.sigma * S P φ ⌊x⌋₊ + φ * x + w0 with hVb
  set Wb : ℝ → ℝ := fun a => φ * a + w0 with hWb
  have hV : ∀ k : ℕ, Vb k = E.sigma * S P φ k + φ * k + Wb 0 := fun k => by simp [hVb, hWb]
  refine ⟨Vb, Wb, hV, fun a => ?_, by simp [hWb]⟩
  rw [W_eq natH_nonempty (buyer_bddAbove E hφ hV) a]
  have hs : sSup (contObj (fun m => φ * m) E.beta Vb '' natH) =
      E.beta * obj P E φ n + E.beta * Wb 0 := by
    rw [← buyer_contObj E hV n]
    refine IsGreatest.csSup_eq ⟨⟨n, ⟨n, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (buyer_isMaxOn_iff E hV n).mpr hn ⟨k, rfl⟩
  rw [hs, hWb]
  have hr := E.r_pos.ne'
  have hbr := beta_mul_r E
  have hw : w0 * E.r = obj P E φ n := by rw [hw0]; field_simp
  linear_combination (-w0) * hbr + E.beta * hw

end NosalRocheteau.RoleOfMoney.Decentralised

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Stationary monetary equilibrium with one unit of indivisible money

Nosal and Rocheteau (2011), Chapter 3 "The Role of Money", Section 3.2, pp. 57–59,
eqs. (3.27)–(3.29).

Every buyer holds `M = 1` unit. A stationary equilibrium is a price `φ ≥ 0` at which `m = 1`
solves the buyer's problem (3.26) over all of `ℕ` (`IsStationaryEq`); the book defines it by
the two inequalities (3.27) (one unit is better than two) and (3.28) (one unit is better than
none) (`IsBookEq`). The two definitions agree because `G` is concave (`isStationaryEq_iff`),
not in general (`book_conditions_insufficient`). Then sellers hold no money and buyers hold
`M`: the money market clears (`market_clears`), the buyer spends his unit in a match
(`buyer_spends_unit`), and the traded allocation `(c⁻¹(φ), φ)` lies in the incentive-feasible
set `A^M` of Section 3.1 (`eq_allocation_mem_AM`).

`φ = 0` is always an equilibrium (`isStationaryEq_zero`). The efficient quantity `q*` is traded
in an equilibrium iff (3.29) `c(q*) ≤ σ/(r + σ) · u(q*)` (`qstar_eq_iff`), i.e. iff it is
incentive feasible (`qstar_eq_iff_mem_AM`), and then (3.27) is automatic (`eq_3_27_at_qstar`).
Otherwise `φ = c(q̂)` with `c(q̂) = σ/(r + σ) · u(q̂)` is an equilibrium (`g(0) = g(1) = 0`
forces `g(2) < 0` by strict concavity) that trades the largest incentive-feasible quantity and
maximises the match surplus over `A^M` (`best_IF_decentralised`). Instances with `u = 2√q`,
`c = q`: `q* = 1` is an equilibrium for `σ/(r + σ) = 2/3`; for `σ/(r + σ) = 1/3` it is not and
`φ = q̂ = 4/9` is.
-/

namespace NosalRocheteau.RoleOfMoney.Equilibrium

open NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.Environment.CentralMarket NosalRocheteau.MoneyInEquilibrium
open NosalRocheteau.RoleOfMoney.Decentralised NosalRocheteau.RoleOfMoney.Mechanism

variable (P : DMPrefs) (E : Env.EnvParams)

/-- Nosal and Rocheteau (2011), p. 58: with `M = 1`, `φ ≥ 0` is a stationary equilibrium when one
unit of money solves the buyer's problem (3.26) over all `m ∈ ℕ`. -/
def IsStationaryEq (φ : ℝ) : Prop := 0 ≤ φ ∧ ∀ n : ℕ, G P E φ n ≤ G P E φ 1

/-- Nosal and Rocheteau (2011), eqs. (3.27)–(3.28), p. 58: the book's definition, `φ ≥ 0` with
(3.27) `−rφ + σ[u ∘ c⁻¹(φ) − φ] ≥ −2rφ + σ[u ∘ c⁻¹(2φ) − 2φ]` and
(3.28) `−rφ + σ[u ∘ c⁻¹(φ) − φ] ≥ 0`. -/
def IsBookEq (φ : ℝ) : Prop := 0 ≤ φ ∧ G P E φ 2 ≤ G P E φ 1 ∧ 0 ≤ G P E φ 1

/-- Nosal and Rocheteau (2011), p. 58 (printed error 5: sufficiency over all of `ℕ` is implicit):
by concavity of `G`, `φ` is a stationary equilibrium iff it satisfies (3.27)–(3.28). -/
theorem isStationaryEq_iff (φ : ℝ) : IsStationaryEq P E φ ↔ IsBookEq P E φ := by
  constructor
  · rintro ⟨hφ, h⟩
    have h2 := h 2
    have h0 := h 0
    push_cast at h2 h0
    rw [G_zero] at h0
    exact ⟨hφ, h2, h0⟩
  · rintro ⟨hφ, h2, h0⟩
    refine ⟨hφ, ?_⟩
    have key := (DiscreteConcave.isMax_iff (G_discConcave (P := P) E hφ) 1).mpr ⟨?_, fun k hk => ?_⟩
    · intro n
      have := key n
      push_cast at this
      exact this
    · have e : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
      simp only [e, Nat.cast_one]
      exact h2
    · have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.cast_zero, Nat.cast_one, G_zero]
      exact h0

/-- Nosal and Rocheteau (2011), p. 58 (the two inequalities alone are not enough without
concavity): the sequence `0, 1, 0, 5, 0, …` satisfies `f(2) ≤ f(1)` and `f(0) ≤ f(1)` but is not
maximised at `1`, and is not discretely concave. -/
theorem book_conditions_insufficient :
    let f : ℕ → ℝ := fun n => if n = 1 then 1 else if n = 3 then 5 else 0
    f 2 ≤ f 1 ∧ f 0 ≤ f 1 ∧ f 1 < f 3 ∧ ¬ DiscreteConcave.DiscConcave f := by
  intro f
  refine ⟨by norm_num [f], by norm_num [f], by norm_num [f], fun h => ?_⟩
  have := h 1
  norm_num [f] at this

/-- Nosal and Rocheteau (2011), p. 58: `φ = 0` (the non-monetary equilibrium) is always a
stationary equilibrium. -/
theorem isStationaryEq_zero : IsStationaryEq P E 0 := by
  refine ⟨le_rfl, fun n => ?_⟩
  have e : ∀ x : ℝ, G P E 0 x = 0 := fun x => by
    simp [G, TakeItOrLeaveIt.g, P.cinv_zero, P.u_zero]
  rw [e, e]

variable {P E}

/-- Nosal and Rocheteau (2011), pp. 57–58: in a stationary equilibrium, one unit solves the
buyer's money-holdings problem (3.25). -/
theorem obj_max_of_eq {φ : ℝ} (h : IsStationaryEq P E φ) :
    ∀ k : ℕ, obj P E φ k ≤ obj P E φ 1 :=
  (obj_isMax_iff_G E h.1 1).mpr fun k => by simpa using h.2 k

/-- Nosal and Rocheteau (2011), p. 57 and Figure 3.3: in a monetary equilibrium (`φ > 0`) a
matched buyer spends his unit of money, `d = m = 1`: `d = 1` is the only surplus-maximising
transfer and `c(q) = φ`. -/
theorem buyer_spends_unit {φ : ℝ} (hφ : 0 < φ) (h : IsStationaryEq P E φ) :
    S P φ 1 = hval P φ 1 ∧ ∀ d, d ≤ 1 → hval P φ d = S P φ 1 → d = 1 :=
  ⟨S_eq_hval_of_max E hφ (obj_max_of_eq h), fun _ hd hS => spend_all E hφ (obj_max_of_eq h) hd hS⟩

/-- Nosal and Rocheteau (2011), p. 58 and Figure 3.3 (market clearing): in a monetary equilibrium,
whatever money they bring into the CM, buyers choose to hold `M = 1` unit and sellers choose to
hold none, so the money stock `M = 1` is held by the buyers at the end of every CM. -/
theorem market_clears {φ : ℝ} (hφ : 0 < φ) (h : IsStationaryEq P E φ) {Vb Wb Vs Ws : ℝ → ℝ}
    (hVb : ∀ n : ℕ, Vb n = E.sigma * S P φ n + φ * n + Wb 0)
    (hVs : ∀ n : ℕ, Vs n = φ * n + Ws 0) (a : ℝ) :
    (1 : ℝ) ∈ cmArgmax natH (fun m => φ * m) E.beta Vb a ∧
      cmArgmax natH (fun m => φ * m) E.beta Vs a = {0} := by
  refine ⟨(buyer_cmArgmax E hφ.le hVb a 1).mpr ⟨1, by norm_num, fun k => by simpa using h.2 k⟩,
    ?_⟩
  rw [cmArgmax_eq natH_nonempty (seller_bddAbove hφ.le E.beta_lt_one.le hVs) a]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨n, rfl⟩, hmax⟩
    rw [(seller_isMaxOn_iff hφ E.beta_lt_one hVs n).mp hmax]
    simp
  · rintro rfl
    refine ⟨⟨0, Nat.cast_zero⟩, ?_⟩
    have := (seller_isMaxOn_iff (β := E.beta) hφ E.beta_lt_one hVs 0).mpr rfl
    simpa using this

/-- Nosal and Rocheteau (2011), pp. 58–59: the allocation traded in a monetary equilibrium,
`q = c⁻¹(φ)` for one unit in the DM and `y = φ` for one unit in the CM, is incentive feasible:
`(c⁻¹(φ), φ) ∈ A^M` (3.8). -/
theorem eq_allocation_mem_AM {φ : ℝ} (hφ : 0 < φ) (h : IsStationaryEq P E φ) :
    (P.cinv φ, φ) ∈ AM P E := by
  have h0 := ((isStationaryEq_iff P E φ).mp h).2.2
  rw [AM_eq_allocSet]
  refine ⟨P.cinv_nonneg φ, (P.c_cinv hφ.le).le, ?_⟩
  simp only [G, TakeItOrLeaveIt.g, mul_one] at h0
  have hrs : 0 < E.r + E.sigma := by linarith [E.r_pos, E.sigma_pos]
  simp only [Env.EnvParams.kPR]
  rw [div_mul_eq_mul_div, le_div_iff₀ hrs]
  linarith

/-- Nosal and Rocheteau (2011), p. 59: at `φ = c(q*)`, (3.27) holds strictly: a second unit of
money cannot raise the match surplus but is costly to hold. -/
theorem eq_3_27_at_qstar : G P E (P.c P.qstar) 2 < G P E (P.c P.qstar) 1 := by
  have hc := P.c_pos P.qstar_pos
  have hr := E.r_pos
  have h2 := TakeItOrLeaveIt.g_le (P := P) (y := P.c P.qstar * 2) (by positivity)
  have h1 := TakeItOrLeaveIt.g_c (P := P) P.qstar_pos.le
  simp only [G, mul_one]
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left h2 E.sigma_pos.le]

/-- Nosal and Rocheteau (2011), eq. (3.29), p. 59: `φ = c(q*)` (the price at which one unit buys
`q*`) is a stationary equilibrium iff `c(q*) ≤ σ/(r + σ) · u(q*)`. -/
theorem qstar_eq_iff :
    IsStationaryEq P E (P.c P.qstar) ↔ P.c P.qstar ≤ E.kPR * P.u P.qstar := by
  rw [isStationaryEq_iff]
  have hrs : 0 < E.r + E.sigma := by linarith [E.r_pos, E.sigma_pos]
  have h1 := TakeItOrLeaveIt.g_c (P := P) P.qstar_pos.le
  have e1 : G P E (P.c P.qstar) 1 =
      E.sigma * P.u P.qstar - (E.r + E.sigma) * P.c P.qstar := by
    simp only [G, mul_one]
    rw [h1, DMPrefs.surplus]
    ring
  simp only [Env.EnvParams.kPR]
  rw [div_mul_eq_mul_div, le_div_iff₀ hrs]
  constructor
  · rintro ⟨-, -, h0⟩
    rw [e1] at h0
    linarith
  · intro h
    refine ⟨(P.c_pos P.qstar_pos).le, eq_3_27_at_qstar.le, ?_⟩
    rw [e1]
    linarith

/-- Nosal and Rocheteau (2011), p. 59: at `φ = c(q*)` the quantity traded is `q* = c⁻¹(φ)`. -/
theorem cinv_c_qstar : P.cinv (P.c P.qstar) = P.qstar := P.cinv_c P.qstar_pos.le

/-- Nosal and Rocheteau (2011), p. 59 ("if the efficient level … is incentive feasible … then it
can be implemented"): `q*` is traded in a stationary equilibrium iff some `(q*, y) ∈ A^M`. -/
theorem qstar_eq_iff_mem_AM :
    IsStationaryEq P E (P.c P.qstar) ↔ ∃ y, (P.qstar, y) ∈ AM P E := by
  rw [qstar_eq_iff, AM_eq_allocSet, Allocations.exists_qstar_mem_iff]

/-- Nosal and Rocheteau (2011), p. 59: if `q*` is not incentive feasible,
`c(q*) > σ/(r + σ) · u(q*)`, then with `q̂ = q̂(σ/(r + σ))` (`c(q̂) = σ/(r + σ) · u(q̂)`) and
`φ = c(q̂) > 0`: the buyer is indifferent between zero and one unit (`G(0) = G(1) = 0`),
`G(2) < 0`, `φ` is a stationary equilibrium, `q̂ < q*`, `q̂` is the largest incentive-feasible
quantity, the traded allocation `(q̂, c(q̂))` lies in `A^M`, and it maximises the match surplus
over `A^M`. -/
theorem best_IF_decentralised (hq : E.kPR * P.u P.qstar < P.c P.qstar) :
    0 < P.c (P.qhat E.kPR) ∧ G P E (P.c (P.qhat E.kPR)) 1 = 0 ∧
      G P E (P.c (P.qhat E.kPR)) 2 < 0 ∧ IsStationaryEq P E (P.c (P.qhat E.kPR)) ∧
      P.qhat E.kPR < P.qstar ∧ IsGreatest (Prod.fst '' AM P E) (P.qhat E.kPR) ∧
      (P.qhat E.kPR, P.c (P.qhat E.kPR)) ∈ AM P E ∧
      ∀ x ∈ AM P E, P.surplus x.1 ≤ P.surplus (P.qhat E.kPR) := by
  have hk := E.kPR_mem_Ioo
  have hroot := P.exists_root_of_le_one hk.1 hk.2.le
  obtain ⟨hpos, hspec⟩ := P.qhat_spec hroot
  set qh := P.qhat E.kPR with hqh
  have hc := P.c_pos hpos
  have hrs : 0 < E.r + E.sigma := by linarith [E.r_pos, E.sigma_pos]
  have hG1 : G P E (P.c qh) 1 = 0 := by
    have h1 := TakeItOrLeaveIt.g_c (P := P) hpos.le
    simp only [G, mul_one]
    rw [h1, DMPrefs.surplus]
    simp only [Env.EnvParams.kPR] at hspec
    rw [hspec]
    field_simp
    ring
  have hG2 : G P E (P.c qh) 2 < 0 := by
    have key := (G_strictConcaveOn (P := P) E hc).2 (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at key
    have e : (1 / 2 : ℝ) * 0 + 1 / 2 * 2 = 1 := by norm_num
    rw [e, hG1, G_zero] at key
    linarith
  have heq : IsStationaryEq P E (P.c qh) :=
    (isStationaryEq_iff P E _).mpr ⟨hc.le, by linarith, hG1.ge⟩
  have hlt : qh < P.qstar := by
    by_contra hle
    push Not at hle
    exact absurd ((P.qstar_le_qhat_iff hroot).mp hle) (not_le.mpr hq)
  have hfst : Prod.fst '' AM P E = Set.Icc 0 qh := by
    rw [AM_eq_allocSet, Allocations.fst_image_allocSet P hroot]
  have hgreat : IsGreatest (Prod.fst '' AM P E) qh := by
    rw [hfst]
    exact isGreatest_Icc hpos.le
  refine ⟨hc, hG1, hG2, heq, hlt, hgreat, ?_, ?_⟩
  · rw [AM_eq_allocSet]
    exact ⟨hpos.le, le_rfl, hspec.le⟩
  · intro x hx
    have hx1 : x.1 ∈ Set.Icc 0 qh := by
      rw [← hfst]
      exact ⟨x, hx, rfl⟩
    exact P.surplus_strictMonoOn.monotoneOn ⟨hx1.1, hx1.2.trans hlt.le⟩ ⟨hpos.le, hlt.le⟩ hx1.2

/-- Nosal and Rocheteau (2011), p. 59: if `q*` is not incentive feasible, every stationary
equilibrium trades at most `q̂`: `c⁻¹(φ) ≤ q̂(σ/(r + σ))`. -/
theorem eq_quantity_le_qhat (hq : E.kPR * P.u P.qstar < P.c P.qstar) {φ : ℝ}
    (h : IsStationaryEq P E φ) : P.cinv φ ≤ P.qhat E.kPR := by
  rcases h.1.lt_or_eq with hφ | hφ
  · exact (best_IF_decentralised hq).2.2.2.2.2.1.2 ⟨_, eq_allocation_mem_AM hφ h, rfl⟩
  · rw [← hφ, P.cinv_zero]
    have hk := E.kPR_mem_Ioo
    exact (P.qhat_spec (P.exists_root_of_le_one hk.1 hk.2.le)).1.le

/-- Nosal and Rocheteau (2011), p. 59 (instance): with `u = 2√q`, `c = q`, `β = 2/3`, `σ = 1`
(`σ/(r + σ) = 2/3`), `φ = c(q*) = 1` is a stationary equilibrium. -/
theorem envPatient_qstar_eq : IsStationaryEq Examples.sqrtLinear envPatient 1 := by
  have h : Examples.sqrtLinear.c Examples.sqrtLinear.qstar = 1 := by
    rw [Examples.sqrtLinear_qstar]
    rfl
  rw [← h, qstar_eq_iff, envPatient_kPR.2, Examples.sqrtLinear_qstar]
  change (1 : ℝ) ≤ 2 / 3 * (2 * Real.sqrt 1)
  norm_num

/-- Nosal and Rocheteau (2011), p. 59 (instance): with `u = 2√q`, `c = q`, `β = σ = 1/2`
(`σ/(r + σ) = 1/3`), `q̂ = 4/9`: `φ = c(q*) = 1` is not an equilibrium, and `φ = 4/9` is. -/
theorem envImpatient_eq :
    Examples.sqrtLinear.qhat envImpatient.kPR = 4 / 9 ∧
      ¬ IsStationaryEq Examples.sqrtLinear envImpatient 1 ∧
      IsStationaryEq Examples.sqrtLinear envImpatient (4 / 9) := by
  have hs : Real.sqrt (4 / 9) = 2 / 3 := by
    rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hqh : Examples.sqrtLinear.qhat envImpatient.kPR = 4 / 9 := by
    rw [envImpatient_kPR.2]
    refine (Examples.sqrtLinear.eq_qhat (by norm_num) ?_).symm
    change (4 / 9 : ℝ) = 1 / 3 * (2 * Real.sqrt (4 / 9))
    rw [hs]
    norm_num
  have hc1 : Examples.sqrtLinear.c Examples.sqrtLinear.qstar = 1 := by
    rw [Examples.sqrtLinear_qstar]
    rfl
  have hlt : envImpatient.kPR * Examples.sqrtLinear.u Examples.sqrtLinear.qstar <
      Examples.sqrtLinear.c Examples.sqrtLinear.qstar := by
    rw [hc1, envImpatient_kPR.2, Examples.sqrtLinear_qstar]
    change 1 / 3 * (2 * Real.sqrt 1) < (1 : ℝ)
    norm_num
  refine ⟨hqh, ?_, ?_⟩
  · rw [← hc1, qstar_eq_iff]
    exact not_le.mpr hlt
  · have := (best_IF_decentralised hlt).2.2.2.1
    rw [hqh] at this
    exact this

end NosalRocheteau.RoleOfMoney.Equilibrium

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

set_option linter.style.longLine false
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.TransferFeasible
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.transferFeasible_iff
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.transferFeasible_one_one
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.transferFeasible_zero
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.transferFeasible_neg
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.holdings_restored
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.BuyerBellman
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.SellerBellman
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.PrintedSellerBellman
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.vb
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.vsVal
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.stationary_iff
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.buyerBellman_iff
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.sellerBellman_iff
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.printed_eq_3_2_fails
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.IC
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.AM
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.IC_iff_of_bellman
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.eq_3_3_iff
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.eq_3_4_iff
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.c_le_le_u_of_pc
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.eq_3_6_iff
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.eq_3_6_of_eq_3_4
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.eq_3_7
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.eq_3_3_of_eq_3_5
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.AM_eq_allocSet
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.mem_AM_iff
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.NoMoneyIF
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.noMoneySet
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.noMoneySet_eq
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.money_essential
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.envPatient
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.envImpatient
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.envPatient_kPR
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.envImpatient_kPR
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.qstar_mem_AM_envPatient
#print axioms NosalRocheteau.RoleOfMoney.Mechanism.qstar_not_mem_AM_envImpatient
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.natH
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.natH_nonempty
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.W_linear_nat
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.cmArgmax_indep_nat
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.exists_cm_choice_nat
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.Feasible
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.IsOffer
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.RFeasible
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.IsROffer
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.feasible_iff
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.pc_binds
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.isOffer_iff
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.d_nonneg
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.isOffer_neg_phi_zero
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.hval
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.S
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.canon
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.hval_le_S
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.exists_hval_eq_S
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.S_mono
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.S_le_surplus
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.hval_phi_zero
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.S_phi_zero
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.value_canon
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.rfeasible_canon
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.eq_canon_of_rfeasible
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.isROffer_value
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.isROffer_iff
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.isROffer_indep_ms
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.exists_isROffer
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.isROffer_surplus
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.eq_3_20
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.VsDist
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.eq_3_22
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.eq_3_23
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.seller_contObj
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.seller_isMaxOn_iff
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.seller_isMaxOn_phi_zero
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.seller_bddAbove
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.seller_values_zero
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.seller_values_exist
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.obj
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.G
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.beta_mul_r
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.G_nat
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.G_zero
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.buyer_contObj
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.buyer_isMaxOn_iff
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.spend_all
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.S_eq_hval_of_max
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.obj_isMax_iff_G
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.G_strictConcaveOn
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.G_concaveOn
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.G_discConcave
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.exists_G_pos
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.existsUnique_mstar
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.mstar_pos
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.nat_maximiser_mem_floor
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.exists_obj_max
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.buyer_bddAbove
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.buyer_cmArgmax
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.Wb_zero_eq
#print axioms NosalRocheteau.RoleOfMoney.Decentralised.buyer_values_exist
#print axioms NosalRocheteau.RoleOfMoney.Equilibrium.IsStationaryEq
#print axioms NosalRocheteau.RoleOfMoney.Equilibrium.IsBookEq
#print axioms NosalRocheteau.RoleOfMoney.Equilibrium.isStationaryEq_iff
#print axioms NosalRocheteau.RoleOfMoney.Equilibrium.book_conditions_insufficient
#print axioms NosalRocheteau.RoleOfMoney.Equilibrium.isStationaryEq_zero
#print axioms NosalRocheteau.RoleOfMoney.Equilibrium.obj_max_of_eq
#print axioms NosalRocheteau.RoleOfMoney.Equilibrium.buyer_spends_unit
#print axioms NosalRocheteau.RoleOfMoney.Equilibrium.market_clears
#print axioms NosalRocheteau.RoleOfMoney.Equilibrium.eq_allocation_mem_AM
#print axioms NosalRocheteau.RoleOfMoney.Equilibrium.eq_3_27_at_qstar
#print axioms NosalRocheteau.RoleOfMoney.Equilibrium.qstar_eq_iff
#print axioms NosalRocheteau.RoleOfMoney.Equilibrium.cinv_c_qstar
#print axioms NosalRocheteau.RoleOfMoney.Equilibrium.qstar_eq_iff_mem_AM
#print axioms NosalRocheteau.RoleOfMoney.Equilibrium.best_IF_decentralised
#print axioms NosalRocheteau.RoleOfMoney.Equilibrium.eq_quantity_le_qhat
#print axioms NosalRocheteau.RoleOfMoney.Equilibrium.envPatient_qstar_eq
#print axioms NosalRocheteau.RoleOfMoney.Equilibrium.envImpatient_eq
#print axioms NosalRocheteau.RoleOfMoney.MoneyIsMemory.AM_eq_APR
#print axioms NosalRocheteau.RoleOfMoney.MoneyIsMemory.vb_one_eq
#print axioms NosalRocheteau.RoleOfMoney.MoneyIsMemory.vsVal_eq
#print axioms NosalRocheteau.RoleOfMoney.MoneyIsMemory.IC_iff_PR_constraints
#print axioms NosalRocheteau.RoleOfMoney.MoneyIsMemory.constraints_identical
#print axioms NosalRocheteau.RoleOfMoney.MoneyIsMemory.mem_AM_iff_PR_autarky
#print axioms NosalRocheteau.RoleOfMoney.MoneyIsMemory.mem_AM_iff_PR_commitment
