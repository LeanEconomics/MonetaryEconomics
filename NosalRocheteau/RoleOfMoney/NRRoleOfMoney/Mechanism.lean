/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NREnvironment.Allocations
import NREnvironment.Env
import NREnvironment.Examples
import Mathlib.Tactic.LinearCombination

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
