/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NREnvironment.CentralMarket
import NREnvironment.DecentralMarket
import NREnvironment.DiscreteConcave
import NREnvironment.Env
import NRMoneyInEquilibrium.TakeItOrLeaveIt
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset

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
