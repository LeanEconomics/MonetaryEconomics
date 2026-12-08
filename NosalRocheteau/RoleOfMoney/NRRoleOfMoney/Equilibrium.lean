/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRRoleOfMoney.Mechanism
import NRRoleOfMoney.Decentralised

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
