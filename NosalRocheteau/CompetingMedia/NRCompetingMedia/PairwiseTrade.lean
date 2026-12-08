/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRCompetingMedia.Bonds

/-!
# Pairwise trade and rate-of-return dominance

Nosal and Rocheteau (2011), Chapter 10, Section 10.5 "Pairwise Trade and Rate-of-Return
Dominance", pp. 280–282, eqs. (10.60)–(10.71).

Money and bonds are equally divisible and recognizable, and bonds can be spent without
restriction; a two-step trading mechanism makes them differ in liquidity.

* **Step 1** (10.60)–(10.62): the buyer's surplus `U^b(m, b)` is the value of a
  take-it-or-leave-it offer in which at most a fraction `g` of bonds can be spent (`values1`,
  `Ub`). It is attained and equals the closed form (10.63)
  `U^b = S(φ(m + gb))` (`isGreatest_values1`, `Ub_eq`, `Ub_eq_piecewise`); the offer of step 1 is
  unique (`step1_unique`).
* **Step 2** (10.64)–(10.66): the terms of trade maximise the seller's surplus subject to the
  buyer getting `U^b`, with unrestricted use of bonds (`IsStep2Opt`). If
  `φ(m + b) ≥ u(q*) − U^b`, the solutions are exactly `q = q*`, `φ(d_m + d_b) = u(q*) − U^b`
  (10.67)–(10.68) (`isStep2Opt_iff_case1`), and the composition is not unique when the inequality
  is strict (`step2_composition_not_unique`); otherwise the unique solution is `u(q) = φ(m + b) +
  U^b`, `(d_m, d_b) = (m, b)` (10.69)–(10.70) (`isStep2Opt_iff_case2`, with `u⁻¹` from
  `exists_u_eq`). The seller's surplus is nonnegative (`Us_nonneg`), the buyer gets exactly
  `U^b` (`IsStep2Opt.buyer_eq`), and the allocation is pairwise Pareto efficient
  (`IsStep2Opt.pareto`).
* **The portfolio problem** (10.71): the buyer's CM objective is the one of the illiquid-bond
  economy (10.38) (`pairwiseObj_eq`, `pairwiseObj_eq_objective`), so the equilibria coincide
  (`isPairwiseEq_iff_isBondEq`) and the rate of return on bonds is (10.41)
  (`isPairwiseEq_iff`, `existsUnique_isPairwiseEq`).
* **Marginal values** (p. 282): an extra unit of money raises `U^b` by `φ(u'/c' − 1)`, an extra
  bond by `φg(u'/c' − 1)` (`hasDerivAt_Ub_money`, `hasDerivAt_Ub_bonds`).
* **Instances** with `u = 2√q`, `c = q`: `Ub_sqrt_instance`, `step2_case2_instance`,
  `step2_case1_instance`, `pairwise_instance`.
-/

namespace NosalRocheteau.CompetingMedia.PairwiseTrade

open Filter Topology
open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.Environment.Env
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioLemma
open NosalRocheteau.MoneyInEquilibrium.PortfolioExamples
open NosalRocheteau.MoneyInEquilibrium.PortfolioLink
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.CompetingMedia.Bonds

/-- Nosal and Rocheteau (2011), (10.60)–(10.70) pp. 280–281: terms of trade in a bilateral match:
output `q` and transfers of money `d_m` and bonds `d_b`. -/
structure Terms where
  q : ℝ
  dm : ℝ
  db : ℝ

/-- Nosal and Rocheteau (2011), (10.61)–(10.62) p. 280: feasible offers of step 1: the seller
accepts, `c(q) ≤ φ(d_m + d_b)`, `d_m ∈ [0, m]` and `d_b ∈ [0, gb]`. -/
def Feasible1 (P : DMPrefs) (φ g m b : ℝ) (x : Terms) : Prop :=
  0 ≤ x.q ∧ P.c x.q ≤ φ * (x.dm + x.db) ∧ 0 ≤ x.dm ∧ x.dm ≤ m ∧ 0 ≤ x.db ∧ x.db ≤ g * b

/-- Nosal and Rocheteau (2011), (10.60) p. 280: the buyer's surpluses `u(q) − φ(d_m + d_b)` over
the feasible offers of step 1. -/
def values1 (P : DMPrefs) (φ g m b : ℝ) : Set ℝ :=
  {v | ∃ x : Terms, Feasible1 P φ g m b x ∧ v = P.u x.q - φ * (x.dm + x.db)}

/-- Nosal and Rocheteau (2011), (10.60) p. 280: the buyer's surplus of step 1, `U^b(m, b)`. -/
noncomputable def Ub (P : DMPrefs) (φ g m b : ℝ) : ℝ := sSup (values1 P φ g m b)

/-- Nosal and Rocheteau (2011), (10.65)–(10.66) p. 281: feasible terms of step 2: the buyer gets at
least `U`, `u(q) − φ(d_m + d_b) ≥ U`, and `d_m ∈ [0, m]`, `d_b ∈ [0, b]` (bonds unrestricted). -/
def Feasible2 (P : DMPrefs) (φ U m b : ℝ) (x : Terms) : Prop :=
  0 ≤ x.q ∧ U ≤ P.u x.q - φ * (x.dm + x.db) ∧ 0 ≤ x.dm ∧ x.dm ≤ m ∧ 0 ≤ x.db ∧ x.db ≤ b

/-- Nosal and Rocheteau (2011), (10.64) p. 281: the seller's surpluses `−c(q) + φ(d_m + d_b)` over
the feasible terms of step 2. -/
def values2 (P : DMPrefs) (φ U m b : ℝ) : Set ℝ :=
  {v | ∃ x : Terms, Feasible2 P φ U m b x ∧ v = -P.c x.q + φ * (x.dm + x.db)}

/-- Nosal and Rocheteau (2011), (10.64) p. 281: the seller's surplus `U^s(m, b)` given the buyer's
step-1 surplus `U^b(m, b)`. -/
noncomputable def Us (P : DMPrefs) (φ g m b : ℝ) : ℝ := sSup (values2 P φ (Ub P φ g m b) m b)

/-- Nosal and Rocheteau (2011), (10.64)–(10.66) p. 281: `x` solves the problem of step 2. -/
def IsStep2Opt (P : DMPrefs) (φ U m b : ℝ) (x : Terms) : Prop :=
  Feasible2 P φ U m b x ∧
    ∀ x', Feasible2 P φ U m b x' → -P.c x'.q + φ * (x'.dm + x'.db) ≤ -P.c x.q + φ * (x.dm + x.db)

variable {P : DMPrefs} {φ g m b U : ℝ} {x : Terms}

/-- Nosal and Rocheteau (2011), pp. 280–281: any real payment `y ∈ [0, φ(m + b)]` can be made with
transfers `d_m ∈ [0, m]`, `d_b ∈ [0, b]` (proportional split). -/
theorem exists_split (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ φ * (m + b)) :
    ∃ dm db : ℝ, 0 ≤ dm ∧ dm ≤ m ∧ 0 ≤ db ∧ db ≤ b ∧ φ * (dm + db) = y := by
  have hW : 0 ≤ φ * (m + b) := by positivity
  set θ := y / (φ * (m + b)) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg hy0 hW
  have hθ1 : θ ≤ 1 := div_le_one_of_le₀ hy hW
  refine ⟨θ * m, θ * b, mul_nonneg hθ0 hm, by nlinarith, mul_nonneg hθ0 hb, by nlinarith, ?_⟩
  rcases hW.lt_or_eq with h | h
  · have hmb : m + b ≠ 0 := by intro h0; rw [h0, mul_zero] at h; exact lt_irrefl 0 h
    rw [hθ]; field_simp
  · have : y = 0 := le_antisymm (h ▸ hy) hy0
    rw [hθ, this, zero_div]; ring

/-- Nosal and Rocheteau (2011), p. 281: the take-it-or-leave-it surplus is nonnegative on
`[0, ∞)`. -/
theorem tioliSurplus_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ tioliSurplus P w := by
  have h := (tioliSurplus_shape P).monotoneOn_Ici (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
  have h0 : tioliSurplus P 0 = 0 := by
    simp [tioliSurplus, min_eq_left (P.c_nonneg P.qstar_pos.le), P.cinv_zero, P.u_zero]
  linarith

/-- Nosal and Rocheteau (2011), p. 281: the take-it-or-leave-it surplus is at most the efficient
surplus `u(q*) − c(q*)`. -/
theorem tioliSurplus_le {w : ℝ} (hw : 0 ≤ w) : tioliSurplus P w ≤ P.surplus P.qstar := by
  have h := (tioliSurplus_shape P).le_sat hw
  have hs : tioliSurplus P (P.c P.qstar) = P.surplus P.qstar := by
    simp only [tioliSurplus, min_self, P.cinv_c P.qstar_pos.le, DMPrefs.surplus]
  linarith

/-- Nosal and Rocheteau (2011), (10.60)–(10.63) pp. 280–281: for `φ > 0`, `m, b, g ≥ 0`, the
buyer's surplus of step 1 is attained and equals `S(φ(m + gb))`, the take-it-or-leave-it surplus
of liquid wealth `φ(m + gb)`. -/
theorem isGreatest_values1 (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hg : 0 ≤ g) :
    IsGreatest (values1 P φ g m b) (tioliSurplus P (φ * (m + g * b))) := by
  set w := φ * (m + g * b) with hw
  have hw0 : 0 ≤ w := by positivity
  have hval : P.u (tq P w) - P.c (tq P w) = tioliSurplus P w := dmSurplus_eq P hw0
  have hmax := (tioli_isMaxOn (P := P) hw0).2
  refine ⟨?_, ?_⟩
  · obtain ⟨dm, db, h1, h2, h3, h4, h5⟩ := exists_split hφ hm (mul_nonneg hg hb)
      (P.c_nonneg (tq_nonneg w)) (c_tq_le hw0)
    refine ⟨⟨tq P w, dm, db⟩, ⟨tq_nonneg w, ?_, h1, h2, h3, h4⟩, ?_⟩
    · dsimp only; rw [h5]
    · dsimp only; rw [h5, hval]
  · rintro v ⟨x, ⟨hq, hpay, hdm0, hdm, hdb0, hdb⟩, rfl⟩
    have hF : Feasible (P := P) w (x.q, φ * (x.dm + x.db)) :=
      ⟨hq, hpay, by rw [hw]; nlinarith⟩
    have h := hmax hF
    simp only [Set.mem_ofPred_eq] at h
    rw [← hval]
    exact h

/-- Nosal and Rocheteau (2011), (10.63) p. 281: `U^b(m, b) = S(φ(m + gb))`. -/
theorem Ub_eq (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hg : 0 ≤ g) :
    Ub P φ g m b = tioliSurplus P (φ * (m + g * b)) :=
  (isGreatest_values1 hφ hm hb hg).csSup_eq

/-- Nosal and Rocheteau (2011), (10.63) p. 281, as printed: `U^b = u(q*) − c(q*)` if
`φ(m + gb) ≥ c(q*)`, and `U^b = u∘c⁻¹[φ(m + gb)] − φ(m + gb)` otherwise. -/
theorem Ub_eq_piecewise (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hg : 0 ≤ g) :
    Ub P φ g m b = if P.c P.qstar ≤ φ * (m + g * b) then P.u P.qstar - P.c P.qstar
      else P.u (P.cinv (φ * (m + g * b))) - φ * (m + g * b) := by
  rw [Ub_eq hφ hm hb hg, tioliSurplus]
  split_ifs with h
  · rw [min_eq_right h, P.cinv_c P.qstar_pos.le]
  · rw [min_eq_left (le_of_lt (not_le.mp h))]

/-- Nosal and Rocheteau (2011), (10.60)–(10.63) p. 281 ("The buyer's payoff is uniquely
determined"): an offer of step 1 that attains `U^b` has `q = min(q*, c⁻¹(φ(m + gb)))` and real
payment `c(q)`. -/
theorem step1_unique (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hF : Feasible1 P φ g m b x) (hv : P.u x.q - φ * (x.dm + x.db) = Ub P φ g m b) :
    x.q = tq P (φ * (m + g * b)) ∧ φ * (x.dm + x.db) = P.c (tq P (φ * (m + g * b))) := by
  have hw0 : 0 ≤ φ * (m + g * b) := by have := mul_nonneg hg hb; positivity
  obtain ⟨hq, hpay, -, hdm, -, hdb⟩ := hF
  rw [Ub_eq hφ hm hb hg, ← dmSurplus_eq P hw0] at hv
  have h := tioli_unique (P := P) hw0 (p := (x.q, φ * (x.dm + x.db)))
    ⟨hq, hpay, by nlinarith⟩ hv.ge
  simp only [Prod.mk.injEq] at h
  exact h

/-- Nosal and Rocheteau (2011), (10.69) p. 281 (`u⁻¹`): for `0 ≤ v < u(q*)` there is
`q ∈ [0, q*)` with `u(q) = v`. -/
theorem exists_u_eq {v : ℝ} (hv0 : 0 ≤ v) (hv : v < P.u P.qstar) :
    ∃ q, 0 ≤ q ∧ q < P.qstar ∧ P.u q = v := by
  have hivt := intermediate_value_Icc P.qstar_pos.le
    (P.u_continuousOn.mono Set.Icc_subset_Ici_self)
  obtain ⟨q, hq, hu⟩ := hivt ⟨by rw [P.u_zero]; exact hv0, hv.le⟩
  refine ⟨q, hq.1, lt_of_le_of_ne hq.2 fun h => ?_, hu⟩
  rw [h] at hu
  exact absurd hu hv.ne'

/-- Nosal and Rocheteau (2011), (10.69) p. 281: `u⁻¹` is well defined: `u(q₁) = u(q₂)` with
`q₁, q₂ ≥ 0` implies `q₁ = q₂`. -/
theorem u_injOn {q₁ q₂ : ℝ} (h₁ : 0 ≤ q₁) (h₂ : 0 ≤ q₂) (h : P.u q₁ = P.u q₂) : q₁ = q₂ :=
  P.u_strictMonoOn.injOn h₁ h₂ h

/-- Nosal and Rocheteau (2011), (10.64)–(10.68) p. 281: on step-2 feasible terms the seller gets at
most `u(q*) − c(q*) − U`, with equality only at `q = q*`, `φ(d_m + d_b) = u(q*) − U`. -/
theorem seller_le_case1 (hF : Feasible2 P φ U m b x) :
    -P.c x.q + φ * (x.dm + x.db) ≤ P.surplus P.qstar - U ∧
      (-P.c x.q + φ * (x.dm + x.db) = P.surplus P.qstar - U →
        x.q = P.qstar ∧ φ * (x.dm + x.db) = P.u P.qstar - U) := by
  obtain ⟨hq, hU, -⟩ := hF
  have hs : P.surplus x.q ≤ P.surplus P.qstar := P.qstar_isMaxOn (Set.mem_Ici.mpr hq)
  unfold DMPrefs.surplus at hs ⊢
  refine ⟨by linarith, fun he => ?_⟩
  have hq' : x.q = P.qstar := by
    by_contra hne
    have := P.surplus_lt_qstar hq hne
    unfold DMPrefs.surplus at this
    linarith
  refine ⟨hq', ?_⟩
  rw [hq'] at hU he
  linarith

/-- Nosal and Rocheteau (2011), (10.64)–(10.70) p. 281: if `u(q₂) = W + U` with `W = φ(m + b)` and
`0 ≤ q₂ ≤ q*`, the seller gets at most `W − c(q₂)` on step-2 feasible terms, with equality only
at `q = q₂`, `φ(d_m + d_b) = W`. -/
theorem seller_le_case2 (hφ : 0 < φ) (hF : Feasible2 P φ U m b x) {q₂ : ℝ} (hq₂ : 0 ≤ q₂)
    (hq₂s : q₂ ≤ P.qstar) (hu : P.u q₂ = φ * (m + b) + U) :
    -P.c x.q + φ * (x.dm + x.db) ≤ φ * (m + b) - P.c q₂ ∧
      (-P.c x.q + φ * (x.dm + x.db) = φ * (m + b) - P.c q₂ →
        x.q = q₂ ∧ φ * (x.dm + x.db) = φ * (m + b)) := by
  obtain ⟨hq, hU, -, hdm, -, hdb⟩ := hF
  have hy : φ * (x.dm + x.db) ≤ φ * (m + b) := by nlinarith
  rcases lt_or_ge x.q q₂ with hlt | hle
  · have hs := P.surplus_strictMonoOn ⟨hq, hlt.le.trans hq₂s⟩ ⟨hq₂, hq₂s⟩ hlt
    unfold DMPrefs.surplus at hs
    have : -P.c x.q + φ * (x.dm + x.db) < φ * (m + b) - P.c q₂ := by linarith
    exact ⟨this.le, fun he => absurd he this.ne⟩
  · have hc := P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq₂) (Set.mem_Ici.mpr hq) hle
    refine ⟨by linarith, fun he => ?_⟩
    have hy' : φ * (x.dm + x.db) = φ * (m + b) := by linarith
    refine ⟨?_, hy'⟩
    have hcc : P.c x.q = P.c q₂ := by linarith
    exact P.c_strictMonoOn.injOn hq hq₂ hcc

/-- Nosal and Rocheteau (2011), (10.67)–(10.68) p. 281: for `φ > 0`, `m, b ≥ 0`,
`U ≤ u(q*) − c(q*)` and `φ(m + b) ≥ u(q*) − U`, the solutions of step 2 are exactly the
transfers in `[0, m] × [0, b]` with `q = q*` and `φ(d_m + d_b) = u(q*) − U`. -/
theorem isStep2Opt_iff_case1 (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hU : U ≤ P.surplus P.qstar) (hc : P.u P.qstar - U ≤ φ * (m + b)) :
    IsStep2Opt P φ U m b x ↔ (0 ≤ x.dm ∧ x.dm ≤ m ∧ 0 ≤ x.db ∧ x.db ≤ b) ∧ x.q = P.qstar ∧
      φ * (x.dm + x.db) = P.u P.qstar - U := by
  have hy0 : 0 ≤ P.u P.qstar - U := by
    unfold DMPrefs.surplus at hU; have := P.c_nonneg P.qstar_pos.le; linarith
  constructor
  · rintro ⟨hF, hopt⟩
    obtain ⟨dm, db, h1, h2, h3, h4, h5⟩ := exists_split hφ hm hb hy0 hc
    have hF0 : Feasible2 P φ U m b ⟨P.qstar, dm, db⟩ :=
      ⟨P.qstar_pos.le, by dsimp only; rw [h5]; linarith, h1, h2, h3, h4⟩
    have hge := hopt _ hF0
    dsimp only at hge
    rw [h5] at hge
    obtain ⟨hle, heq⟩ := seller_le_case1 hF
    unfold DMPrefs.surplus at hle heq
    obtain ⟨-, -, hdm0, hdm, hdb0, hdb⟩ := hF
    exact ⟨⟨hdm0, hdm, hdb0, hdb⟩, heq (by linarith)⟩
  · rintro ⟨⟨hdm0, hdm, hdb0, hdb⟩, hq, hy⟩
    have hF : Feasible2 P φ U m b x :=
      ⟨by rw [hq]; exact P.qstar_pos.le, by rw [hq, hy]; linarith, hdm0, hdm, hdb0, hdb⟩
    refine ⟨hF, fun x' hF' => ?_⟩
    have := (seller_le_case1 hF').1
    unfold DMPrefs.surplus at this
    rw [hq, hy]
    linarith

/-- Nosal and Rocheteau (2011), (10.69)–(10.70) p. 281: for `φ > 0`, `m, b ≥ 0` and
`φ(m + b) < u(q*) − U`, with `u(q₂) = φ(m + b) + U`, the unique solution of step 2 is
`q = q₂ = u⁻¹[φ(m + b) + U]`, `(d_m, d_b) = (m, b)`. -/
theorem isStep2Opt_iff_case2 (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hc : φ * (m + b) < P.u P.qstar - U) {q₂ : ℝ} (hq₂ : 0 ≤ q₂)
    (hu : P.u q₂ = φ * (m + b) + U) : IsStep2Opt P φ U m b x ↔ x = ⟨q₂, m, b⟩ := by
  have hq₂s : q₂ ≤ P.qstar := by
    by_contra h
    push Not at h
    have := P.u_strictMonoOn (Set.mem_Ici.mpr P.qstar_pos.le) (Set.mem_Ici.mpr hq₂) h
    linarith
  have hF0 : Feasible2 P φ U m b ⟨q₂, m, b⟩ :=
    ⟨hq₂, by dsimp only; rw [hu]; linarith, hm, le_rfl, hb, le_rfl⟩
  constructor
  · rintro ⟨hF, hopt⟩
    have hge := hopt _ hF0
    dsimp only at hge
    obtain ⟨hle, heq⟩ := seller_le_case2 hφ hF hq₂ hq₂s hu
    obtain ⟨hq', hy⟩ := heq (by linarith)
    obtain ⟨-, -, -, hdm, -, hdb⟩ := hF
    have hsum : x.dm + x.db = m + b := mul_left_cancel₀ hφ.ne' hy
    obtain ⟨q, dm, db⟩ := x
    simp only [Terms.mk.injEq]
    dsimp only at hq' hsum hdm hdb
    exact ⟨hq', by linarith, by linarith⟩
  · rintro rfl
    refine ⟨hF0, fun x' hF' => ?_⟩
    have := (seller_le_case2 hφ hF' hq₂ hq₂s hu).1
    dsimp only
    linarith

/-- Nosal and Rocheteau (2011), p. 281 ("there are a continuum of transfers"): if
`φ(m + b) > u(q*) − U` with `m, b > 0`, step 2 has two distinct solutions (same `q = q*` and
payment, different composition). -/
theorem step2_composition_not_unique (hφ : 0 < φ) (hm : 0 < m) (hb : 0 < b)
    (hU : U ≤ P.surplus P.qstar) (hc : P.u P.qstar - U < φ * (m + b)) :
    ∃ x₁ x₂, IsStep2Opt P φ U m b x₁ ∧ IsStep2Opt P φ U m b x₂ ∧ x₁ ≠ x₂ := by
  have hy0 : 0 < P.u P.qstar - U := by
    unfold DMPrefs.surplus at hU; have := P.c_pos P.qstar_pos; linarith
  have hW : 0 < φ * (m + b) := by positivity
  set θ := (P.u P.qstar - U) / (φ * (m + b)) with hθ
  have hθ0 : 0 < θ := div_pos hy0 hW
  have hθ1 : θ < 1 := (div_lt_one hW).mpr hc
  have hθW : φ * (θ * m + θ * b) = P.u P.qstar - U := by rw [hθ]; field_simp
  set ε := min (θ * m) ((1 - θ) * b) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (mul_pos (by linarith) hb)
  have hε1 : ε ≤ θ * m := min_le_left _ _
  have hε2 : ε ≤ (1 - θ) * b := min_le_right _ _
  have hiff := fun x => isStep2Opt_iff_case1 (P := P) (x := x) hφ hm.le hb.le hU hc.le
  refine ⟨⟨P.qstar, θ * m, θ * b⟩, ⟨P.qstar, θ * m - ε, θ * b + ε⟩, (hiff _).mpr
    ⟨⟨by positivity, by nlinarith, by positivity, by nlinarith⟩, rfl, hθW⟩, (hiff _).mpr
    ⟨⟨by linarith, by nlinarith, by positivity, by nlinarith⟩, rfl, ?_⟩, ?_⟩
  · dsimp only; rw [← hθW]; ring
  · intro h
    simp only [Terms.mk.injEq] at h
    linarith [h.2.1]

/-- Nosal and Rocheteau (2011), (10.64)–(10.70) p. 281: for `φ > 0`, `m, b ≥ 0` and
`0 ≤ U ≤ u(q*) − c(q*)`, a solution of step 2 gives the buyer exactly `U`, and any two solutions
have the same output and the same real payment. -/
theorem IsStep2Opt.buyer_eq_and_unique (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hU0 : 0 ≤ U)
    (hU : U ≤ P.surplus P.qstar) (hx : IsStep2Opt P φ U m b x) :
    P.u x.q - φ * (x.dm + x.db) = U ∧ ∀ x', IsStep2Opt P φ U m b x' →
      x'.q = x.q ∧ φ * (x'.dm + x'.db) = φ * (x.dm + x.db) := by
  rcases le_or_gt (P.u P.qstar - U) (φ * (m + b)) with hc | hc
  · have hiff := fun x => isStep2Opt_iff_case1 (P := P) (x := x) hφ hm hb hU hc
    obtain ⟨-, hq, hy⟩ := (hiff x).mp hx
    refine ⟨by rw [hq, hy]; ring, fun x' hx' => ?_⟩
    obtain ⟨-, hq', hy'⟩ := (hiff x').mp hx'
    exact ⟨hq'.trans hq.symm, hy'.trans hy.symm⟩
  · obtain ⟨q₂, hq₂, -, hu⟩ := exists_u_eq (P := P) (v := φ * (m + b) + U)
      (by have := mul_nonneg hφ.le (add_nonneg hm hb); linarith) (by linarith)
    have hiff := fun x => isStep2Opt_iff_case2 (P := P) (x := x) hφ hm hb hc hq₂ hu
    have h1 := (hiff x).mp hx
    refine ⟨by rw [h1]; dsimp only; rw [hu]; ring, fun x' hx' => ?_⟩
    rw [(hiff x').mp hx', h1]
    exact ⟨rfl, rfl⟩

/-- Nosal and Rocheteau (2011), p. 281: a solution of step 2 gives the buyer exactly the surplus
`U` determined in step 1. -/
theorem IsStep2Opt.buyer_eq (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hU0 : 0 ≤ U)
    (hU : U ≤ P.surplus P.qstar) (hx : IsStep2Opt P φ U m b x) :
    P.u x.q - φ * (x.dm + x.db) = U :=
  (hx.buyer_eq_and_unique hφ hm hb hU0 hU).1

/-- Nosal and Rocheteau (2011), p. 281 ("the terms of trade are chosen so that the allocation is
pairwise Pareto efficient"): no terms with transfers in `[0, m] × [0, b]` make one side better
off and the other no worse off than a solution of step 2. -/
theorem IsStep2Opt.pareto (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hU0 : 0 ≤ U)
    (hU : U ≤ P.surplus P.qstar) (hx : IsStep2Opt P φ U m b x) :
    ¬ ∃ x' : Terms, (0 ≤ x'.q ∧ 0 ≤ x'.dm ∧ x'.dm ≤ m ∧ 0 ≤ x'.db ∧ x'.db ≤ b) ∧
      P.u x.q - φ * (x.dm + x.db) ≤ P.u x'.q - φ * (x'.dm + x'.db) ∧
      -P.c x.q + φ * (x.dm + x.db) ≤ -P.c x'.q + φ * (x'.dm + x'.db) ∧
      (P.u x.q - φ * (x.dm + x.db) < P.u x'.q - φ * (x'.dm + x'.db) ∨
        -P.c x.q + φ * (x.dm + x.db) < -P.c x'.q + φ * (x'.dm + x'.db)) := by
  rintro ⟨x', ⟨hq', hdm0, hdm, hdb0, hdb⟩, hbuy, hsell, hstrict⟩
  obtain ⟨hbx, huniq⟩ := hx.buyer_eq_and_unique hφ hm hb hU0 hU
  have hF' : Feasible2 P φ U m b x' := ⟨hq', by linarith, hdm0, hdm, hdb0, hdb⟩
  have hle := hx.2 x' hF'
  have hx' : IsStep2Opt P φ U m b x' := ⟨hF', fun x'' h'' => (hx.2 x'' h'').trans hsell⟩
  obtain ⟨e1, e2⟩ := huniq x' hx'
  rw [e1, e2] at hstrict
  rcases hstrict with h | h <;> exact absurd h (lt_irrefl _)

/-- Nosal and Rocheteau (2011), p. 281 ("`U^s(m, b) ≥ 0` since the allocation determined in the
first step ... is still feasible in the second step"): for `φ > 0`, `m, b ≥ 0`, `g ∈ [0, 1]`. -/
theorem Us_nonneg (hφ : 0 < φ) (hm : 0 ≤ m) (hb : 0 ≤ b) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    0 ≤ Us P φ g m b := by
  obtain ⟨⟨x, ⟨hq, hpay, hdm0, hdm, hdb0, hdb⟩, hv⟩, -⟩ := isGreatest_values1 (P := P) hφ hm hb hg0
  have hgb : g * b ≤ b := by nlinarith
  have hF : Feasible2 P φ (Ub P φ g m b) m b x :=
    ⟨hq, by rw [Ub_eq hφ hm hb hg0, hv], hdm0, hdm, hdb0, hdb.trans hgb⟩
  have hbdd : BddAbove (values2 P φ (Ub P φ g m b) m b) := by
    refine ⟨P.surplus P.qstar - Ub P φ g m b, ?_⟩
    rintro v ⟨x', hF', rfl⟩
    exact (seller_le_case1 hF').1
  have hmem : -P.c x.q + φ * (x.dm + x.db) ∈ values2 P φ (Ub P φ g m b) m b := ⟨x, hF, rfl⟩
  have := le_csSup hbdd hmem
  unfold Us
  linarith

/-- Nosal and Rocheteau (2011), (10.71) p. 282 with (10.32): the buyer's CM objective under the
pairwise mechanism, `−φm − ωb + β[σU^b(m, b) + φ(m + b)]`. -/
noncomputable def pairwiseObj (P : DMPrefs) (β σ g φ ω m b : ℝ) : ℝ :=
  -(φ * m) - ω * b + β * (σ * Ub P φ g m b + φ * (m + b))

/-- Nosal and Rocheteau (2011), (10.71) p. 282: an equilibrium of the economy with pairwise trade:
positive prices and `(M, B)` solves the buyer's CM problem over `m, b ≥ 0`. -/
def IsPairwiseEq (P : DMPrefs) (β σ g M B φ ω : ℝ) : Prop :=
  0 < φ ∧ 0 < ω ∧ ∀ m b : ℝ, 0 ≤ m → 0 ≤ b → pairwiseObj P β σ g φ ω m b ≤
    pairwiseObj P β σ g φ ω M B

/-- Nosal and Rocheteau (2011), (10.71) p. 282: for `m, b ≥ 0` the CM objective under pairwise
trade is the CM objective (10.32) of the illiquid-bond economy of §10.3.2. -/
theorem pairwiseObj_eq {β σ ω : ℝ} (hφ : 0 < φ) (hg : 0 ≤ g) (hm : 0 ≤ m) (hb : 0 ≤ b) :
    pairwiseObj P β σ g φ ω m b = cmObj β σ g φ ω (tioliSurplus P) m b := by
  rw [pairwiseObj, cmObj, Ub_eq hφ hm hb hg]

/-- Nosal and Rocheteau (2011), p. 282 ("this portfolio problem is identical to (10.38)"): for
`m, b ≥ 0` the CM objective is `β[−rφm − ((r − r_b)/(1 + r_b))φb + σU^b(m, b)]`, the core
portfolio objective of (10.38). -/
theorem pairwiseObj_eq_objective {β σ ω : ℝ} (hβ : 0 < β) (hφ : 0 < φ) (hω : 0 < ω)
    (hg : 0 ≤ g) (hm : 0 ≤ m) (hb : 0 ≤ b) :
    pairwiseObj P β σ g φ ω m b = β * objective ![rate β, bondCost (rate β) (bondRate φ ω)]
      ![1, g] σ (tioliSurplus P) ![φ * m, φ * b] := by
  rw [pairwiseObj_eq hφ hg hm hb, cmObj_eq hβ hφ hω]

/-- Nosal and Rocheteau (2011), p. 282 ("the buyer's demands for money and bonds are identical to
the ones in the liquidity-constrained economy"): with `M, B ≥ 0`, the equilibria with pairwise
trade are those of §10.3.2. -/
theorem isPairwiseEq_iff_isBondEq {β σ M B ω : ℝ} (hg : 0 ≤ g) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    IsPairwiseEq P β σ g M B φ ω ↔ IsBondEq β σ g (tioliSurplus P) M B φ ω := by
  constructor
  · rintro ⟨hφ, hω, h⟩
    refine ⟨hφ, hω, fun m b hm hb => ?_⟩
    rw [← pairwiseObj_eq hφ hg hm hb, ← pairwiseObj_eq hφ hg hM hB]
    exact h m b hm hb
  · rintro ⟨hφ, hω, h⟩
    refine ⟨hφ, hω, fun m b hm hb => ?_⟩
    rw [pairwiseObj_eq hφ hg hm hb, pairwiseObj_eq hφ hg hM hB]
    exact h m b hm hb

/-- Nosal and Rocheteau (2011), p. 282 ("the rate of return of bonds is given by (10.41)"): with
pairwise trade, `β ∈ (0, 1)`, `σ > 0`, `g ≥ 0`, `M, B > 0` and `Ω > 0` the optimal liquid wealth
at cost `r`, `(φ, ω)` is an equilibrium iff `r_b = r(1 − g)/(1 + gr)` and `φ = Ω/(M + gB)`. -/
theorem isPairwiseEq_iff {β σ Ω M B ω : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ)
    (hg : 0 ≤ g) (hΩ : 0 < Ω) (hmax : IsMaxOn (reduced (rate β) σ (tioliSurplus P)) (Set.Ici 0) Ω)
    (hM : 0 < M) (hB : 0 < B) :
    IsPairwiseEq P β σ g M B φ ω ↔
      bondRate φ ω = illiquidRate (rate β) g ∧ φ = Ω / (M + g * B) := by
  rw [isPairwiseEq_iff_isBondEq hg hM.le hB.le]
  exact isBondEq_iff (tioliSurplus_shape P) hβ0 hβ1 hσ hg hΩ hmax hM hB

/-- Nosal and Rocheteau (2011), pp. 280–282: with pairwise trade, for every `DMPrefs`,
`β ∈ (0, 1)`, `σ > 0`, `g ≥ 0` and `M, B > 0` the equilibrium prices exist and are unique. -/
theorem existsUnique_isPairwiseEq (P : DMPrefs) {β σ g M B : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hσ : 0 < σ) (hg : 0 ≤ g) (hM : 0 < M) (hB : 0 < B) :
    ∃! p : ℝ × ℝ, IsPairwiseEq P β σ g M B p.1 p.2 := by
  simp only [isPairwiseEq_iff_isBondEq (P := P) (β := β) (σ := σ) hg hM.le hB.le]
  exact existsUnique_isBondEq P hβ0 hβ1 hσ hg hM hB

/-- Nosal and Rocheteau (2011), p. 282: under `DMPrefs.Smooth`, if `0 < φ(m + gb) < c(q*)` an
additional unit of money raises the buyer's surplus (10.63) at rate `φ(u'(q)/c'(q) − 1)`. -/
theorem hasDerivAt_Ub_money (hS : P.Smooth) (hw0 : 0 < φ * (m + g * b))
    (hw : φ * (m + g * b) < P.c P.qstar) :
    HasDerivAt (fun m' => tioliSurplus P (φ * (m' + g * b)))
      (φ * (ratio P (P.cinv (φ * (m + g * b))) - 1)) m := by
  have hin : HasDerivAt (fun m' : ℝ => φ * (m' + g * b)) (φ * 1) m :=
    ((hasDerivAt_id m).add_const (g * b)).const_mul φ
  have h := (hasDerivAt_tioliSurplus hS hw0 hw).comp m hin
  have e : (ratio P (P.cinv (φ * (m + g * b))) - 1) * (φ * 1) =
      φ * (ratio P (P.cinv (φ * (m + g * b))) - 1) := by ring
  rw [e] at h
  exact h

/-- Nosal and Rocheteau (2011), p. 282 ("the marginal unit of bond commands a surplus that is `g`
times the surplus that the marginal unit of money generates"): under `DMPrefs.Smooth`, if
`0 < φ(m + gb) < c(q*)`, an additional bond raises the buyer's surplus at rate
`φg(u'(q)/c'(q) − 1)`. -/
theorem hasDerivAt_Ub_bonds (hS : P.Smooth) (hw0 : 0 < φ * (m + g * b))
    (hw : φ * (m + g * b) < P.c P.qstar) :
    HasDerivAt (fun b' => tioliSurplus P (φ * (m + g * b')))
      (φ * g * (ratio P (P.cinv (φ * (m + g * b))) - 1)) b := by
  have hin : HasDerivAt (fun b' : ℝ => φ * (m + g * b')) (φ * (g * 1)) b :=
    (((hasDerivAt_id b).const_mul g).const_add m).const_mul φ
  have h := (hasDerivAt_tioliSurplus hS hw0 hw).comp b hin
  have e : (ratio P (P.cinv (φ * (m + g * b))) - 1) * (φ * (g * 1)) =
      φ * g * (ratio P (P.cinv (φ * (m + g * b))) - 1) := by ring
  rw [e] at h
  exact h

/-- Nosal and Rocheteau (2011), (10.63) p. 281, non-vacuity: with `u = 2√q`, `c = q`, `φ = 1`,
`g = 1/2`, `m = 1/8`, `b = 1/4` the buyer's surplus is `U^b = 2√(1/4) − 1/4 = 3/4`. -/
theorem Ub_sqrt_instance : Ub sqrtLinear 1 (1 / 2) (1 / 8) (1 / 4) = 3 / 4 := by
  rw [Ub_eq one_pos (by norm_num) (by norm_num) (by norm_num)]
  rw [sqrtSurplus_of_le (by norm_num) (by norm_num)]
  have : Real.sqrt (1 * (1 / 8 + 1 / 2 * (1 / 4)) : ℝ) = 1 / 2 := by
    rw [show (1 * (1 / 8 + 1 / 2 * (1 / 4)) : ℝ) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [this]
  norm_num

/-- Nosal and Rocheteau (2011), (10.69)–(10.70) p. 281, non-vacuity: in `Ub_sqrt_instance`
(`U^b = 3/4`, `φ(m + b) = 3/8 < u(q*) − U^b = 5/4`) step 2 gives `q = 81/256`
(`2√q = 9/8`) and `(d_m, d_b) = (1/8, 1/4)`. -/
theorem step2_case2_instance :
    IsStep2Opt sqrtLinear 1 (3 / 4) (1 / 8) (1 / 4) ⟨81 / 256, 1 / 8, 1 / 4⟩ := by
  have hq : sqrtLinear.qstar = 1 := sqrtLinear_qstar
  have hu1 : sqrtLinear.u 1 = 2 := by
    change 2 * Real.sqrt 1 = 2; rw [Real.sqrt_one]; norm_num
  have hu : sqrtLinear.u (81 / 256) = 1 * (1 / 8 + 1 / 4) + 3 / 4 := by
    change 2 * Real.sqrt (81 / 256) = _
    rw [show (81 / 256 : ℝ) = (9 / 16) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine (isStep2Opt_iff_case2 one_pos (by norm_num) (by norm_num) ?_ (by norm_num) hu).mpr rfl
  rw [hq, hu1]; norm_num

/-- Nosal and Rocheteau (2011), (10.67)–(10.68) p. 281, non-vacuity: with `u = 2√q`, `c = q`,
`φ = 1`, `m = b = 2` and `U = 1 = u(q*) − c(q*)`, step 2 gives `q = q* = 1` paid by
`(d_m, d_b) = (1, 0)` (and the composition is not unique). -/
theorem step2_case1_instance :
    IsStep2Opt sqrtLinear 1 1 2 2 ⟨sqrtLinear.qstar, 1, 0⟩ := by
  have hq : sqrtLinear.qstar = 1 := sqrtLinear_qstar
  have hu1 : sqrtLinear.u 1 = 2 := by
    change 2 * Real.sqrt 1 = 2; rw [Real.sqrt_one]; norm_num
  have hs : sqrtLinear.surplus sqrtLinear.qstar = 1 := by
    rw [hq, DMPrefs.surplus, hu1]; change (2 : ℝ) - 1 = 1; norm_num
  refine (isStep2Opt_iff_case1 one_pos (by norm_num) (by norm_num) hs.ge ?_).mpr
    ⟨⟨by norm_num, by norm_num, le_rfl, by norm_num⟩, rfl, ?_⟩
  · rw [hq, hu1]; norm_num
  · dsimp only; rw [hq, hu1]; norm_num

/-- Nosal and Rocheteau (2011), p. 282, non-vacuity of `IsPairwiseEq`: with `u = 2√q`, `c = q`,
`β = 1/2`, `σ = 1`, `g = 1/2`, `M = 1`, `B = 2`, the prices `φ = 1/8`, `ω = 3/32`
(`r_b = 1/3`) are an equilibrium with pairwise trade. -/
theorem pairwise_instance : IsPairwiseEq sqrtLinear (1 / 2) 1 (1 / 2) 1 2 (1 / 8) (3 / 32) :=
  (isPairwiseEq_iff_isBondEq (by norm_num) zero_le_one zero_le_two).mpr illiquid_instance

end NosalRocheteau.CompetingMedia.PairwiseTrade
