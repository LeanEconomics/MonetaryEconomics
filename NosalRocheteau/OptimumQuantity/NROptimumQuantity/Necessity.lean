/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NROptimumQuantity.FriedmanRule
import NRMoneyInEquilibrium.Proportional

/-!
# The Friedman rule is not necessary for the first best

Nosal and Rocheteau (2011), Chapter 6, Section 6.4 "Necessity of the Friedman Rule",
pp. 138–142, eqs. (6.23)–(6.25), Figs. 6.4–6.5.

**The mechanism (p. 138).** For `z ≥ c(q*)` it prescribes `q = q*`, `d = c(q*)`; for
`z < c(q*)` it prescribes `q = u⁻¹(z) < q*`, `d = z` (`mq`, `md`, `uinv`, `mech_of_le`,
`mech_of_lt`). It is a `TradingProtocol` (`mech`), so it satisfies the liquidity constraint and
both participation constraints: it is individually rational (`mech_ir`). It is pairwise Pareto
efficient for every `z ≥ 0` (`mech_pairwiseEfficient`): no `(q', d')` with `q' ≥ 0`, `d' ≤ z`
makes one party better off without making the other worse off. The buyer's surplus is the step
function `[u(q*) − c(q*)] 1{z ≥ c(q*)}` (`mech_Sb`, Fig. 6.5 top), and the seller's is
`z − c(u⁻¹(z))` below `c(q*)` and `0` above (`mech_seller`).

**The buyer's problem (6.23)** is `max_{z ≥ 0} −i z + σ [u(q*) − c(q*)] 1{z ≥ c(q*)}`
(`obj623`, `demandObj_mech`). For `i > 0`, with `Δ = −i c(q*) + σ [u(q*) − c(q*)]`, its solutions
are exactly `z = c(q*)` if `Δ > 0`, `z ∈ {0, c(q*)}` if `Δ = 0`, and `z = 0` if `Δ < 0`
(`isMaxOn_623_iff`); at `i = 0` they are `z ≥ c(q*)` (`isMaxOn_623_zero_iff`). Money is valued
iff `Δ ≥ 0` (`exists_monetary_iff`), and then the monetary solution trades `q*` whatever `i`:
**money is superneutral** (`superneutral`).

**(6.24)–(6.25).** With `i = γ/β − 1`, `Δ ≥ 0` iff `γ ≤ γ̄ = β + σ [u(q*) − c(q*)]/[(1 + r) c(q*)]`
(`gammaBar`, `delta_nonneg_iff_624`, `exists_monetary_gamma_iff`, `superneutral_gamma`), and
`γ̄ ≥ 1` iff (6.25) `c(q*) ≤ σ u(q*)/(r + σ)` (`gammaBar_ge_one_iff_625`): under (6.25) the first
best is implemented at price stability `γ = 1` (`price_stability_625`), whereas under
take-it-or-leave-it offers `γ = 1 > β` gives `q < q*` (`tioli_price_stability_lt`). Instance
`u = 2√q`, `c = q`: `γ̄ = β(1 + σ)` and (6.25) iff `r ≤ σ` (`sqrtLinear_gammaBar`,
`sqrtLinear_625`).
-/

namespace NosalRocheteau.OptimumQuantity.Necessity

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.OptimumQuantity.FriedmanRule
open NosalRocheteau.MoneyInEquilibrium.Proportional.Inverse

/-! ### The mechanism -/

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), p. 138: the inverse `u⁻¹` of the buyer's utility on
`[0, u(q*)]` (clamped to `[0, q*]`). -/
noncomputable def uinv (z : ℝ) : ℝ := invQ P.u P.qstar z

/-- Nosal and Rocheteau (2011), p. 138: the mechanism's quantity, `q* ` if `z ≥ c(q*)`,
`u⁻¹(z)` otherwise. -/
noncomputable def mq (z : ℝ) : ℝ := if P.c P.qstar ≤ z then P.qstar else uinv P z

/-- Nosal and Rocheteau (2011), p. 138: the mechanism's real payment, `c(q*)` if `z ≥ c(q*)`,
`z` otherwise. -/
noncomputable def md (z : ℝ) : ℝ := if P.c P.qstar ≤ z then P.c P.qstar else z

variable {P}

/-- Nosal and Rocheteau (2011), p. 138: `u⁻¹(z) ∈ [0, q*]`. -/
theorem uinv_mem (z : ℝ) : uinv P z ∈ Set.Icc 0 P.qstar :=
  invQ_mem P.qstar_pos (P.u_continuousOn.mono Set.Icc_subset_Ici_self) P.u_zero z

/-- Nosal and Rocheteau (2011), p. 138: `u(u⁻¹(z)) = z` for `z ∈ [0, u(q*)]`. -/
theorem u_uinv {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ P.u P.qstar) : P.u (uinv P z) = z :=
  f_invQ_of_mem P.qstar_pos (P.u_strictMonoOn.mono Set.Icc_subset_Ici_self)
    (P.u_continuousOn.mono Set.Icc_subset_Ici_self) P.u_zero ⟨hz0, hz⟩

/-- Nosal and Rocheteau (2011), p. 138: `c(q*) < u(q*)`. -/
theorem c_qstar_lt_u : P.c P.qstar < P.u P.qstar :=
  (P.c_lt_u_iff P.qstar_pos).mpr P.qstar_lt_qbar

/-- Nosal and Rocheteau (2011), p. 138: for `z ≥ c(q*)` the mechanism gives `q = q*`,
`d = c(q*)`. -/
theorem mech_of_le {z : ℝ} (h : P.c P.qstar ≤ z) : mq P z = P.qstar ∧ md P z = P.c P.qstar := by
  simp [mq, md, h]

/-- Nosal and Rocheteau (2011), p. 138: for `0 ≤ z < c(q*)` the mechanism gives
`q = u⁻¹(z) < q*` with `u(q) = z`, and `d = z`. -/
theorem mech_of_lt {z : ℝ} (hz0 : 0 ≤ z) (h : z < P.c P.qstar) :
    mq P z = uinv P z ∧ md P z = z ∧ uinv P z < P.qstar ∧ P.u (uinv P z) = z := by
  have hu := u_uinv hz0 (h.trans c_qstar_lt_u).le
  refine ⟨by simp [mq, not_le.mpr h], by simp [md, not_le.mpr h], ?_, hu⟩
  rcases (uinv_mem (P := P) z).2.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    rw [heq] at hu
    linarith [c_qstar_lt_u (P := P)]

variable (P) in
/-- Nosal and Rocheteau (2011), p. 138, Fig. 6.4: the mechanism as a trading protocol: liquidity
constraint `d ≤ z`, seller participation `c(q) ≤ d`, buyer participation `d ≤ u(q)`. -/
noncomputable def mech : TradingProtocol P where
  q := mq P
  d := md P
  q_nonneg z _ := by
    unfold mq
    split_ifs
    · exact P.qstar_pos.le
    · exact (uinv_mem z).1
  d_le z _ := by
    unfold md
    split_ifs with h
    · exact h
    · exact le_rfl
  seller_ir z hz := by
    unfold mq md
    split_ifs with h
    · exact le_rfl
    · have hm := uinv_mem (P := P) z
      have := c_le_u_of_le_qstar hm.1 hm.2
      rwa [u_uinv hz ((not_le.mp h).trans c_qstar_lt_u).le] at this
  buyer_ir z hz := by
    unfold mq md
    split_ifs with h
    · exact c_le_u_of_le_qstar P.qstar_pos.le le_rfl
    · rw [u_uinv hz ((not_le.mp h).trans c_qstar_lt_u).le]

/-- Nosal and Rocheteau (2011), p. 138: the mechanism is individually rational: for every
`z ≥ 0`, both `u^b = u(q) − d ≥ 0` and `u^s = d − c(q) ≥ 0`. -/
theorem mech_ir {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ P.u (mq P z) - md P z ∧ 0 ≤ md P z - P.c (mq P z) :=
  ⟨sub_nonneg.mpr ((mech P).buyer_ir z hz), sub_nonneg.mpr ((mech P).seller_ir z hz)⟩

/-- Nosal and Rocheteau (2011), p. 140, Fig. 6.5 (top panel): the buyer's surplus under the
mechanism is the step function `[u(q*) − c(q*)] 1{z ≥ c(q*)}`. -/
theorem mech_Sb {z : ℝ} (hz : 0 ≤ z) :
    (mech P).Sb z = if P.c P.qstar ≤ z then P.surplus P.qstar else 0 := by
  change P.u (mq P z) - md P z = _
  split_ifs with h
  · rw [(mech_of_le h).1, (mech_of_le h).2]
    rfl
  · have h' := mech_of_lt hz (not_le.mp h)
    rw [h'.1, h'.2.1, h'.2.2.2, sub_self]

/-- Nosal and Rocheteau (2011), pp. 138–140, Fig. 6.4: the seller's surplus under the mechanism:
`0` if `z ≥ c(q*)` (the buyer gets the whole match surplus), `z − c(u⁻¹(z)) = u(q) − c(q)` if
`z < c(q*)` (the seller gets the whole match surplus). -/
theorem mech_seller {z : ℝ} (hz : 0 ≤ z) :
    (P.c P.qstar ≤ z → md P z - P.c (mq P z) = 0) ∧
      (z < P.c P.qstar → md P z - P.c (mq P z) = P.surplus (mq P z)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [(mech_of_le h).1, (mech_of_le h).2, sub_self]
  · have h' := mech_of_lt hz h
    rw [h'.1, h'.2.1]
    unfold DMPrefs.surplus
    rw [h'.2.2.2]

/-- Nosal and Rocheteau (2011), p. 138: the terms `(q, d)` are feasible in a match where the
buyer holds `z`: `q ≥ 0` and the liquidity constraint `d ≤ z`. -/
def MechFeasible (z q d : ℝ) : Prop := 0 ≤ q ∧ d ≤ z

variable (P) in
/-- Nosal and Rocheteau (2011), p. 138: pairwise Pareto efficiency of `(q, d)` given `z`: it is
feasible and every feasible `(q', d')` that makes neither party worse off gives both exactly the
same payoffs (no joint defection by the matched pair is profitable). -/
def PairwiseEfficient (z q d : ℝ) : Prop :=
  MechFeasible z q d ∧ ∀ q' d', MechFeasible z q' d' → P.u q - d ≤ P.u q' - d' →
    d - P.c q ≤ d' - P.c q' → P.u q' - d' = P.u q - d ∧ d' - P.c q' = d - P.c q

/-- Nosal and Rocheteau (2011), p. 138: the mechanism is pairwise Pareto efficient for every
`z ≥ 0` (even among agreements with negative payments). -/
theorem mech_pairwiseEfficient {z : ℝ} (hz : 0 ≤ z) :
    PairwiseEfficient P z (mq P z) (md P z) := by
  refine ⟨⟨(mech P).q_nonneg z hz, (mech P).d_le z hz⟩, fun q' d' hf hb hs => ?_⟩
  by_cases h : P.c P.qstar ≤ z
  · rw [(mech_of_le h).1, (mech_of_le h).2] at hb hs ⊢
    have hmax : P.surplus q' ≤ P.surplus P.qstar := P.qstar_isMaxOn (Set.mem_Ici.mpr hf.1)
    unfold DMPrefs.surplus at hmax
    constructor <;> linarith
  · have h' := mech_of_lt hz (not_le.mp h)
    rw [h'.1, h'.2.1] at hb hs ⊢
    have hq := uinv_mem (P := P) z
    have hle : q' ≤ uinv P z := by
      by_contra hlt
      push Not at hlt
      have := P.c_strictMonoOn (Set.mem_Ici.mpr hq.1) (Set.mem_Ici.mpr hf.1) hlt
      linarith [hf.2]
    have heq : q' = uinv P z := by
      rcases hle.lt_or_eq with hlt | heq
      · exfalso
        have := P.surplus_strictMonoOn ⟨hf.1, hle.trans hq.2⟩ hq hlt
        unfold DMPrefs.surplus at this
        rw [h'.2.2.2] at this hb
        linarith
      · exact heq
    subst heq
    rw [h'.2.2.2] at hb ⊢
    constructor <;> linarith [hf.2]

/-! ### The buyer's problem (6.23) -/

variable (P) in
/-- Nosal and Rocheteau (2011), eq. (6.23), p. 140: the objective
`−i z + σ [u(q*) − c(q*)] 1{z ≥ c(q*)}`. -/
noncomputable def obj623 (σ i z : ℝ) : ℝ :=
  -i * z + σ * (if P.c P.qstar ≤ z then P.surplus P.qstar else 0)

variable (P) in
/-- Nosal and Rocheteau (2011), p. 140: the buyer's net payoff from holding `c(q*)`,
`Δ = −i c(q*) + σ [u(q*) − c(q*)]`. -/
noncomputable def delta (σ i : ℝ) : ℝ := -i * P.c P.qstar + σ * P.surplus P.qstar

variable {σ i : ℝ}

/-- Nosal and Rocheteau (2011), eq. (6.23), p. 140: under the mechanism the money-demand
objective (6.6) is (6.23). -/
theorem demandObj_mech {z : ℝ} (hz : 0 ≤ z) : demandObj (mech P).Sb σ i z = obj623 P σ i z := by
  rw [demandObj, mech_Sb hz, obj623]

/-- Nosal and Rocheteau (2011), eq. (6.23), p. 140: below `c(q*)` the objective is `−i z`. -/
theorem obj623_of_lt {z : ℝ} (h : z < P.c P.qstar) : obj623 P σ i z = -i * z := by
  simp [obj623, not_le.mpr h]

/-- Nosal and Rocheteau (2011), eq. (6.23), p. 140: from `c(q*)` on the objective is
`−i z + σ [u(q*) − c(q*)]`. -/
theorem obj623_of_le {z : ℝ} (h : P.c P.qstar ≤ z) :
    obj623 P σ i z = -i * z + σ * P.surplus P.qstar := by
  simp [obj623, h]

/-- Nosal and Rocheteau (2011), eq. (6.23), p. 140: for `i > 0` the solutions of (6.23) are
`z = c(q*)` if `Δ > 0`, `z ∈ {0, c(q*)}` if `Δ = 0`, and `z = 0` if `Δ < 0`. -/
theorem isMaxOn_623_iff (hi : 0 < i) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (obj623 P σ i) (Set.Ici 0) z ↔
      (0 < delta P σ i ∧ z = P.c P.qstar) ∨ (delta P σ i = 0 ∧ (z = 0 ∨ z = P.c P.qstar)) ∨
        (delta P σ i < 0 ∧ z = 0) := by
  have hc := zbar_pos P
  have v0 : obj623 P σ i 0 = 0 := by rw [obj623_of_lt hc]; ring
  have vc : obj623 P σ i (P.c P.qstar) = delta P σ i := by rw [obj623_of_le le_rfl, delta]
  have bound : ∀ x, 0 ≤ x → obj623 P σ i x ≤ 0 ∨ obj623 P σ i x ≤ delta P σ i := by
    intro x hx
    rcases lt_or_ge x (P.c P.qstar) with h | h
    · left; rw [obj623_of_lt h]; nlinarith
    · right; rw [obj623_of_le h, delta]; nlinarith
  constructor
  · intro hmax
    have a0 : obj623 P σ i 0 ≤ obj623 P σ i z := hmax (Set.mem_Ici.mpr le_rfl)
    have ac : obj623 P σ i (P.c P.qstar) ≤ obj623 P σ i z := hmax (Set.mem_Ici.mpr hc.le)
    rw [v0] at a0
    rw [vc] at ac
    rcases lt_or_ge z (P.c P.qstar) with h | h
    · rw [obj623_of_lt h] at a0 ac
      have hz0 : z = 0 := by nlinarith
      rcases lt_or_eq_of_le (show delta P σ i ≤ 0 by nlinarith) with hd | hd
      · exact Or.inr (Or.inr ⟨hd, hz0⟩)
      · exact Or.inr (Or.inl ⟨hd, Or.inl hz0⟩)
    · rw [obj623_of_le h] at a0 ac
      have hzc : z = P.c P.qstar := by
        rw [delta] at ac
        nlinarith
      have hd : 0 ≤ delta P σ i := by
        rw [delta]
        rw [hzc] at a0
        linarith
      rcases hd.lt_or_eq with hd | hd
      · exact Or.inl ⟨hd, hzc⟩
      · exact Or.inr (Or.inl ⟨hd.symm, Or.inr hzc⟩)
  · intro hcase x (hx : 0 ≤ x)
    change obj623 P σ i x ≤ obj623 P σ i z
    rcases hcase with ⟨hd, rfl⟩ | ⟨hd, rfl | rfl⟩ | ⟨hd, rfl⟩
    · rw [vc]; rcases bound x hx with h | h <;> linarith
    · rw [v0]; rcases bound x hx with h | h <;> linarith
    · rw [vc]; rcases bound x hx with h | h <;> linarith
    · rw [v0]; rcases bound x hx with h | h <;> linarith

/-- Nosal and Rocheteau (2011), eq. (6.23), p. 140: at `i = 0` (with `σ > 0`) the solutions of
(6.23) are exactly `z ≥ c(q*)`. -/
theorem isMaxOn_623_zero_iff (hσ : 0 < σ) {z : ℝ} :
    IsMaxOn (obj623 P σ 0) (Set.Ici 0) z ↔ P.c P.qstar ≤ z := by
  have hS := P.surplus_qstar_pos
  constructor
  · intro hmax
    by_contra h
    push Not at h
    have ac : obj623 P σ 0 (P.c P.qstar) ≤ obj623 P σ 0 z :=
      hmax (Set.mem_Ici.mpr (zbar_pos P).le)
    rw [obj623_of_le le_rfl, obj623_of_lt h] at ac
    nlinarith
  · intro h x (hx : 0 ≤ x)
    change obj623 P σ 0 x ≤ obj623 P σ 0 z
    rw [obj623_of_le h]
    rcases lt_or_ge x (P.c P.qstar) with h' | h'
    · rw [obj623_of_lt h']; nlinarith
    · rw [obj623_of_le h']; simp

/-- Nosal and Rocheteau (2011), p. 140: for `i > 0`, money is valued (some solution of (6.23)
has `z > 0`) iff `Δ = −i c(q*) + σ [u(q*) − c(q*)] ≥ 0`, and then `z = c(q*)` is a solution. -/
theorem exists_monetary_iff (hi : 0 < i) :
    (∃ z, 0 < z ∧ IsMaxOn (obj623 P σ i) (Set.Ici 0) z) ↔ 0 ≤ delta P σ i := by
  have hc := zbar_pos P
  constructor
  · rintro ⟨z, hz, hmax⟩
    rcases (isMaxOn_623_iff hi hz.le).mp hmax with ⟨hd, -⟩ | ⟨hd, -⟩ | ⟨-, rfl⟩
    · exact hd.le
    · exact hd.ge
    · exact absurd hz (lt_irrefl 0)
  · intro hd
    refine ⟨P.c P.qstar, hc, (isMaxOn_623_iff hi hc.le).mpr ?_⟩
    rcases hd.lt_or_eq with hd | hd
    · exact Or.inl ⟨hd, rfl⟩
    · exact Or.inr (Or.inl ⟨hd.symm, Or.inr rfl⟩)

/-- Nosal and Rocheteau (2011), p. 140: **superneutrality**: whenever money is valued
(`i > 0`, `Δ ≥ 0`), `z = c(q*)` solves (6.23) and every monetary solution trades `q*`,
independently of `i`; if `Δ > 0` it is the unique solution. -/
theorem superneutral (hi : 0 < i) (hd : 0 ≤ delta P σ i) :
    IsMaxOn (obj623 P σ i) (Set.Ici 0) (P.c P.qstar) ∧ mq P (P.c P.qstar) = P.qstar ∧
      (∀ z, 0 < z → IsMaxOn (obj623 P σ i) (Set.Ici 0) z → mq P z = P.qstar) ∧
      (0 < delta P σ i → ∀ z, 0 ≤ z → IsMaxOn (obj623 P σ i) (Set.Ici 0) z →
        z = P.c P.qstar) := by
  have hc := zbar_pos P
  refine ⟨(exists_monetary_iff hi).mpr hd |>.elim fun _ _ => ?_, (mech_of_le le_rfl).1,
    fun z hz hmax => ?_, fun hd' z hz hmax => ?_⟩
  · refine (isMaxOn_623_iff hi hc.le).mpr ?_
    rcases hd.lt_or_eq with hd | hd
    · exact Or.inl ⟨hd, rfl⟩
    · exact Or.inr (Or.inl ⟨hd.symm, Or.inr rfl⟩)
  · rcases (isMaxOn_623_iff hi hz.le).mp hmax with ⟨-, rfl⟩ | ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩
    · exact (mech_of_le le_rfl).1
    · exact absurd hz (lt_irrefl 0)
    · exact (mech_of_le le_rfl).1
    · exact absurd hz (lt_irrefl 0)
  · rcases (isMaxOn_623_iff hi hz).mp hmax with ⟨-, h⟩ | ⟨hd0, -⟩ | ⟨hd0, -⟩
    · exact h
    · linarith
    · linarith

/-- Nosal and Rocheteau (2011), p. 140: `Δ ≥ 0` iff `i ≤ σ [u(q*) − c(q*)]/c(q*)`. -/
theorem delta_nonneg_iff : 0 ≤ delta P σ i ↔ i ≤ σ * P.surplus P.qstar / P.c P.qstar := by
  have hc := zbar_pos P
  rw [delta, le_div_iff₀ hc]
  constructor <;> intro h <;> linarith

/-! ### The threshold `γ̄` (6.24) and condition (6.25) -/

variable (P) in
/-- Nosal and Rocheteau (2011), eq. (6.24), p. 140: the highest money growth rate compatible with
a monetary equilibrium, `γ̄ = β + σ [u(q*) − c(q*)]/[(1 + r) c(q*)]`. -/
noncomputable def gammaBar (β σ : ℝ) : ℝ :=
  β + σ * P.surplus P.qstar / ((1 + Env.rate β) * P.c P.qstar)

/-- Nosal and Rocheteau (2011), eq. (6.24), p. 140: `γ̄ = β (1 + σ [u(q*) − c(q*)]/c(q*))`. -/
theorem gammaBar_eq {β : ℝ} (hβ : 0 < β) (σ : ℝ) :
    gammaBar P β σ = β * (1 + σ * P.surplus P.qstar / P.c P.qstar) := by
  have hc := (zbar_pos P).ne'
  unfold gammaBar Env.rate
  rw [add_sub_cancel]
  field_simp

/-- Nosal and Rocheteau (2011), eq. (6.24), p. 140: with `i = γ/β − 1`, `Δ ≥ 0` iff `γ ≤ γ̄`. -/
theorem delta_nonneg_iff_624 {β γ : ℝ} (hβ : 0 < β) :
    0 ≤ delta P σ (nominalRate β γ) ↔ γ ≤ gammaBar P β σ := by
  have hc := zbar_pos P
  rw [delta_nonneg_iff, gammaBar_eq hβ, nominalRate, sub_le_iff_le_add, add_comm,
    div_le_iff₀ hβ, mul_comm]

/-- Nosal and Rocheteau (2011), eq. (6.24), p. 140: for `γ > β`, a monetary equilibrium exists
under the mechanism iff `γ ≤ γ̄`. -/
theorem exists_monetary_gamma_iff {β γ : ℝ} (hβ : 0 < β) (hγ : β < γ) :
    (∃ z, 0 < z ∧ IsMaxOn (obj623 P σ (nominalRate β γ)) (Set.Ici 0) z) ↔
      γ ≤ gammaBar P β σ := by
  rw [exists_monetary_iff ((nominalRate_pos_iff hβ).mpr hγ), delta_nonneg_iff_624 hβ]

/-- Nosal and Rocheteau (2011), pp. 140–141: superneutrality in terms of money growth: for every
`γ ∈ (β, γ̄]`, `z = c(q*)` solves (6.23) and every monetary solution trades `q*`. -/
theorem superneutral_gamma {β γ : ℝ} (hβ : 0 < β) (hγ : β < γ) (hγb : γ ≤ gammaBar P β σ) :
    IsMaxOn (obj623 P σ (nominalRate β γ)) (Set.Ici 0) (P.c P.qstar) ∧
      ∀ z, 0 < z → IsMaxOn (obj623 P σ (nominalRate β γ)) (Set.Ici 0) z → mq P z = P.qstar := by
  have h := superneutral ((nominalRate_pos_iff hβ).mpr hγ) ((delta_nonneg_iff_624 hβ).mpr hγb)
  exact ⟨h.1, h.2.2.1⟩

/-- Nosal and Rocheteau (2011), eq. (6.25), p. 140: for `0 < β < 1` (`r > 0`) and `σ > 0`,
`γ̄ ≥ 1` iff `c(q*) ≤ σ u(q*)/(r + σ)`. -/
theorem gammaBar_ge_one_iff_625 {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) :
    1 ≤ gammaBar P β σ ↔ P.c P.qstar ≤ σ / (Env.rate β + σ) * P.u P.qstar := by
  have hc := zbar_pos P
  have hr := Env.rate_pos hβ hβ1
  have hrs : 0 < Env.rate β + σ := by linarith
  have e : β = 1 / (1 + Env.rate β) := Env.beta_eq_inv hβ
  set r := Env.rate β with hr_def
  rw [gammaBar_eq hβ, e, one_div_mul_eq_div, le_div_iff₀ (by linarith),
    one_mul, div_mul_eq_mul_div, le_div_iff₀ hrs, ← sub_le_iff_le_add', add_sub_cancel_left,
    le_div_iff₀ hc]
  unfold DMPrefs.surplus
  constructor <;> intro h <;> nlinarith

/-- Nosal and Rocheteau (2011), p. 140: under (6.25) the first best is implemented under price
stability `γ = 1`: `z = c(q*)` solves (6.23) at `i = r` and every monetary solution trades `q*`. -/
theorem price_stability_625 {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ)
    (h : P.c P.qstar ≤ σ / (Env.rate β + σ) * P.u P.qstar) :
    IsMaxOn (obj623 P σ (nominalRate β 1)) (Set.Ici 0) (P.c P.qstar) ∧
      ∀ z, 0 < z → IsMaxOn (obj623 P σ (nominalRate β 1)) (Set.Ici 0) z → mq P z = P.qstar :=
  superneutral_gamma hβ hβ1 ((gammaBar_ge_one_iff_625 hβ hβ1 hσ).mpr h)

/-- Nosal and Rocheteau (2011), p. 138 (contrast): under take-it-or-leave-it offers price
stability `γ = 1 > β` gives `q < q*`: there the Friedman rule is necessary. -/
theorem tioli_price_stability_lt {β : ℝ} (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β)
    (hβ1 : β < 1) : qEq P σ (nominalRate β 1) < P.qstar :=
  (qEq_mem_of_pos hS hσ ((nominalRate_pos_iff hβ).mpr hβ1)).2

/-! ### Instance: `u = 2√q`, `c = q` -/

/-- Nosal and Rocheteau (2011), eq. (6.24), p. 140, with `u = 2√q`, `c = q` (`q* = 1`,
`u(q*) = 2`, `c(q*) = 1`): `γ̄ = β (1 + σ)`. -/
theorem sqrtLinear_gammaBar {β : ℝ} (hβ : 0 < β) (σ : ℝ) :
    gammaBar Examples.sqrtLinear β σ = β * (1 + σ) := by
  rw [gammaBar_eq hβ]
  have hu : Examples.sqrtLinear.u Examples.sqrtLinear.qstar = 2 := by
    rw [Examples.sqrtLinear_qstar]
    change 2 * Real.sqrt 1 = 2
    rw [Real.sqrt_one, mul_one]
  have hc : Examples.sqrtLinear.c Examples.sqrtLinear.qstar = 1 := by
    rw [Examples.sqrtLinear_qstar]
    rfl
  rw [DMPrefs.surplus, hu, hc]
  ring

/-- Nosal and Rocheteau (2011), eq. (6.25), p. 140, with `u = 2√q`, `c = q`: (6.25) holds iff
`r ≤ σ`; e.g. `β = 9/10`, `σ = 1/2` gives `γ̄ = 27/20 ≥ 1`. -/
theorem sqrtLinear_625 {r : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ) :
    (Examples.sqrtLinear.c Examples.sqrtLinear.qstar ≤
        σ / (r + σ) * Examples.sqrtLinear.u Examples.sqrtLinear.qstar ↔ r ≤ σ) ∧
      gammaBar Examples.sqrtLinear (9 / 10) (1 / 2) = 27 / 20 := by
  have hu : Examples.sqrtLinear.u Examples.sqrtLinear.qstar = 2 := by
    rw [Examples.sqrtLinear_qstar]
    change 2 * Real.sqrt 1 = 2
    rw [Real.sqrt_one, mul_one]
  have hc : Examples.sqrtLinear.c Examples.sqrtLinear.qstar = 1 := by
    rw [Examples.sqrtLinear_qstar]
    rfl
  refine ⟨?_, by rw [sqrtLinear_gammaBar (by norm_num)]; norm_num⟩
  rw [hu, hc, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

end NosalRocheteau.OptimumQuantity.Necessity
