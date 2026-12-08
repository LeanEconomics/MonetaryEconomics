/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.Proportional
import NREnvironment.Examples
import Mathlib.Data.Set.Card

/-!
# Strategic complementarities and payments

Nosal and Rocheteau (2011), Chapter 8, Section 8.3 "Strategic Complementarities and Payments",
pp. 207–214, eqs. (8.22)–(8.31).

Sellers invest (utility cost `ζ > 0`) in a record-keeping technology before matching; terms of
trade are proportional (buyer share `θ ∈ (0, 1)`), reusing the core proportional solution
`NosalRocheteau.MoneyInEquilibrium.Proportional`.

* **Terms of trade (8.22)–(8.25).** With credit, the liquidity constraint never binds: the
  solutions are exactly `q = q*`, `d + b = (1 − θ)u(q*) + θc(q*)`, `d ≤ z`; `d = 0` is one of them
  (`credit_terms_iff`, `credit_terms_credit_only`). Without credit (`b = 0`) the problem is the core
  proportional problem, with `q(z) = z_θ⁻¹(z) < q*` below `z_θ(q*)` (`nocredit_terms_iff`,
  `qP_lt_qstar`).
* **Sellers (8.26)–(8.28).** The payoff from not investing rises with `z` from `0` to
  `σ(1 − θ)(u* − c*)`; a threshold `z_c ∈ (0, z_θ(q*))` solving (8.27) exists, and is unique,
  iff `ζ < σ(1 − θ)(u* − c*)` (`zc_existsUnique_iff`); the seller's best response is the step
  function (8.28) (`sellerBR_iff`); for `ζ > σ(1 − θ)(u* − c*)` not investing is strictly dominant
  (`sellerBR_iff_of_bound_lt`). The buyer's gain from credit is `θ/(1 − θ)` times the seller's
  (`buyer_gain_eq`), the hold-up problem.
* **Buyers (8.29)–(8.31).** The buyer's problem has a unique solution `z(Λ)` for every
  `Λ ∈ [0, 1]` (`buyer_existsUnique`); `z(Λ) = 0` iff `Λ ≥ Λ_c = [σθ − (1 − θ)i]/(σθ)`
  (`zB_eq_zero_iff`, derivative-free), and `Λ_c > 0` iff `i < σθ/(1 − θ)` (`lamC_pos_iff`);
  `z(Λ)` is antitone (`zB_antitoneOn`, revealed preference, derivative-free) and, with
  derivatives, strictly decreasing on `[0, Λ_c]` (`zB_strictAntiOn`), with the closed form and
  the first-order conditions (8.30)–(8.31) (`zB_eq_of_lt`, `ratio_eq_831`, `numerator_830_eq_zero`,
  `num830_neg`).
* **Equilibria.** (a) `ζ > σ(1 − θ)(u* − c*)`: the unique equilibrium is `Λ = 0`
  (`isEquilibrium_iff_of_bound_lt`); (b) `ζ < σ(1 − θ)(u* − c*)` and `z_0 > z_c`: **exactly
  three** equilibria, pure monetary, pure credit and mixed (`equilibria_eq_three`,
  `equilibria_ncard_three`); (c) `z_0 < z_c`: the unique equilibrium is `Λ = 1`
  (`isEquilibrium_iff_of_z0_lt`). `z_0 > z_c` for all small `i` and `z_0 < z_c` for
  `i ≥ σθ/(1 − θ)` (`eventually_zc_lt_z0`, `z0_lt_zc_of_le`). Two edge cases the book omits:
  at `ζ = σ(1 − θ)(u* − c*)` there is a continuum of credit equilibria
  (`isEquilibrium_iff_of_eq_bound`, `equilibria_infinite_of_eq_bound`), and at `z_0 = z_c`
  exactly two equilibria (`isEquilibrium_iff_of_z0_eq`).
* **Welfare.** The book's "`ζ ≈ …`" (p. 213) is made exact: at `z_0 = z_c`,
  `W_1 − W_0 = σθ[(u* − c*) − (u − c)(q(z_0))] > 0` (`welfare_gap_at_zc`), so `W_1 > W_0` for all
  `z_0` near `z_c` (`eventually_welfare_zero_lt_one`); as `i → 0`, `W_0 → σ(u* − c*) > W_1`
  (`tendsto_welfare_z0`, `eventually_welfare_one_lt_zero`).
* **Instances** with `u = 2√q`, `c = q`, `σ = 1`, `θ = 1/2`: three equilibria at `i = 1/9`,
  `ζ = 1/4` (`SqrtLinear.sqrtLinear_three_equilibria`), a unique credit equilibrium at `i = 1`
  (`SqrtLinear.sqrtLinear_unique_credit`), a unique monetary equilibrium at `ζ = 1`
  (`SqrtLinear.sqrtLinear_unique_monetary`).
-/

namespace NosalRocheteau.MoneyCredit.Complementarities

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.Environment.Bargaining NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.Proportional
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus

variable {P : DMPrefs} {θ : ℝ}

/-! ### Terms of trade (8.22)–(8.25) -/

/-- Nosal and Rocheteau (2011), eqs. (8.22)–(8.24), p. 208: the constraints of the bargaining
problem in a match with a seller who accepts credit: `q ≥ 0`, the proportional split (8.23)
`−c(q) + d + b = ((1 − θ)/θ)(u(q) − d − b)` and the liquidity constraint (8.24) `d ≤ z`. -/
def CreditFeasible (P : DMPrefs) (θ z q d b : ℝ) : Prop :=
  0 ≤ q ∧ -P.c q + d + b = (1 - θ) / θ * (P.u q - d - b) ∧ d ≤ z

/-- Nosal and Rocheteau (2011), eq. (8.23), p. 208: for `θ > 0` the split constraint is the core
proportional constraint on the total payment `d + b`. -/
theorem creditFeasible_iff (hθ : 0 < θ) {z q d b : ℝ} :
    CreditFeasible P θ z q d b ↔ 0 ≤ q ∧ propConstraint P θ q (d + b) ∧ d ≤ z := by
  unfold CreditFeasible propConstraint
  rw [div_mul_eq_mul_div, eq_div_iff hθ.ne']
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, h3⟩

/-- Nosal and Rocheteau (2011), p. 208: with credit "`d ≤ z` never constrains the purchase of
`q`": for `θ ∈ (0, 1]` and `z ≥ 0`, `(q, d, b)` solves (8.22)–(8.24) iff `q = q*`,
`d + b = (1 − θ)u(q*) + θc(q*)` and `d ≤ z`. -/
theorem credit_terms_iff (hθ : 0 < θ) {z : ℝ} (hz : 0 ≤ z) {q d b : ℝ} :
    (CreditFeasible P θ z q d b ∧ ∀ q' d' b', CreditFeasible P θ z q' d' b' →
      P.u q' - d' - b' ≤ P.u q - d - b) ↔
      q = P.qstar ∧ d + b = nashPayment P θ ∧ d ≤ z := by
  constructor
  · rintro ⟨hf, hmax⟩
    rw [creditFeasible_iff hθ] at hf
    have key := (proportional_iff P (q := q) (y := d + b) hθ).mp ⟨hf.1, hf.2.1,
      fun q' y' hq' hc' => by
        have := hmax q' 0 y' ((creditFeasible_iff hθ).mpr ⟨hq', by rwa [zero_add], hz⟩)
        linarith⟩
    exact ⟨key.1, key.2, hf.2.2⟩
  · rintro ⟨hq, hy, hdz⟩
    have key := (proportional_iff P (q := q) (y := d + b) hθ).mpr ⟨hq, hy⟩
    refine ⟨(creditFeasible_iff hθ).mpr ⟨key.1, key.2.1, hdz⟩, fun q' d' b' hf' => ?_⟩
    rw [creditFeasible_iff hθ] at hf'
    have := key.2.2 q' (d' + b') hf'.1 hf'.2.1
    linarith

/-- Nosal and Rocheteau (2011), p. 208: "without loss of generality, assume that `d = 0`": the
credit-only terms `(q*, 0, (1 − θ)u(q*) + θc(q*))` solve (8.22)–(8.24) for every `z ≥ 0`. -/
theorem credit_terms_credit_only (hθ : 0 < θ) {z : ℝ} (hz : 0 ≤ z) :
    CreditFeasible P θ z P.qstar 0 (nashPayment P θ) ∧ ∀ q' d' b',
      CreditFeasible P θ z q' d' b' → P.u q' - d' - b' ≤ P.u P.qstar - 0 - nashPayment P θ :=
  (credit_terms_iff hθ hz).mpr ⟨rfl, zero_add _, hz⟩

/-- Nosal and Rocheteau (2011), p. 208: without credit (`b = 0`) the problem (8.22)–(8.24) is
the core proportional problem (4.35)–(4.37). -/
theorem nocredit_iff (hθ : 0 < θ) {z q d : ℝ} :
    CreditFeasible P θ z q d 0 ↔ PropFeasible P θ z q d := by
  rw [creditFeasible_iff hθ, add_zero]
  rfl

/-- Nosal and Rocheteau (2011), (8.25), p. 208: without credit the unique solution is
`q = q(z)` with payment `z_θ(q(z)) = min(z, z_θ(q*))`, `z_θ(q) = (1 − θ)u(q) + θc(q)`. -/
theorem nocredit_terms_iff (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {z : ℝ} (hz : 0 ≤ z) {q d : ℝ} :
    (CreditFeasible P θ z q d 0 ∧ ∀ q' d', CreditFeasible P θ z q' d' 0 →
      P.u q' - d' - 0 ≤ P.u q - d - 0) ↔ q = qP P θ z ∧ d = zP P θ (qP P θ z) := by
  simp only [sub_zero, nocredit_iff hθ0]
  constructor
  · rintro ⟨hf, hmax⟩
    exact prop_unique hθ0 hθ1 hf (hmax _ _ (prop_isMaxOn hθ0 hθ1 hz).1)
  · rintro ⟨rfl, rfl⟩
    exact prop_isMaxOn hθ0 hθ1 hz

/-- Nosal and Rocheteau (2011), (8.25), p. 208: `z(q) = (1 − θ)u(q) + θc(q)` is the core
payment schedule `z_θ`. -/
theorem zP_eq_825 (θ q : ℝ) : zP P θ q = (1 - θ) * P.u q + θ * P.c q := by
  unfold zP
  ring

/-- Nosal and Rocheteau (2011), (8.25), p. 208: "`q(z) < q*`" when `z < z_θ(q*)`. -/
theorem qP_lt_qstar (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ℝ} (hz : 0 ≤ z)
    (hzb : z < zP P θ P.qstar) : qP P θ z < P.qstar := by
  rcases (qP_mem (P := P) θ z).2.lt_or_eq with h | h
  · exact h
  · have := zP_qP_of_le (P := P) hθ0 hθ1 hz hzb.le
    rw [h] at this
    linarith

/-! ### The surplus in a money-only match -/

/-- Nosal and Rocheteau (2011), (8.26), p. 209: `q(0) = 0`. -/
theorem qP_zero (θ : ℝ) : qP P θ 0 = 0 := by
  simp only [qP, Inverse.invQ, le_refl, ↓reduceIte]

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus `(u − c)(q(z))` is `0` at
`z = 0`. -/
theorem surplus_qP_zero (θ : ℝ) : P.surplus (qP P θ 0) = 0 := by
  rw [qP_zero, P.surplus_zero]

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus `(u − c)(q(z))` is
nondecreasing in `z`. -/
theorem surplus_qP_monotone (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Monotone (fun z => P.surplus (qP P θ z)) := fun _ _ hxy =>
  P.surplus_strictMonoOn.monotoneOn (qP_mem θ _) (qP_mem θ _) (qP_monotone hθ0 hθ1 hxy)

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus is strictly increasing in `z`
on `[0, z_θ(q*)]`. -/
theorem surplus_qP_strictMonoOn (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    StrictMonoOn (fun z => P.surplus (qP P θ z)) (Set.Icc 0 (zP P θ P.qstar)) :=
  fun _ hx _ hy hxy => P.surplus_strictMonoOn (qP_mem θ _) (qP_mem θ _)
    (qP_strictMonoOn hθ0 hθ1 hx hy hxy)

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus is continuous in `z`. -/
theorem surplus_qP_continuous (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Continuous (fun z => P.surplus (qP P θ z)) :=
  P.surplus_continuousOn.comp_continuous (qP_continuous hθ0 hθ1)
    fun z => Set.mem_Ici.mpr (qP_mem θ z).1

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus is `u* − c*` for
`z ≥ z_θ(q*)`. -/
theorem surplus_qP_of_le (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ℝ} (hz : zP P θ P.qstar ≤ z) :
    P.surplus (qP P θ z) = P.surplus P.qstar := by
  rw [qP_of_le hθ0 hθ1 hz]

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus is below `u* − c*` for
`0 ≤ z < z_θ(q*)`. -/
theorem surplus_qP_lt (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ℝ} (hz : 0 ≤ z)
    (hzb : z < zP P θ P.qstar) : P.surplus (qP P θ z) < P.surplus P.qstar :=
  P.surplus_lt_qstar (qP_mem θ z).1 (qP_lt_qstar hθ0 hθ1 hz hzb).ne

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus is positive for `z > 0`. -/
theorem surplus_qP_pos (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ℝ} (hz : 0 < z) :
    0 < P.surplus (qP P θ z) := by
  have hq : 0 < qP P θ z := by
    rcases le_or_gt (zP P θ P.qstar) z with h | h
    · rw [qP_of_le hθ0 hθ1 h]
      exact P.qstar_pos
    · have := qP_strictMonoOn (P := P) hθ0 hθ1 ⟨le_rfl, (zP_qstar_pos hθ0 hθ1).le⟩
        ⟨hz.le, h.le⟩ hz
      rwa [qP_zero] at this
  exact P.surplus_pos hq ((qP_mem θ z).2.trans_lt P.qstar_lt_qbar)

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus is nonnegative. -/
theorem surplus_qP_nonneg (θ z : ℝ) : 0 ≤ P.surplus (qP P θ z) := by
  have := P.surplus_strictMonoOn.monotoneOn ⟨le_rfl, P.qstar_pos.le⟩ (qP_mem θ z)
    (qP_mem θ z).1
  rwa [P.surplus_zero] at this

/-- Nosal and Rocheteau (2011), (8.26), p. 209: the match surplus is at most `u* − c*`. -/
theorem surplus_qP_le (θ z : ℝ) : P.surplus (qP P θ z) ≤ P.surplus P.qstar :=
  P.qstar_isMaxOn (Set.mem_Ici.mpr (qP_mem θ z).1)

/-- Nosal and Rocheteau (2011), (8.26), p. 209: below a point `w < z_θ(q*)` the match surplus is
strictly ordered: for `z, w ≥ 0`, `z < w ↔ (u − c)(q(z)) < (u − c)(q(w))`. -/
theorem lt_iff_surplus_qP_lt (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z w : ℝ} (hz : 0 ≤ z)
    (hw : 0 ≤ w) (hwb : w < zP P θ P.qstar) :
    z < w ↔ P.surplus (qP P θ z) < P.surplus (qP P θ w) := by
  constructor
  · intro h
    exact surplus_qP_strictMonoOn hθ0 hθ1 ⟨hz, (h.trans hwb).le⟩ ⟨hw, hwb.le⟩ h
  · intro h
    by_contra hle
    have := surplus_qP_monotone (P := P) hθ0 hθ1 (not_lt.mp hle)
    exact absurd h (not_lt.mpr this)

/-- Nosal and Rocheteau (2011), (8.26), p. 209: if `0 ≤ w < z_θ(q*)` and `w < z`, the match
surplus at `z` strictly exceeds that at `w` (also beyond `z_θ(q*)`). -/
theorem surplus_qP_lt_of_lt (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z w : ℝ} (hw : 0 ≤ w)
    (hwb : w < zP P θ P.qstar) (h : w < z) :
    P.surplus (qP P θ w) < P.surplus (qP P θ z) := by
  rcases le_or_gt z (zP P θ P.qstar) with hz | hz
  · exact surplus_qP_strictMonoOn hθ0 hθ1 ⟨hw, hwb.le⟩ ⟨hw.trans h.le, hz⟩ h
  · rw [surplus_qP_of_le hθ0 hθ1 hz.le]
    exact surplus_qP_lt hθ0 hθ1 hw hwb

/-! ### The seller's investment decision (8.26)–(8.28) -/

/-- Nosal and Rocheteau (2011), eq. (8.26), p. 209, left side: a seller's expected payoff when he
does not invest and buyers hold real balances `z`, `σ(1 − θ)[u(q(z)) − c(q(z))]`. -/
noncomputable def sellerNo (P : DMPrefs) (θ σ z : ℝ) : ℝ := σ * (1 - θ) * P.surplus (qP P θ z)

/-- Nosal and Rocheteau (2011), eq. (8.26), p. 209, right side: a seller's expected payoff when
he invests, `σ(1 − θ)[u(q*) − c(q*)] − ζ`. -/
noncomputable def sellerYes (P : DMPrefs) (θ σ ζ : ℝ) : ℝ :=
  σ * (1 - θ) * P.surplus P.qstar - ζ

variable {σ i ζ : ℝ}

/-- Nosal and Rocheteau (2011), p. 209: the left side of (8.26) "equals `0` if `z = 0`". -/
theorem sellerNo_zero (θ σ : ℝ) : sellerNo P θ σ 0 = 0 := by
  rw [sellerNo, surplus_qP_zero, mul_zero]

/-- Nosal and Rocheteau (2011), p. 209: "the left side of (8.26) is increasing in `z`"
(nondecreasing on `ℝ`, strictly on `[0, z_θ(q*)]` by `surplus_qP_strictMonoOn`). -/
theorem sellerNo_monotone (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hσ : 0 ≤ σ) :
    Monotone (sellerNo P θ σ) := fun _ _ hxy =>
  mul_le_mul_of_nonneg_left (surplus_qP_monotone hθ0 hθ1 hxy) (mul_nonneg hσ (by linarith))

/-- Nosal and Rocheteau (2011), p. 209: the left side of (8.26) equals `σ(1 − θ)(u* − c*)` for
`z ≥ (1 − θ)u(q*) + θc(q*)`. -/
theorem sellerNo_of_le (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ℝ} (hz : zP P θ P.qstar ≤ z) :
    sellerNo P θ σ z = σ * (1 - θ) * P.surplus P.qstar := by
  rw [sellerNo, surplus_qP_of_le hθ0 hθ1 hz]

/-- Nosal and Rocheteau (2011), Fig. 8.5, p. 210: the buyer's gain from credit,
`θ[(u* − c*) − (u − c)(q(z))]`, is `θ/(1 − θ)` times the seller's gain
`(1 − θ)[(u* − c*) − (u − c)(q(z))]` (the hold-up problem). -/
theorem buyer_gain_eq (hθ1 : θ < 1) (z : ℝ) :
    θ * (P.surplus P.qstar - P.surplus (qP P θ z)) =
      θ / (1 - θ) * ((1 - θ) * (P.surplus P.qstar - P.surplus (qP P θ z))) := by
  have : (1 : ℝ) - θ ≠ 0 := by linarith
  field_simp

open Classical in
/-- Nosal and Rocheteau (2011), eq. (8.27), p. 209: the threshold `z_c ∈ (0, z_θ(q*))` solving
`u(q(z_c)) − c(q(z_c)) = u(q*) − c(q*) − ζ/(σ(1 − θ))` (`0` if there is none). -/
noncomputable def zc (P : DMPrefs) (θ σ ζ : ℝ) : ℝ :=
  if h : ∃ z, z ∈ Set.Ioo 0 (zP P θ P.qstar) ∧
      P.surplus (qP P θ z) = P.surplus P.qstar - ζ / (σ * (1 - θ)) then h.choose else 0

/-- Nosal and Rocheteau (2011), eq. (8.27), p. 209: for `θ ∈ (0, 1)`, `σ > 0` and `ζ > 0`, a
threshold `z_c ∈ (0, z_θ(q*))` solving (8.27) exists, and is unique, iff
`ζ < σ(1 − θ)(u* − c*)`. -/
theorem zc_existsUnique_iff (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ) :
    (∃! z, z ∈ Set.Ioo 0 (zP P θ P.qstar) ∧
      P.surplus (qP P θ z) = P.surplus P.qstar - ζ / (σ * (1 - θ))) ↔
      ζ < σ * (1 - θ) * P.surplus P.qstar := by
  have hk : 0 < σ * (1 - θ) := mul_pos hσ (by linarith)
  constructor
  · rintro ⟨z, ⟨hz, he⟩, -⟩
    have := surplus_qP_pos (P := P) hθ0.le hθ1.le hz.1
    rw [he, sub_pos, div_lt_iff₀ hk] at this
    linarith
  · intro hb
    set t := P.surplus P.qstar - ζ / (σ * (1 - θ)) with ht
    have ht0 : 0 < t := by
      rw [ht, sub_pos, div_lt_iff₀ hk]
      linarith
    have ht1 : t < P.surplus P.qstar := by
      rw [ht]
      linarith [div_pos hζ hk]
    have hab := (zP_qstar_pos (P := P) hθ0.le hθ1.le).le
    obtain ⟨z, hz, he⟩ := intermediate_value_Ioo hab
      (surplus_qP_continuous (P := P) hθ0.le hθ1.le).continuousOn
      (show t ∈ Set.Ioo (P.surplus (qP P θ 0)) (P.surplus (qP P θ (zP P θ P.qstar))) by
        rw [surplus_qP_zero, surplus_qP_of_le hθ0.le hθ1.le le_rfl]
        exact ⟨ht0, ht1⟩)
    refine ⟨z, ⟨hz, he⟩, fun w ⟨hw, hwe⟩ => ?_⟩
    exact (surplus_qP_strictMonoOn hθ0.le hθ1.le).injOn ⟨hw.1.le, hw.2.le⟩
      ⟨hz.1.le, hz.2.le⟩ (hwe.trans he.symm)

/-- Nosal and Rocheteau (2011), eq. (8.27), p. 209: if `0 < ζ < σ(1 − θ)(u* − c*)`, `z_c` lies
in `(0, z_θ(q*))` and solves (8.27). -/
theorem zc_spec (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) :
    zc P θ σ ζ ∈ Set.Ioo 0 (zP P θ P.qstar) ∧
      P.surplus (qP P θ (zc P θ σ ζ)) = P.surplus P.qstar - ζ / (σ * (1 - θ)) := by
  have h := ((zc_existsUnique_iff (P := P) hθ0 hθ1 hσ hζ).mpr hb).exists
  simp only [zc, h, ↓reduceDIte]
  exact h.choose_spec

/-- Nosal and Rocheteau (2011), eqs. (8.26)–(8.27), p. 209: the seller's net gain from
investing is `σ(1 − θ)[(u − c)(q(z_c)) − (u − c)(q(z))]`. -/
theorem sellerYes_sub_sellerNo (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) (z : ℝ) :
    sellerYes P θ σ ζ - sellerNo P θ σ z =
      σ * (1 - θ) * (P.surplus (qP P θ (zc P θ σ ζ)) - P.surplus (qP P θ z)) := by
  have h1 : (1 : ℝ) - θ ≠ 0 := by linarith
  have h2 : σ ≠ 0 := hσ.ne'
  rw [(zc_spec hθ0 hθ1 hσ hζ hb).2, sellerYes, sellerNo]
  field_simp

/-- Nosal and Rocheteau (2011), p. 209: sellers strictly prefer to invest iff buyers' real
balances are below the threshold, `z < z_c`. -/
theorem sellerNo_lt_iff (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) {z : ℝ} (hz : 0 ≤ z) :
    sellerNo P θ σ z < sellerYes P θ σ ζ ↔ z < zc P θ σ ζ := by
  have hk : 0 < σ * (1 - θ) := mul_pos hσ (by linarith)
  have hs := zc_spec (P := P) hθ0 hθ1 hσ hζ hb
  rw [← sub_pos, sellerYes_sub_sellerNo hθ0 hθ1 hσ hζ hb, mul_pos_iff_of_pos_left hk, sub_pos,
    lt_iff_surplus_qP_lt hθ0.le hθ1.le hz hs.1.1.le hs.1.2]

/-- Nosal and Rocheteau (2011), p. 209: sellers strictly prefer not to invest iff `z > z_c`. -/
theorem sellerYes_lt_iff (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) {z : ℝ} :
    sellerYes P θ σ ζ < sellerNo P θ σ z ↔ zc P θ σ ζ < z := by
  have hk : 0 < σ * (1 - θ) := mul_pos hσ (by linarith)
  have hs := zc_spec (P := P) hθ0 hθ1 hσ hζ hb
  rw [← sub_neg, sellerYes_sub_sellerNo hθ0 hθ1 hσ hζ hb, mul_neg_iff, sub_neg]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · by_contra hle
      exact absurd h (not_lt.mpr (surplus_qP_monotone hθ0.le hθ1.le (not_lt.mp hle)))
    · exact absurd hk (not_lt.mpr h.le)
  · intro h
    exact Or.inl ⟨hk, surplus_qP_lt_of_lt hθ0.le hθ1.le hs.1.1.le hs.1.2 h⟩

/-- Nosal and Rocheteau (2011), eq. (8.28), p. 209: the seller's best response: a measure
`Λ ∈ [0, 1]` of sellers invest, all of them if investing is strictly better, none if it is
strictly worse. -/
def SellerBR (P : DMPrefs) (θ σ ζ z Λ : ℝ) : Prop :=
  Λ ∈ Set.Icc 0 1 ∧ (sellerNo P θ σ z < sellerYes P θ σ ζ → Λ = 1) ∧
    (sellerYes P θ σ ζ < sellerNo P θ σ z → Λ = 0)

/-- Nosal and Rocheteau (2011), eq. (8.28), p. 209: for `0 < ζ < σ(1 − θ)(u* − c*)` the seller's
reaction function is the decreasing step function `Λ = 1` if `z < z_c`, `Λ ∈ [0, 1]` if
`z = z_c`, `Λ = 0` if `z > z_c`. -/
theorem sellerBR_iff (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) {z Λ : ℝ} (hz : 0 ≤ z) :
    SellerBR P θ σ ζ z Λ ↔ (z < zc P θ σ ζ ∧ Λ = 1) ∨ (z = zc P θ σ ζ ∧ Λ ∈ Set.Icc 0 1) ∨
      (zc P θ σ ζ < z ∧ Λ = 0) := by
  rw [SellerBR, sellerNo_lt_iff hθ0 hθ1 hσ hζ hb hz, sellerYes_lt_iff hθ0 hθ1 hσ hζ hb]
  constructor
  · rintro ⟨hΛ, h1, h2⟩
    rcases lt_trichotomy z (zc P θ σ ζ) with h | h | h
    · exact Or.inl ⟨h, h1 h⟩
    · exact Or.inr (Or.inl ⟨h, hΛ⟩)
    · exact Or.inr (Or.inr ⟨h, h2 h⟩)
  · rintro (⟨h, rfl⟩ | ⟨rfl, hΛ⟩ | ⟨h, rfl⟩)
    · exact ⟨⟨zero_le_one, le_rfl⟩, fun _ => rfl, fun h' => absurd (h.trans h') (lt_irrefl _)⟩
    · exact ⟨hΛ, fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (lt_irrefl _)⟩
    · exact ⟨⟨le_rfl, zero_le_one⟩, fun h' => absurd (h.trans h') (lt_irrefl _), fun _ => rfl⟩

/-- Nosal and Rocheteau (2011), p. 212: if `ζ > σ(1 − θ)(u* − c*)` "it is a strictly dominant
strategy for sellers not to invest": `sellerYes < sellerNo z` for every `z`. -/
theorem not_invest_dominant (hθ1 : θ ≤ 1) (hσ : 0 ≤ σ)
    (hb : σ * (1 - θ) * P.surplus P.qstar < ζ) (z : ℝ) :
    sellerYes P θ σ ζ < sellerNo P θ σ z := by
  have h2 : 0 ≤ sellerNo P θ σ z :=
    mul_nonneg (mul_nonneg hσ (by linarith)) (surplus_qP_nonneg θ z)
  rw [sellerYes]
  linarith

/-- Nosal and Rocheteau (2011), p. 212: if `ζ > σ(1 − θ)(u* − c*)` the seller's best response is
`Λ = 0` whatever `z`. -/
theorem sellerBR_iff_of_bound_lt (hθ1 : θ ≤ 1) (hσ : 0 ≤ σ)
    (hb : σ * (1 - θ) * P.surplus P.qstar < ζ) {z Λ : ℝ} :
    SellerBR P θ σ ζ z Λ ↔ Λ = 0 := by
  have h := not_invest_dominant (P := P) hθ1 hσ hb z
  constructor
  · rintro ⟨-, -, h2⟩
    exact h2 h
  · rintro rfl
    exact ⟨⟨le_rfl, zero_le_one⟩, fun h' => absurd (h.trans h') (lt_irrefl _), fun _ => rfl⟩

/-- Nosal and Rocheteau (2011), p. 212, the boundary case `ζ = σ(1 − θ)(u* − c*)` the book
leaves out: sellers strictly prefer not to invest if `z > 0` and are indifferent at `z = 0`. -/
theorem sellerBR_iff_of_eq_bound (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hb : ζ = σ * (1 - θ) * P.surplus P.qstar) {z Λ : ℝ} (hz : 0 ≤ z) :
    SellerBR P θ σ ζ z Λ ↔ (z = 0 ∧ Λ ∈ Set.Icc 0 1) ∨ (0 < z ∧ Λ = 0) := by
  have hk : 0 < σ * (1 - θ) := mul_pos hσ (by linarith)
  have hy : sellerYes P θ σ ζ = 0 := by rw [sellerYes, hb, sub_self]
  rw [SellerBR, hy]
  rcases hz.lt_or_eq with h | h
  · have hp : 0 < sellerNo P θ σ z := mul_pos hk (surplus_qP_pos hθ0.le hθ1.le h)
    constructor
    · rintro ⟨-, -, h2⟩
      exact Or.inr ⟨h, h2 hp⟩
    · rintro (⟨h', -⟩ | ⟨-, rfl⟩)
      · exact absurd h' h.ne'
      · exact ⟨⟨le_rfl, zero_le_one⟩, fun h' => absurd (h'.trans hp) (lt_irrefl _),
          fun _ => rfl⟩
  · subst h
    rw [sellerNo_zero]
    constructor
    · rintro ⟨hΛ, -, -⟩
      exact Or.inl ⟨rfl, hΛ⟩
    · rintro (⟨-, hΛ⟩ | ⟨h', -⟩)
      · exact ⟨hΛ, fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (lt_irrefl _)⟩
      · exact absurd h' (lt_irrefl _)

/-! ### The buyer's choice of real balances (8.29)–(8.31) -/

/-- Nosal and Rocheteau (2011), eq. (8.29), p. 210: the buyer's objective when a measure `Λ` of
sellers accept credit, `−iz + σ(1 − Λ)θ[u(q(z)) − c(q(z))] + σΛθ[u(q*) − c(q*)]`. -/
noncomputable def buyerObj (P : DMPrefs) (θ σ i Λ z : ℝ) : ℝ :=
  -i * z + σ * (1 - Λ) * θ * P.surplus (qP P θ z) + σ * Λ * θ * P.surplus P.qstar

/-- Nosal and Rocheteau (2011), eq. (8.29), p. 210: up to a constant, (8.29) is the core
proportional money-demand objective (4.30) with matching probability `σ(1 − Λ)`. -/
theorem buyerObj_eq (θ σ i Λ z : ℝ) :
    buyerObj P θ σ i Λ z =
      demandObj (propSb P θ) (σ * (1 - Λ)) i z + σ * Λ * θ * P.surplus P.qstar := by
  unfold buyerObj demandObj propSb
  ring

/-- Nosal and Rocheteau (2011), eq. (8.29), p. 210: the maximisers of (8.29) are those of the
core problem with matching probability `σ(1 − Λ)`. -/
theorem isMaxOn_buyerObj_iff {Λ z : ℝ} :
    IsMaxOn (buyerObj P θ σ i Λ) (Set.Ici 0) z ↔
      IsMaxOn (demandObj (propSb P θ) (σ * (1 - Λ)) i) (Set.Ici 0) z := by
  simp only [isMaxOn_iff, buyerObj_eq, add_le_add_iff_right]

/-- Nosal and Rocheteau (2011), p. 211: if every seller accepts credit (`Λ = 1`) and `i > 0`, the
buyer holds no real balances. -/
theorem isMaxOn_buyerObj_one_iff (hi : 0 < i) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (buyerObj P θ σ i 1) (Set.Ici 0) z ↔ z = 0 := by
  have hf : ∀ x, buyerObj P θ σ i 1 x = -i * x + σ * 1 * θ * P.surplus P.qstar := by
    intro x
    unfold buyerObj
    ring
  simp only [isMaxOn_iff, hf, Set.mem_Ici]
  constructor
  · intro h
    have := h 0 le_rfl
    refine le_antisymm ?_ hz
    nlinarith
  · rintro rfl x hx
    nlinarith

/-- Nosal and Rocheteau (2011), eq. (8.29), p. 210: for `θ ∈ (0, 1]`, `σ > 0`, `i > 0` and every
`Λ ∈ [0, 1]`, the buyer's problem has a unique solution. -/
theorem buyer_existsUnique (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) {Λ : ℝ}
    (hΛ : Λ ∈ Set.Icc 0 1) : ∃! z, 0 ≤ z ∧ IsMaxOn (buyerObj P θ σ i Λ) (Set.Ici 0) z := by
  rcases hΛ.2.lt_or_eq with h | rfl
  · simp only [isMaxOn_buyerObj_iff]
    exact prop_existsUnique_demand hθ0 hθ1 (mul_pos hσ (by linarith)) hi
  · refine ⟨0, ⟨le_rfl, (isMaxOn_buyerObj_one_iff hi le_rfl).mpr rfl⟩, fun y hy => ?_⟩
    exact (isMaxOn_buyerObj_one_iff hi hy.1).mp hy.2

open Classical in
/-- Nosal and Rocheteau (2011), eq. (8.29) and Fig. 8.4, p. 210: the buyer's reaction function
`z(Λ)`, the solution of (8.29) (`0` if there is none). -/
noncomputable def zB (P : DMPrefs) (θ σ i Λ : ℝ) : ℝ :=
  if h : ∃ z, 0 ≤ z ∧ IsMaxOn (buyerObj P θ σ i Λ) (Set.Ici 0) z then h.choose else 0

/-- Nosal and Rocheteau (2011), eq. (8.29), p. 210: `z(Λ)` solves (8.29). -/
theorem zB_spec (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) {Λ : ℝ}
    (hΛ : Λ ∈ Set.Icc 0 1) :
    0 ≤ zB P θ σ i Λ ∧ IsMaxOn (buyerObj P θ σ i Λ) (Set.Ici 0) (zB P θ σ i Λ) := by
  have h := (buyer_existsUnique (P := P) hθ0 hθ1 hσ hi hΛ).exists
  simp only [zB, h, ↓reduceDIte]
  exact h.choose_spec

/-- Nosal and Rocheteau (2011), eq. (8.29), p. 210: `z ≥ 0` solves (8.29) iff `z = z(Λ)`. -/
theorem isMaxOn_iff_eq_zB (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) {Λ z : ℝ}
    (hΛ : Λ ∈ Set.Icc 0 1) (hz : 0 ≤ z) :
    IsMaxOn (buyerObj P θ σ i Λ) (Set.Ici 0) z ↔ z = zB P θ σ i Λ := by
  constructor
  · intro h
    exact (buyer_existsUnique hθ0 hθ1 hσ hi hΛ).unique ⟨hz, h⟩ (zB_spec hθ0 hθ1 hσ hi hΛ)
  · rintro rfl
    exact (zB_spec hθ0 hθ1 hσ hi hΛ).2

/-- Nosal and Rocheteau (2011), p. 212: the critical measure of credit-accepting sellers,
`Λ_c = [σθ − (1 − θ)i]/(σθ)`. -/
noncomputable def lamC (θ σ i : ℝ) : ℝ := (σ * θ - (1 - θ) * i) / (σ * θ)

/-- Nosal and Rocheteau (2011), p. 212: the denominator of (8.31),
`σ(1 − Λ)θ − i(1 − θ)`, is nonpositive iff `Λ ≥ Λ_c`. -/
theorem wedge_nonpos_iff (hθ0 : 0 < θ) (hσ : 0 < σ) {Λ : ℝ} :
    σ * (1 - Λ) * θ - i * (1 - θ) ≤ 0 ↔ lamC θ σ i ≤ Λ := by
  rw [lamC, div_le_iff₀ (mul_pos hσ hθ0)]
  constructor <;> intro h <;> nlinarith

/-- Nosal and Rocheteau (2011), p. 212: `Λ_c ≤ 1` for `θ ≤ 1`, `i ≥ 0`. -/
theorem lamC_le_one (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 ≤ i) :
    lamC θ σ i ≤ 1 := by
  rw [lamC, div_le_one (mul_pos hσ hθ0)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 212: `Λ_c < 1` for `θ < 1`, `i > 0`. -/
theorem lamC_lt_one (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hi : 0 < i) :
    lamC θ σ i < 1 := by
  rw [lamC, div_lt_one (mul_pos hσ hθ0)]
  nlinarith [mul_pos (sub_pos.mpr hθ1) hi]

/-- Nosal and Rocheteau (2011), p. 212: "`Λ_c > 0` if `i < σθ/(1 − θ)`" (and only then). -/
theorem lamC_pos_iff (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) :
    0 < lamC θ σ i ↔ i < σ * θ / (1 - θ) := by
  rw [lamC, div_pos_iff_of_pos_right (mul_pos hσ hθ0), lt_div_iff₀ (by linarith : (0 : ℝ) < 1 - θ)]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 212: if the denominator of (8.31) is positive, `z = 0` does
not solve the money-demand problem (derivative-free: from `u'(0) = ∞` in the form
`c(q) < k u(q)` for small `q`). -/
theorem not_isMaxOn_zero (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {s : ℝ} (hs : 0 < s) (hi : 0 ≤ i)
    (hA : 0 < s * θ - i * (1 - θ)) :
    ¬ IsMaxOn (demandObj (propSb P θ) s i) (Set.Ici 0) 0 := by
  intro hmax
  have hB : 0 < (i + s) * θ := by positivity
  have hB' := hB.ne'
  obtain ⟨q, hq1, hq2⟩ := ((P.eventually_c_lt_mul_u (div_pos hA hB)).and
    (Ioo_mem_nhdsGT P.qstar_pos)).exists
  have hqm : q ∈ Set.Icc 0 P.qstar := ⟨hq2.1.le, hq2.2.le⟩
  have hmono := (zP_strictMonoOn (P := P) hθ0.le hθ1).monotoneOn
  have hz0 : 0 ≤ zP P θ q := by
    rw [← zP_zero (P := P) θ]
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hq2.1.le) hq2.1.le
  have hz1 : zP P θ q ≤ zP P θ P.qstar :=
    hmono (Set.mem_Ici.mpr hq2.1.le) (Set.mem_Ici.mpr P.qstar_pos.le) hq2.2.le
  have h1 := (isMaxOn_iff.mp hmax) (zP P θ q) hz0
  rw [demandObj_eq_propObj hθ0.le hθ1 hz0 hz1, qP_zP hθ0.le hθ1 hqm,
    demandObj_eq_propObj hθ0.le hθ1 le_rfl (zP_qstar_pos hθ0.le hθ1).le, qP_zero,
    propObj_eq_442, propObj_eq_442, P.u_zero, P.c_zero] at h1
  have e : (i + s) * θ * ((s * θ - i * (1 - θ)) / ((i + s) * θ) * P.u q) =
      (s * θ - i * (1 - θ)) * P.u q := by
    field_simp
  have hlt := mul_lt_mul_of_pos_left hq1 hB
  rw [e] at hlt
  linarith

/-- Nosal and Rocheteau (2011), p. 212: the buyer holds no real balances, `z(Λ) = 0`, iff
`Λ ≥ Λ_c = [σθ − (1 − θ)i]/(σθ)` (derivative-free). -/
theorem zB_eq_zero_iff (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) {Λ : ℝ}
    (hΛ : Λ ∈ Set.Icc 0 1) : zB P θ σ i Λ = 0 ↔ lamC θ σ i ≤ Λ := by
  have hspec := zB_spec (P := P) hθ0 hθ1 hσ hi hΛ
  rcases hΛ.2.lt_or_eq with h | h
  · have hs : 0 < σ * (1 - Λ) := mul_pos hσ (by linarith)
    rw [← wedge_nonpos_iff hθ0 hσ]
    constructor
    · intro h0
      by_contra hA
      push Not at hA
      have := hspec.2
      rw [h0, isMaxOn_buyerObj_iff] at this
      exact not_isMaxOn_zero hθ0 hθ1 hs hi.le hA this
    · intro hA
      have := hspec.2
      rw [isMaxOn_buyerObj_iff] at this
      exact (prop_isMaxOn_demand_zero_iff hθ0 hθ1 hs hi hA hspec.1).mp this
  · subst h
    exact ⟨fun _ => lamC_le_one hθ0 hθ1 hσ hi.le,
      fun _ => (isMaxOn_buyerObj_one_iff hi hspec.1).mp hspec.2⟩

/-- Nosal and Rocheteau (2011), p. 212: `z(Λ) > 0` iff `Λ < Λ_c`. -/
theorem zB_pos_iff (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) {Λ : ℝ}
    (hΛ : Λ ∈ Set.Icc 0 1) : 0 < zB P θ σ i Λ ↔ Λ < lamC θ σ i := by
  have h0 := (zB_spec (P := P) hθ0 hθ1 hσ hi hΛ).1
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := (zB_eq_zero_iff (P := P) hθ0 hθ1 hσ hi hΛ).mpr hle
    linarith
  · intro h
    rcases h0.lt_or_eq with h' | h'
    · exact h'
    · exact absurd ((zB_eq_zero_iff hθ0 hθ1 hσ hi hΛ).mp h'.symm) (not_le.mpr h)

/-- Nosal and Rocheteau (2011), p. 211: the buyer never holds more than `z_θ(q*)`. -/
theorem zB_le (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) {Λ : ℝ}
    (hΛ : Λ ∈ Set.Icc 0 1) : zB P θ σ i Λ ≤ zP P θ P.qstar := by
  have hspec := zB_spec (P := P) hθ0 hθ1 hσ hi hΛ
  rcases hΛ.2.lt_or_eq with h | h
  · have := hspec.2
    rw [isMaxOn_buyerObj_iff, demandObj_eq_reduced] at this
    exact le_sat_of_isMaxOn (propSb_surplusShape hθ0 hθ1) hi this
  · subst h
    rw [(isMaxOn_buyerObj_one_iff hi hspec.1).mp hspec.2]
    exact (zP_qstar_pos hθ0.le hθ1).le

/-- Nosal and Rocheteau (2011), p. 211 and Fig. 8.4: "the buyer's choice of real balances is
decreasing in `Λ`": `z(Λ)` is antitone on `[0, 1]` (revealed preference, derivative-free). -/
theorem zB_antitoneOn (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) :
    AntitoneOn (zB P θ σ i) (Set.Icc 0 1) := by
  intro Λ₁ h₁ Λ₂ h₂ h12
  rcases h12.lt_or_eq with hlt | heq
  swap
  · rw [heq]
  obtain ⟨hz1, hm1⟩ := zB_spec (P := P) hθ0 hθ1 hσ hi h₁
  obtain ⟨hz2, hm2⟩ := zB_spec (P := P) hθ0 hθ1 hσ hi h₂
  have hb2 := zB_le (P := P) hθ0 hθ1 hσ hi h₂
  have e1 := (isMaxOn_iff.mp hm1) _ hz2
  have e2 := (isMaxOn_iff.mp hm2) _ hz1
  simp only [buyerObj] at e1 e2
  have key : 0 ≤ σ * θ * (Λ₂ - Λ₁) * (P.surplus (qP P θ (zB P θ σ i Λ₁)) -
      P.surplus (qP P θ (zB P θ σ i Λ₂))) := by
    linarith
  have hpos : 0 < σ * θ * (Λ₂ - Λ₁) := mul_pos (mul_pos hσ hθ0) (sub_pos.mpr hlt)
  have hG := (mul_nonneg_iff_of_pos_left hpos).mp key
  by_contra hcon
  push Not at hcon
  have := surplus_qP_strictMonoOn (P := P) hθ0.le hθ1 ⟨hz1, (hcon.trans_le hb2).le⟩
    ⟨hz2, hb2⟩ hcon
  linarith

/-! ### First-order conditions (8.30)–(8.31) -/

/-- Nosal and Rocheteau (2011), eq. (8.30), p. 211: the numerator
`[σ(1 − Λ)θ − i(1 − θ)]u'(q) − [i + σ(1 − Λ)]θc'(q)`. -/
noncomputable def num830 (P : DMPrefs) (θ σ i Λ q : ℝ) : ℝ :=
  (σ * (1 - Λ) * θ - i * (1 - θ)) * deriv P.u q - (i + σ * (1 - Λ)) * θ * deriv P.c q

/-- Nosal and Rocheteau (2011), eq. (8.30), p. 211: the denominator
`(1 − θ)u'(q) + θc'(q) = z'(q)`. -/
noncomputable def den830 (P : DMPrefs) (θ q : ℝ) : ℝ :=
  (1 - θ) * deriv P.u q + θ * deriv P.c q

/-- Nosal and Rocheteau (2011), eq. (8.30), p. 211: the denominator is positive for `q > 0`. -/
theorem den830_pos (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    0 < den830 P θ q := by
  have hu := hS.deriv_u_pos hq
  have hc := hS.deriv_c_pos hq
  unfold den830
  nlinarith

/-- Nosal and Rocheteau (2011), eq. (8.30), p. 211: for `0 < z < z_θ(q*)` the objective (8.29) is
differentiable in `z` with derivative (8.30), numerator over denominator at `q = q(z)` (the
inverse-function rule for `q(z) = z_θ⁻¹(z)`). -/
theorem hasDerivAt_buyerObj (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {Λ z : ℝ}
    (hz : 0 < z) (hzb : z < zP P θ P.qstar) :
    HasDerivAt (buyerObj P θ σ i Λ)
      (num830 P θ σ i Λ (qP P θ z) / den830 P θ (qP P θ z)) z := by
  set q := qP P θ z with hqdef
  have hq : 0 < q := by
    have := qP_strictMonoOn (P := P) hθ0.le hθ1 ⟨le_rfl, (zP_qstar_pos hθ0.le hθ1).le⟩
      ⟨hz.le, hzb.le⟩ hz
    rwa [qP_zero] at this
  have hD := den830_pos hS hθ0 hθ1 hq
  have hu := (hS.u_differentiableAt q hq).hasDerivAt
  have hc := (hS.c_differentiableAt q hq).hasDerivAt
  have hzP : HasDerivAt (zP P θ) (den830 P θ q) q := by
    have h0 := (hc.const_mul θ).add (hu.const_mul (1 - θ))
    refine h0.congr_deriv ?_
    unfold den830
    ring
  have hfg : ∀ᶠ y in 𝓝 z, zP P θ (qP P θ y) = y := by
    filter_upwards [Ioo_mem_nhds hz hzb] with y hy
    exact zP_qP_of_le hθ0.le hθ1 hy.1.le hy.2.le
  have hqP : HasDerivAt (qP P θ) (den830 P θ q)⁻¹ z :=
    HasDerivAt.of_local_left_inverse (qP_continuous hθ0.le hθ1).continuousAt hzP hD.ne' hfg
  have hsurp : HasDerivAt P.surplus (deriv P.u q - deriv P.c q) q := HasDerivAt.sub hu hc
  have hcomp := hsurp.comp z hqP
  have h1 : HasDerivAt (fun y => -i * y) (-i * 1) z := (hasDerivAt_id' z).const_mul (-i)
  have h3 := (HasDerivAt.add h1 (hcomp.const_mul (σ * (1 - Λ) * θ))).add_const
    (σ * Λ * θ * P.surplus P.qstar)
  refine h3.congr_deriv ?_
  unfold num830
  field_simp
  unfold den830
  ring

/-- Nosal and Rocheteau (2011), eq. (8.30), p. 211: if `Λ ≥ Λ_c` the numerator of (8.30) is
negative at every `q > 0`, so the marginal value of real balances is negative and `z = 0`. -/
theorem num830_neg (hS : P.Smooth) (hθ0 : 0 < θ) (hσ : 0 < σ) (hi : 0 < i) {Λ : ℝ}
    (hΛ : Λ ≤ 1) (hc : lamC θ σ i ≤ Λ) {q : ℝ} (hq : 0 < q) : num830 P θ σ i Λ q < 0 := by
  have hA := (wedge_nonpos_iff (i := i) hθ0 hσ).mpr hc
  have hu := hS.deriv_u_pos hq
  have hcd := hS.deriv_c_pos hq
  have hB : 0 < (i + σ * (1 - Λ)) * θ := mul_pos (by nlinarith) hθ0
  unfold num830
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hA hu.le, mul_pos hB hcd]

/-- Nosal and Rocheteau (2011), p. 212: for `Λ < Λ_c` the denominator of (8.31) is positive. -/
theorem wedge_pos_of_lt (hθ0 : 0 < θ) (hσ : 0 < σ) {Λ : ℝ} (hlt : Λ < lamC θ σ i) :
    0 < σ * (1 - Λ) * θ - i * (1 - θ) := by
  by_contra h
  push Not at h
  exact absurd ((wedge_nonpos_iff hθ0 hσ).mp h) (not_le.mpr hlt)

/-- Nosal and Rocheteau (2011), eq. (8.31), p. 211: for `Λ < Λ_c` the buyer's real balances are
`z(Λ) = z_θ(q)` with `q` the core proportional quantity at matching probability `σ(1 − Λ)`. -/
theorem zB_eq_of_lt (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i)
    {Λ : ℝ} (hΛ : Λ ∈ Set.Icc 0 1) (hlt : Λ < lamC θ σ i) :
    zB P θ σ i Λ = zP P θ (qProp P θ (σ * (1 - Λ)) i) := by
  have hΛ1 : Λ < 1 := hlt.trans_le (lamC_le_one hθ0 hθ1 hσ hi.le)
  have hs : 0 < σ * (1 - Λ) := mul_pos hσ (by linarith)
  have hA := wedge_pos_of_lt (i := i) hθ0 hσ hlt
  have hspec := zB_spec (P := P) hθ0 hθ1 hσ hi hΛ
  have := hspec.2
  rw [isMaxOn_buyerObj_iff] at this
  exact (prop_isMaxOn_demand_iff hS hθ0 hθ1 hs hi hA hspec.1).mp this

/-- Nosal and Rocheteau (2011), eq. (8.31), p. 211: for `Λ < Λ_c`, `q(z(Λ))` is the core
proportional quantity, in `(0, q*)`. -/
theorem qP_zB (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i)
    {Λ : ℝ} (hΛ : Λ ∈ Set.Icc 0 1) (hlt : Λ < lamC θ σ i) :
    qP P θ (zB P θ σ i Λ) = qProp P θ (σ * (1 - Λ)) i ∧
      qProp P θ (σ * (1 - Λ)) i ∈ Set.Ioo 0 P.qstar := by
  have hm := qProp_mem (θ := θ) (σ := σ * (1 - Λ)) hS hi (wedge_pos_of_lt hθ0 hσ hlt)
  rw [zB_eq_of_lt hS hθ0 hθ1 hσ hi hΛ hlt]
  exact ⟨qP_zP hθ0.le hθ1 ⟨hm.1.le, hm.2.le⟩, hm⟩

/-- Nosal and Rocheteau (2011), eq. (8.31), p. 211: for `Λ < Λ_c`,
`u'(q)/c'(q) = [i + σ(1 − Λ)]θ/([i + σ(1 − Λ)]θ − i)` at `q = q(z(Λ))`. -/
theorem ratio_eq_831 (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i)
    {Λ : ℝ} (hΛ : Λ ∈ Set.Icc 0 1) (hlt : Λ < lamC θ σ i) :
    ratio P (qP P θ (zB P θ σ i Λ)) = (i + σ * (1 - Λ)) * θ / ((i + σ * (1 - Λ)) * θ - i) := by
  rw [(qP_zB hS hθ0 hθ1 hσ hi hΛ hlt).1, ratio_qProp hS hi (wedge_pos_of_lt hθ0 hσ hlt)]
  congr 1
  ring

/-- Nosal and Rocheteau (2011), eq. (8.30), p. 211: "(8.30) holds with an equality if `z > 0`":
for `Λ < Λ_c`, `z(Λ) ∈ (0, z_θ(q*))` and the derivative (8.30) vanishes there, so its numerator
is `0`. -/
theorem numerator_830_eq_zero (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ)
    (hi : 0 < i) {Λ : ℝ} (hΛ : Λ ∈ Set.Icc 0 1) (hlt : Λ < lamC θ σ i) :
    zB P θ σ i Λ ∈ Set.Ioo 0 (zP P θ P.qstar) ∧
      num830 P θ σ i Λ (qP P θ (zB P θ σ i Λ)) = 0 := by
  have hq := qP_zB (P := P) hS hθ0 hθ1 hσ hi hΛ hlt
  have hmono := zP_strictMonoOn (P := P) hθ0.le hθ1
  have hmem : zB P θ σ i Λ ∈ Set.Ioo 0 (zP P θ P.qstar) := by
    rw [zB_eq_of_lt hS hθ0 hθ1 hσ hi hΛ hlt]
    refine ⟨?_, hmono (Set.mem_Ici.mpr hq.2.1.le) (Set.mem_Ici.mpr P.qstar_pos.le) hq.2.2⟩
    rw [← zP_zero (P := P) θ]
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hq.2.1.le) hq.2.1
  refine ⟨hmem, ?_⟩
  have hd := hasDerivAt_buyerObj (σ := σ) (i := i) (Λ := Λ) hS hθ0 hθ1 hmem.1 hmem.2
  have hmax := (zB_spec (P := P) hθ0 hθ1 hσ hi hΛ).2
  have hloc := hmax.isLocalMax (Ici_mem_nhds hmem.1)
  have h0 := hloc.hasDerivAt_eq_zero hd
  have hD := den830_pos hS hθ0 hθ1 (hq.1 ▸ hq.2.1)
  rwa [div_eq_zero_iff, or_iff_left hD.ne'] at h0

/-- Nosal and Rocheteau (2011), p. 211: "the right side of (8.31) is increasing with `Λ`", on
`Λ < Λ_c` where its denominator is positive. -/
theorem rhs831_strictMonoOn (hθ0 : 0 < θ) (hσ : 0 < σ) (hi : 0 < i) :
    StrictMonoOn (fun Λ => (i + σ * (1 - Λ)) * θ / ((i + σ * (1 - Λ)) * θ - i))
      (Set.Iio (lamC θ σ i)) := by
  intro Λ₁ h₁ Λ₂ h₂ h12
  have hA₁ := wedge_pos_of_lt (i := i) hθ0 hσ h₁
  have hA₂ := wedge_pos_of_lt (i := i) hθ0 hσ h₂
  have e₁ : (i + σ * (1 - Λ₁)) * θ - i = σ * (1 - Λ₁) * θ - i * (1 - θ) := by ring
  have e₂ : (i + σ * (1 - Λ₂)) * θ - i = σ * (1 - Λ₂) * θ - i * (1 - θ) := by ring
  simp only
  rw [e₁, e₂, div_lt_div_iff₀ hA₁ hA₂]
  have : 0 < σ * θ * (Λ₂ - Λ₁) := mul_pos (mul_pos hσ hθ0) (sub_pos.mpr h12)
  nlinarith

/-- Nosal and Rocheteau (2011), p. 211 and Fig. 8.4: "an increase in `Λ` will decrease `q`, and
hence `z`": with derivatives, `z(Λ)` is strictly decreasing on `[0, Λ_c]`. -/
theorem zB_strictAntiOn (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ)
    (hi : 0 < i) : StrictAntiOn (zB P θ σ i) (Set.Icc 0 (lamC θ σ i)) := by
  have hc1 := lamC_le_one hθ0 hθ1 hσ hi.le
  intro Λ₁ h₁ Λ₂ h₂ h12
  have hm₁ : Λ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨h₁.1, h₁.2.trans hc1⟩
  have hm₂ : Λ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨h₂.1, h₂.2.trans hc1⟩
  have hl₁ : Λ₁ < lamC θ σ i := h12.trans_le h₂.2
  rcases h₂.2.lt_or_eq with hl₂ | hl₂
  · rw [zB_eq_of_lt hS hθ0 hθ1 hσ hi hm₁ hl₁, zB_eq_of_lt hS hθ0 hθ1 hσ hi hm₂ hl₂]
    have hA₁ := wedge_pos_of_lt (i := i) hθ0 hσ hl₁
    have hA₂ := wedge_pos_of_lt (i := i) hθ0 hσ hl₂
    have hq₂ := qProp_mem (P := P) (θ := θ) (σ := σ * (1 - Λ₂)) hS hi hA₂
    have hq₁ := qProp_mem (P := P) (θ := θ) (σ := σ * (1 - Λ₁)) hS hi hA₁
    refine zP_strictMonoOn hθ0.le hθ1 (Set.mem_Ici.mpr hq₂.1.le) (Set.mem_Ici.mpr hq₁.1.le) ?_
    unfold qProp
    refine qD_strictAntiOn hS one_pos (div_pos hi hA₁) (div_pos hi hA₂) ?_
    refine div_lt_div_of_pos_left hi hA₂ ?_
    nlinarith [mul_pos (mul_pos hσ hθ0) (sub_pos.mpr h12)]
  · have h0 : zB P θ σ i Λ₂ = 0 := (zB_eq_zero_iff hθ0 hθ1 hσ hi hm₂).mpr hl₂.ge
    rw [h0]
    exact (zB_pos_iff hθ0 hθ1 hσ hi hm₁).mpr hl₁

/-! ### Equilibria -/

/-- Nosal and Rocheteau (2011), p. 212: a stationary symmetric equilibrium is a pair `(z, Λ)`
solving (8.28) (sellers' best response) and (8.29) (buyers' best response). -/
def IsEquilibrium (P : DMPrefs) (θ σ i ζ Λ z : ℝ) : Prop :=
  0 ≤ z ∧ SellerBR P θ σ ζ z Λ ∧ IsMaxOn (buyerObj P θ σ i Λ) (Set.Ici 0) z

/-- Nosal and Rocheteau (2011), p. 212: `(z, Λ)` is an equilibrium iff `Λ` is a seller best
response to `z` and `z = z(Λ)`. -/
theorem isEquilibrium_iff (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) {Λ z : ℝ} :
    IsEquilibrium P θ σ i ζ Λ z ↔ SellerBR P θ σ ζ z Λ ∧ z = zB P θ σ i Λ := by
  constructor
  · rintro ⟨hz, hs, hm⟩
    exact ⟨hs, (isMaxOn_iff_eq_zB hθ0 hθ1 hσ hi hs.1 hz).mp hm⟩
  · rintro ⟨hs, rfl⟩
    exact ⟨(zB_spec hθ0 hθ1 hσ hi hs.1).1, hs, (zB_spec hθ0 hθ1 hσ hi hs.1).2⟩

/-- Nosal and Rocheteau (2011), p. 212, case (a): if `ζ > σ(1 − θ)(u* − c*)` there is a unique
equilibrium, `Λ = 0` and `z = z_0 = z(0)`. -/
theorem isEquilibrium_iff_of_bound_lt (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i)
    (hb : σ * (1 - θ) * P.surplus P.qstar < ζ) {Λ z : ℝ} :
    IsEquilibrium P θ σ i ζ Λ z ↔ Λ = 0 ∧ z = zB P θ σ i 0 := by
  rw [isEquilibrium_iff hθ0 hθ1 hσ hi, sellerBR_iff_of_bound_lt hθ1 hσ.le hb]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- Nosal and Rocheteau (2011), p. 211: with all sellers accepting credit the buyer holds no
money, `z(1) = 0`. -/
theorem zB_one (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i) : zB P θ σ i 1 = 0 :=
  (zB_eq_zero_iff hθ0 hθ1 hσ hi ⟨zero_le_one, le_rfl⟩).mpr (lamC_le_one hθ0 hθ1 hσ hi.le)

/-- Nosal and Rocheteau (2011), p. 212: for `0 < ζ < σ(1 − θ)(u* − c*)` the pure credit
allocation `Λ = 1`, `z = 0` is always an equilibrium. -/
theorem isEquilibrium_one_zero (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hi : 0 < i)
    (hζ : 0 < ζ) (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) : IsEquilibrium P θ σ i ζ 1 0 := by
  rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff hθ0 hθ1 hσ hζ hb le_rfl,
    zB_one hθ0 hθ1.le hσ hi]
  exact ⟨Or.inl ⟨(zc_spec hθ0 hθ1 hσ hζ hb).1.1, rfl⟩, rfl⟩

/-- Nosal and Rocheteau (2011), p. 212: if `z_0 > z_c` the pure monetary allocation `Λ = 0`,
`z = z_0` is an equilibrium. -/
theorem isEquilibrium_zero_z0 (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hi : 0 < i)
    (hζ : 0 < ζ) (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) (hz : zc P θ σ ζ < zB P θ σ i 0) :
    IsEquilibrium P θ σ i ζ 0 (zB P θ σ i 0) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [isEquilibrium_iff hθ0 hθ1.le hσ hi,
    sellerBR_iff hθ0 hθ1 hσ hζ hb (zB_spec hθ0 hθ1.le hσ hi h0).1]
  exact ⟨Or.inr (Or.inr ⟨hz, rfl⟩), rfl⟩

/-- Nosal and Rocheteau (2011), (8.25), p. 208: for `0 < z < z_θ(q*)`, `q(z) ∈ (0, q*)`. -/
theorem qP_mem_Ioo (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {z : ℝ} (hz : 0 < z)
    (hzb : z < zP P θ P.qstar) : qP P θ z ∈ Set.Ioo 0 P.qstar := by
  refine ⟨?_, qP_lt_qstar hθ0.le hθ1 hz.le hzb⟩
  have := qP_strictMonoOn (P := P) hθ0.le hθ1 ⟨le_rfl, (zP_qstar_pos hθ0.le hθ1).le⟩
    ⟨hz.le, hzb.le⟩ hz
  rwa [qP_zero] at this

/-- Nosal and Rocheteau (2011), Fig. 8.4, p. 210: with derivatives, every level `w ∈ (0, z_0)` is
attained by the buyer's reaction function at some `Λ ∈ (0, 1)` with `Λ < Λ_c` (explicit
inversion of (8.31); unique by `zB_strictAntiOn`). -/
theorem exists_zB_eq (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hi : 0 < i)
    {w : ℝ} (hw0 : 0 < w) (hw : w < zB P θ σ i 0) :
    ∃ Λ ∈ Set.Ioo (0 : ℝ) 1, Λ < lamC θ σ i ∧ zB P θ σ i Λ = w := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc0 : 0 < lamC θ σ i := (zB_pos_iff hθ0 hθ1 hσ hi h0).mp (hw0.trans hw)
  have hwb : w < zP P θ P.qstar := hw.trans_le (zB_le hθ0 hθ1 hσ hi h0)
  have hqc := qP_mem_Ioo (P := P) hθ0 hθ1 hw0 hwb
  obtain ⟨hκ, hqκ⟩ := qD_iq hS one_pos hqc.1 hqc.2
  set κ := iq P 1 (qP P θ w) with hκdef
  set s' := (i / κ + i * (1 - θ)) / θ with hs'def
  have hs'pos : 0 < s' := div_pos (by nlinarith [div_pos hi hκ]) hθ0
  have hwed : s' * θ - i * (1 - θ) = i / κ := by
    rw [hs'def]
    field_simp
    ring
  have hA0 := wedge_pos_of_lt (i := i) hθ0 hσ hc0
  rw [sub_zero, mul_one] at hA0
  have hz0 := zB_eq_of_lt hS hθ0 hθ1 hσ hi h0 hc0
  rw [sub_zero, mul_one] at hz0
  have hlt_q : qD P 1 κ < qD P 1 (i / (σ * θ - i * (1 - θ))) := by
    have hq0 := qProp_mem (P := P) (θ := θ) (σ := σ) hS hi hA0
    by_contra hle
    push Not at hle
    have := (zP_strictMonoOn (P := P) hθ0.le hθ1).monotoneOn (Set.mem_Ici.mpr hq0.1.le)
      (Set.mem_Ici.mpr hqc.1.le) (by rw [← hqκ]; exact hle)
    rw [← hz0, zP_qP_of_le hθ0.le hθ1 hw0.le hwb.le] at this
    exact absurd hw (not_lt.mpr this)
  have hrate : i / (σ * θ - i * (1 - θ)) < κ := by
    by_contra hle
    push Not at hle
    exact absurd hlt_q (not_lt.mpr ((qD_strictAntiOn hS one_pos).antitoneOn hκ
      (div_pos hi hA0) hle))
  have hs'σ : s' < σ := by
    have : i / κ < σ * θ - i * (1 - θ) := by
      rw [div_lt_iff₀ hκ]
      rw [div_lt_iff₀ hA0] at hrate
      linarith
    nlinarith
  refine ⟨1 - s' / σ, ⟨?_, ?_⟩, ?_⟩
  · rw [sub_pos, div_lt_one hσ]
    exact hs'σ
  · linarith [div_pos hs'pos hσ]
  have he : σ * (1 - (1 - s' / σ)) = s' := by
    field_simp
    ring
  have hlt : 1 - s' / σ < lamC θ σ i := by
    by_contra hle
    push Not at hle
    have := (wedge_nonpos_iff (i := i) hθ0 hσ).mpr hle
    rw [he, hwed] at this
    linarith [div_pos hi hκ]
  refine ⟨hlt, ?_⟩
  have hmem : 1 - s' / σ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by rw [sub_nonneg, div_le_one hσ]; exact hs'σ.le, by linarith [div_pos hs'pos hσ]⟩
  rw [zB_eq_of_lt hS hθ0 hθ1 hσ hi hmem hlt, he, qProp, hwed, div_div_cancel₀ hi.ne', hqκ,
    zP_qP_of_le hθ0.le hθ1 hw0.le hwb.le]

/-- Nosal and Rocheteau (2011), p. 212, case (b): if `0 < ζ < σ(1 − θ)(u* − c*)` and
`z_0 > z_c`, the equilibria are exactly the pure monetary `(Λ, z) = (0, z_0)`, the pure credit
`(1, 0)` and a mixed `(Λ_m, z_c)` with `Λ_m ∈ (0, 1)`. -/
theorem equilibria_eq_three (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hi : 0 < i) (hζ : 0 < ζ) (hb : ζ < σ * (1 - θ) * P.surplus P.qstar)
    (hz : zc P θ σ ζ < zB P θ σ i 0) :
    ∃ Λm ∈ Set.Ioo (0 : ℝ) 1, {p : ℝ × ℝ | IsEquilibrium P θ σ i ζ p.1 p.2} =
      {((0 : ℝ), zB P θ σ i 0), ((1 : ℝ), (0 : ℝ)), (Λm, zc P θ σ ζ)} := by
  have hzc := zc_spec (P := P) hθ0 hθ1 hσ hζ hb
  obtain ⟨Λm, hΛm, hlm, hzm⟩ := exists_zB_eq hS hθ0 hθ1.le hσ hi hzc.1.1 hz
  refine ⟨Λm, hΛm, ?_⟩
  ext ⟨Λ, z⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro he
    have hz0 := he.1
    rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff hθ0 hθ1 hσ hζ hb hz0] at he
    obtain ⟨hsel, rfl⟩ := he
    rcases hsel with ⟨-, rfl⟩ | ⟨heq, hΛ⟩ | ⟨-, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, zB_one hθ0 hθ1.le hσ hi⟩)
    · refine Or.inr (Or.inr ⟨?_, heq⟩)
      have hl : Λ < lamC θ σ i := (zB_pos_iff hθ0 hθ1.le hσ hi hΛ).mp (heq ▸ hzc.1.1)
      exact (zB_strictAntiOn hS hθ0 hθ1.le hσ hi).injOn ⟨hΛ.1, hl.le⟩
        ⟨hΛm.1.le, hlm.le⟩ (heq.trans hzm.symm)
    · exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isEquilibrium_zero_z0 hθ0 hθ1 hσ hi hζ hb hz
    · exact isEquilibrium_one_zero hθ0 hθ1 hσ hi hζ hb
    · rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff hθ0 hθ1 hσ hζ hb hzc.1.1.le]
      exact ⟨Or.inr (Or.inl ⟨rfl, hΛm.1.le, hΛm.2.le⟩), hzm.symm⟩

/-- Nosal and Rocheteau (2011), p. 212 and Fig. 8.4: "the buyers' and sellers' reaction
functions intersect three times": in case (b) there are exactly three equilibria. -/
theorem equilibria_ncard_three (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hi : 0 < i) (hζ : 0 < ζ) (hb : ζ < σ * (1 - θ) * P.surplus P.qstar)
    (hz : zc P θ σ ζ < zB P θ σ i 0) :
    {p : ℝ × ℝ | IsEquilibrium P θ σ i ζ p.1 p.2}.ncard = 3 := by
  obtain ⟨Λm, hΛm, he⟩ := equilibria_eq_three hS hθ0 hθ1 hσ hi hζ hb hz
  rw [he, Set.ncard_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · intro h
    have := congrArg Prod.fst h
    simp only at this
    norm_num at this
  · intro h
    have := congrArg Prod.fst h
    simp only at this
    exact absurd this hΛm.1.ne
  · intro h
    have := congrArg Prod.fst h
    simp only at this
    exact absurd this hΛm.2.ne'

/-- Nosal and Rocheteau (2011), p. 213, case (c): if `0 < ζ < σ(1 − θ)(u* − c*)` and
`z_0 < z_c`, the unique equilibrium is pure credit, `Λ = 1`, `z = 0` (derivative-free). -/
theorem isEquilibrium_iff_of_z0_lt (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hi : 0 < i)
    (hζ : 0 < ζ) (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) (hz : zB P θ σ i 0 < zc P θ σ ζ)
    {Λ z : ℝ} : IsEquilibrium P θ σ i ζ Λ z ↔ Λ = 1 ∧ z = 0 := by
  constructor
  · intro he
    have hz0 := he.1
    rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff hθ0 hθ1 hσ hζ hb hz0] at he
    obtain ⟨hsel, rfl⟩ := he
    rcases hsel with ⟨-, rfl⟩ | ⟨heq, hΛ⟩ | ⟨h, rfl⟩
    · exact ⟨rfl, zB_one hθ0 hθ1.le hσ hi⟩
    · have := zB_antitoneOn (P := P) hθ0 hθ1.le hσ hi ⟨le_rfl, zero_le_one⟩ hΛ hΛ.1
      linarith
    · linarith
  · rintro ⟨rfl, rfl⟩
    exact isEquilibrium_one_zero hθ0 hθ1 hσ hi hζ hb

/-- Nosal and Rocheteau (2011), p. 212, the boundary case `ζ = σ(1 − θ)(u* − c*)` the book
omits: the equilibria are `(Λ, 0)` for every `Λ ∈ [max(0, Λ_c), 1]`, together with `(0, z_0)`
when `z_0 > 0`. -/
theorem isEquilibrium_iff_of_eq_bound (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hi : 0 < i)
    (hb : ζ = σ * (1 - θ) * P.surplus P.qstar) {Λ z : ℝ} :
    IsEquilibrium P θ σ i ζ Λ z ↔ (z = 0 ∧ Λ ∈ Set.Icc 0 1 ∧ lamC θ σ i ≤ Λ) ∨
      (0 < zB P θ σ i 0 ∧ Λ = 0 ∧ z = zB P θ σ i 0) := by
  constructor
  · intro he
    have hz0 := he.1
    rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff_of_eq_bound hθ0 hθ1 hσ hb hz0] at he
    obtain ⟨hsel, rfl⟩ := he
    rcases hsel with ⟨h0, hΛ⟩ | ⟨hpos, rfl⟩
    · exact Or.inl ⟨h0, hΛ, (zB_eq_zero_iff hθ0 hθ1.le hσ hi hΛ).mp h0⟩
    · exact Or.inr ⟨hpos, rfl, rfl⟩
  · rintro (⟨rfl, hΛ, hc⟩ | ⟨hpos, rfl, rfl⟩)
    · rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff_of_eq_bound hθ0 hθ1 hσ hb le_rfl]
      exact ⟨Or.inl ⟨rfl, hΛ⟩, ((zB_eq_zero_iff hθ0 hθ1.le hσ hi hΛ).mpr hc).symm⟩
    · rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff_of_eq_bound hθ0 hθ1 hσ hb hpos.le]
      exact ⟨Or.inr ⟨hpos, rfl⟩, rfl⟩

/-- Nosal and Rocheteau (2011), p. 212, the boundary case `ζ = σ(1 − θ)(u* − c*)`: there are
infinitely many equilibria (the book's "unique equilibrium" for `ζ > …` fails at equality). -/
theorem equilibria_infinite_of_eq_bound (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hi : 0 < i)
    (hb : ζ = σ * (1 - θ) * P.surplus P.qstar) :
    {p : ℝ × ℝ | IsEquilibrium P θ σ i ζ p.1 p.2}.Infinite := by
  have hlt : max 0 (lamC θ σ i) < 1 := max_lt one_pos (lamC_lt_one hθ0 hθ1 hσ hi)
  have hinf : ((fun Λ : ℝ => (Λ, (0 : ℝ))) '' Set.Icc (max 0 (lamC θ σ i)) 1).Infinite :=
    (Set.Icc_infinite hlt).image fun a _ b _ h => congrArg Prod.fst h
  refine hinf.mono ?_
  rintro _ ⟨Λ, hΛ, rfl⟩
  exact (isEquilibrium_iff_of_eq_bound hθ0 hθ1 hσ hi hb).mpr
    (Or.inl ⟨rfl, ⟨(le_max_left _ _).trans hΛ.1, hΛ.2⟩, (le_max_right _ _).trans hΛ.1⟩)

/-- Nosal and Rocheteau (2011), p. 212, the boundary case `z_0 = z_c` the book omits: exactly two
equilibria, `(1, 0)` and `(0, z_c)`. -/
theorem isEquilibrium_iff_of_z0_eq (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hi : 0 < i) (hζ : 0 < ζ) (hb : ζ < σ * (1 - θ) * P.surplus P.qstar)
    (hz : zB P θ σ i 0 = zc P θ σ ζ) {Λ z : ℝ} :
    IsEquilibrium P θ σ i ζ Λ z ↔ (Λ = 1 ∧ z = 0) ∨ (Λ = 0 ∧ z = zc P θ σ ζ) := by
  have hzc := zc_spec (P := P) hθ0 hθ1 hσ hζ hb
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc0 : 0 < lamC θ σ i := (zB_pos_iff hθ0 hθ1.le hσ hi h0).mp (hz ▸ hzc.1.1)
  constructor
  · intro he
    have hz0 := he.1
    rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff hθ0 hθ1 hσ hζ hb hz0] at he
    obtain ⟨hsel, rfl⟩ := he
    rcases hsel with ⟨-, rfl⟩ | ⟨heq, hΛ⟩ | ⟨h, rfl⟩
    · exact Or.inl ⟨rfl, zB_one hθ0 hθ1.le hσ hi⟩
    · refine Or.inr ⟨?_, heq⟩
      have hl : Λ < lamC θ σ i := (zB_pos_iff hθ0 hθ1.le hσ hi hΛ).mp (heq ▸ hzc.1.1)
      exact (zB_strictAntiOn hS hθ0 hθ1.le hσ hi).injOn ⟨hΛ.1, hl.le⟩ ⟨le_rfl, hc0.le⟩
        (heq.trans hz.symm)
    · linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isEquilibrium_one_zero hθ0 hθ1 hσ hi hζ hb
    · rw [isEquilibrium_iff hθ0 hθ1.le hσ hi, sellerBR_iff hθ0 hθ1 hσ hζ hb hzc.1.1.le]
      exact ⟨Or.inr (Or.inl ⟨rfl, h0⟩), hz.symm⟩

/-- Nosal and Rocheteau (2011), p. 212: "if `z_0 > z_c`, which happens if `i` is sufficiently
low": for `0 < ζ < σ(1 − θ)(u* − c*)`, `z_0(i) > z_c` for all small `i > 0` (`z_c` does not
depend on `i`, and `z_0(i) → z_θ(q*)`). -/
theorem eventually_zc_lt_z0 (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hζ : 0 < ζ) (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) :
    ∀ᶠ i in 𝓝[>] 0, zc P θ σ ζ < zB P θ σ i 0 := by
  have hzc := zc_spec (P := P) hθ0 hθ1 hσ hζ hb
  have hcont : ContinuousAt (zP P θ) P.qstar :=
    (zP_continuousOn θ).continuousAt (Ici_mem_nhds P.qstar_pos)
  have hlim := hcont.tendsto.comp (tendsto_qProp (P := P) hS hθ0 hσ)
  have hev := hlim.eventually_const_lt hzc.1.2
  have hpos : 0 < σ * θ / (1 - θ) := div_pos (mul_pos hσ hθ0) (by linarith)
  filter_upwards [hev, Ioo_mem_nhdsGT hpos] with i h1 h2
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc : (0 : ℝ) < lamC θ σ i := (lamC_pos_iff hθ0 hθ1 hσ).mpr h2.2
  rw [zB_eq_of_lt hS hθ0 hθ1.le hσ h2.1 h0 hc, sub_zero, mul_one]
  exact h1

/-- Nosal and Rocheteau (2011), p. 213: "provided that the increase in the inflation rate is
sufficiently large, `z_0 < z_c`": for `i ≥ σθ/(1 − θ)`, `z_0 = 0 < z_c`. -/
theorem z0_lt_zc_of_le (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) (hi : σ * θ / (1 - θ) ≤ i) :
    zB P θ σ i 0 < zc P θ σ ζ := by
  have hi0 : 0 < i := (div_pos (mul_pos hσ hθ0) (by linarith)).trans_le hi
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc : lamC θ σ i ≤ 0 := not_lt.mp fun h => absurd ((lamC_pos_iff hθ0 hθ1 hσ).mp h)
    (not_lt.mpr hi)
  rw [(zB_eq_zero_iff hθ0 hθ1.le hσ hi0 h0).mpr hc]
  exact (zc_spec hθ0 hθ1 hσ hζ hb).1.1

/-! ### Welfare -/

/-- Nosal and Rocheteau (2011), p. 213: social welfare
`W = σΛ[u(q*) − c(q*)] + σ(1 − Λ)[u(q(z)) − c(q(z))] − Λζ`. -/
noncomputable def welfare (P : DMPrefs) (θ σ ζ Λ z : ℝ) : ℝ :=
  σ * Λ * P.surplus P.qstar + σ * (1 - Λ) * P.surplus (qP P θ z) - Λ * ζ

/-- Nosal and Rocheteau (2011), p. 213: in the pure monetary equilibrium
`W_0 = σ[u(q(z_0)) − c(q(z_0))]`. -/
theorem welfare_zero (θ σ ζ z : ℝ) :
    welfare P θ σ ζ 0 z = σ * P.surplus (qP P θ z) := by
  unfold welfare
  ring

/-- Nosal and Rocheteau (2011), p. 213: in the pure credit equilibrium
`W_1 = σ[u(q*) − c(q*)] − ζ`. -/
theorem welfare_one (θ σ ζ z : ℝ) : welfare P θ σ ζ 1 z = σ * P.surplus P.qstar - ζ := by
  unfold welfare
  ring

/-- Nosal and Rocheteau (2011), p. 213, the exact version of "`ζ ≈ σ(1 − θ){…} < σ{…}`": at
`z_0 = z_c`, `ζ = σ(1 − θ)[(u* − c*) − (u − c)(q(z_0))] < σ[(u* − c*) − (u − c)(q(z_0))]` and
`W_1 − W_0 = σθ[(u* − c*) − (u − c)(q(z_0))] > 0`. -/
theorem welfare_gap_at_zc (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) :
    ζ = σ * (1 - θ) * (P.surplus P.qstar - P.surplus (qP P θ (zc P θ σ ζ))) ∧
      ζ < σ * (P.surplus P.qstar - P.surplus (qP P θ (zc P θ σ ζ))) ∧
      welfare P θ σ ζ 1 0 - welfare P θ σ ζ 0 (zc P θ σ ζ) =
        σ * θ * (P.surplus P.qstar - P.surplus (qP P θ (zc P θ σ ζ))) ∧
      0 < welfare P θ σ ζ 1 0 - welfare P θ σ ζ 0 (zc P θ σ ζ) := by
  have hzc := zc_spec (P := P) hθ0 hθ1 hσ hζ hb
  have hlt := surplus_qP_lt (P := P) hθ0.le hθ1.le hzc.1.1.le hzc.1.2
  have h1 : (1 : ℝ) - θ ≠ 0 := by linarith
  have h2 : σ ≠ 0 := hσ.ne'
  have he : ζ = σ * (1 - θ) * (P.surplus P.qstar - P.surplus (qP P θ (zc P θ σ ζ))) := by
    rw [hzc.2]
    field_simp
    ring
  have hd : 0 < P.surplus P.qstar - P.surplus (qP P θ (zc P θ σ ζ)) := sub_pos.mpr hlt
  have hgap : welfare P θ σ ζ 1 0 - welfare P θ σ ζ 0 (zc P θ σ ζ) =
      σ * θ * (P.surplus P.qstar - P.surplus (qP P θ (zc P θ σ ζ))) := by
    rw [welfare_one, welfare_zero]
    nth_rewrite 1 [he]
    ring
  refine ⟨he, ?_, hgap, ?_⟩
  · have := mul_pos (mul_pos hσ hθ0) hd
    linarith
  · rw [hgap]
    exact mul_pos (mul_pos hσ hθ0) hd

/-- Nosal and Rocheteau (2011), p. 213: "consider a case where `z_0` is greater than but close
to `z_c` … `W_1 > W_0`": for all `z_0` in a neighbourhood of `z_c`,
`σ(u − c)(q(z_0)) < σ(u* − c*) − ζ`. -/
theorem eventually_welfare_zero_lt_one (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hζ : 0 < ζ)
    (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) :
    ∀ᶠ z in 𝓝 (zc P θ σ ζ), welfare P θ σ ζ 0 z < welfare P θ σ ζ 1 0 := by
  have hgap := (welfare_gap_at_zc (P := P) hθ0 hθ1 hσ hζ hb).2.2.2
  have hcont : Continuous (fun z => welfare P θ σ ζ 0 z) := by
    simp only [welfare_zero]
    exact continuous_const.mul (surplus_qP_continuous hθ0.le hθ1.le)
  exact (hcont.tendsto _).eventually_lt_const (by linarith)

/-- Nosal and Rocheteau (2011), p. 214: "when `i` is close to zero … `W_0 ≈ σ[u(q*) − c(q*)]`":
`W_0 = σ(u − c)(q(z_0(i))) → σ(u* − c*)` as `i → 0⁺`. -/
theorem tendsto_welfare_z0 (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) :
    Tendsto (fun i => welfare P θ σ ζ 0 (zB P θ σ i 0)) (𝓝[>] 0)
      (𝓝 (σ * P.surplus P.qstar)) := by
  have hcont : ContinuousAt P.surplus P.qstar :=
    P.surplus_continuousOn.continuousAt (Ici_mem_nhds P.qstar_pos)
  have hlim := (hcont.tendsto.comp (tendsto_qProp (P := P) hS hθ0 hσ)).const_mul σ
  refine hlim.congr' ?_
  have hpos : 0 < σ * θ / (1 - θ) := div_pos (mul_pos hσ hθ0) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hpos] with i hi
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc : (0 : ℝ) < lamC θ σ i := (lamC_pos_iff hθ0 hθ1 hσ).mpr hi.2
  rw [welfare_zero, (qP_zB hS hθ0 hθ1.le hσ hi.1 h0 hc).1, sub_zero, mul_one]
  rfl

/-- Nosal and Rocheteau (2011), p. 214: "provided that `ζ > 0`, the pure monetary equilibrium
dominates the pure credit equilibrium": `W_1 < W_0` for all small `i > 0`. -/
theorem eventually_welfare_one_lt_zero (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hσ : 0 < σ) (hζ : 0 < ζ) :
    ∀ᶠ i in 𝓝[>] 0, welfare P θ σ ζ 1 0 < welfare P θ σ ζ 0 (zB P θ σ i 0) := by
  rw [welfare_one]
  exact (tendsto_welfare_z0 hS hθ0 hθ1 hσ).eventually_const_lt (by linarith)

/-- Nosal and Rocheteau (2011), p. 214: "if `ζ < σ(1 − θ)[u(q*) − c(q*)]`, agents can end up
coordinating on the inferior (credit) equilibrium": for all small `i > 0` both `(1, 0)` and
`(0, z_0)` are equilibria and `W_1 < W_0`. -/
theorem eventually_inferior_credit (hS : P.Smooth) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hζ : 0 < ζ) (hb : ζ < σ * (1 - θ) * P.surplus P.qstar) :
    ∀ᶠ i in 𝓝[>] 0, IsEquilibrium P θ σ i ζ 1 0 ∧ IsEquilibrium P θ σ i ζ 0 (zB P θ σ i 0) ∧
      welfare P θ σ ζ 1 0 < welfare P θ σ ζ 0 (zB P θ σ i 0) := by
  filter_upwards [eventually_zc_lt_z0 hS hθ0 hθ1 hσ hζ hb,
    eventually_welfare_one_lt_zero hS hθ0 hθ1 hσ hζ, self_mem_nhdsWithin] with i h1 h2 hi
  exact ⟨isEquilibrium_one_zero hθ0 hθ1 hσ hi hζ hb,
    isEquilibrium_zero_z0 hθ0 hθ1 hσ hi hζ hb h1, h2⟩

/-! ### Instances: `u = 2√q`, `c = q`, `σ = 1`, `θ = 1/2` -/

namespace SqrtLinear

open NosalRocheteau.Environment.Examples

/-- Nosal and Rocheteau (2011), p. 16 functional form: with `u = 2√q`, `c = q`, the match surplus at
`q = a²` (`a ≥ 0`) is `2a − a²`. -/
theorem surplus_sq {a : ℝ} (ha : 0 ≤ a) : sqrtLinear.surplus (a ^ 2) = 2 * a - a ^ 2 := by
  change 2 * Real.sqrt (a ^ 2) - a ^ 2 = 2 * a - a ^ 2
  rw [Real.sqrt_sq ha]

/-- Nosal and Rocheteau (2011), p. 16 functional form: `u(q*) − c(q*) = 1` (`q* = 1`). -/
theorem surplus_qstar : sqrtLinear.surplus sqrtLinear.qstar = 1 := by
  rw [sqrtLinear_qstar, show (1 : ℝ) = 1 ^ 2 by norm_num, surplus_sq zero_le_one]
  norm_num

/-- Nosal and Rocheteau (2011), p. 212, with `u = 2√q`, `c = q`, `σ = 1`, `θ = 1/2`,
`i = 1/9`: the money-only quantity is `q(z_0) = (4/5)² = 16/25`. -/
theorem qP_z0 : qP sqrtLinear (1 / 2) (zB sqrtLinear (1 / 2) 1 (1 / 9) 0) = (4 / 5) ^ 2 := by
  have hc : (0 : ℝ) < lamC (1 / 2) 1 (1 / 9) := by
    unfold lamC
    norm_num
  rw [(qP_zB sqrtLinear_smooth (by norm_num) (by norm_num) one_pos (by norm_num)
    ⟨le_rfl, zero_le_one⟩ hc).1, qProp_sqrtLinear (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- Nosal and Rocheteau (2011), p. 212, with `u = 2√q`, `c = q`, `σ = 1`, `θ = 1/2`,
`i = 1/9`: the pure monetary real balances are `z_0 = 28/25`. -/
theorem z0_eq : zB sqrtLinear (1 / 2) 1 (1 / 9) 0 = 28 / 25 := by
  have hc : (0 : ℝ) < lamC (1 / 2) 1 (1 / 9) := by
    unfold lamC
    norm_num
  rw [zB_eq_of_lt sqrtLinear_smooth (by norm_num) (by norm_num) one_pos (by norm_num)
    ⟨le_rfl, zero_le_one⟩ hc, qProp_sqrtLinear (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  change 1 / 2 * _ + (1 - 1 / 2) * (2 * Real.sqrt _) = _
  change 1 / 2 * ((1 * (1 - 0) * (1 / 2) - 1 / 9 * (1 - 1 / 2)) / (1 / 2 * (1 * (1 - 0) + 1 / 9))
    : ℝ) ^ 2 + _ = _
  rw [show ((1 * (1 - 0) * (1 / 2) - 1 / 9 * (1 - 1 / 2)) / (1 / 2 * (1 * (1 - 0) + 1 / 9))
    : ℝ) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Nosal and Rocheteau (2011), p. 212, case (b), with `u = 2√q`, `c = q`, `σ = 1`, `θ = 1/2`,
`i = 1/9`, `ζ = 1/4` (so `ζ < σ(1 − θ)(u* − c*) = 1/2` and `(u − c)(q(z_0)) = 24/25 > 1/2 =
(u − c)(q(z_c))`, i.e. `z_0 > z_c`): exactly three equilibria. -/
theorem sqrtLinear_three_equilibria :
    {p : ℝ × ℝ | IsEquilibrium sqrtLinear (1 / 2) 1 (1 / 9) (1 / 4) p.1 p.2}.ncard = 3 := by
  have hb : (1 / 4 : ℝ) < 1 * (1 - 1 / 2) * sqrtLinear.surplus sqrtLinear.qstar := by
    rw [surplus_qstar]
    norm_num
  refine equilibria_ncard_three sqrtLinear_smooth (by norm_num) (by norm_num) one_pos
    (by norm_num) (by norm_num) hb ?_
  by_contra hle
  push Not at hle
  have hm := surplus_qP_monotone (P := sqrtLinear) (θ := 1 / 2) (by norm_num) (by norm_num) hle
  simp only at hm
  rw [(zc_spec (by norm_num) (by norm_num) one_pos (by norm_num) hb).2, qP_z0,
    surplus_sq (by norm_num), surplus_qstar] at hm
  norm_num at hm

/-- Nosal and Rocheteau (2011), p. 213, case (c), with `u = 2√q`, `c = q`, `σ = 1`, `θ = 1/2`,
`ζ = 1/4` and `i = 1 ≥ σθ/(1 − θ)`: the unique equilibrium is pure credit. -/
theorem sqrtLinear_unique_credit {Λ z : ℝ} :
    IsEquilibrium sqrtLinear (1 / 2) 1 1 (1 / 4) Λ z ↔ Λ = 1 ∧ z = 0 := by
  have hb : (1 / 4 : ℝ) < 1 * (1 - 1 / 2) * sqrtLinear.surplus sqrtLinear.qstar := by
    rw [surplus_qstar]
    norm_num
  exact isEquilibrium_iff_of_z0_lt (by norm_num) (by norm_num) one_pos one_pos (by norm_num) hb
    (z0_lt_zc_of_le (by norm_num) (by norm_num) one_pos (by norm_num) hb (by norm_num))

/-- Nosal and Rocheteau (2011), p. 212, case (a), with `u = 2√q`, `c = q`, `σ = 1`, `θ = 1/2`,
`i = 1/9` and `ζ = 1 > σ(1 − θ)(u* − c*) = 1/2`: the unique equilibrium is pure monetary,
`Λ = 0`, `z = 28/25`. -/
theorem sqrtLinear_unique_monetary {Λ z : ℝ} :
    IsEquilibrium sqrtLinear (1 / 2) 1 (1 / 9) 1 Λ z ↔ Λ = 0 ∧ z = 28 / 25 := by
  have hb : 1 * (1 - 1 / 2) * sqrtLinear.surplus sqrtLinear.qstar < (1 : ℝ) := by
    rw [surplus_qstar]
    norm_num
  rw [isEquilibrium_iff_of_bound_lt (by norm_num) (by norm_num) one_pos (by norm_num) hb, z0_eq]

end SqrtLinear

end NosalRocheteau.MoneyCredit.Complementarities
