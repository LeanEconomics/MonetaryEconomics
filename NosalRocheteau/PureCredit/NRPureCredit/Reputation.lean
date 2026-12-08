/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRPureCredit.Partnership
import NREnvironment.Allocations
import NREnvironment.Examples

/-!
# Credit with reputation: the endogenous borrowing limit

Nosal and Rocheteau (2011), Chapter 2, Section 2.4 "Credit with Reputation", pp. 41–43,
eqs. (2.39)–(2.47).

With the closed-form values of the Partnership module, the participation constraints
(2.39)–(2.40), the continuation constraints (2.41)–(2.42) and the buyer's repayment constraint
(2.45) are the book's one-shot-deviation inequalities; they define incentive feasibility
(`IncentiveFeasible`). The surpluses are (2.43)–(2.44); (2.45) is equivalent to the endogenous
borrowing limit `y ≤ β(1 − λ)(1 − σ)u(q)`, so the incentive-feasible set is
`A^R = {c(q) ≤ y ≤ β(1 − λ)(1 − σ)u(q)}` (2.46), the core allocation set with
`k = β(1 − λ)(1 − σ)`; the borrowing limit rises with `β` and `q` and falls with `λ` and `σ`;
`q*` is implementable iff (2.47).

Printed errors corrected here:
* p. 41, "(2.41) and (2.42) imply (2.39) and (2.40)": true when `σ < 1`, or under the implicit
  `V_u ≥ 0`; false for `σ = 1` (`printed_cont_imp_part_false`).
* p. 42, "(2.41) and (2.42) are satisfied if `u(q) − y ≥ 0` and `−c(y) + y ≥ 0`": the seller's
  condition is `−c(q) + y ≥ 0` (`cont_iff_surplus_nonneg`); the printed one does not suffice
  (`printed_p42_typo_false`).
* p. 42, "`A^R` will be empty if `λ = 1` and/or `σ = 1`": `A^R = {(0, 0)}`, never empty
  (`AR_eq_singleton`, `printed_AR_empty_false`); the book itself says `A^R = {(0, 0)}` on p. 44.
-/

namespace NosalRocheteau.PureCredit.Reputation

open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Allocations
open NosalRocheteau.Environment.Examples NosalRocheteau.PureCredit.Partnership

/-- Nosal and Rocheteau (2011), eq. (2.46), p. 42: the slope `β(1 − λ)(1 − σ)` of the
endogenous borrowing limit. -/
def kR (β σ l : ℝ) : ℝ := β * (1 - l) * (1 - σ)

/-- Nosal and Rocheteau (2011), eqs. (2.43)–(2.44), p. 41: the denominator
`1 − (1 − σ)(1 − λ)β` equals `1 − β(1 − λ)(1 − σ)`. -/
theorem den_eq_one_sub_kR (β σ l : ℝ) : 1 - (1 - σ) * (1 - l) * β = 1 - kR β σ l := by
  unfold kR
  ring

/-- Nosal and Rocheteau (2011), p. 42: `β(1 − λ)(1 − σ) ≥ 0` for `β ≥ 0`, `σ, λ ≤ 1`. -/
theorem kR_nonneg {β σ l : ℝ} (h0 : 0 ≤ β) (hσ1 : σ ≤ 1) (hl1 : l ≤ 1) : 0 ≤ kR β σ l :=
  mul_nonneg (mul_nonneg h0 (by linarith)) (by linarith)

/-- Nosal and Rocheteau (2011), p. 42: `β(1 − λ)(1 − σ) < 1` for `β < 1`, `σ, λ ∈ [0, 1]`. -/
theorem kR_lt_one {β σ l : ℝ} (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) : kR β σ l < 1 := by
  unfold kR
  have hm : 0 ≤ (1 - l) * (1 - σ) := mul_nonneg (by linarith) (by linarith)
  have hm1 : (1 - l) * (1 - σ) ≤ 1 := by nlinarith
  rcases le_or_gt β 0 with hb | hb
  · nlinarith
  · nlinarith

/-- Nosal and Rocheteau (2011), p. 42: `β(1 − λ)(1 − σ) > 0` iff `λ < 1` and `σ < 1`
(`β > 0`, `σ, λ ≤ 1`). -/
theorem kR_pos_iff {β σ l : ℝ} (h0 : 0 < β) (hσ1 : σ ≤ 1) (hl1 : l ≤ 1) :
    0 < kR β σ l ↔ l < 1 ∧ σ < 1 := by
  unfold kR
  constructor
  · intro h
    constructor
    · by_contra hl
      have : l = 1 := le_antisymm hl1 (not_lt.mp hl)
      rw [this] at h
      simp at h
    · by_contra hσ
      have : σ = 1 := le_antisymm hσ1 (not_lt.mp hσ)
      rw [this] at h
      simp at h
  · rintro ⟨hl, hσ⟩
    exact mul_pos (mul_pos h0 (by linarith)) (by linarith)

/-- Nosal and Rocheteau (2011), eqs. (2.43)–(2.44), p. 41: `1 − (1 − σ)(1 − λ)β > 0`. -/
theorem den_pos {β σ l : ℝ} (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) : 0 < 1 - (1 - σ) * (1 - l) * β := by
  rw [den_eq_one_sub_kR]
  linarith [kR_lt_one h1 hσ0 hσ1 hl0 hl1]

/-- Nosal and Rocheteau (2011), eqs. (2.43)–(2.44), p. 41: the surplus from being in a
partnership, `V_e − V_u = (1 − σ)s/[1 − (1 − σ)(1 − λ)β]`, for flow surplus `s`. -/
theorem valE_sub_valU {β σ l : ℝ} (s : ℝ) (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    valE β σ l s - valU β σ l s = (1 - σ) * s / (1 - (1 - σ) * (1 - l) * β) := by
  have hb : (1 : ℝ) - β ≠ 0 := by linarith
  have hd := (den_pos h1 hσ0 hσ1 hl0 hl1).ne'
  unfold valE valU pdet
  field_simp
  ring

/-- Nosal and Rocheteau (2011), eqs. (2.39)–(2.40), p. 41: the gain from accepting,
`V_e − βV_u = s/[1 − (1 − σ)(1 − λ)β]`. -/
theorem valE_sub_beta_valU {β σ l : ℝ} (s : ℝ) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    valE β σ l s - β * valU β σ l s = s / (1 - (1 - σ) * (1 - l) * β) := by
  have hb : (1 : ℝ) - β ≠ 0 := by linarith
  have hd := (den_pos h1 hσ0 hσ1 hl0 hl1).ne'
  unfold valE valU pdet
  field_simp
  ring

/-- Nosal and Rocheteau (2011), eq. (2.43), p. 41: the buyer's surplus
`V_e^b − V_u^b = (1 − σ)[u(q) − y]/[1 − (1 − σ)(1 − λ)β]`. -/
theorem eq_2_43 (P : DMPrefs) {β σ l : ℝ} (q y : ℝ) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    valE β σ l (P.u q - y) - valU β σ l (P.u q - y) =
      (1 - σ) * (P.u q - y) / (1 - (1 - σ) * (1 - l) * β) :=
  valE_sub_valU _ h1 hσ0 hσ1 hl0 hl1

/-- Nosal and Rocheteau (2011), eq. (2.44), p. 42: the seller's surplus
`V_e^s − V_u^s = (1 − σ)[−c(q) + y]/[1 − (1 − σ)(1 − λ)β]`. -/
theorem eq_2_44 (P : DMPrefs) {β σ l : ℝ} (q y : ℝ) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    valE β σ l (-P.c q + y) - valU β σ l (-P.c q + y) =
      (1 - σ) * (-P.c q + y) / (1 - (1 - σ) * (1 - l) * β) :=
  valE_sub_valU _ h1 hσ0 hσ1 hl0 hl1

/-- Nosal and Rocheteau (2011), eqs. (2.39)–(2.40), p. 41: the participation constraint
`V_e ≥ βV_u` holds iff the flow surplus is nonnegative, `s ≥ 0`. -/
theorem participation_iff {β σ l : ℝ} (s : ℝ) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    β * valU β σ l s ≤ valE β σ l s ↔ 0 ≤ s := by
  rw [← sub_nonneg, valE_sub_beta_valU s h1 hσ0 hσ1 hl0 hl1,
    le_div_iff₀ (den_pos h1 hσ0 hσ1 hl0 hl1), zero_mul]

/-- Nosal and Rocheteau (2011), eqs. (2.41)–(2.42), p. 41: for `σ < 1` the continuation
constraint `V_e ≥ V_u` holds iff `s ≥ 0`. -/
theorem continuation_iff {β σ l : ℝ} (s : ℝ) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    valU β σ l s ≤ valE β σ l s ↔ 0 ≤ s := by
  rw [← sub_nonneg, valE_sub_valU s h1 hσ0 hσ1.le hl0 hl1,
    le_div_iff₀ (den_pos h1 hσ0 hσ1.le hl0 hl1), zero_mul]
  constructor
  · intro h
    by_contra hs
    push Not at hs
    nlinarith
  · intro h
    exact mul_nonneg (by linarith) h

/-- Nosal and Rocheteau (2011), eqs. (2.41)–(2.42), p. 41: for `σ = 1` the continuation
constraint holds for every flow surplus (`V_e = V_u`). -/
theorem continuation_of_sigma_one {β l : ℝ} (s : ℝ) (h1 : β < 1) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) : valU β 1 l s ≤ valE β 1 l s := by
  rw [← sub_nonneg, valE_sub_valU s h1 zero_le_one le_rfl hl0 hl1]
  simp

/-- Nosal and Rocheteau (2011), p. 41 (corrected): `V_e ≥ V_u` together with the implicit
`V_u ≥ 0` gives `V_e ≥ βV_u` for `β ≤ 1`. -/
theorem part_of_cont_of_nonneg {β Ve Vu : ℝ} (h1 : β ≤ 1) (hc : Vu ≤ Ve) (hVu : 0 ≤ Vu) :
    β * Vu ≤ Ve := by
  nlinarith

/-- Nosal and Rocheteau (2011), p. 41 (corrected): for `σ < 1`, (2.41)–(2.42) imply
(2.39)–(2.40). -/
theorem part_of_cont {β σ l : ℝ} (s : ℝ) (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hc : valU β σ l s ≤ valE β σ l s) :
    β * valU β σ l s ≤ valE β σ l s :=
  (participation_iff s h1 hσ0 hσ1.le hl0 hl1).mpr
    ((continuation_iff s h1 hσ0 hσ1 hl0 hl1).mp hc)

/-- Nosal and Rocheteau (2011), p. 41, printed error: "(2.41) and (2.42) imply (2.39) and
(2.40)" fails for `σ = 1`: with `u = 2√q`, `c = q`, `β = λ = 1/2`, the allocation `q = 0`,
`y = 1` satisfies the buyer's (2.42) but violates his (2.40). -/
theorem printed_cont_imp_part_false :
    valU (1 / 2) 1 (1 / 2) (sqrtLinear.u 0 - 1) ≤ valE (1 / 2) 1 (1 / 2) (sqrtLinear.u 0 - 1) ∧
      ¬ (1 / 2 * valU (1 / 2) 1 (1 / 2) (sqrtLinear.u 0 - 1) ≤
        valE (1 / 2) 1 (1 / 2) (sqrtLinear.u 0 - 1)) := by
  refine ⟨continuation_of_sigma_one _ (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [participation_iff _ (by norm_num) zero_le_one le_rfl (by norm_num) (by norm_num),
    sqrtLinear.u_zero]
  norm_num

/-- Nosal and Rocheteau (2011), p. 42 (corrected): for `σ < 1`, (2.41) and (2.42) hold iff
`u(q) − y ≥ 0` and `−c(q) + y ≥ 0`. -/
theorem cont_iff_surplus_nonneg (P : DMPrefs) {β σ l : ℝ} (q y : ℝ) (h1 : β < 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (valU β σ l (-P.c q + y) ≤ valE β σ l (-P.c q + y) ∧
        valU β σ l (P.u q - y) ≤ valE β σ l (P.u q - y)) ↔
      (0 ≤ P.u q - y ∧ 0 ≤ -P.c q + y) := by
  rw [continuation_iff _ h1 hσ0 hσ1 hl0 hl1, continuation_iff _ h1 hσ0 hσ1 hl0 hl1]
  exact and_comm

/-- Nosal and Rocheteau (2011), p. 42, printed error: the printed condition
"`u(q) − y ≥ 0` and `−c(y) + y ≥ 0`" does not imply (2.41): with `u = 2√q`, `c = q`, `q = 1`,
`y = 0` it holds, but the seller's continuation constraint fails (for any `β ∈ (0, 1)`,
`σ ∈ [0, 1)`, `λ ∈ [0, 1]`). -/
theorem printed_p42_typo_false {β σ l : ℝ} (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (0 ≤ sqrtLinear.u 1 - 0 ∧ 0 ≤ -sqrtLinear.c 0 + 0) ∧
      ¬ (valU β σ l (-sqrtLinear.c 1 + 0) ≤ valE β σ l (-sqrtLinear.c 1 + 0)) := by
  refine ⟨⟨by rw [sub_zero]; exact sqrtLinear.u_nonneg zero_le_one, by
    rw [sqrtLinear.c_zero]; norm_num⟩, ?_⟩
  rw [continuation_iff _ h1 hσ0 hσ1 hl0 hl1]
  change ¬ (0 ≤ -(1 : ℝ) + 0)
  norm_num

/-- Nosal and Rocheteau (2011), eq. (2.45), p. 42: the repayment constraint
`−y + λβV_u + (1 − λ)βV_e ≥ βV_u` is `y ≤ (1 − λ)β(V_e − V_u)`. -/
theorem repay_iff_diff (β l y Ve Vu : ℝ) :
    β * Vu ≤ -y + l * β * Vu + (1 - l) * β * Ve ↔ y ≤ (1 - l) * β * (Ve - Vu) := by
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), eq. (2.45)–(2.46), p. 42: with the buyer's values (2.33)–(2.34)
for a utility `U = u(q)`, the repayment constraint (2.45) holds iff `y ≤ β(1 − λ)(1 − σ)U`. -/
theorem repay_iff {β σ l : ℝ} (U y : ℝ) (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    β * valU β σ l (U - y) ≤ -y + l * β * valU β σ l (U - y) + (1 - l) * β * valE β σ l (U - y)
      ↔ y ≤ kR β σ l * U := by
  rw [repay_iff_diff, valE_sub_valU _ h1 hσ0 hσ1 hl0 hl1, den_eq_one_sub_kR]
  have hk := kR_lt_one h1 hσ0 hσ1 hl0 hl1
  have hd : 0 < 1 - kR β σ l := by linarith
  rw [← mul_div_assoc, le_div_iff₀ hd]
  have e : (1 - l) * β * ((1 - σ) * (U - y)) = kR β σ l * (U - y) := by unfold kR; ring
  rw [e]
  constructor <;> intro h <;> nlinarith

/-- Nosal and Rocheteau (2011), pp. 41–42: incentive feasibility with reputation, the book's
one-shot-deviation inequalities at the closed-form values: `q ≥ 0`, the participation
constraints (2.39)–(2.40), the continuation constraints (2.41)–(2.42), and the repayment
constraint (2.45). -/
def IncentiveFeasible (P : DMPrefs) (β σ l q y : ℝ) : Prop :=
  0 ≤ q ∧
    β * valU β σ l (-P.c q + y) ≤ valE β σ l (-P.c q + y) ∧
    β * valU β σ l (P.u q - y) ≤ valE β σ l (P.u q - y) ∧
    valU β σ l (-P.c q + y) ≤ valE β σ l (-P.c q + y) ∧
    valU β σ l (P.u q - y) ≤ valE β σ l (P.u q - y) ∧
    β * valU β σ l (P.u q - y) ≤
      -y + l * β * valU β σ l (P.u q - y) + (1 - l) * β * valE β σ l (P.u q - y)

/-- Nosal and Rocheteau (2011), eq. (2.46), p. 42: the set of incentive-feasible allocations
with reputation, `A^R = {(q, y) : c(q) ≤ y ≤ β(1 − λ)(1 − σ)u(q)}`. -/
def AR (P : DMPrefs) (β σ l : ℝ) : Set (ℝ × ℝ) := allocSet P (kR β σ l)

/-- Nosal and Rocheteau (2011), eqs. (2.39)–(2.46), pp. 41–42: an allocation is
incentive-feasible iff it lies in `A^R` (`β ∈ (0, 1)`, `σ, λ ∈ [0, 1]`). -/
theorem incentiveFeasible_iff (P : DMPrefs) {β σ l : ℝ} (q y : ℝ) (h0 : 0 < β) (h1 : β < 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    IncentiveFeasible P β σ l q y ↔ (q, y) ∈ AR P β σ l := by
  unfold IncentiveFeasible AR allocSet
  simp only [Set.mem_ofPred_eq]
  rw [participation_iff _ h1 hσ0 hσ1 hl0 hl1, participation_iff _ h1 hσ0 hσ1 hl0 hl1,
    repay_iff _ _ h1 hσ0 hσ1 hl0 hl1]
  constructor
  · rintro ⟨hq, hs, _, _, _, hr⟩
    exact ⟨hq, by linarith, hr⟩
  · rintro ⟨hq, hc, hr⟩
    have hk0 := kR_nonneg h0.le hσ1 hl1
    have hk1 := kR_lt_one h1 hσ0 hσ1 hl0 hl1
    have hu := P.u_nonneg hq
    have hyu : 0 ≤ P.u q - y := by nlinarith
    have hyc : 0 ≤ -P.c q + y := by linarith
    have hcont : ∀ s, 0 ≤ s → valU β σ l s ≤ valE β σ l s := by
      intro s hs
      rw [← sub_nonneg, valE_sub_valU s h1 hσ0 hσ1 hl0 hl1]
      exact div_nonneg (mul_nonneg (by linarith) hs) (den_pos h1 hσ0 hσ1 hl0 hl1).le
    exact ⟨hq, hyc, hyu, hcont _ hyc, hcont _ hyu, hr⟩

/-- Nosal and Rocheteau (2011), eq. (2.46), p. 42: `A^R` is exactly the set of incentive-feasible
allocations. -/
theorem AR_eq_setOf (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    {x : ℝ × ℝ | IncentiveFeasible P β σ l x.1 x.2} = AR P β σ l := by
  ext ⟨q, y⟩
  exact incentiveFeasible_iff P q y h0 h1 hσ0 hσ1 hl0 hl1

/-- Nosal and Rocheteau (2011), p. 42: the borrowing limit is higher "the more patient he is":
`β(1 − λ)(1 − σ)` is strictly increasing in `β` when `λ, σ < 1`. -/
theorem kR_strictMono_beta {σ l : ℝ} (hσ1 : σ < 1) (hl1 : l < 1) :
    StrictMono (fun β => kR β σ l) := by
  intro x y hxy
  simp only [kR]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hxy (by linarith)) (by linarith)

/-- Nosal and Rocheteau (2011), p. 42: the borrowing limit is higher "the more stable is the
match": `β(1 − λ)(1 − σ)` is strictly decreasing in `λ` when `β > 0`, `σ < 1`. -/
theorem kR_strictAnti_l {β σ : ℝ} (h0 : 0 < β) (hσ1 : σ < 1) :
    StrictAnti (fun l => kR β σ l) := by
  intro x y hxy
  simp only [kR]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith) h0) (by linarith)

/-- Nosal and Rocheteau (2011), p. 42: the borrowing limit is higher "the greater is the
matching friction": `β(1 − λ)(1 − σ)` is strictly decreasing in `σ` when `β > 0`, `λ < 1`. -/
theorem kR_strictAnti_sigma {β l : ℝ} (h0 : 0 < β) (hl1 : l < 1) :
    StrictAnti (fun σ => kR β σ l) := by
  intro x y hxy
  simp only [kR]
  exact mul_lt_mul_of_pos_left (by linarith) (mul_pos h0 (by linarith))

/-- Nosal and Rocheteau (2011), p. 42: the borrowing limit `β(1 − λ)(1 − σ)u(q)` is higher "the
higher is his consumption the next DM": strictly increasing in `q ≥ 0` when `λ, σ < 1`,
`β > 0`. -/
theorem limit_strictMonoOn_q (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (hσ1 : σ < 1)
    (hl1 : l < 1) : StrictMonoOn (fun q => kR β σ l * P.u q) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hk : 0 < kR β σ l := (kR_pos_iff h0 hσ1.le hl1.le).mpr ⟨hl1, hσ1⟩
  exact mul_lt_mul_of_pos_left (P.u_strictMonoOn hx hy hxy) hk

/-- Nosal and Rocheteau (2011), p. 42: `A^R` grows with `β` (`σ, λ ≤ 1`). -/
theorem AR_mono_beta (P : DMPrefs) {β₁ β₂ σ l : ℝ} (hβ : β₁ ≤ β₂) (hσ1 : σ ≤ 1) (hl1 : l ≤ 1) :
    AR P β₁ σ l ⊆ AR P β₂ σ l :=
  allocSet_mono P (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ (by linarith))
    (by linarith))

/-- Nosal and Rocheteau (2011), p. 42: `A^R` shrinks as `λ` rises (`β ≥ 0`, `σ ≤ 1`). -/
theorem AR_anti_l (P : DMPrefs) {β σ l₁ l₂ : ℝ} (h0 : 0 ≤ β) (hσ1 : σ ≤ 1) (hl : l₁ ≤ l₂) :
    AR P β σ l₂ ⊆ AR P β σ l₁ :=
  allocSet_mono P (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) h0)
    (by linarith))

/-- Nosal and Rocheteau (2011), pp. 42–43: `A^R` shrinks as `σ` rises (`β ≥ 0`, `λ ≤ 1`). -/
theorem AR_anti_sigma (P : DMPrefs) {β σ₁ σ₂ l : ℝ} (h0 : 0 ≤ β) (hl1 : l ≤ 1)
    (hσ : σ₁ ≤ σ₂) : AR P β σ₂ l ⊆ AR P β σ₁ l :=
  allocSet_mono P (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h0 (by linarith)))

/-- Nosal and Rocheteau (2011), p. 42 (corrected) and p. 44: if `λ = 1` or `σ = 1` then
`A^R = {(0, 0)}`. -/
theorem AR_eq_singleton (P : DMPrefs) {β σ l : ℝ} (h : l = 1 ∨ σ = 1) :
    AR P β σ l = {((0 : ℝ), (0 : ℝ))} := by
  refine allocSet_eq_singleton P (le_of_eq ?_)
  unfold kR
  rcases h with h | h <;> simp [h]

/-- Nosal and Rocheteau (2011), p. 42: autarky `(0, 0)` is always in `A^R`. -/
theorem zero_mem_AR (P : DMPrefs) (β σ l : ℝ) : ((0 : ℝ), (0 : ℝ)) ∈ AR P β σ l :=
  zero_mem_allocSet P _

/-- Nosal and Rocheteau (2011), p. 42, printed error: "`A^R` will be empty if … `λ = 1`, and/or
… `σ = 1`" is false: `A^R` is never empty (it is `{(0, 0)}` in those cases). -/
theorem printed_AR_empty_false (P : DMPrefs) (β σ l : ℝ) : AR P β σ l ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp ⟨_, zero_mem_AR P β σ l⟩

/-- Nosal and Rocheteau (2011), p. 42: "the existence of credit relationships relies on the
threat of termination": `A^R` is strictly larger than autarky iff `λ < 1` and `σ < 1`
(`β > 0`, `σ, λ ≤ 1`). -/
theorem singleton_ssubset_AR_iff (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (hσ1 : σ ≤ 1)
    (hl1 : l ≤ 1) : {((0 : ℝ), (0 : ℝ))} ⊂ AR P β σ l ↔ l < 1 ∧ σ < 1 := by
  rw [AR, singleton_ssubset_allocSet_iff, kR_pos_iff h0 hσ1 hl1]

/-- Nosal and Rocheteau (2011), eq. (2.47), p. 42: `q*` is implementable, `(q*, y) ∈ A^R` for
some `y`, iff `c(q*) ≤ β(1 − λ)(1 − σ)u(q*)`. -/
theorem eq_2_47 (P : DMPrefs) (β σ l : ℝ) :
    (∃ y, (P.qstar, y) ∈ AR P β σ l) ↔ P.c P.qstar ≤ kR β σ l * P.u P.qstar :=
  exists_qstar_mem_iff P _

/-- Nosal and Rocheteau (2011), p. 43: (2.47) holds iff the curve `β(1 − λ)(1 − σ)u(q)` meets
`c(q)` at some `q̂ ≥ q*` (`β ∈ (0, 1)`, `λ, σ ∈ [0, 1)`); `q̂` is the core root
`NosalRocheteau.Environment.Prefs.DMPrefs.qhat`. -/
theorem eq_2_47_iff_le_qhat (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) (hl0 : 0 ≤ l) (hl1 : l < 1) :
    P.c P.qstar ≤ kR β σ l * P.u P.qstar ↔ P.qstar ≤ P.qhat (kR β σ l) := by
  have hk := (kR_pos_iff h0 hσ1.le hl1.le).mpr ⟨hl1, hσ1⟩
  have hk1 := kR_lt_one h1 hσ0 hσ1.le hl0 hl1.le
  exact (P.qstar_le_qhat_iff (P.exists_root_of_le_one hk hk1.le)).symm

/-- Nosal and Rocheteau (2011), p. 43: "agents are able to trade `q*` … if `λ` is low, if `σ` is
low, and if agents are patient": if (2.47) holds at `(β, σ, λ)` it holds at every `(β', σ', λ')`
with `β' ≥ β`, `σ' ≤ σ`, `λ' ≤ λ` (`β ≥ 0`, `σ, λ ≤ 1`). -/
theorem eq_2_47_mono (P : DMPrefs) {β β' σ σ' l l' : ℝ} (h0 : 0 ≤ β) (hσ1 : σ ≤ 1)
    (hl1 : l ≤ 1) (hβ : β ≤ β') (hσ : σ' ≤ σ) (hl : l' ≤ l)
    (h : P.c P.qstar ≤ kR β σ l * P.u P.qstar) :
    P.c P.qstar ≤ kR β' σ' l' * P.u P.qstar := by
  have hk : kR β σ l ≤ kR β' σ' l' := by
    unfold kR
    have a1 : β * (1 - l) ≤ β' * (1 - l') :=
      mul_le_mul hβ (by linarith) (by linarith) (h0.trans hβ)
    exact mul_le_mul a1 (by linarith) (by linarith)
      (mul_nonneg (h0.trans hβ) (by linarith))
  exact h.trans (mul_le_mul_of_nonneg_right hk (P.u_nonneg P.qstar_pos.le))

end NosalRocheteau.PureCredit.Reputation
