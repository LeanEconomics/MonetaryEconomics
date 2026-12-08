/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRSettlement.Frictionless
import Mathlib.Algebra.BigOperators.Fin

/-!
# Settlement frictions and liquidity

Nosal and Rocheteau (2011), Chapter 9 "Money, Negotiable Debt, and Settlement", Section 9.3
"Settlement and Liquidity", eqs. (9.13)–(9.20), pp. 236–241.

A share `α` of debtors arrives early at the settlement place and a share `δ` of creditors leaves
early; IOUs are resold at the price `ρ`. The expected dollar value of a one-dollar IOU is `ϖ`
(9.15) (`varpi`), the expectation of Table 9.1 (`varpi_eq_expectation`). The late buyer's problem
(9.13)–(9.14) reuses `Frictionless.late_isMaxOn_iff` with creditor valuation `ϖφ₁` (9.16)
(`eq_916_of_problem`). The
CM2 clearing (9.18)–(9.19) follows from the money-holding sellers' choice (`eq_919_of_choice`),
and (9.20) is the clearing of the resale market (`eq_920_iff_clearing`); `ρ ≤ 1`.

The equilibrium is `FrictionsEqm`. Results:
* `ρ = 1` makes the equilibrium a frictionless one with `ϖ = 1`, `Δ = 0`
  (`frictionless_of_rho_eq_one`, `delta_eq_zero_of_rho_eq_one`), which needs `α ≥ δ`
  (`delta_le_alpha_of_rho_eq_one`); conversely `α ≥ δ` forces `ρ = 1` in every equilibrium
  (`rho_eq_one_of_delta_le_alpha`), and the efficient list is then an equilibrium
  (`efficient_isFrictionsEqm`), the only one under (H) (`frictionsEqm_iff_of_le`).
* If `ρ < 1` then `q^b < q* < q^m` — this needs NO uniqueness hypothesis
  (`qb_lt_qstar_lt_qm`); under the uniqueness hypothesis (H) also `Δ > 0` and `φ₂ = φ₁/ρ`
  (`delta_pos_of_rho_lt_one`, `phi2_eq_of_rho_lt_one`). Without (H) the claim `Δ > 0` is false:
  `delta_pos_needs_uniqueness` is an equilibrium with `ρ = 1/3` and `Δ = 0` for `u'(q) = q^(−2)`.
* New (not in the book): for `u = 2√q`, `c = q` and `α < δ` there is exactly one equilibrium; its
  `ρ ∈ (0, 1)` is the unique root of the polynomial `G` (`sqrtLinear_existsUnique_of_lt`).
  For `α ≥ δ` the unique equilibrium is the efficient one (`sqrtLinear_eqm_iff_of_le`).

Correction to the chapter survey (not a book error): `ϖ = 1` iff `ρ = 1` OR
`ρ = (1−δ)α/(δ(1−α))` (`varpi_eq_one_iff`); the book itself uses the second root on p. 241.
-/

namespace NosalRocheteau.Settlement.Frictions

open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.Settlement.Frictionless

/-! ### The value of an IOU, eq. (9.15) and Table 9.1 -/

/-- Nosal and Rocheteau (2011), eq. (9.15), p. 238: the expected dollar value of a one-dollar
IOU, `ϖ = δ[α + (1 − α)ρ] + (1 − δ)[α/ρ + (1 − α)]`. -/
noncomputable def varpi (α δ ρ : ℝ) : ℝ := δ * (α + (1 - α) * ρ) + (1 - δ) * (α / ρ + (1 - α))

/-- Nosal and Rocheteau (2011), Table 9.1, p. 239: the dollar value of a one-dollar IOU when the
creditor leaves early (`true`) or late and the debtor arrives early (`true`) or late. -/
noncomputable def table91 (ρ : ℝ) (leaveEarly arriveEarly : Bool) : ℝ :=
  if leaveEarly then (if arriveEarly then 1 else ρ) else (if arriveEarly then 1 / ρ else 1)

/-- Nosal and Rocheteau (2011), Table 9.1, p. 239: the probabilities of the four outcomes
(independent departures with probability `δ` and arrivals with probability `α`). -/
def prob91 (α δ : ℝ) (leaveEarly arriveEarly : Bool) : ℝ :=
  (if leaveEarly then δ else 1 - δ) * (if arriveEarly then α else 1 - α)

/-- Nosal and Rocheteau (2011), Table 9.1, p. 239: the outcome probabilities sum to one. -/
theorem prob91_sum (α δ : ℝ) : ∑ l : Bool, ∑ a : Bool, prob91 α δ l a = 1 := by
  simp only [prob91, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Nosal and Rocheteau (2011), eq. (9.15) and Table 9.1, pp. 238–239: `ϖ` is the expectation of
the values of Table 9.1. -/
theorem varpi_eq_expectation (α δ ρ : ℝ) :
    ∑ l : Bool, ∑ a : Bool, prob91 α δ l a * table91 ρ l a = varpi α δ ρ := by
  simp only [prob91, table91, varpi, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Nosal and Rocheteau (2011), p. 240: at `ρ = 1`, `ϖ = 1`. -/
theorem varpi_one (α δ : ℝ) : varpi α δ 1 = 1 := by
  simp only [varpi, div_one]
  ring

/-- Nosal and Rocheteau (2011), eq. (9.15): `ρϖ` as a polynomial in `ρ`. -/
theorem mul_varpi (α δ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ρ * varpi α δ ρ = δ * α * ρ + δ * (1 - α) * ρ ^ 2 + (1 - δ) * α + (1 - δ) * (1 - α) * ρ := by
  simp only [varpi]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), eq. (9.15): `ϖ > 0` for `ρ > 0` and `α, δ ∈ (0, 1)`. -/
theorem varpi_pos {α δ ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hρ : 0 < ρ) : 0 < varpi α δ ρ := by
  have h1 : 0 < α / ρ := div_pos hα0 hρ
  unfold varpi
  nlinarith [mul_pos (sub_pos.2 hδ1) (sub_pos.2 hα1), mul_pos hδ0 hα0,
    mul_pos (sub_pos.2 hδ1) h1, mul_pos (mul_pos hδ0 (sub_pos.2 hα1)) hρ]

/-- Nosal and Rocheteau (2011), p. 241: `ρϖ − 1 = (ρ − 1)(δ(1 − α)ρ + 1 − (1 − δ)α)`. -/
theorem mul_varpi_sub_one (α δ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ρ * varpi α δ ρ - 1 = (ρ - 1) * (δ * (1 - α) * ρ + 1 - (1 - δ) * α) := by
  rw [mul_varpi α δ hρ]
  ring

/-- Nosal and Rocheteau (2011), p. 241: "From (9.15), `ϖ < 1/ρ`" when `ρ ∈ (0, 1)`. -/
theorem varpi_lt_inv {α δ ρ : ℝ} (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) : varpi α δ ρ < 1 / ρ := by
  rw [lt_div_iff₀ hρ0, mul_comm]
  have h := mul_varpi_sub_one α δ hρ0.ne'
  have hpos : 0 < δ * (1 - α) * ρ + 1 - (1 - δ) * α := by
    nlinarith [mul_pos (mul_pos hδ0 (sub_pos.2 hα1)) hρ0, mul_lt_mul_of_pos_left hα1
      (sub_pos.2 hδ1)]
  nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 hρ1) hpos]

/-- Nosal and Rocheteau (2011), p. 241: the price of resold IOUs when sellers with money
provide no liquidity, `ρ = (1 − δ)α / (δ(1 − α))`. -/
noncomputable def rhoAut (α δ : ℝ) : ℝ := (1 - δ) * α / (δ * (1 - α))

/-- Nosal and Rocheteau (2011), p. 240–241 (correcting the survey's "`ϖ = 1` iff `ρ = 1`"):
`ϖ = 1` iff `ρ = 1` or `ρ = (1 − δ)α/(δ(1 − α))`; the book uses the second root on p. 241. -/
theorem varpi_eq_one_iff {α δ ρ : ℝ} (hα1 : α < 1) (hδ0 : 0 < δ) (hρ : 0 < ρ) :
    varpi α δ ρ = 1 ↔ ρ = 1 ∨ ρ = rhoAut α δ := by
  have hD : 0 < δ * (1 - α) := mul_pos hδ0 (sub_pos.2 hα1)
  have hne : (1 : ℝ) - α ≠ 0 := (sub_pos.2 hα1).ne'
  have key : ρ * varpi α δ ρ - ρ = δ * (1 - α) * (ρ - 1) * (ρ - rhoAut α δ) := by
    rw [mul_varpi α δ hρ.ne', rhoAut]
    field_simp
    ring
  constructor
  · intro h
    rw [h, mul_one, sub_self] at key
    rcases mul_eq_zero.mp key.symm with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hD.ne'
      · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · intro h
    have : ρ * varpi α δ ρ - ρ = 0 := by
      rcases h with h | h <;> rw [key, h] <;> ring
    have h2 : ρ * (varpi α δ ρ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hρ.ne'
    · linarith

/-- Nosal and Rocheteau (2011), p. 241: with `Δ = 0` and `ρ < 1`, "from (9.15), `ϖ = 1`":
`varpi α δ (rhoAut α δ) = 1`. -/
theorem varpi_rhoAut {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    varpi α δ (rhoAut α δ) = 1 := by
  have hpos : 0 < rhoAut α δ :=
    div_pos (mul_pos (sub_pos.2 hδ1) hα0) (mul_pos hδ0 (sub_pos.2 hα1))
  exact (varpi_eq_one_iff hα1 hδ0 hpos).mpr (Or.inr rfl)

/-! ### The late buyer, eqs. (9.13)–(9.17) -/

/-- Nosal and Rocheteau (2011), eqs. (9.13)–(9.16), pp. 238–239: the late buyer's problem
`max u(q^b) − φ₂ b` subject to `−c(q^b) + ϖφ₁ b = 0` is solved at `q^b > 0` iff
`u'(q^b)/c'(q^b) = φ₂/(ϖφ₁)`. -/
theorem eq_916_of_problem {P : DMPrefs} (hS : P.Smooth) {φ1 φ2 ϖ qb : ℝ} (hφ1 : 0 < φ1)
    (hφ2 : 0 < φ2) (hϖ : 0 < ϖ) (hqb : 0 < qb) :
    IsMaxOn (fun x => P.u x - φ2 * (P.c x / (ϖ * φ1))) (Set.Ici 0) qb ↔
      mrs P qb = φ2 / (ϖ * φ1) :=
  late_isMaxOn_iff hS hφ2 (mul_pos hϖ hφ1) hqb

/-- Nosal and Rocheteau (2011), eqs. (9.14), (9.17), pp. 238–239: the participation constraint
`−c(q^b) + ϖφ₁ b = 0` gives the debt `b = c(q^b)/(ϖφ₁)`. -/
theorem eq_917_iff {c : ℝ → ℝ} {φ1 ϖ qb b : ℝ} (hφ1 : 0 < φ1) (hϖ : 0 < ϖ) :
    -c qb + ϖ * φ1 * b = 0 ↔ b = c qb / (ϖ * φ1) :=
  late_constraint_iff (mul_pos hϖ hφ1).ne'

/-! ### The resale market, eq. (9.20), and CM2, eqs. (9.18)–(9.19) -/

/-- Nosal and Rocheteau (2011), p. 239–240: "`ρ > 1` implies that anyone who purchases the IOU
will get a strictly negative net payoff": a dollar buys `1/ρ` dollars of face value. -/
theorem resale_payoff_neg {ρ : ℝ} (hρ : 1 < ρ) : 1 / ρ - 1 < 0 := by
  have : 1 / ρ < 1 := by rw [div_lt_one (by linarith)]; exact hρ
  linarith

/-- Nosal and Rocheteau (2011), eq. (9.20), p. 240: the market-clearing price of second-hand debt,
`ρ = 1` if `(1 − δ)αb/2 + Δ/2 ≥ δ(1 − α)b/2`, and `ρ = ((1 − δ)αb + Δ)/(δ(1 − α)b)` otherwise. -/
noncomputable def rho920 (α δ b Δ : ℝ) : ℝ :=
  if δ * (1 - α) * b / 2 ≤ (1 - δ) * α * b / 2 + Δ / 2 then 1
  else ((1 - δ) * α * b + Δ) / (δ * (1 - α) * b)

/-- Nosal and Rocheteau (2011), p. 240: "Therefore `ρ ≤ 1`": the price (9.20) is at most one. -/
theorem rho920_le_one {α δ b Δ : ℝ} (hα1 : α < 1) (hδ0 : 0 < δ) (hb : 0 < b) :
    rho920 α δ b Δ ≤ 1 := by
  unfold rho920
  split_ifs with h
  · exact le_rfl
  · rw [div_le_one (by positivity)]
    linarith

/-- Nosal and Rocheteau (2011), eq. (9.20), p. 240: `ρ < 1` iff there is a shortage of funds,
`(1 − δ)αb + Δ < δ(1 − α)b`. -/
theorem rho920_lt_one_iff {α δ b Δ : ℝ} (hα1 : α < 1) (hδ0 : 0 < δ) (hb : 0 < b) :
    rho920 α δ b Δ < 1 ↔ (1 - δ) * α * b + Δ < δ * (1 - α) * b := by
  have hD : 0 < δ * (1 - α) * b := mul_pos (mul_pos hδ0 (sub_pos.2 hα1)) hb
  unfold rho920
  split_ifs with h
  · constructor
    · intro h1
      exact absurd h1 (lt_irrefl 1)
    · intro h1
      linarith
  · rw [div_lt_one hD]

/-- Nosal and Rocheteau (2011), eq. (9.20), p. 240: the price is positive when `α > 0`, `δ < 1`,
`Δ ≥ 0` and `b > 0`. -/
theorem rho920_pos {α δ b Δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hb : 0 < b) (hΔ : 0 ≤ Δ) : 0 < rho920 α δ b Δ := by
  unfold rho920
  split_ifs
  · exact one_pos
  · have : 0 < (1 - δ) * α * b := mul_pos (mul_pos (sub_pos.2 hδ1) hα0) hb
    exact div_pos (by linarith) (mul_pos (mul_pos hδ0 (sub_pos.2 hα1)) hb)

/-- Nosal and Rocheteau (2011), eq. (9.20), p. 240: (9.20) is the clearing of the resale market:
the price is at most one, the funds `(1 − δ)αb + Δ` cover the purchases `ρ δ(1 − α)b`, with
equality when `ρ < 1` (when `ρ = 1` the buyers of IOUs are indifferent). -/
theorem eq_920_iff_clearing {α δ b Δ ρ : ℝ} (hα1 : α < 1) (hδ0 : 0 < δ) (hb : 0 < b) :
    ρ = rho920 α δ b Δ ↔
      ρ ≤ 1 ∧ ρ * (δ * (1 - α) * b) ≤ (1 - δ) * α * b + Δ ∧
        (ρ < 1 → ρ * (δ * (1 - α) * b) = (1 - δ) * α * b + Δ) := by
  have hD : 0 < δ * (1 - α) * b := mul_pos (mul_pos hδ0 (sub_pos.2 hα1)) hb
  have hne : (1 : ℝ) - α ≠ 0 := (sub_pos.2 hα1).ne'
  constructor
  · rintro rfl
    refine ⟨rho920_le_one hα1 hδ0 hb, ?_, ?_⟩
    · unfold rho920
      split_ifs with h
      · linarith
      · rw [div_mul_cancel₀ _ hD.ne']
    · intro hlt
      have hs := (rho920_lt_one_iff hα1 hδ0 hb).mp hlt
      unfold rho920
      have hn : ¬ δ * (1 - α) * b / 2 ≤ (1 - δ) * α * b / 2 + Δ / 2 := by
        intro h
        linarith
      simp only [hn, ↓reduceIte]
      rw [div_mul_cancel₀ _ hD.ne']
  · rintro ⟨h1, h2, h3⟩
    unfold rho920
    rcases h1.lt_or_eq with hlt | heq
    · have he := h3 hlt
      have hn : ¬ δ * (1 - α) * b / 2 ≤ (1 - δ) * α * b / 2 + Δ / 2 := by
        intro h
        nlinarith
      simp only [hn, ↓reduceIte]
      rw [← he]
      field_simp
    · have hy : δ * (1 - α) * b / 2 ≤ (1 - δ) * α * b / 2 + Δ / 2 := by
        rw [heq, one_mul] at h2
        linarith
      simp only [hy, ↓reduceIte]
      exact heq

/-- Nosal and Rocheteau (2011), eqs. (9.18)–(9.19), p. 239: a seller holding `2M` spends `s` in
CM2 (value `φ₂` per dollar) and keeps `Δ = 2M − s` to buy IOUs (value `φ₁/ρ` per dollar). If the
choice is optimal and CM2 clears (9.18) with `b > 0`, then `φ₂ ≥ φ₁/ρ` and (9.19) holds. -/
theorem eq_919_of_choice {φ1 φ2 ρ M b s Δ : ℝ} (hM : 0 < M) (hs : s ∈ Set.Icc 0 (2 * M))
    (hmax : IsMaxOn (fun x => φ2 * x + φ1 / ρ * (2 * M - x)) (Set.Icc 0 (2 * M)) s)
    (hΔ : Δ = 2 * M - s) (hclear : b / 2 + Δ / 2 = M) (hb : 0 < b) :
    (φ1 / ρ < φ2 ∧ Δ = 0) ∨ (φ2 = φ1 / ρ ∧ 0 ≤ Δ) := by
  rcases (seller_choice_iff (by linarith) hs).mp hmax with ⟨h, h'⟩ | ⟨_, h'⟩ | h
  · exact Or.inl ⟨h, by linarith⟩
  · linarith
  · exact Or.inr ⟨h, by linarith [hs.2]⟩

/-! ### The equilibrium -/

variable (R c : ℝ → ℝ) (α δ M φ1 φ2 ρ qm qb b Δ ϖ : ℝ)

/-- Nosal and Rocheteau (2011), p. 240: a steady-state equilibrium with settlement frictions is a
list `(φ₁, φ₂, ρ, q^m, q^b, b, Δ)` satisfying (9.5)–(9.7) and (9.16)–(9.20), with `ϖ` given by
(9.15); `R` stands for `u'/c'`. -/
structure FrictionsEqm : Prop where
  phi1_pos : 0 < φ1
  phi2_pos : 0 < φ2
  rho_pos : 0 < ρ
  qm_pos : 0 < qm
  qb_pos : 0 < qb
  eq_95 : R qm = φ1 / φ2
  eq_97 : c qm = 2 * M * φ2
  eq_915 : ϖ = varpi α δ ρ
  eq_916 : R qb = φ2 / (ϖ * φ1)
  eq_917 : b = c qb / (ϖ * φ1)
  eq_918 : b / 2 + Δ / 2 = M
  eq_919 : (φ1 / ρ < φ2 ∧ Δ = 0) ∨ (φ2 = φ1 / ρ ∧ 0 ≤ Δ)
  eq_920 : ρ = rho920 α δ b Δ

variable {R c α δ M φ1 φ2 ρ qm qb b Δ ϖ}

/-- Nosal and Rocheteau (2011), p. 240: the equilibrium conditions only involve `R` and `c` at
positive quantities. -/
theorem frictionsEqm_congr {R' c' : ℝ → ℝ} (hR : ∀ q, 0 < q → R q = R' q)
    (hc : ∀ q, 0 < q → c q = c' q) :
    FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ ↔ FrictionsEqm R' c' α δ M φ1 φ2 ρ qm qb b Δ ϖ := by
  constructor
  · intro h
    exact ⟨h.phi1_pos, h.phi2_pos, h.rho_pos, h.qm_pos, h.qb_pos,
      by rw [← hR _ h.qm_pos, h.eq_95], by rw [← hc _ h.qm_pos, h.eq_97], h.eq_915,
      by rw [← hR _ h.qb_pos, h.eq_916], by rw [← hc _ h.qb_pos, h.eq_917], h.eq_918, h.eq_919,
      h.eq_920⟩
  · intro h
    exact ⟨h.phi1_pos, h.phi2_pos, h.rho_pos, h.qm_pos, h.qb_pos,
      by rw [hR _ h.qm_pos, h.eq_95], by rw [hc _ h.qm_pos, h.eq_97], h.eq_915,
      by rw [hR _ h.qb_pos, h.eq_916], by rw [hc _ h.qb_pos, h.eq_917], h.eq_918, h.eq_919,
      h.eq_920⟩

/-- Nosal and Rocheteau (2011), eq. (9.19), p. 239: in equilibrium `Δ ≥ 0`. -/
theorem FrictionsEqm.delta_nonneg (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ) : 0 ≤ Δ := by
  rcases h.eq_919 with ⟨_, h0⟩ | ⟨_, h0⟩
  · exact h0.ge
  · exact h0

/-- Nosal and Rocheteau (2011), p. 237: "`φ₂ ≥ φ₁/ρ` is required for equilibrium in the CM2". -/
theorem FrictionsEqm.phi1_div_le (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ) :
    φ1 / ρ ≤ φ2 := by
  rcases h.eq_919 with ⟨h0, _⟩ | ⟨h0, _⟩
  · exact h0.le
  · exact h0.ge

/-- Nosal and Rocheteau (2011), eq. (9.15): in equilibrium `ϖ > 0`. -/
theorem FrictionsEqm.varpi_pos (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α)
    (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < ϖ := by
  rw [h.eq_915]
  exact Frictions.varpi_pos hα0 hα1 hδ0 hδ1 h.rho_pos

/-- Nosal and Rocheteau (2011), eq. (9.17): in equilibrium `b > 0` when `c > 0` on `(0, ∞)`. -/
theorem FrictionsEqm.b_pos (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α)
    (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc : ∀ q, 0 < q → 0 < c q) : 0 < b := by
  rw [h.eq_917]
  exact div_pos (hc _ h.qb_pos) (mul_pos (h.varpi_pos hα0 hα1 hδ0 hδ1) h.phi1_pos)

/-- Nosal and Rocheteau (2011), p. 240: "Therefore `ρ ≤ 1`." -/
theorem FrictionsEqm.rho_le_one (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hb : 0 < b) : ρ ≤ 1 := by
  rw [h.eq_920]
  exact rho920_le_one hα1 hδ0 hb

/-- Nosal and Rocheteau (2011), eq. (9.16), p. 239: "The quantities traded in the DM in exchange
for IOUs are efficient if `φ₂ = ϖφ₁`" (and only then). -/
theorem qb_eq_qstar_iff_frictions {P : DMPrefs} (hS : P.Smooth)
    (h : FrictionsEqm (mrs P) P.c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hϖ : 0 < ϖ) :
    qb = P.qstar ↔ φ2 = ϖ * φ1 := by
  rw [← mrs_eq_one_iff hS h.qb_pos, h.eq_916, div_eq_one_iff_eq (mul_pos hϖ h.phi1_pos).ne']

/-! ### `ρ = 1`: no liquidity shortage -/

/-- Nosal and Rocheteau (2011), p. 240: "If `ρ = 1` ... `ϖ = 1`. As a result the equilibrium
conditions are identical to those of the economy without any frictions". -/
theorem frictionless_of_rho_eq_one (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ)
    (hρ : ρ = 1) : ϖ = 1 ∧ FrictionlessEqm R c M qm qb φ1 φ2 b := by
  have hϖ : ϖ = 1 := by rw [h.eq_915, hρ, varpi_one]
  refine ⟨hϖ, h.phi1_pos, h.phi2_pos, h.qm_pos, h.qb_pos, h.eq_95, h.eq_97, ?_, ?_, ?_⟩
  · rw [h.eq_916, hϖ, one_mul]
  · rw [h.eq_917, hϖ, one_mul]
  · have h18 := h.eq_918
    rcases h.eq_919 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hρ, div_one] at h1
      exact Or.inl ⟨h1, by linarith⟩
    · rw [hρ, div_one] at h1
      exact Or.inr ⟨h1, by linarith⟩

/-- Nosal and Rocheteau (2011), p. 240: if `ρ = 1` then `Δ = 0` and `b = 2M`. -/
theorem delta_eq_zero_of_rho_eq_one {P : DMPrefs} (hS : P.Smooth)
    (h : FrictionsEqm (mrs P) P.c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hρ : ρ = 1) :
    Δ = 0 ∧ b = 2 * M := by
  obtain ⟨_, hF⟩ := frictionless_of_rho_eq_one h hρ
  have h18 := h.eq_918
  rcases h.eq_919 with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact ⟨h2, by linarith⟩
  · rw [hρ, div_one] at h1
    obtain ⟨-, -, -, -, hb⟩ := eqm_of_phi_eq hS hF h1.symm
    exact ⟨by linarith, hb⟩

/-- Nosal and Rocheteau (2011), p. 240: "from (9.20), `ρ = 1` requires that
`(1 − δ)α/δ(1 − α) ≥ 1` or, equivalently, `α ≥ δ`". -/
theorem delta_le_alpha_of_rho_eq_one {P : DMPrefs} (hS : P.Smooth)
    (h : FrictionsEqm (mrs P) P.c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hρ : ρ = 1) (hα0 : 0 < α)
    (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) : δ ≤ α := by
  obtain ⟨hΔ, -⟩ := delta_eq_zero_of_rho_eq_one hS h hρ
  have hb := h.b_pos hα0 hα1 hδ0 hδ1 (fun _ hq => P.c_pos hq)
  have h20 := h.eq_920
  rw [hρ] at h20
  have hnot : ¬ rho920 α δ b Δ < 1 := by rw [← h20]; exact lt_irrefl 1
  rw [rho920_lt_one_iff hα1 hδ0 hb, hΔ, add_zero, not_lt] at hnot
  nlinarith

/-- Nosal and Rocheteau (2011), p. 240: if `α < δ` then every equilibrium has `ρ < 1`. -/
theorem rho_lt_one_of_alpha_lt_delta {P : DMPrefs} (hS : P.Smooth)
    (h : FrictionsEqm (mrs P) P.c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hαδ : α < δ) : ρ < 1 := by
  rcases (h.rho_le_one hα1 hδ0 (h.b_pos hα0 hα1 hδ0 hδ1 (fun _ hq => P.c_pos hq))).lt_or_eq
    with h1 | h1
  · exact h1
  · exact absurd (delta_le_alpha_of_rho_eq_one hS h h1 hα0 hα1 hδ0 hδ1) (not_le.mpr hαδ)

/-- Nosal and Rocheteau (2011), p. 240 ("there is no liquidity shortage if ... `α` is larger
than ... `δ`"): if `α ≥ δ`, every equilibrium has `ρ = 1` (no equilibrium with `ρ < 1`). -/
theorem rho_eq_one_of_delta_le_alpha (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc : ∀ q, 0 < q → 0 < c q)
    (hδα : δ ≤ α) : ρ = 1 := by
  have hb := h.b_pos hα0 hα1 hδ0 hδ1 hc
  rcases (h.rho_le_one hα1 hδ0 hb).lt_or_eq with h1 | h1
  · rw [h.eq_920, rho920_lt_one_iff hα1 hδ0 hb] at h1
    have hΔ := h.delta_nonneg
    nlinarith
  · exact h1

/-- Nosal and Rocheteau (2011), p. 240: `ρ = 1` iff `α ≥ δ`. -/
theorem rho_eq_one_iff {P : DMPrefs} (hS : P.Smooth)
    (h : FrictionsEqm (mrs P) P.c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : ρ = 1 ↔ δ ≤ α :=
  ⟨fun hρ => delta_le_alpha_of_rho_eq_one hS h hρ hα0 hα1 hδ0 hδ1,
    rho_eq_one_of_delta_le_alpha h hα0 hα1 hδ0 hδ1 (fun _ hq => P.c_pos hq)⟩

/-- Nosal and Rocheteau (2011), p. 240: if `α ≥ δ`, the efficient list with `ρ = 1`, `Δ = 0`,
`ϖ = 1`, `q^m = q^b = q*`, `φ₁ = φ₂ = c(q*)/2M`, `b = 2M` is an equilibrium. -/
theorem efficient_isFrictionsEqm {P : DMPrefs} (hS : P.Smooth) (hM : 0 < M) (hδα : δ ≤ α) :
    FrictionsEqm (mrs P) P.c α δ M (P.c P.qstar / (2 * M)) (P.c P.qstar / (2 * M)) 1 P.qstar
      P.qstar (2 * M) 0 1 := by
  have hE := efficient_isEqm hS hM
  refine ⟨hE.phi1_pos, hE.phi2_pos, one_pos, hE.qm_pos, hE.qb_pos, hE.eq_95, hE.eq_97,
    (varpi_one α δ).symm, by rw [one_mul]; exact hE.eq_910, by rw [one_mul]; exact hE.eq_911,
    by ring, Or.inr ⟨by rw [div_one], le_rfl⟩, ?_⟩
  unfold rho920
  have : δ * (1 - α) * (2 * M) / 2 ≤ (1 - δ) * α * (2 * M) / 2 + 0 / 2 := by nlinarith
  simp only [this, ↓reduceIte]

/-- Nosal and Rocheteau (2011), p. 240: under (H) and `α ≥ δ`, the equilibria are exactly the
efficient list with `ρ = 1`. -/
theorem frictionsEqm_iff_of_le {P : DMPrefs} (hS : P.Smooth)
    (hU : FrictionlessUnique (mrs P) P.c M) (hM : 0 < M) (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδα : δ ≤ α) :
    FrictionsEqm (mrs P) P.c α δ M φ1 φ2 ρ qm qb b Δ ϖ ↔
      φ1 = P.c P.qstar / (2 * M) ∧ φ2 = P.c P.qstar / (2 * M) ∧ ρ = 1 ∧ qm = P.qstar ∧
        qb = P.qstar ∧ b = 2 * M ∧ Δ = 0 ∧ ϖ = 1 := by
  constructor
  · intro h
    have hρ := rho_eq_one_of_delta_le_alpha h hα0 hα1 hδ0 hδ1 (fun _ hq => P.c_pos hq) hδα
    obtain ⟨hϖ, hF⟩ := frictionless_of_rho_eq_one h hρ
    obtain ⟨h1, h2, h3, h4, h5⟩ := eqm_unique_of hS hU hF
    obtain ⟨hΔ, -⟩ := delta_eq_zero_of_rho_eq_one hS h hρ
    exact ⟨h3, h4, hρ, h1, h2, h5, hΔ, hϖ⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact efficient_isFrictionsEqm hS hM hδα

/-! ### `ρ < 1`: liquidity shortage -/

/-- Nosal and Rocheteau (2011), p. 241: with `ρ < 1`, `u'(q^m)/c'(q^m) < 1 < u'(q^b)/c'(q^b)`.
This holds in every equilibrium, without the uniqueness hypothesis (H). -/
theorem R_qm_lt_one_lt_R_qb (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α)
    (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ : ρ < 1) : R qm < 1 ∧ 1 < R qb := by
  have h1 := h.phi1_pos
  have h2 := h.phi2_pos
  have hρ0 := h.rho_pos
  have hle := h.phi1_div_le
  have hϖ := h.varpi_pos hα0 hα1 hδ0 hδ1
  have hlt : φ1 < φ1 / ρ := by rw [lt_div_iff₀ hρ0]; nlinarith
  have hv : ϖ < 1 / ρ := by rw [h.eq_915]; exact varpi_lt_inv hα1 hδ0 hδ1 hρ0 hρ
  have hv' : ϖ * φ1 < φ1 / ρ := by
    rw [lt_div_iff₀ hρ0]
    rw [lt_div_iff₀ hρ0] at hv
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [h.eq_95, div_lt_one h2]
    linarith
  · rw [h.eq_916, one_lt_div (mul_pos hϖ h1)]
    linarith

/-- Nosal and Rocheteau (2011), p. 241: "The quantities traded in the DM must satisfy
`q^b < q* < q^m`" whenever `ρ < 1` (no uniqueness hypothesis is needed). -/
theorem qb_lt_qstar_lt_qm {P : DMPrefs} (hS : P.Smooth)
    (h : FrictionsEqm (mrs P) P.c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ : ρ < 1) : qb < P.qstar ∧ P.qstar < qm := by
  obtain ⟨h1, h2⟩ := R_qm_lt_one_lt_R_qb h hα0 hα1 hδ0 hδ1 hρ
  exact ⟨(one_lt_mrs_iff hS h.qb_pos).mp h2, (mrs_lt_one_iff hS h.qm_pos).mp h1⟩

/-- Nosal and Rocheteau (2011), p. 241: "if `ρ < 1`, then `Δ > 0`", under the uniqueness
hypothesis (H) of the frictionless equilibrium, which the book's proof invokes. -/
theorem delta_pos_of_rho_lt_one (hU : FrictionlessUnique R c M)
    (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hρ : ρ < 1) : 0 < Δ := by
  rcases h.delta_nonneg.lt_or_eq with hΔ | hΔ
  · exact hΔ
  · exfalso
    have hD : 0 < δ * (1 - α) := mul_pos hδ0 (sub_pos.2 hα1)
    have h20 := h.eq_920
    have hb0 : b ≠ 0 := by
      intro hb
      rw [hb, ← hΔ] at h20
      simp [rho920] at h20
      linarith
    have hshort : ¬ δ * (1 - α) * b / 2 ≤ (1 - δ) * α * b / 2 + Δ / 2 := by
      intro hc
      rw [h20] at hρ
      simp only [rho920, hc, ↓reduceIte] at hρ
      exact lt_irrefl 1 hρ
    simp only [rho920, hshort, ↓reduceIte] at h20
    rw [← hΔ, add_zero] at h20
    have hρa : ρ = rhoAut α δ := by
      rw [h20, rhoAut]
      field_simp
    have hϖ : ϖ = 1 := by rw [h.eq_915, hρa]; exact varpi_rhoAut hα0 hα1 hδ0 hδ1
    have hle := h.phi1_div_le
    have h1 := h.phi1_pos
    have hlt : φ1 < φ2 := by
      have : φ1 < φ1 / ρ := by rw [lt_div_iff₀ h.rho_pos]; nlinarith
      linarith
    have h18 := h.eq_918
    have hF : FrictionlessEqm R c M qm qb φ1 φ2 b :=
      ⟨h.phi1_pos, h.phi2_pos, h.qm_pos, h.qb_pos, h.eq_95, h.eq_97,
        by rw [h.eq_916, hϖ, one_mul], by rw [h.eq_917, hϖ, one_mul],
        Or.inl ⟨hlt, by rw [← hΔ] at h18; linarith⟩⟩
    have := hU _ _ _ _ _ hF
    linarith

/-- Nosal and Rocheteau (2011), p. 241: "When `ρ < 1` and `Δ > 0`, condition (9.19) implies that
`φ₂ = φ₁/ρ`" (under (H)). -/
theorem phi2_eq_of_rho_lt_one (hU : FrictionlessUnique R c M)
    (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hρ : ρ < 1) : φ2 = φ1 / ρ := by
  have hΔ := delta_pos_of_rho_lt_one hU h hα0 hα1 hδ0 hδ1 hρ
  rcases h.eq_919 with ⟨_, h0⟩ | ⟨h0, _⟩
  · linarith
  · exact h0

/-- Nosal and Rocheteau (2011), p. 241: the claim "`ρ < 1` implies `Δ > 0`" needs (H). With
`c(q) = q`, `u'(q) = q^(−2)`, `α = 1/4`, `δ = 1/2`, `M = 1/2`, the list `φ₁ = 1/3`, `φ₂ = 3`,
`ρ = 1/3`, `q^m = 3`, `q^b = 1/3`, `b = 1`, `Δ = 0`, `ϖ = 1` is an equilibrium with `ρ < 1` and
`Δ = 0`. -/
theorem delta_pos_needs_uniqueness :
    FrictionsEqm (fun q => q ^ (-(2 : ℝ))) (fun q => q) (1 / 4) (1 / 2) (1 / 2) (1 / 3) 3 (1 / 3)
      3 (1 / 3) 1 0 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_,
    ?_, by norm_num, by norm_num, Or.inl ⟨by norm_num, rfl⟩, ?_⟩
  · rw [Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  · simp only [varpi]
    norm_num
  · rw [Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  · simp only [rho920]
    norm_num

/-! ### Existence and uniqueness for `u = 2√q`, `c = q` (not in the book) -/

/-- Nosal and Rocheteau (2011), eq. (9.15): `w(ρ) = ρϖ(ρ)`, a polynomial in `ρ`. -/
def wpoly (α δ ρ : ℝ) : ℝ :=
  δ * α * ρ + δ * (1 - α) * ρ ^ 2 + (1 - δ) * α + (1 - δ) * (1 - α) * ρ

/-- Nosal and Rocheteau (2011), §9.3 (new): for `u = 2√q`, `c = q` a liquidity-constrained
equilibrium has `ρ` solving `G(ρ) = w(ρ) ρ² (δ(1 − α)ρ + 1 − (1 − δ)α) − 1 = 0`. -/
def gpoly (α δ ρ : ℝ) : ℝ := wpoly α δ ρ * ρ ^ 2 * (δ * (1 - α) * ρ + 1 - (1 - δ) * α) - 1

/-- Nosal and Rocheteau (2011), eq. (9.15): `ρϖ(ρ) = w(ρ)`. -/
theorem mul_varpi_eq_wpoly (α δ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) : ρ * varpi α δ ρ = wpoly α δ ρ := by
  rw [mul_varpi α δ hρ, wpoly]

/-- Nosal and Rocheteau (2011), p. 241: `w(ρ) − 1 = (ρ − 1)(δ(1 − α)ρ + 1 − (1 − δ)α)`. -/
theorem wpoly_sub_one (α δ ρ : ℝ) :
    wpoly α δ ρ - 1 = (ρ - 1) * (δ * (1 - α) * ρ + 1 - (1 - δ) * α) := by
  unfold wpoly
  ring

/-- Nosal and Rocheteau (2011), §9.3 (new): `G(0) = −1`. -/
theorem gpoly_zero (α δ : ℝ) : gpoly α δ 0 = -1 := by
  simp [gpoly]

/-- Nosal and Rocheteau (2011), §9.3 (new): `G(1) = δ − α`. -/
theorem gpoly_one (α δ : ℝ) : gpoly α δ 1 = δ - α := by
  simp only [gpoly, wpoly]
  ring

/-- Nosal and Rocheteau (2011), §9.3 (new): `G` is strictly increasing on `[0, 1]`. -/
theorem gpoly_strictMonoOn {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    StrictMonoOn (gpoly α δ) (Set.Icc 0 1) := by
  intro x ⟨hx0, _⟩ y ⟨_, _⟩ hxy
  have hd : 0 < δ * (1 - α) := mul_pos hδ0 (sub_pos.2 hα1)
  have hk : 0 < 1 - (1 - δ) * α := by nlinarith [mul_lt_mul_of_pos_left hα1 (sub_pos.2 hδ1)]
  have hw0 : 0 < (1 - δ) * α := mul_pos (sub_pos.2 hδ1) hα0
  have hy0 : 0 < y := lt_of_le_of_lt hx0 hxy
  have hwx : 0 < wpoly α δ x := by
    unfold wpoly
    have := mul_pos (sub_pos.2 hδ1) (sub_pos.2 hα1)
    nlinarith [mul_nonneg (mul_pos hδ0 hα0).le hx0, mul_nonneg hd.le (sq_nonneg x),
      mul_nonneg this.le hx0]
  have hwle : wpoly α δ x ≤ wpoly α δ y := by
    unfold wpoly
    have := mul_pos (sub_pos.2 hδ1) (sub_pos.2 hα1)
    nlinarith [mul_le_mul_of_nonneg_left hxy.le (mul_pos hδ0 hα0).le,
      mul_le_mul_of_nonneg_left hxy.le this.le, mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx0 hxy.le 2) hd.le]
  have hbx : 0 < δ * (1 - α) * x + 1 - (1 - δ) * α := by nlinarith [mul_nonneg hd.le hx0]
  have hble : δ * (1 - α) * x + 1 - (1 - δ) * α ≤ δ * (1 - α) * y + 1 - (1 - δ) * α := by
    nlinarith [mul_le_mul_of_nonneg_left hxy.le hd.le]
  have hsq : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx0 (by norm_num)
  have hA : wpoly α δ x * (δ * (1 - α) * x + 1 - (1 - δ) * α) ≤
      wpoly α δ y * (δ * (1 - α) * y + 1 - (1 - δ) * α) :=
    mul_le_mul hwle hble hbx.le (hwx.le.trans hwle)
  have hApos : 0 < wpoly α δ y * (δ * (1 - α) * y + 1 - (1 - δ) * α) :=
    lt_of_lt_of_le (mul_pos hwx hbx) hA
  unfold gpoly
  nlinarith [mul_le_mul_of_nonneg_left hA (sq_nonneg x), mul_lt_mul_of_pos_left hsq hApos]

/-- Nosal and Rocheteau (2011), §9.3 (new): `G` is continuous. -/
theorem gpoly_continuous (α δ : ℝ) : Continuous (gpoly α δ) := by
  unfold gpoly wpoly
  fun_prop

/-- Nosal and Rocheteau (2011), §9.3 (new): if `α < δ`, `G` has a unique root in `(0, 1)`
(intermediate value theorem and strict monotonicity). -/
theorem existsUnique_gpoly_root {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hαδ : α < δ) : ∃! ρ, ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ gpoly α δ ρ = 0 := by
  have hivt := intermediate_value_Icc (zero_le_one' ℝ) (gpoly_continuous α δ).continuousOn
  rw [gpoly_zero, gpoly_one] at hivt
  have hmem : (0 : ℝ) ∈ Set.Icc (-1) (δ - α) := ⟨by norm_num, by linarith⟩
  obtain ⟨ρ, ⟨h0, h1⟩, hG⟩ := hivt hmem
  have hne0 : ρ ≠ 0 := by
    rintro rfl
    rw [gpoly_zero] at hG
    norm_num at hG
  have hne1 : ρ ≠ 1 := by
    rintro rfl
    rw [gpoly_one] at hG
    linarith
  refine ⟨ρ, ⟨⟨lt_of_le_of_ne h0 (Ne.symm hne0), lt_of_le_of_ne h1 hne1⟩, hG⟩, ?_⟩
  rintro y ⟨⟨hy0, hy1⟩, hGy⟩
  exact (gpoly_strictMonoOn hα0 hα1 hδ0 hδ1).injOn ⟨hy0.le, hy1.le⟩ ⟨h0, h1⟩ (hGy.trans hG.symm)

/-- Nosal and Rocheteau (2011), §9.3 (new): for `u = 2√q`, `c = q`, a root `ρ ∈ (0, 1)` of `G`
gives the equilibrium `φ₁ = 1/(2Mρ)`, `φ₂ = 1/(2Mρ²)`, `q^m = 1/ρ²`, `q^b = w²`, `b = 2Mwρ²`,
`Δ = 2M(1 − wρ²) > 0`, `ϖ = w/ρ`, with `w = w(ρ)`. -/
theorem sqrt_eqm_of_root {α δ ρ : ℝ} (hM : 0 < M) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hG : gpoly α δ ρ = 0) :
    FrictionsEqm (fun q => (Real.sqrt q)⁻¹) (fun q => q) α δ M (1 / (2 * M * ρ))
      (1 / (2 * M * ρ ^ 2)) ρ (1 / ρ ^ 2) (wpoly α δ ρ ^ 2) (2 * M * wpoly α δ ρ * ρ ^ 2)
      (2 * M * (1 - wpoly α δ ρ * ρ ^ 2)) (wpoly α δ ρ / ρ) := by
  obtain ⟨hρ0, hρ1⟩ := hρ
  set w := wpoly α δ ρ with hw
  have hd : 0 < δ * (1 - α) := mul_pos hδ0 (sub_pos.2 hα1)
  have hne : (1 : ℝ) - α ≠ 0 := (sub_pos.2 hα1).ne'
  have hwpos : 0 < w := by
    rw [hw]
    unfold wpoly
    have := mul_pos (sub_pos.2 hδ1) (sub_pos.2 hα1)
    nlinarith [mul_pos (mul_pos hδ0 hα0) hρ0, mul_pos hd (pow_pos hρ0 2), mul_pos this hρ0,
      mul_pos (sub_pos.2 hδ1) hα0]
  have hw1 : w < 1 := by
    have h := wpoly_sub_one α δ ρ
    rw [← hw] at h
    have hk : 0 < δ * (1 - α) * ρ + 1 - (1 - δ) * α := by
      nlinarith [mul_pos hd hρ0, mul_lt_mul_of_pos_left hα1 (sub_pos.2 hδ1)]
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 hρ1) hk]
  have hwr : w * ρ ^ 2 < 1 := by
    have : ρ ^ 2 < 1 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left this hwpos]
  have hM2 : 0 < 2 * M := by linarith
  refine ⟨by positivity, by positivity, hρ0, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [show (1 : ℝ) / ρ ^ 2 = (1 / ρ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    field_simp
  · field_simp
  · rw [varpi, hw, wpoly]
    field_simp
    ring
  · rw [Real.sqrt_sq hwpos.le]
    field_simp
  · field_simp
  · ring
  · refine Or.inr ⟨by field_simp, ?_⟩
    nlinarith
  · have hG' := hG
    unfold gpoly at hG'
    rw [← hw] at hG'
    have key : (1 - δ) * α * (2 * M * w * ρ ^ 2) + 2 * M * (1 - w * ρ ^ 2) =
        ρ * (δ * (1 - α) * (2 * M * w * ρ ^ 2)) := by
      linear_combination (-2 * M) * hG'
    have hDpos : 0 < δ * (1 - α) * (2 * M * w * ρ ^ 2) := by positivity
    have hn : ¬ δ * (1 - α) * (2 * M * w * ρ ^ 2) / 2 ≤
        (1 - δ) * α * (2 * M * w * ρ ^ 2) / 2 + 2 * M * (1 - w * ρ ^ 2) / 2 := by
      intro h
      nlinarith
    simp only [rho920, hn, ↓reduceIte]
    rw [key]
    field_simp

/-- Nosal and Rocheteau (2011), §9.3 (new): in an equilibrium of the `u = 2√q`, `c = q` economy
with `φ₂ = φ₁/ρ`, every variable is the function of `ρ` given in `sqrt_eqm_of_root`. -/
theorem sqrt_values_of_phi2_eq
    (h : FrictionsEqm (fun q => (Real.sqrt q)⁻¹) (fun q => q) α δ M φ1 φ2 ρ qm qb b Δ ϖ)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hφ : φ2 = φ1 / ρ) :
    φ1 = 1 / (2 * M * ρ) ∧ φ2 = 1 / (2 * M * ρ ^ 2) ∧ qm = 1 / ρ ^ 2 ∧
      qb = wpoly α δ ρ ^ 2 ∧ b = 2 * M * wpoly α δ ρ * ρ ^ 2 ∧
        Δ = 2 * M * (1 - wpoly α δ ρ * ρ ^ 2) ∧ ϖ = wpoly α δ ρ / ρ := by
  have h1 := h.phi1_pos
  have h2 := h.phi2_pos
  have hρ0 := h.rho_pos
  have hϖ := h.varpi_pos hα0 hα1 hδ0 hδ1
  have e95 : (Real.sqrt qm)⁻¹ = φ1 / φ2 := h.eq_95
  have e97 : qm = 2 * M * φ2 := h.eq_97
  have e916 : (Real.sqrt qb)⁻¹ = φ2 / (ϖ * φ1) := h.eq_916
  have e917 : b = qb / (ϖ * φ1) := h.eq_917
  have h18 := h.eq_918
  have hϖw : ϖ = wpoly α δ ρ / ρ := by
    rw [h.eq_915, ← mul_varpi_eq_wpoly α δ hρ0.ne']
    field_simp
  have hwpos : 0 < wpoly α δ ρ := by
    rw [← mul_varpi_eq_wpoly α δ hρ0.ne', ← h.eq_915]
    exact mul_pos hρ0 hϖ
  have hM : M ≠ 0 := by
    intro hM
    have hq := h.qm_pos
    rw [e97, hM, mul_zero, zero_mul] at hq
    exact lt_irrefl 0 hq
  have hr : φ1 / φ2 = ρ := by rw [hφ]; field_simp
  have hqm : qm = 1 / ρ ^ 2 := by
    rw [hr] at e95
    have hs : Real.sqrt qm = 1 / ρ := by rw [← e95, one_div, inv_inv]
    rw [← Real.sq_sqrt h.qm_pos.le, hs]
    ring
  have hφ2 : φ2 = 1 / (2 * M * ρ ^ 2) := by
    rw [hqm] at e97
    field_simp
    field_simp at e97
    linarith
  have hφ1 : φ1 = 1 / (2 * M * ρ) := by
    rw [hφ2] at hφ
    have : φ1 = ρ * (1 / (2 * M * ρ ^ 2)) := by
      rw [hφ]
      field_simp
    rw [this]
    field_simp
  have hratio : φ2 / (ϖ * φ1) = 1 / wpoly α δ ρ := by
    rw [hφ2, hφ1, hϖw]
    field_simp
  have hqb : qb = wpoly α δ ρ ^ 2 := by
    rw [hratio] at e916
    have hs : Real.sqrt qb = wpoly α δ ρ := by
      rw [← inv_inv (Real.sqrt qb), e916]
      field_simp
    rw [← Real.sq_sqrt h.qb_pos.le, hs]
  have hb : b = 2 * M * wpoly α δ ρ * ρ ^ 2 := by
    rw [e917, hqb, hϖw, hφ1]
    field_simp
  refine ⟨hφ1, hφ2, hqm, hqb, hb, ?_, hϖw⟩
  rw [hb] at h18
  linarith

/-- Nosal and Rocheteau (2011), §9.3 (new): for `u = 2√q`, `c = q` and `α < δ` there is exactly one
equilibrium: `ρ` is the unique root of `G` in `(0, 1)` and all other variables are as in
`sqrt_eqm_of_root`. -/
theorem sqrtLinear_existsUnique_of_lt (hM : 0 < M) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hαδ : α < δ) :
    ∃ ρ0, ρ0 ∈ Set.Ioo (0 : ℝ) 1 ∧ gpoly α δ ρ0 = 0 ∧
      FrictionsEqm (mrs sqrtLinear) sqrtLinear.c α δ M (1 / (2 * M * ρ0))
        (1 / (2 * M * ρ0 ^ 2)) ρ0 (1 / ρ0 ^ 2) (wpoly α δ ρ0 ^ 2)
        (2 * M * wpoly α δ ρ0 * ρ0 ^ 2) (2 * M * (1 - wpoly α δ ρ0 * ρ0 ^ 2))
        (wpoly α δ ρ0 / ρ0) ∧
      ∀ φ1 φ2 ρ qm qb b Δ ϖ,
        FrictionsEqm (mrs sqrtLinear) sqrtLinear.c α δ M φ1 φ2 ρ qm qb b Δ ϖ →
          ρ = ρ0 ∧ φ1 = 1 / (2 * M * ρ0) ∧ φ2 = 1 / (2 * M * ρ0 ^ 2) ∧ qm = 1 / ρ0 ^ 2 ∧
            qb = wpoly α δ ρ0 ^ 2 ∧ b = 2 * M * wpoly α δ ρ0 * ρ0 ^ 2 ∧
              Δ = 2 * M * (1 - wpoly α δ ρ0 * ρ0 ^ 2) ∧ ϖ = wpoly α δ ρ0 / ρ0 := by
  have hcongr : ∀ {φ1 φ2 ρ qm qb b Δ ϖ : ℝ},
      FrictionsEqm (mrs sqrtLinear) sqrtLinear.c α δ M φ1 φ2 ρ qm qb b Δ ϖ ↔
        FrictionsEqm (fun q => (Real.sqrt q)⁻¹) (fun q => q) α δ M φ1 φ2 ρ qm qb b Δ ϖ :=
    frictionsEqm_congr (fun _ hq => sqrtLinear_mrs hq) (fun _ _ => rfl)
  obtain ⟨ρ0, ⟨hρ0, hG0⟩, huniq⟩ := existsUnique_gpoly_root hα0 hα1 hδ0 hδ1 hαδ
  refine ⟨ρ0, hρ0, hG0, hcongr.mpr (sqrt_eqm_of_root hM hα0 hα1 hδ0 hδ1 hρ0 hG0), ?_⟩
  intro φ1 φ2 ρ qm qb b Δ ϖ h
  have hρ := rho_lt_one_of_alpha_lt_delta sqrtLinear_smooth h hα0 hα1 hδ0 hδ1 hαδ
  have hφ := phi2_eq_of_rho_lt_one sqrtLinear_frictionlessUnique h hα0 hα1 hδ0 hδ1 hρ
  have h' := hcongr.mp h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := sqrt_values_of_phi2_eq h' hα0 hα1 hδ0 hδ1 hφ
  have hρ0' : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨h.rho_pos, hρ⟩
  have hG : gpoly α δ ρ = 0 := by
    have h20 := h'.eq_920
    have hb := h'.b_pos hα0 hα1 hδ0 hδ1 (fun _ hq => hq)
    have hshort := (rho920_lt_one_iff hα1 hδ0 hb).mp (by rw [← h20]; exact hρ)
    have hn : ¬ δ * (1 - α) * b / 2 ≤ (1 - δ) * α * b / 2 + Δ / 2 := by
      intro hc
      linarith
    simp only [rho920, hn, ↓reduceIte] at h20
    have hD : 0 < δ * (1 - α) * b := mul_pos (mul_pos hδ0 (sub_pos.2 hα1)) hb
    rw [eq_div_iff hD.ne', e5, e6] at h20
    unfold gpoly
    have hM2 : (2 * M) ≠ 0 := by positivity
    apply mul_left_cancel₀ hM2
    linear_combination h20
  have hρeq : ρ = ρ0 := huniq ρ ⟨hρ0', hG⟩
  subst hρeq
  exact ⟨rfl, e1, e2, e3, e4, e5, e6, e7⟩

/-- Nosal and Rocheteau (2011), p. 240 and §9.3 (new): for `u = 2√q`, `c = q` and `α ≥ δ` the
unique equilibrium is the efficient one: `φ₁ = φ₂ = 1/2M`, `ρ = 1`, `q^m = q^b = 1`, `b = 2M`,
`Δ = 0`, `ϖ = 1`. -/
theorem sqrtLinear_eqm_iff_of_le (hM : 0 < M) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hδα : δ ≤ α) :
    FrictionsEqm (mrs sqrtLinear) sqrtLinear.c α δ M φ1 φ2 ρ qm qb b Δ ϖ ↔
      φ1 = 1 / (2 * M) ∧ φ2 = 1 / (2 * M) ∧ ρ = 1 ∧ qm = 1 ∧ qb = 1 ∧ b = 2 * M ∧ Δ = 0 ∧
        ϖ = 1 := by
  rw [frictionsEqm_iff_of_le sqrtLinear_smooth sqrtLinear_frictionlessUnique hM hα0 hα1 hδ0
    hδ1 hδα, sqrtLinear_qstar]
  rfl

end NosalRocheteau.Settlement.Frictions
