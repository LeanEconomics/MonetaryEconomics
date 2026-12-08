/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRSettlement.Frictions

/-!
# Settlement and default risk

Nosal and Rocheteau (2011), Chapter 9 "Money, Negotiable Debt, and Settlement", Section 9.4
"Settlement and Default Risk", eqs. (9.21)–(9.30), pp. 242–246, and the second part of the
appendix, pp. 249–250.

A debtor repays with probability `ϱ ∈ (0, 1]`. The actuarial price of a resold IOU is the
conditional probability of repayment given no early arrival, `ρ* = ϱ(1 − α)/(1 − ϱα)` (9.24)
(`rhoStar_eq_cond`, by Bayes' rule on three outcomes). The expected value `ϖ` of a dollar of debt
is the expectation of Table 9.2 (`varpi925_eq_expectation`), and (9.25) ⇔ (9.26)
(`varpi925_eq_926`). The resale price (9.29) is (9.30) (`eq_929_iff_930`).

The invariance theorem: `(b, ρ, ϖ, …)` solves the default system (`DefaultEqm`) iff
`(ϱb, ρ/ρ*, ϖ/ϱ, …)` solves the no-default system of §9.3 (`invariance_iff`), a bijection of
solution sets (`invariance_bijOn`); hence `(φ₁, φ₂, q^m, q^b, Δ)` do not depend on `ϱ`
(`allocation_indep`). There is no liquidity shortage iff `α ≥ δ`, for every `ϱ`
(`noShortage_iff`, `default_rho_eq_rhoStar_iff`).

Printed error (p. 250): the re-expressed (9.28) reads "`Δ = 0` if `φ₂ > ρ̃φ₁`; `Δ ∈ [0, 2M]` if
`φ₂ = ρ̃φ₁`"; it must be `φ₂ > φ₁/ρ̃` and `φ₂ = φ₁/ρ̃`, since `(ρ*/ρ)φ₁ = φ₁/ρ̃`. As printed, the
claimed identity with (9.19) fails (`printed928_ne_corrected`), and the printed system excludes a
genuine equilibrium (`printed_appendix_excludes_eqm`). The book's list of equilibrium conditions
(p. 245) omits the definition of `ϖ`, (9.25)–(9.26); `DefaultEqm` includes it, as the appendix does.
-/

namespace NosalRocheteau.Settlement.Default

open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.Settlement.Frictionless NosalRocheteau.Settlement.Frictions

/-! ### The actuarial price (9.24) -/

/-- Nosal and Rocheteau (2011), eq. (9.24), p. 243: the actuarial price `ρ* = ϱ(1 − α)/(1 − ϱα)`. -/
noncomputable def rhoStar (ϱ α : ℝ) : ℝ := ϱ * (1 - α) / (1 - ϱ * α)

/-- Nosal and Rocheteau (2011), p. 243: the three outcomes of an IOU: not repaid (`0`, probability
`1 − ϱ`), repaid early (`1`, `ϱα`), repaid late (`2`, `ϱ(1 − α)`). -/
def outcomeProb (ϱ α : ℝ) : Fin 3 → ℝ := ![1 - ϱ, ϱ * α, ϱ * (1 - α)]

/-- Nosal and Rocheteau (2011), p. 243: the outcome probabilities sum to one. -/
theorem outcomeProb_sum (ϱ α : ℝ) : ∑ i, outcomeProb ϱ α i = 1 := by
  simp only [Fin.sum_univ_three, outcomeProb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Nosal and Rocheteau (2011), p. 243: `Pr[no early arrival] = 1 − ϱ + ϱ(1 − α) = 1 − ϱα`. -/
theorem prob_noEarly (ϱ α : ℝ) :
    ∑ i ∈ ({0, 2} : Finset (Fin 3)), outcomeProb ϱ α i = 1 - ϱ * α := by
  rw [Finset.sum_pair (by decide)]
  simp only [outcomeProb, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Nosal and Rocheteau (2011), eq. (9.24), p. 243 (Bayes' rule): `ρ*` is
`Pr[no default | no early arrival] = Pr[no default ∩ no early arrival]/Pr[no early arrival]`. -/
theorem rhoStar_eq_cond (ϱ α : ℝ) :
    rhoStar ϱ α = (∑ i ∈ ({2} : Finset (Fin 3)), outcomeProb ϱ α i) /
      ∑ i ∈ ({0, 2} : Finset (Fin 3)), outcomeProb ϱ α i := by
  rw [prob_noEarly, Finset.sum_singleton, rhoStar]
  simp only [outcomeProb, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- Nosal and Rocheteau (2011), p. 243: `1 − ϱα > 0` for `ϱ ≤ 1`, `α < 1`, `0 ≤ α`. -/
theorem one_sub_mul_pos {ϱ α : ℝ} (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) : 0 < 1 - ϱ * α := by
  nlinarith [mul_le_mul_of_nonneg_right hϱ1 hα0]

/-- Nosal and Rocheteau (2011), eq. (9.24): `ρ* > 0`. -/
theorem rhoStar_pos {ϱ α : ℝ} (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    0 < rhoStar ϱ α :=
  div_pos (mul_pos hϱ0 (sub_pos.2 hα1)) (one_sub_mul_pos hϱ1 hα0 hα1)

/-- Nosal and Rocheteau (2011), eq. (9.24): `ρ* ≤ 1`, with `ρ* = 1` when `ϱ = 1`. -/
theorem rhoStar_le_one {ϱ α : ℝ} (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    rhoStar ϱ α ≤ 1 := by
  rw [rhoStar, div_le_one (one_sub_mul_pos hϱ1 hα0 hα1)]
  linarith

/-- Nosal and Rocheteau (2011), eq. (9.24): without default risk, `ρ* = 1`. -/
theorem rhoStar_one {α : ℝ} (hα1 : α < 1) : rhoStar 1 α = 1 := by
  simp only [rhoStar, one_mul]
  exact div_self (sub_pos.2 hα1).ne'

/-- Nosal and Rocheteau (2011), eq. (9.24), pp. 243–245: `(1 − ϱα)ρ* = ϱ(1 − α)`, the
substitution behind (9.26) and (9.30). -/
theorem one_sub_mul_rhoStar {ϱ α : ℝ} (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (1 - ϱ * α) * rhoStar ϱ α = ϱ * (1 - α) := by
  rw [rhoStar, mul_div_cancel₀ _ (one_sub_mul_pos hϱ1 hα0 hα1).ne']

/-! ### The value of debt (9.25)–(9.26) and Table 9.2 -/

/-- Nosal and Rocheteau (2011), eq. (9.25), p. 243:
`ϖ = ϱα(δ + (1 − δ)ρ*/ρ) + ϱ(1 − α)(1 − δ) + δ(1 − ϱα)ρ`. -/
noncomputable def varpi925 (ϱ α δ ρ ρs : ℝ) : ℝ :=
  ϱ * α * (δ + (1 - δ) * ρs / ρ) + ϱ * (1 - α) * (1 - δ) + δ * (1 - ϱ * α) * ρ

/-- Nosal and Rocheteau (2011), Table 9.2, p. 244: the value of a one-dollar IOU when the
creditor leaves early (`true`) or late and the debtor never arrives (`0`), arrives early (`1`)
or late (`2`). -/
noncomputable def table92 (ρ ρs : ℝ) (leaveEarly : Bool) : Fin 3 → ℝ :=
  if leaveEarly then ![ρ, 1, ρ] else ![0, ρs / ρ, 1]

/-- Nosal and Rocheteau (2011), eq. (9.25) and Table 9.2, pp. 243–244: `ϖ` is the expectation of
Table 9.2. -/
theorem varpi925_eq_expectation (ϱ α δ ρ ρs : ℝ) :
    ∑ l : Bool, ∑ i : Fin 3, (if l then δ else 1 - δ) * outcomeProb ϱ α i * table92 ρ ρs l i =
      varpi925 ϱ α δ ρ ρs := by
  simp only [Fintype.sum_bool, Fin.sum_univ_three, ↓reduceIte, Bool.false_eq_true, table92,
    outcomeProb, varpi925, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Nosal and Rocheteau (2011), eq. (9.26), p. 243: the bracket of (9.26). -/
noncomputable def bracket926 (α δ ρ ρs : ℝ) : ℝ :=
  δ * α + (1 - δ) * α * (ρs / ρ) + (1 - δ) * (1 - α) + δ * (1 - α) * (ρ / ρs)

/-- Nosal and Rocheteau (2011), eqs. (9.25)–(9.26), p. 243: "or, equivalently from (9.24)",
`ϖ = ϱ[δα + (1 − δ)αρ*/ρ + (1 − δ)(1 − α) + δ(1 − α)ρ/ρ*]`. -/
theorem varpi925_eq_926 {ϱ α δ ρ : ℝ} (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hρ : ρ ≠ 0) : varpi925 ϱ α δ ρ (rhoStar ϱ α) = ϱ * bracket926 α δ ρ (rhoStar ϱ α) := by
  have hs := (rhoStar_pos hϱ0 hϱ1 hα0 hα1).ne'
  have key : δ * (1 - ϱ * α) * ρ = ϱ * (δ * (1 - α) * (ρ / rhoStar ϱ α)) := by
    rw [show ϱ * (δ * (1 - α) * (ρ / rhoStar ϱ α)) = δ * ρ * (ϱ * (1 - α)) / rhoStar ϱ α by ring,
      ← one_sub_mul_rhoStar hϱ1 hα0 hα1]
    field_simp
  rw [varpi925, bracket926, key]
  ring

/-- Nosal and Rocheteau (2011), eq. (9.26) and appendix p. 250: the bracket of (9.26) is the
no-default value (9.15) at the price `ρ̃ = ρ/ρ*`. -/
theorem bracket926_eq_varpi (α δ : ℝ) {ρ ρs : ℝ} (hρ : ρ ≠ 0) (hρs : ρs ≠ 0) :
    bracket926 α δ ρ ρs = varpi α δ (ρ / ρs) := by
  rw [bracket926, varpi]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 242: "In the absence of any settlement frictions, it will be
the case that `ϖ = ϱ`": at the actuarial price `ρ = ρ*`, (9.25) gives `ϖ = ϱ`. -/
theorem varpi925_at_rhoStar {ϱ α δ : ℝ} (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α)
    (hα1 : α < 1) : varpi925 ϱ α δ (rhoStar ϱ α) (rhoStar ϱ α) = ϱ := by
  rw [varpi925_eq_926 hϱ0 hϱ1 hα0 hα1 (rhoStar_pos hϱ0 hϱ1 hα0 hα1).ne',
    bracket926_eq_varpi α δ (rhoStar_pos hϱ0 hϱ1 hα0 hα1).ne'
      (rhoStar_pos hϱ0 hϱ1 hα0 hα1).ne', div_self (rhoStar_pos hϱ0 hϱ1 hα0 hα1).ne',
    varpi_one, mul_one]

/-- Nosal and Rocheteau (2011), p. 242: with `ϖ = ϱ`, (9.23) is identical to (9.10). -/
theorem eq_923_no_friction {ϱ φ1 φ2 : ℝ} (hϱ : ϱ ≠ 0) : ϱ * φ2 / (ϱ * φ1) = φ2 / φ1 :=
  mul_div_mul_left φ2 φ1 hϱ

/-- Nosal and Rocheteau (2011), eqs. (9.21)–(9.23), p. 242: the late buyer's problem
`max u(q^b) − ϱφ₂ b` subject to `−c(q^b) + ϖφ₁ b = 0` is solved at `q^b > 0` iff
`u'(q^b)/c'(q^b) = ϱφ₂/(ϖφ₁)`. -/
theorem eq_923_of_problem {P : DMPrefs} (hS : P.Smooth) {ϱ φ1 φ2 ϖ qb : ℝ} (hϱ : 0 < ϱ)
    (hφ1 : 0 < φ1) (hφ2 : 0 < φ2) (hϖ : 0 < ϖ) (hqb : 0 < qb) :
    IsMaxOn (fun x => P.u x - ϱ * φ2 * (P.c x / (ϖ * φ1))) (Set.Ici 0) qb ↔
      mrs P qb = ϱ * φ2 / (ϖ * φ1) :=
  late_isMaxOn_iff hS (mul_pos hϱ hφ2) (mul_pos hϖ hφ1) hqb

/-! ### The resale price (9.29)–(9.30) -/

/-- Nosal and Rocheteau (2011), eq. (9.29), p. 245: `ρ = ρ*` if
`(1 − δ)αϱb/2 + Δ/2 ≥ δ(1 − ϱα)bρ*/2`, and `ρ = ((1 − δ)αϱb + Δ)/(δ(1 − ϱα)b)` otherwise. -/
noncomputable def rho929 (ϱ α δ b Δ : ℝ) : ℝ :=
  if δ * (1 - ϱ * α) * b * rhoStar ϱ α / 2 ≤ (1 - δ) * α * (ϱ * b) / 2 + Δ / 2 then rhoStar ϱ α
  else ((1 - δ) * α * (ϱ * b) + Δ) / (δ * (1 - ϱ * α) * b)

/-- Nosal and Rocheteau (2011), eqs. (9.29)–(9.30), p. 245: "Substituting `1 − ϱα` by its
expression given by (9.24) into (9.29)": `ρ` solves (9.29) iff `ρ/ρ*` is given by (9.30), which is
(9.20) with `b` replaced by `ϱb`. -/
theorem eq_929_iff_930 {ϱ α δ b Δ ρ : ℝ} (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ρ = rho929 ϱ α δ b Δ ↔ ρ / rhoStar ϱ α = rho920 α δ (ϱ * b) Δ := by
  have hs := rhoStar_pos hϱ0 hϱ1 hα0 hα1
  have e := one_sub_mul_rhoStar hϱ1 hα0 hα1
  have hD : δ * (1 - ϱ * α) * b * rhoStar ϱ α = δ * (1 - α) * (ϱ * b) := by
    rw [show δ * (1 - ϱ * α) * b * rhoStar ϱ α = δ * b * ((1 - ϱ * α) * rhoStar ϱ α) by ring, e]
    ring
  unfold rho929 rho920
  rw [hD]
  split_ifs with h
  · rw [div_eq_one_iff_eq hs.ne']
  · rw [← hD, ← div_div ((1 - δ) * α * (ϱ * b) + Δ) (δ * (1 - ϱ * α) * b) (rhoStar ϱ α),
      div_left_inj' hs.ne']

/-! ### The equilibrium and the invariance theorem -/

variable (R c : ℝ → ℝ) (α δ ϱ M φ1 φ2 ρ qm qb b Δ ϖ : ℝ)

/-- Nosal and Rocheteau (2011), p. 245: an equilibrium with default risk is a list
`(φ₁, φ₂, ρ, q^m, q^b, b, Δ)` satisfying (9.2)–(9.4) (as (9.5), (9.7)), (9.22), (9.23), (9.27),
(9.28), (9.30), with `ϖ` given by (9.26). -/
structure DefaultEqm : Prop where
  phi1_pos : 0 < φ1
  phi2_pos : 0 < φ2
  rho_pos : 0 < ρ
  qm_pos : 0 < qm
  qb_pos : 0 < qb
  eq_95 : R qm = φ1 / φ2
  eq_97 : c qm = 2 * M * φ2
  eq_922 : -c qb + ϖ * φ1 * b = 0
  eq_923 : R qb = ϱ * φ2 / (ϖ * φ1)
  eq_926 : ϖ = ϱ * bracket926 α δ ρ (rhoStar ϱ α)
  eq_927 : Δ / 2 + ϱ * b / 2 = M
  eq_928 : (rhoStar ϱ α / ρ * φ1 < φ2 ∧ Δ = 0) ∨
    (φ2 = rhoStar ϱ α / ρ * φ1 ∧ 0 ≤ Δ ∧ Δ ≤ 2 * M)
  eq_930 : ρ / rhoStar ϱ α = rho920 α δ (ϱ * b) Δ

variable {R c α δ ϱ M φ1 φ2 ρ qm qb b Δ ϖ}

/-- Nosal and Rocheteau (2011), appendix pp. 249–250 (with the corrected (9.28)): `(b, ρ, ϖ, …)`
is an equilibrium with default risk iff `(ϱb, ρ/ρ*, ϖ/ϱ, …)` is an equilibrium of the no-default
economy of §9.3. -/
theorem invariance_iff (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hc : ∀ q, 0 < q → 0 < c q) :
    DefaultEqm R c α δ ϱ M φ1 φ2 ρ qm qb b Δ ϖ ↔
      FrictionsEqm R c α δ M φ1 φ2 (ρ / rhoStar ϱ α) qm qb (ϱ * b) Δ (ϖ / ϱ) := by
  have hs := rhoStar_pos hϱ0 hϱ1 hα0.le hα1
  constructor
  · intro h
    have h1 := h.phi1_pos
    have hρt : 0 < ρ / rhoStar ϱ α := div_pos h.rho_pos hs
    have hϖt : ϖ / ϱ = varpi α δ (ρ / rhoStar ϱ α) := by
      rw [h.eq_926, mul_div_cancel_left₀ _ hϱ0.ne', bracket926_eq_varpi α δ h.rho_pos.ne' hs.ne']
    have hϖ : 0 < ϖ := by
      have := varpi_pos hα0 hα1 hδ0 hδ1 hρt
      rw [← hϖt] at this
      exact (div_pos_iff_of_pos_right hϱ0).mp this
    have h27 := h.eq_927
    refine ⟨h1, h.phi2_pos, hρt, h.qm_pos, h.qb_pos, h.eq_95, h.eq_97, hϖt, ?_, ?_, by linarith,
      ?_, h.eq_930⟩
    · rw [h.eq_923]
      field_simp
    · have h22 := h.eq_922
      field_simp
      linarith
    · have e : φ1 / (ρ / rhoStar ϱ α) = rhoStar ϱ α / ρ * φ1 := by
        field_simp
      rw [e]
      rcases h.eq_928 with ⟨h3, h4⟩ | ⟨h3, h4, _⟩
      · exact Or.inl ⟨h3, h4⟩
      · exact Or.inr ⟨h3, h4⟩
  · intro h
    have h1 := h.phi1_pos
    have hρ : 0 < ρ := by
      have := h.rho_pos
      rwa [div_pos_iff_of_pos_right hs] at this
    have hϖt := h.varpi_pos hα0 hα1 hδ0 hδ1
    have hϖ : 0 < ϖ := (div_pos_iff_of_pos_right hϱ0).mp hϖt
    have hb := h.b_pos hα0 hα1 hδ0 hδ1 hc
    have h18 := h.eq_918
    refine ⟨h1, h.phi2_pos, hρ, h.qm_pos, h.qb_pos, h.eq_95, h.eq_97, ?_, ?_, ?_, by linarith,
      ?_, h.eq_920⟩
    · have h17 := h.eq_917
      rw [eq_div_iff (mul_pos hϖt h1).ne'] at h17
      field_simp at h17
      linarith
    · rw [h.eq_916]
      field_simp
    · have h15 := h.eq_915
      rw [← bracket926_eq_varpi α δ hρ.ne' hs.ne'] at h15
      rw [← h15]
      field_simp
    · have e : φ1 / (ρ / rhoStar ϱ α) = rhoStar ϱ α / ρ * φ1 := by
        field_simp
      have h19 := h.eq_919
      rw [e] at h19
      rcases h19 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨h3, h4⟩
      · exact Or.inr ⟨h3, h4, by nlinarith [mul_pos hϱ0 hb]⟩

/-- Nosal and Rocheteau (2011), appendix pp. 249–250: the change of variables
`(b, ρ, ϖ) ↦ (ϱb, ρ/ρ*, ϖ/ϱ)` is a bijection from the default equilibria onto the no-default
equilibria with the same `(φ₁, φ₂, q^m, q^b, Δ)`. -/
theorem invariance_bijOn (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hc : ∀ q, 0 < q → 0 < c q) :
    Set.BijOn (fun x : ℝ × ℝ × ℝ => (ϱ * x.1, x.2.1 / rhoStar ϱ α, x.2.2 / ϱ))
      {x | DefaultEqm R c α δ ϱ M φ1 φ2 x.2.1 qm qb x.1 Δ x.2.2}
      {y | FrictionsEqm R c α δ M φ1 φ2 y.2.1 qm qb y.1 Δ y.2.2} := by
  have hs := (rhoStar_pos hϱ0 hϱ1 hα0.le hα1).ne'
  refine ⟨fun x hx => (invariance_iff hϱ0 hϱ1 hα0 hα1 hδ0 hδ1 hc).mp hx, ?_, ?_⟩
  · rintro ⟨x1, x2, x3⟩ _ ⟨y1, y2, y3⟩ _ hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨e1, e2, e3⟩ := hxy
    refine Prod.ext (mul_left_cancel₀ hϱ0.ne' e1) (Prod.ext ?_ ?_)
    · exact (div_left_inj' hs).mp e2
    · exact (div_left_inj' hϱ0.ne').mp e3
  · rintro ⟨y1, y2, y3⟩ hy
    refine ⟨(y1 / ϱ, y2 * rhoStar ϱ α, y3 * ϱ), ?_, ?_⟩
    · change DefaultEqm R c α δ ϱ M φ1 φ2 (y2 * rhoStar ϱ α) qm qb (y1 / ϱ) Δ (y3 * ϱ)
      rw [invariance_iff hϱ0 hϱ1 hα0 hα1 hδ0 hδ1 hc]
      have e1 : ϱ * (y1 / ϱ) = y1 := by field_simp
      have e2 : y2 * rhoStar ϱ α / rhoStar ϱ α = y2 := by field_simp
      have e3 : y3 * ϱ / ϱ = y3 := by field_simp
      rw [e1, e2, e3]
      exact hy
    · simp only [Prod.mk.injEq]
      refine ⟨by field_simp, by field_simp, by field_simp⟩

/-- Nosal and Rocheteau (2011), p. 245: "Hence `(φ₁, φ₂, q^m, q^b, Δ)` coincide with their values
in the no-default economy": they are supported by a default equilibrium iff by a no-default one. -/
theorem allocation_indep (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hc : ∀ q, 0 < q → 0 < c q) :
    (∃ b ρ ϖ, DefaultEqm R c α δ ϱ M φ1 φ2 ρ qm qb b Δ ϖ) ↔
      ∃ b ρ ϖ, FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ := by
  constructor
  · rintro ⟨b, ρ, ϖ, h⟩
    exact ⟨_, _, _, (invariance_iff hϱ0 hϱ1 hα0 hα1 hδ0 hδ1 hc).mp h⟩
  · rintro ⟨b, ρ, ϖ, h⟩
    obtain ⟨x, hx, _⟩ := (invariance_bijOn (R := R) (M := M) (φ1 := φ1) (φ2 := φ2) (qm := qm)
      (qb := qb) (Δ := Δ) hϱ0 hϱ1 hα0 hα1 hδ0 hδ1 hc).surjOn (show (b, ρ, ϖ) ∈ _ from h)
    exact ⟨x.1, x.2.1, x.2.2, hx⟩

/-- Nosal and Rocheteau (2011), p. 245: "The value of money and the quantities traded in the DM
are not affected by the probability of default": the supported `(φ₁, φ₂, q^m, q^b, Δ)` are the
same for any two repayment probabilities `ϱ, ϱ'`. -/
theorem allocation_indep_of_two {ϱ' : ℝ} (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hϱ0' : 0 < ϱ')
    (hϱ1' : ϱ' ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hc : ∀ q, 0 < q → 0 < c q) :
    (∃ b ρ ϖ, DefaultEqm R c α δ ϱ M φ1 φ2 ρ qm qb b Δ ϖ) ↔
      ∃ b ρ ϖ, DefaultEqm R c α δ ϱ' M φ1 φ2 ρ qm qb b Δ ϖ := by
  rw [allocation_indep hϱ0 hϱ1 hα0 hα1 hδ0 hδ1 hc, allocation_indep hϱ0' hϱ1' hα0 hα1 hδ0 hδ1 hc]

/-! ### Liquidity shortage -/

/-- Nosal and Rocheteau (2011), p. 245: "the condition `ϱα(1 − δ) ≥ δ(1 − αϱ)ρ*` is equivalent to
`α ≥ δ`", for every `ϱ ∈ (0, 1]`. -/
theorem noShortage_iff {ϱ α δ : ℝ} (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    δ * (1 - α * ϱ) * rhoStar ϱ α ≤ ϱ * α * (1 - δ) ↔ δ ≤ α := by
  have e := one_sub_mul_rhoStar hϱ1 hα0 hα1
  rw [mul_comm α ϱ, mul_assoc, e]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Nosal and Rocheteau (2011), p. 245: the demand for liquidity
`δρ*(1 − αϱ)b/2 = δϱ(1 − α)b/2`. -/
theorem liquidity_demand_eq {ϱ α δ b : ℝ} (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    δ * rhoStar ϱ α * (1 - α * ϱ) * b / 2 = δ * ϱ * (1 - α) * b / 2 := by
  have e := one_sub_mul_rhoStar hϱ1 hα0 hα1
  rw [mul_comm α ϱ, show δ * rhoStar ϱ α * (1 - ϱ * α) * b / 2 =
    δ * ((1 - ϱ * α) * rhoStar ϱ α) * b / 2 by ring, e]
  ring

/-- Nosal and Rocheteau (2011), p. 245: with default risk, the resale price is actuarial
(`ρ = ρ*`, no liquidity shortage) iff `α ≥ δ`, whatever `ϱ`. -/
theorem default_rho_eq_rhoStar_iff {P : DMPrefs} (hS : P.Smooth)
    (h : DefaultEqm (mrs P) P.c α δ ϱ M φ1 φ2 ρ qm qb b Δ ϖ) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ρ = rhoStar ϱ α ↔ δ ≤ α := by
  have hs := rhoStar_pos hϱ0 hϱ1 hα0.le hα1
  have h' := (invariance_iff hϱ0 hϱ1 hα0 hα1 hδ0 hδ1 (fun _ hq => P.c_pos hq)).mp h
  rw [← rho_eq_one_iff hS h' hα0 hα1 hδ0 hδ1, div_eq_one_iff_eq hs.ne']

/-- Nosal and Rocheteau (2011), pp. 245–246: with default risk and `α < δ`, `q^b < q* < q^m`:
"the presence of an idiosyncratic default risk does not make it more likely that the settlement
frictions will generate a shortage of liquidity", nor less. -/
theorem default_qb_lt_qstar_lt_qm {P : DMPrefs} (hS : P.Smooth)
    (h : DefaultEqm (mrs P) P.c α δ ϱ M φ1 φ2 ρ qm qb b Δ ϖ) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hαδ : α < δ) :
    qb < P.qstar ∧ P.qstar < qm := by
  have h' := (invariance_iff hϱ0 hϱ1 hα0 hα1 hδ0 hδ1 (fun _ hq => P.c_pos hq)).mp h
  exact qb_lt_qstar_lt_qm hS h' hα0 hα1 hδ0 hδ1
    (rho_lt_one_of_alpha_lt_delta hS h' hα0 hα1 hδ0 hδ1 hαδ)

/-- Nosal and Rocheteau (2011), pp. 242 and 246: with default risk, `α ≥ δ` and (H), the
equilibrium allocation is efficient; the default risk is priced into the debt: `b = 2M/ϱ`,
`ρ = ρ*`, `ϖ = ϱ`. -/
theorem default_eqm_iff_of_le {P : DMPrefs} (hS : P.Smooth)
    (hU : FrictionlessUnique (mrs P) P.c M) (hM : 0 < M) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδα : δ ≤ α) :
    DefaultEqm (mrs P) P.c α δ ϱ M φ1 φ2 ρ qm qb b Δ ϖ ↔
      φ1 = P.c P.qstar / (2 * M) ∧ φ2 = P.c P.qstar / (2 * M) ∧ ρ = rhoStar ϱ α ∧
        qm = P.qstar ∧ qb = P.qstar ∧ b = 2 * M / ϱ ∧ Δ = 0 ∧ ϖ = ϱ := by
  have hs := rhoStar_pos hϱ0 hϱ1 hα0.le hα1
  rw [invariance_iff hϱ0 hϱ1 hα0 hα1 hδ0 hδ1 (fun _ hq => P.c_pos hq),
    frictionsEqm_iff_of_le hS hU hM hα0 hα1 hδ0 hδ1 hδα, div_eq_one_iff_eq hs.ne',
    div_eq_one_iff_eq hϱ0.ne', eq_div_iff hϱ0.ne', mul_comm ϱ b]

/-! ### The printed error on p. 250 -/

/-- Nosal and Rocheteau (2011), appendix p. 250: the re-expressed (9.28) AS PRINTED,
"`Δ = 0` if `φ₂ > ρ̃φ₁`; `Δ ∈ [0, 2M]` if `φ₂ = ρ̃φ₁`". -/
def printed928 (ρt φ1 φ2 Δ M : ℝ) : Prop :=
  (ρt * φ1 < φ2 ∧ Δ = 0) ∨ (φ2 = ρt * φ1 ∧ 0 ≤ Δ ∧ Δ ≤ 2 * M)

/-- Nosal and Rocheteau (2011), appendix p. 250 (corrected): `Δ = 0` if `φ₂ > φ₁/ρ̃`,
`Δ ∈ [0, 2M]` if `φ₂ = φ₁/ρ̃`, which is (9.28) since `(ρ*/ρ)φ₁ = φ₁/ρ̃`. -/
def corrected928 (ρt φ1 φ2 Δ M : ℝ) : Prop :=
  (φ1 / ρt < φ2 ∧ Δ = 0) ∨ (φ2 = φ1 / ρt ∧ 0 ≤ Δ ∧ Δ ≤ 2 * M)

/-- Nosal and Rocheteau (2011), appendix p. 250: the corrected re-expression is (9.28):
with `ρ̃ = ρ/ρ*`, `corrected928` is exactly the condition of (9.28). -/
theorem corrected928_iff {ρ ρs φ1 φ2 Δ M : ℝ} (hρ : ρ ≠ 0) (hρs : ρs ≠ 0) :
    corrected928 (ρ / ρs) φ1 φ2 Δ M ↔
      (ρs / ρ * φ1 < φ2 ∧ Δ = 0) ∨ (φ2 = ρs / ρ * φ1 ∧ 0 ≤ Δ ∧ Δ ≤ 2 * M) := by
  have e : φ1 / (ρ / ρs) = ρs / ρ * φ1 := by field_simp
  rw [corrected928, e]

/-- Nosal and Rocheteau (2011), appendix p. 250, counterexample to the printed re-expression of
(9.28): at `ρ̃ = 1/2`, `φ₁ = 1`, `φ₂ = 2`, `Δ = 1`, `M = 1` the true condition holds and the
printed one fails. -/
theorem printed928_ne_corrected :
    corrected928 (1 / 2) 1 2 1 1 ∧ ¬ printed928 (1 / 2) 1 2 1 1 := by
  refine ⟨Or.inr ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rintro (⟨_, h⟩ | ⟨h, _⟩) <;> norm_num at h

/-- Nosal and Rocheteau (2011), appendix p. 250: the printed system excludes genuine equilibria.
For `u = 2√q`, `c = q`, `α = 1/4`, `δ = 1/2`, `M = 1/2`, `ϱ = 1` there is an equilibrium with
default risk (Section 9.4) whose `(ρ̃, φ₁, φ₂, Δ)` violate the printed condition. -/
theorem printed_appendix_excludes_eqm :
    ∃ φ1 φ2 ρ qm qb b Δ ϖ : ℝ,
      DefaultEqm (mrs sqrtLinear) sqrtLinear.c (1 / 4) (1 / 2) 1 (1 / 2) φ1 φ2 ρ qm qb b Δ ϖ ∧
        ¬ printed928 (ρ / rhoStar 1 (1 / 4)) φ1 φ2 Δ (1 / 2) := by
  have hα0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hα1 : (1 : ℝ) / 4 < 1 := by norm_num
  have hδ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hδ1 : (1 : ℝ) / 2 < 1 := by norm_num
  obtain ⟨ρ0, hρ0, -, hE, -⟩ := sqrtLinear_existsUnique_of_lt (M := 1 / 2) (by norm_num) hα0 hα1
    hδ0 hδ1 (by norm_num)
  have hs : rhoStar 1 (1 / 4) = 1 := rhoStar_one hα1
  have hc : ∀ q, 0 < q → 0 < sqrtLinear.c q := fun _ hq => hq
  refine ⟨1 / (2 * (1 / 2) * ρ0), 1 / (2 * (1 / 2) * ρ0 ^ 2), ρ0, 1 / ρ0 ^ 2,
    wpoly (1 / 4) (1 / 2) ρ0 ^ 2, 2 * (1 / 2) * wpoly (1 / 4) (1 / 2) ρ0 * ρ0 ^ 2,
    2 * (1 / 2) * (1 - wpoly (1 / 4) (1 / 2) ρ0 * ρ0 ^ 2), wpoly (1 / 4) (1 / 2) ρ0 / ρ0, ?_, ?_⟩
  · rw [invariance_iff one_pos le_rfl hα0 hα1 hδ0 hδ1 hc, hs, div_one, one_mul, div_one]
    exact hE
  · rw [hs, div_one]
    have hΔ := delta_pos_of_rho_lt_one sqrtLinear_frictionlessUnique hE hα0 hα1 hδ0 hδ1 hρ0.2
    have hφ := phi2_eq_of_rho_lt_one sqrtLinear_frictionlessUnique hE hα0 hα1 hδ0 hδ1 hρ0.2
    have h1 := hE.phi1_pos
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · rw [hφ, div_eq_iff hρ0.1.ne'] at h
      have : ρ0 * ρ0 = 1 := by nlinarith
      nlinarith [hρ0.1, hρ0.2]

end NosalRocheteau.Settlement.Default
