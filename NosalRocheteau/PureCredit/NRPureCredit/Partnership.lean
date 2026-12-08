/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NREnvironment.Env
import NREnvironment.Prefs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Long-term partnerships: matching dynamics and value functions

Nosal and Rocheteau (2011), Chapter 2, Section 2.4 "Credit with Reputation", pp. 38–41, and the
Chapter 2 appendix, p. 46.

Partnerships are destroyed at the end of a period with probability `λ` (written `l`), and
unmatched agents find a partner with probability `σ`. The measure of partnerships follows
(2.29), `e_{t+1} = (1 − λ)e_t + σ[1 − (1 − λ)e_t]`; its unique steady state is
`ē = σ/(σ + λ(1 − σ))` (2.30), every path converges to it (a genuine `Filter.Tendsto`), and
`ē` is strictly increasing in `σ` and strictly decreasing in `λ` (p. 40).

The value functions (2.31)–(2.32) of a buyer and (2.35)–(2.36) of a seller form the 2×2 linear
system of the appendix; its determinant is `Δ = (1 − β)[1 − (1 − σ)(1 − λ)β] ∈ (0, 1)`, the
inverse matrix is `Δ⁻¹` times the adjugate, and the system holds iff the closed forms
(2.33)–(2.34), (2.37)–(2.38) (= (2.50)–(2.53)) hold. The algebra of the system is reused from
the core: `NosalRocheteau.Environment.Env.partnership_values_iff`.

Standing ranges: `β ∈ (0, 1)`, `σ ∈ [0, 1]`, `λ ∈ (0, 1]` (the book has `λ ∈ (0, 1)`,
`σ ∈ (0, 1]`; `σ = 0` is needed for the welfare function of p. 43).
-/

namespace NosalRocheteau.PureCredit.Partnership

open Filter Topology
open NosalRocheteau.Environment.Env NosalRocheteau.Environment.Prefs

/-- Nosal and Rocheteau (2011), eq. (2.29), p. 39: the law of motion of the measure of
partnerships, `e_{t+1} = (1 − λ)e_t + σ[1 − (1 − λ)e_t]`. -/
def eNext (σ l e : ℝ) : ℝ := (1 - l) * e + σ * (1 - (1 - l) * e)

/-- Nosal and Rocheteau (2011), eq. (2.29), p. 39: the law of motion is affine,
`e_{t+1} = (1 − λ)(1 − σ)e_t + σ`. -/
theorem eNext_eq (σ l e : ℝ) : eNext σ l e = (1 - l) * (1 - σ) * e + σ := by
  unfold eNext
  ring

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: the steady-state measure of partnerships
`ē = σ/(σ + λ(1 − σ))`. -/
noncomputable def ebar (σ l : ℝ) : ℝ := σ / (σ + l * (1 - σ))

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: the denominator of `ē` is
`1 − (1 − λ)(1 − σ)`. -/
theorem ebar_denom_eq (σ l : ℝ) : σ + l * (1 - σ) = 1 - (1 - l) * (1 - σ) := by ring

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: the denominator `σ + λ(1 − σ)` is positive for
`σ ∈ [0, 1]` and `λ ∈ (0, 1]` (it is at least `λ`). -/
theorem ebar_denom_pos {σ l : ℝ} (hσ0 : 0 ≤ σ) (hl0 : 0 < l) (hl1 : l ≤ 1) :
    0 < σ + l * (1 - σ) := by
  nlinarith [mul_nonneg hσ0 (sub_nonneg.mpr hl1)]

/-- Nosal and Rocheteau (2011), eqs. (2.29)–(2.30), pp. 39–40: `e` is a steady state of (2.29)
iff `e = ē`, whenever `σ + λ(1 − σ) ≠ 0`. -/
theorem eNext_eq_self_iff {σ l e : ℝ} (hD : σ + l * (1 - σ) ≠ 0) :
    eNext σ l e = e ↔ e = ebar σ l := by
  unfold ebar
  rw [eq_div_iff hD]
  unfold eNext
  constructor <;> intro h <;> linear_combination (-1 : ℝ) * h

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: the steady state of (2.29) exists and is
unique (`σ ∈ [0, 1]`, `λ ∈ (0, 1]`). -/
theorem steady_state_existsUnique {σ l : ℝ} (hσ0 : 0 ≤ σ) (hl0 : 0 < l) (hl1 : l ≤ 1) :
    ∃! e, eNext σ l e = e := by
  have hD := (ebar_denom_pos hσ0 hl0 hl1).ne'
  refine ⟨ebar σ l, (eNext_eq_self_iff hD).mpr rfl, fun e he => (eNext_eq_self_iff hD).mp he⟩

/-- Nosal and Rocheteau (2011), eqs. (2.29)–(2.30), pp. 39–40: along any path of (2.29),
`e_t − ē = [(1 − λ)(1 − σ)]^t (e_0 − ē)`. -/
theorem ePath_eq {σ l : ℝ} (hσ0 : 0 ≤ σ) (hl0 : 0 < l) (hl1 : l ≤ 1) (e : ℕ → ℝ)
    (he : ∀ t, e (t + 1) = eNext σ l (e t)) (t : ℕ) :
    e t = ebar σ l + ((1 - l) * (1 - σ)) ^ t * (e 0 - ebar σ l) := by
  have hD := (ebar_denom_pos hσ0 hl0 hl1).ne'
  have hfix : eNext σ l (ebar σ l) = ebar σ l := (eNext_eq_self_iff hD).mpr rfl
  rw [eNext_eq] at hfix
  induction t with
  | zero => simp
  | succ n ih =>
    rw [he n, eNext_eq, ih, pow_succ]
    linear_combination hfix

/-- Nosal and Rocheteau (2011), eqs. (2.29)–(2.30), pp. 39–40: from any initial measure, the
measure of partnerships converges to the steady state `ē` (`σ ∈ [0, 1]`, `λ ∈ (0, 1]`). -/
theorem tendsto_ePath {σ l : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hl0 : 0 < l) (hl1 : l ≤ 1)
    (e : ℕ → ℝ) (he : ∀ t, e (t + 1) = eNext σ l (e t)) :
    Tendsto e atTop (𝓝 (ebar σ l)) := by
  have ha0 : 0 ≤ (1 - l) * (1 - σ) := mul_nonneg (by linarith) (by linarith)
  have ha1 : (1 - l) * (1 - σ) < 1 := by nlinarith
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul_const (e 0 - ebar σ l)
  have hlim := hpow.const_add (ebar σ l)
  rw [zero_mul, add_zero] at hlim
  refine hlim.congr (fun t => ?_)
  exact (ePath_eq hσ0 hl0 hl1 e he t).symm

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: `ē ≥ 0`. -/
theorem ebar_nonneg {σ l : ℝ} (hσ0 : 0 ≤ σ) (hl0 : 0 < l) (hl1 : l ≤ 1) : 0 ≤ ebar σ l :=
  div_nonneg hσ0 (ebar_denom_pos hσ0 hl0 hl1).le

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: `ē > 0` for `σ > 0`. -/
theorem ebar_pos {σ l : ℝ} (hσ0 : 0 < σ) (hl0 : 0 < l) (hl1 : l ≤ 1) : 0 < ebar σ l :=
  div_pos hσ0 (ebar_denom_pos hσ0.le hl0 hl1)

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: `ē ≤ 1` for `σ ≤ 1`. -/
theorem ebar_le_one {σ l : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hl0 : 0 < l) (hl1 : l ≤ 1) :
    ebar σ l ≤ 1 := by
  rw [ebar, div_le_one (ebar_denom_pos hσ0 hl0 hl1)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 43: with `σ = 0` there are no partnerships, `ē = 0`. -/
theorem ebar_zero (l : ℝ) : ebar 0 l = 0 := by simp [ebar]

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: with `σ = 1` every agent is matched, `ē = 1`. -/
theorem ebar_one (l : ℝ) : ebar 1 l = 1 := by simp [ebar]

/-- Nosal and Rocheteau (2011), p. 40: "the number of matches increases with the matching
probability `σ`": `ē` is strictly increasing in `σ ∈ [0, 1]` (`λ ∈ (0, 1]`). -/
theorem ebar_strictMonoOn_sigma {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    StrictMonoOn (fun σ => ebar σ l) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  simp only [ebar]
  rw [div_lt_div_iff₀ (ebar_denom_pos hx.1 hl0 hl1) (ebar_denom_pos hy.1 hl0 hl1)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 40: "the number of matches … decreases with the destruction
probability `λ`": for `σ ∈ (0, 1)`, `ē` is strictly decreasing in `λ ≥ 0`. -/
theorem ebar_strictAntiOn_l {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    StrictAntiOn (fun l => ebar σ l) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  simp only [ebar]
  have h1 : 0 < σ + x * (1 - σ) := by nlinarith
  have h2 : 0 < σ + y * (1 - σ) := by nlinarith
  rw [div_lt_div_iff₀ h2 h1]
  have : x * (1 - σ) < y * (1 - σ) := mul_lt_mul_of_pos_right hxy (by linarith)
  nlinarith

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40 (used p. 44): `dē/dσ = λ/(σ + λ(1 − σ))²`
wherever the denominator is nonzero. -/
theorem hasDerivAt_ebar {σ l : ℝ} (hD : σ + l * (1 - σ) ≠ 0) :
    HasDerivAt (fun s => ebar s l) (l / (σ + l * (1 - σ)) ^ 2) σ := by
  have hden : HasDerivAt (fun s : ℝ => s + l * (1 - s)) (1 + l * (0 - 1)) σ :=
    (hasDerivAt_id σ).add (((hasDerivAt_const σ (1 : ℝ)).sub (hasDerivAt_id σ)).const_mul l)
  have h := (hasDerivAt_id' σ).div hden hD
  have e : 1 * (σ + l * (1 - σ)) - σ * (1 + l * (0 - 1)) = l := by ring
  rw [e] at h
  exact h

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: `ē` is continuous in `σ` on `[0, 1]`
(`λ ∈ (0, 1]`). -/
theorem ebar_continuousOn {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    ContinuousOn (fun σ => ebar σ l) (Set.Icc 0 1) :=
  fun _ hσ => (hasDerivAt_ebar (ebar_denom_pos hσ.1 hl0 hl1).ne').continuousAt.continuousWithinAt

/-- Nosal and Rocheteau (2011), appendix p. 46: the determinant
`Δ = (1 − β)[1 − (1 − σ)(1 − λ)β]` of the partnership system. -/
noncomputable def pdet (β σ l : ℝ) : ℝ := (1 - β) * (1 - (1 - σ) * (1 - l) * β)

/-- Nosal and Rocheteau (2011), appendix p. 46: the book's form of the determinant,
`Δ = [1 − (1 − λ)β][1 − (1 − σ)β] − σλβ`. -/
theorem pdet_eq_book (β σ l : ℝ) :
    pdet β σ l = (1 - (1 - l) * β) * (1 - (1 - σ) * β) - σ * l * β := by
  unfold pdet
  ring

/-- Nosal and Rocheteau (2011), appendix p. 46: `Δ ∈ (0, 1)` for `β ∈ (0, 1)`, `σ, λ ∈ [0, 1]`. -/
theorem pdet_mem_Ioo {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : pdet β σ l ∈ Set.Ioo 0 1 :=
  ⟨partnership_det_pos h0 h1 hσ0 hσ1 hl0 hl1, partnership_det_lt_one h0 h1 hσ0 hσ1 hl0 hl1⟩

/-- Nosal and Rocheteau (2011), appendix p. 46: the coefficient matrix of the system
(2.31)–(2.32), `[[1 − (1 − λ)β, −λβ], [−σ, 1 − (1 − σ)β]]`. -/
def pmat (β σ l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - (1 - l) * β, -(l * β); -σ, 1 - (1 - σ) * β]

/-- Nosal and Rocheteau (2011), appendix p. 46: the adjugate `[[1 − (1 − σ)β, λβ],
[σ, 1 − (1 − λ)β]]` of the coefficient matrix. -/
def padj (β σ l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - (1 - σ) * β, l * β; σ, 1 - (1 - l) * β]

/-- Nosal and Rocheteau (2011), appendix p. 46: `det = Δ`. -/
theorem pmat_det (β σ l : ℝ) : (pmat β σ l).det = pdet β σ l :=
  partnership_det β σ l

/-- Nosal and Rocheteau (2011), appendix p. 46: the coefficient matrix times its adjugate is
`Δ · I`. -/
theorem pmat_mul_padj (β σ l : ℝ) : pmat β σ l * padj β σ l = pdet β σ l • (1 : Matrix _ _ ℝ) := by
  rw [pmat, padj, pdet, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Nosal and Rocheteau (2011), appendix p. 46: the inverse of the coefficient matrix is
`Δ⁻¹` times the adjugate (`β ∈ (0, 1)`, `σ, λ ∈ [0, 1]`). -/
theorem pmat_inv {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : (pmat β σ l)⁻¹ = (pdet β σ l)⁻¹ • padj β σ l := by
  have hD := (pdet_mem_Ioo h0 h1 hσ0 hσ1 hl0 hl1).1.ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, pmat_mul_padj, smul_smul, inv_mul_cancel₀ hD, one_smul]

/-- Nosal and Rocheteau (2011), appendix p. 46: the matrix form of the system,
`M (V_e, V_u)ᵀ = (s, 0)ᵀ`, is the pair of Bellman equations (2.31)–(2.32). -/
theorem pmat_mulVec_iff (β σ l s Ve Vu : ℝ) :
    (pmat β σ l).mulVec ![Ve, Vu] = ![s, 0] ↔
      (Ve = s + l * β * Vu + (1 - l) * β * Ve ∧ Vu = σ * Ve + (1 - σ) * β * Vu) := by
  simp only [pmat, funext_iff, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- Nosal and Rocheteau (2011), appendix p. 46: the value of being in a partnership,
`V_e = [1 − (1 − σ)β] s/Δ`, for flow surplus `s`. -/
noncomputable def valE (β σ l s : ℝ) : ℝ := (1 - (1 - σ) * β) * s / pdet β σ l

/-- Nosal and Rocheteau (2011), appendix p. 46: the value of being unmatched,
`V_u = σ s/Δ`, for flow surplus `s`. -/
noncomputable def valU (β σ l s : ℝ) : ℝ := σ * s / pdet β σ l

/-- Nosal and Rocheteau (2011), appendix p. 46: `Δ⁻¹ · adj · (s, 0)ᵀ = (V_e, V_u)ᵀ`, the
inversion step of the appendix. -/
theorem padj_solution (β σ l s : ℝ) :
    (pdet β σ l)⁻¹ • (padj β σ l).mulVec ![s, 0] = ![valE β σ l s, valU β σ l s] := by
  ext i
  fin_cases i <;> simp [padj, valE, valU] <;> ring

/-- Nosal and Rocheteau (2011), eqs. (2.31)–(2.32), p. 40 and appendix (2.50)–(2.51), p. 46:
the buyer's Bellman equations `V_e = u(q) − y + λβV_u + (1 − λ)βV_e`,
`V_u = σV_e + (1 − σ)βV_u` hold iff `V_e`, `V_u` are the closed forms (2.33)–(2.34). -/
theorem buyer_values_iff (P : DMPrefs) {β σ l q y Ve Vu : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (Ve = P.u q - y + l * β * Vu + (1 - l) * β * Ve ∧ Vu = σ * Ve + (1 - σ) * β * Vu) ↔
      (Ve = valE β σ l (P.u q - y) ∧ Vu = valU β σ l (P.u q - y)) :=
  partnership_values_iff h0 h1 hσ0 hσ1 hl0 hl1

/-- Nosal and Rocheteau (2011), eqs. (2.35)–(2.36), p. 40 and appendix (2.52)–(2.53), p. 46:
the seller's Bellman equations `V_e = −c(q) + y + λβV_u + (1 − λ)βV_e`,
`V_u = σV_e + (1 − σ)βV_u` hold iff `V_e`, `V_u` are the closed forms (2.37)–(2.38). -/
theorem seller_values_iff (P : DMPrefs) {β σ l q y Ve Vu : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (Ve = -P.c q + y + l * β * Vu + (1 - l) * β * Ve ∧ Vu = σ * Ve + (1 - σ) * β * Vu) ↔
      (Ve = valE β σ l (-P.c q + y) ∧ Vu = valU β σ l (-P.c q + y)) :=
  partnership_values_iff h0 h1 hσ0 hσ1 hl0 hl1

/-- Nosal and Rocheteau (2011), eqs. (2.31)–(2.34), p. 40: the partnership system with flow
surplus `s` has exactly one solution `(V_e, V_u)`. -/
theorem values_existsUnique {β σ l s : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    ∃! V : ℝ × ℝ, V.1 = s + l * β * V.2 + (1 - l) * β * V.1 ∧
      V.2 = σ * V.1 + (1 - σ) * β * V.2 := by
  refine ⟨(valE β σ l s, valU β σ l s), (partnership_values_iff h0 h1 hσ0 hσ1 hl0 hl1).mpr
    ⟨rfl, rfl⟩, fun V hV => ?_⟩
  obtain ⟨e1, e2⟩ := (partnership_values_iff h0 h1 hσ0 hσ1 hl0 hl1).mp hV
  exact Prod.ext e1 e2

end NosalRocheteau.PureCredit.Partnership
