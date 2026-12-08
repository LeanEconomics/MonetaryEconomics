/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# Time, discounting and matching

Nosal and Rocheteau (2011), Chapter 1, Section 1.1, pp. 14–15: discrete time, discount factor
`β ∈ (0, 1)` between the night and the next day, `r = β⁻¹ − 1`, and the matching probability
`σ ∈ (0, 1]` in the DM.

Also the algebra reused by later chapters: the factor `σ/(r + σ)` of the incentive-feasible
sets of Ch 2 (2.24) and Ch 3 (3.7)–(3.8), with its range and comparative statics; the
equivalence of the one-shot-deviation inequality `y ≤ β σ (s − y)/(1 − β)` with
`y ≤ σ s/(r + σ)`; stationary values `V = s + βV`, unique among bounded solutions of the
recursion `V_t = s + β V_{t+1}`; and the 2×2 partnership system of Ch 2 (2.31)–(2.32) with its
determinant and closed forms (2.50)–(2.53).
-/

namespace NosalRocheteau.Environment.Env

open Filter Topology

/-- Nosal and Rocheteau (2011), pp. 14–15: the discount factor `β ∈ (0, 1)` and the DM matching
probability `σ ∈ (0, 1]`. -/
structure EnvParams where
  beta : ℝ
  sigma : ℝ
  beta_pos : 0 < beta
  beta_lt_one : beta < 1
  sigma_pos : 0 < sigma
  sigma_le_one : sigma ≤ 1

/-- Nosal and Rocheteau (2011), p. 15: the rate of time preference `r = β⁻¹ − 1` as a function
of `β`. -/
noncomputable def rate (β : ℝ) : ℝ := β⁻¹ - 1

/-- Nosal and Rocheteau (2011), p. 15: `r > 0` for `β ∈ (0, 1)`. -/
theorem rate_pos {β : ℝ} (h0 : 0 < β) (h1 : β < 1) : 0 < rate β := by
  unfold rate
  rw [sub_pos]
  exact one_lt_inv_iff₀.mpr ⟨h0, h1⟩

/-- Nosal and Rocheteau (2011), p. 15: `β = 1/(1 + r)`. -/
theorem beta_eq_inv {β : ℝ} (h0 : 0 < β) : β = 1 / (1 + rate β) := by
  unfold rate
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 15: `β/(1 − β) = 1/r`. -/
theorem beta_div_one_sub {β : ℝ} (h0 : 0 < β) (h1 : β < 1) : β / (1 - β) = 1 / rate β := by
  unfold rate
  have : (1 : ℝ) - β ≠ 0 := by linarith
  field_simp

/-- Nosal and Rocheteau (2011), p. 15: `(1 − β)/β = r`. -/
theorem one_sub_div_beta {β : ℝ} (h0 : 0 < β) : (1 - β) / β = rate β := by
  unfold rate
  field_simp

/-- Nosal and Rocheteau (2011), Ch 2 (2.24) and Ch 3 (3.7): `0 < σ/(r + σ)`. -/
theorem sigma_div_pos {r σ : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ) : 0 < σ / (r + σ) := by positivity

/-- Nosal and Rocheteau (2011), Ch 2 (2.24) and Ch 3 (3.7): `σ/(r + σ) < 1` when `r > 0`. -/
theorem sigma_div_lt_one {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) : σ / (r + σ) < 1 := by
  rw [div_lt_one (by linarith)]
  linarith

/-- Nosal and Rocheteau (2011), Ch 2 p. 35: `σ/(r + σ)` is strictly increasing in `σ > 0`
(`r > 0`). -/
theorem sigma_div_strictMonoOn {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun σ => σ / (r + σ)) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  simp only
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 2 p. 35: `σ/(r + σ)` is strictly decreasing in `r ≥ 0`
(`σ > 0`). -/
theorem sigma_div_strictAntiOn {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (fun r => σ / (r + σ)) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  simp only
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 2 p. 35 (patient limit): `σ/(r + σ) → 1` as `r → 0⁺`. -/
theorem tendsto_sigma_div {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun r => σ / (r + σ)) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun r => σ / (r + σ)) (𝓝 0) (𝓝 (σ / (0 + σ))) :=
    tendsto_const_nhds.div (tendsto_id.add tendsto_const_nhds) (by linarith)
  rw [zero_add, div_self hσ.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- Nosal and Rocheteau (2011), Ch 2 (2.24) and Ch 3 (3.7): in terms of `β`,
`σ/(r + σ) = βσ/(1 − β + βσ)`. -/
theorem sigma_div_eq_beta {β σ : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    σ / (rate β + σ) = β * σ / (1 - β + β * σ) := by
  unfold rate
  have : 0 < 1 - β + β * σ := by nlinarith
  field_simp

/-- Nosal and Rocheteau (2011), Ch 2 (2.21)–(2.24) and Ch 3 (3.5)–(3.7): the one-shot-deviation
constraint `y ≤ β V` with the stationary value `V = σ (s − y)/(1 − β)` is equivalent to
`y ≤ σ/(r + σ) · s`. -/
theorem le_beta_value_iff {β σ s y : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    y ≤ β * (σ * (s - y) / (1 - β)) ↔ y ≤ σ / (rate β + σ) * s := by
  rw [sigma_div_eq_beta h0 h1 hσ]
  have hb : 0 < 1 - β := by linarith
  have hd : 0 < 1 - β + β * σ := by nlinarith
  rw [mul_div_assoc', le_div_iff₀ hb, div_mul_eq_mul_div, le_div_iff₀ hd]
  constructor <;> intro h <;> nlinarith

/-- Nosal and Rocheteau (2011), Ch 2 (2.1)–(2.2), Ch 3 (3.1)–(3.2): a stationary value satisfies
`V = s + βV` iff `V = s/(1 − β)`. -/
theorem stationary_value_iff {β s V : ℝ} (h1 : β < 1) : V = s + β * V ↔ V = s / (1 - β) := by
  have hb : (1 : ℝ) - β ≠ 0 := by linarith
  rw [eq_div_iff hb]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), Ch 2 (2.1)–(2.2): the constant sequence `s/(1 − β)` solves the
recursion `V_t = s + β V_{t+1}`. -/
theorem const_solves_recursion {β s : ℝ} (h1 : β < 1) (t : ℕ) :
    (fun _ : ℕ => s / (1 - β)) t = s + β * (fun _ : ℕ => s / (1 - β)) (t + 1) :=
  (stationary_value_iff h1).mpr rfl

/-- Nosal and Rocheteau (2011), Ch 2 (2.1)–(2.2) and Ch 3 (3.1)–(3.2): the stationary value is
the unique bounded solution of `V_t = s + β V_{t+1}` for `β ∈ [0, 1)`. -/
theorem bounded_recursion_eq {β s : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (V : ℕ → ℝ)
    (hrec : ∀ t, V t = s + β * V (t + 1)) (hbdd : ∃ B, ∀ t, |V t| ≤ B) (t : ℕ) :
    V t = s / (1 - β) := by
  obtain ⟨B, hB⟩ := hbdd
  set D : ℕ → ℝ := fun t => V t - s / (1 - β) with hD
  have hb : (1 : ℝ) - β ≠ 0 := by linarith
  have hstep : ∀ t, D t = β * D (t + 1) := by
    intro t
    simp only [hD]
    rw [hrec t]
    field_simp
    ring
  have hpow : ∀ n t, D t = β ^ n * D (t + n) := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [ih t, hstep (t + n), pow_succ, ← add_assoc]
      ring
  set K := B + |s / (1 - β)|
  have hDb : ∀ t, |D t| ≤ K := fun t => by
    simp only [hD]
    exact (abs_sub _ _).trans (by linarith [hB t])
  have hle : ∀ n : ℕ, |D t| ≤ β ^ n * K := by
    intro n
    rw [hpow n t, abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
    exact mul_le_mul_of_nonneg_left (hDb _) (pow_nonneg h0 n)
  have hlim : Tendsto (fun n : ℕ => β ^ n * K) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const K
    rwa [zero_mul] at this
  have hzero : |D t| ≤ 0 := ge_of_tendsto' hlim hle
  have : D t = 0 := abs_nonpos_iff.mp hzero
  simp only [hD] at this
  linarith

/-- Nosal and Rocheteau (2011), Ch 2 appendix p. 46: the determinant of the partnership system
(2.31)–(2.32), `Δ = [1 − (1 − λ)β][1 − (1 − σ)β] − σλβ = (1 − β)[1 − (1 − σ)(1 − λ)β]`. -/
theorem partnership_det (β σ l : ℝ) :
    Matrix.det !![1 - (1 - l) * β, -(l * β); -σ, 1 - (1 - σ) * β] =
      (1 - β) * (1 - (1 - σ) * (1 - l) * β) := by
  rw [Matrix.det_fin_two_of]
  ring

/-- Nosal and Rocheteau (2011), Ch 2 appendix p. 46: `Δ ∈ (0, 1)` for `β ∈ (0, 1)` and
`σ, λ ∈ [0, 1]`; the positivity half. -/
theorem partnership_det_pos {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : 0 < (1 - β) * (1 - (1 - σ) * (1 - l) * β) := by
  have hm : 0 ≤ (1 - σ) * (1 - l) := mul_nonneg (by linarith) (by linarith)
  have hm1 : (1 - σ) * (1 - l) ≤ 1 := by nlinarith
  have : (1 - σ) * (1 - l) * β < 1 := by nlinarith
  exact mul_pos (by linarith) (by linarith)

/-- Nosal and Rocheteau (2011), Ch 2 appendix p. 46: `Δ ∈ (0, 1)`; the upper half. -/
theorem partnership_det_lt_one {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : (1 - β) * (1 - (1 - σ) * (1 - l) * β) < 1 := by
  have hp := partnership_det_pos h0 h1 hσ0 hσ1 hl0 hl1
  have hm : 0 ≤ (1 - σ) * (1 - l) * β := by
    have := mul_nonneg (sub_nonneg.mpr hσ1) (sub_nonneg.mpr hl1); positivity
  have : 0 < 1 - (1 - σ) * (1 - l) * β := by
    by_contra h
    push Not at h
    nlinarith
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 2 (2.31)–(2.34) and appendix (2.50)–(2.53): the partnership
system `V_e = s + λβV_u + (1 − λ)βV_e`, `V_u = σV_e + (1 − σ)βV_u` holds iff
`V_e = [1 − (1 − σ)β] s/Δ` and `V_u = σ s/Δ`, `Δ = (1 − β)[1 − (1 − σ)(1 − λ)β]` (for buyers
`s = u(q) − y`, for sellers `s = −c(q) + y`). -/
theorem partnership_values_iff {β σ l s Ve Vu : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (Ve = s + l * β * Vu + (1 - l) * β * Ve ∧ Vu = σ * Ve + (1 - σ) * β * Vu) ↔
      (Ve = (1 - (1 - σ) * β) * s / ((1 - β) * (1 - (1 - σ) * (1 - l) * β)) ∧
        Vu = σ * s / ((1 - β) * (1 - (1 - σ) * (1 - l) * β))) := by
  have hD := (partnership_det_pos h0 h1 hσ0 hσ1 hl0 hl1).ne'
  constructor
  · rintro ⟨e1, e2⟩
    constructor
    · rw [eq_div_iff hD]
      linear_combination (1 - (1 - σ) * β) * e1 + l * β * e2
    · rw [eq_div_iff hD]
      linear_combination σ * e1 + (1 - (1 - l) * β) * e2
  · rintro ⟨e1, e2⟩
    have f1 : Ve * ((1 - β) * (1 - (1 - σ) * (1 - l) * β)) = (1 - (1 - σ) * β) * s := by
      rw [e1, div_mul_cancel₀ _ hD]
    have f2 : Vu * ((1 - β) * (1 - (1 - σ) * (1 - l) * β)) = σ * s := by
      rw [e2, div_mul_cancel₀ _ hD]
    constructor
    · apply mul_right_cancel₀ hD
      linear_combination (1 - (1 - l) * β) * f1 - l * β * f2
    · apply mul_right_cancel₀ hD
      linear_combination (1 - (1 - σ) * β) * f2 - σ * f1

namespace EnvParams

variable (E : EnvParams)

/-- Nosal and Rocheteau (2011), p. 15: the rate of time preference `r = β⁻¹ − 1` of an
environment. -/
noncomputable def r : ℝ := rate E.beta

/-- Nosal and Rocheteau (2011), p. 15: `r > 0`. -/
theorem r_pos : 0 < E.r := rate_pos E.beta_pos E.beta_lt_one

/-- Nosal and Rocheteau (2011), Ch 2 (2.24) and Ch 3 (3.8): the factor `σ/(r + σ)` of the
incentive-feasible sets. -/
noncomputable def kPR : ℝ := E.sigma / (E.r + E.sigma)

/-- Nosal and Rocheteau (2011), Ch 2 (2.24) and Ch 3 (3.8): `σ/(r + σ) ∈ (0, 1)`. -/
theorem kPR_mem_Ioo : E.kPR ∈ Set.Ioo 0 1 :=
  ⟨sigma_div_pos E.r_pos.le E.sigma_pos, sigma_div_lt_one E.r_pos E.sigma_pos⟩

end EnvParams

end NosalRocheteau.Environment.Env
