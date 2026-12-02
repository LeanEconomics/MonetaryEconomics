/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBTANK.FiscalMultipliers
import KeynesianStickyPrices.ForwardSolution

/-!
# Inverted Keynesian logic and adding the Phillips curve

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 3, "Inverted Keynesian Logic" (pp. 13–14) and
"Adding the Phillips Curve" (pp. 18–19). With the static Phillips curve `π_t = κc_t + κζg_t` and
the rule `r_t = (φ-1)E_t π_{t+1} - ε_t`, the aggregate Euler-IS becomes
`c_t = (1 - aκ(φ-1)) E_t c_{t+1} + a ε_t - a(φ-1)κζ E_t g_{t+1} + F(g_t - E_t g_{t+1})`, with
`a = σ(1-λ)/(1-λχ)` and `F` the fixed-rate consumption multiplier. By the scalar determinacy
theorem of the Cochrane `KeynesianStickyPrices` project (`scalar_determinate_iff`), the
equilibrium is determinate iff `|1 - aκ(φ-1)| < 1`: for `λχ < 1` this is the Taylor principle
`φ > 1` (with the upper bound `φ < 1 + 2/(aκ)` that a static Phillips curve brings), for
`λχ > 1` the inverted Taylor principle `φ < 1`.

## Main results

* `sp_euler_is` (p. 18): the Euler-IS with the Phillips curve and the rule.
* `sp_scalarEq_iff`, `sp_determinate_iff`, `sp_abs_lt_one_iff` (pp. 13, 18): the monetary block
  is the scalar forward equation `c_t = v E_t c_{t+1} + a ε_t`; determinacy iff
  `0 < aκ(φ-1) < 2`.
* `sp_taylor_principle`, `sp_inverted_taylor_principle`, `sp_inverted_needs_passive` (p. 13):
  for `λχ < 1` determinacy iff `1 < φ < 1 + 2/(aκ)`; for `λχ > 1` iff `1 + 2/(aκ) < φ < 1`, so
  determinacy requires a passive rule.
* `sp_inverted_lam_iff` (p. 13): `λχ > 1` iff `λ > χ⁻¹` (for `χ > 0`).
* `sp_solution`, `sp_solution_unique` (p. 19): for AR(1) shocks of persistence `p` the closed
  form `c = (1-λ)σ/D ε + ζ[(λχ-α)(1-p) - p(1-λ)σκ(φ-1)]/D g`,
  `D = (1-λχ)(1-p) + p(1-λ)σκ(φ-1)`, solves the Euler-IS, and is its only bounded solution when
  `|1 - aκ(φ-1)| < 1`.
* `sp_rank_multiplier`, `sp_reduces_iff`, `sp_positive_iff` (pp. 18–19): in RANK the
  consumption multiplier is negative (output multiplier below one); in TANK the monetary
  response lowers the consumption multiplier iff `α < 1`; it is positive iff
  `p(1-λ)σκ(φ-1) < (λχ-α)(1-p)`.

## Departures

* p. 13 states the inverted Taylor principle without derivation (citing Bilbiie 2008); it is
  derived here from the static-Phillips-curve model of pp. 18–19, where determinacy also bounds
  `φ` on the other side.
* The book writes `λ(χ - α/λ)`; we write `λχ - α`, which equals it for `λ ≠ 0` and is defined at
  `λ = 0` (RANK).
-/

namespace Bilbiie.TANK

open Cochrane.KeynesianStickyPrices

/-- Bilbiie, Ch 3, p. 18: the coefficient on `E_t c_{t+1}` with a static Phillips curve and the
rule `r = (φ-1)E π' - ε`, `1 - σ(1-λ)/(1-λχ)·κ(φ-1)`. -/
noncomputable def stickyCoef (σ lam χ κ φ : ℝ) : ℝ := 1 - eulerCoef σ lam χ * κ * (φ - 1)

/-- Bilbiie, Ch 3, p. 19: the denominator `D = (1-λχ)(1-p) + p(1-λ)σκ(φ-1)`. -/
noncomputable def spDen (σ p lam χ κ φ : ℝ) : ℝ :=
  (1 - lam * χ) * (1 - p) + p * (1 - lam) * σ * κ * (φ - 1)

/-- Bilbiie, Ch 3, p. 19: the response of consumption to the monetary shock, `(1-λ)σ/D`. -/
noncomputable def spEps (σ p lam χ κ φ : ℝ) : ℝ := (1 - lam) * σ / spDen σ p lam χ κ φ

/-- Bilbiie, Ch 3, p. 19: the consumption multiplier of spending,
`ζ[(λχ - α)(1-p) - p(1-λ)σκ(φ-1)]/D`. -/
noncomputable def spG (ζ σ p lam χ κ φ α : ℝ) : ℝ :=
  ζ * ((lam * χ - α) * (1 - p) - p * (1 - lam) * σ * κ * (φ - 1)) / spDen σ p lam χ κ φ

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 3, p. 18: substituting `π_t = κc_t + κζg_t` and `r_t = (φ-1)E_t π_{t+1} - ε_t`
into the Euler-IS `c_t = E_t c_{t+1} - a r_t + F(g_t - E_t g_{t+1})` gives
`c_t = (1 - aκ(φ-1)) E_t c_{t+1} + a ε_t - a(φ-1)κζ E_t g_{t+1} + F(g_t - E_t g_{t+1})`. -/
theorem sp_euler_is {σ lam χ κ φ ζ F : ℝ} {c g π r ε : ℕ → Ω → ℝ}
    (heu : ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t +
      F • (g t - 𝔼.E t (g (t + 1))))
    (hpc : ∀ t, π t = κ • c t + (κ * ζ) • g t)
    (hrule : ∀ t, r t = (φ - 1) • 𝔼.E t (π (t + 1)) - ε t) (t : ℕ) :
    c t = stickyCoef σ lam χ κ φ • 𝔼.E t (c (t + 1)) + eulerCoef σ lam χ • ε t -
      (eulerCoef σ lam χ * (φ - 1) * (κ * ζ)) • 𝔼.E t (g (t + 1)) +
      F • (g t - 𝔼.E t (g (t + 1))) := by
  rw [heu t, hrule t, hpc (t + 1), map_add, map_smul, map_smul, stickyCoef]
  module

/-- Bilbiie, Ch 3, p. 18: without spending, the Euler-IS `c_t = v E_t c_{t+1} + a ε_t` is the
scalar forward equation `1·c_t = v E_t c_{t+1} + f_t` of the Cochrane project, `f = aε`. -/
theorem sp_scalarEq_iff {v a : ℝ} {c ε : ℕ → Ω → ℝ} :
    ForwardSolution.ScalarEq 𝔼 1 v (fun t => a • ε t) c ↔
      ∀ t, c t = v • 𝔼.E t (c (t + 1)) + a • ε t := by
  simp only [ForwardSolution.ScalarEq, one_smul]

/-- Bilbiie, Ch 3, pp. 13 and 18: the TANK equilibrium with a static Phillips curve and the
rule `r = (φ-1)E π' - ε` has exactly one bounded solution for every bounded adapted forcing iff
`|1 - σ(1-λ)/(1-λχ)·κ(φ-1)| < 1` (Cochrane project, `scalar_determinate_iff`). -/
theorem sp_determinate_iff [Nonempty Ω] (σ lam χ κ φ : ℝ) :
    (∀ f : ℕ → Ω → ℝ, BoundedProc f → 𝔼.Adapted f →
      ∃! z, BoundedProc z ∧ ForwardSolution.ScalarEq 𝔼 1 (stickyCoef σ lam χ κ φ) f z) ↔
      |stickyCoef σ lam χ κ φ| < 1 := by
  rw [ForwardSolution.scalar_determinate_iff 𝔼 (Or.inl one_ne_zero), abs_one]

/-- Bilbiie, Ch 3, p. 13: `|1 - x| < 1 ↔ 0 < x < 2`. -/
theorem sp_abs_lt_one_iff (x : ℝ) : |1 - x| < 1 ↔ 0 < x ∧ x < 2 := by
  rw [abs_sub_lt_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Bilbiie, Ch 3, pp. 13, 18: in the standard case (`σ > 0`, `λ < 1`, `λχ < 1`, `κ > 0`) the
equilibrium is determinate iff `1 < φ < 1 + 2/(aκ)`, `a = σ(1-λ)/(1-λχ)`: the Taylor principle
(the upper bound comes from the static Phillips curve). -/
theorem sp_taylor_principle {σ lam χ κ φ : ℝ} (hσ : 0 < σ) (hlam : lam < 1) (hlc : lam * χ < 1)
    (hκ : 0 < κ) :
    |stickyCoef σ lam χ κ φ| < 1 ↔ 1 < φ ∧ φ < 1 + 2 / (eulerCoef σ lam χ * κ) := by
  have ha : 0 < eulerCoef σ lam χ * κ := mul_pos ((core_eulerCoef_pos_iff hσ hlam).mpr hlc) hκ
  rw [stickyCoef, sp_abs_lt_one_iff, mul_pos_iff_of_pos_left ha, sub_pos, ← sub_lt_iff_lt_add',
    lt_div_iff₀ ha, mul_comm]

/-- Bilbiie, Ch 3, p. 13: the inverted Taylor principle. With inverted aggregate-demand logic
(`σ > 0`, `λ < 1`, `λχ > 1`, `κ > 0`), the equilibrium is determinate iff
`1 + 2/(aκ) < φ < 1`: the rule must raise the nominal rate less than one-for-one. -/
theorem sp_inverted_taylor_principle {σ lam χ κ φ : ℝ} (hσ : 0 < σ) (hlam : lam < 1)
    (hlc : 1 < lam * χ) (hκ : 0 < κ) :
    |stickyCoef σ lam χ κ φ| < 1 ↔ 1 + 2 / (eulerCoef σ lam χ * κ) < φ ∧ φ < 1 := by
  have ha : eulerCoef σ lam χ * κ < 0 :=
    mul_neg_of_neg_of_pos ((core_eulerCoef_neg_iff hσ hlam).mpr hlc) hκ
  have e1 : 0 < eulerCoef σ lam χ * κ * (φ - 1) ↔ φ < 1 := by
    constructor
    · intro h
      by_contra hc
      nlinarith [not_lt.mp hc]
    · intro h
      exact mul_pos_of_neg_of_neg ha (sub_neg.mpr h)
  have e2 : eulerCoef σ lam χ * κ * (φ - 1) < 2 ↔ 1 + 2 / (eulerCoef σ lam χ * κ) < φ := by
    rw [← lt_sub_iff_add_lt', div_lt_iff_of_neg ha]
    constructor <;> intro h <;> linarith
  rw [stickyCoef, sp_abs_lt_one_iff, e1, e2]
  exact and_comm

/-- Bilbiie, Ch 3, p. 13: with inverted aggregate-demand logic, determinacy (a unique bounded
equilibrium for every bounded adapted shock) requires a passive rule, `φ < 1`. -/
theorem sp_inverted_needs_passive [Nonempty Ω] {σ lam χ κ φ : ℝ} (hσ : 0 < σ) (hlam : lam < 1)
    (hlc : 1 < lam * χ) (hκ : 0 < κ)
    (hdet : ∀ f : ℕ → Ω → ℝ, BoundedProc f → 𝔼.Adapted f →
      ∃! z, BoundedProc z ∧ ForwardSolution.ScalarEq 𝔼 1 (stickyCoef σ lam χ κ φ) f z) :
    φ < 1 :=
  ((sp_inverted_taylor_principle hσ hlam hlc hκ).mp ((sp_determinate_iff 𝔼 _ _ _ _ _).mp hdet)).2

/-- Bilbiie, Ch 3, p. 13: `λχ > 1` iff `λ > χ⁻¹`, for `χ > 0`. -/
theorem sp_inverted_lam_iff {lam χ : ℝ} (hχ : 0 < χ) : 1 < lam * χ ↔ χ⁻¹ < lam := by
  rw [inv_lt_iff_one_lt_mul₀ hχ]

/-- Bilbiie, Ch 3, p. 19: for AR(1) shocks `ε`, `g` of persistence `p`, with `D ≠ 0` and
`λχ ≠ 1`, the closed form `c = (1-λ)σ/D ε + ζ[(λχ-α)(1-p) - p(1-λ)σκ(φ-1)]/D g` solves the
Euler-IS of `sp_euler_is` with `F = ζ(λχ - α)/(1-λχ)`. -/
theorem sp_solution {σ p lam χ κ φ ζ α : ℝ} (hD : spDen σ p lam χ κ φ ≠ 0)
    (hlc : 1 - lam * χ ≠ 0) {ε g : ℕ → Ω → ℝ} (hε : 𝔼.IsAR1 p ε) (hg : 𝔼.IsAR1 p g) (t : ℕ) :
    spEps σ p lam χ κ φ • ε t + spG ζ σ p lam χ κ φ α • g t =
      stickyCoef σ lam χ κ φ •
        𝔼.E t (spEps σ p lam χ κ φ • ε (t + 1) + spG ζ σ p lam χ κ φ α • g (t + 1)) +
      eulerCoef σ lam χ • ε t - (eulerCoef σ lam χ * (φ - 1) * (κ * ζ)) • 𝔼.E t (g (t + 1)) +
      fiscalTerm ζ lam χ α • (g t - 𝔼.E t (g (t + 1))) := by
  have e1 : 1 - stickyCoef σ lam χ κ φ * p = spDen σ p lam χ κ φ / (1 - lam * χ) := by
    unfold stickyCoef eulerCoef spDen; field_simp; ring
  have hA : spEps σ p lam χ κ φ * (1 - stickyCoef σ lam χ κ φ * p) = eulerCoef σ lam χ := by
    rw [e1]; unfold spEps eulerCoef; field_simp
  have hB : spG ζ σ p lam χ κ φ α * (1 - stickyCoef σ lam χ κ φ * p) =
      fiscalTerm ζ lam χ α * (1 - p) - eulerCoef σ lam χ * (φ - 1) * (κ * ζ) * p := by
    rw [e1]; unfold spG fiscalTerm eulerCoef; field_simp
  rw [map_add, map_smul, map_smul, hε.2 t, hg.2 t]
  funext ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination ε t ω * hA + g t ω * hB

/-- Bilbiie, Ch 3, p. 19: when the equilibrium is determinate (`|1 - aκ(φ-1)| < 1`) and the
AR(1) shocks are bounded, every bounded solution of the Euler-IS is the closed form of
`sp_solution` (via the Cochrane project's `scalar_existsUnique`). -/
theorem sp_solution_unique {σ p lam χ κ φ ζ α M : ℝ} (hD : spDen σ p lam χ κ φ ≠ 0)
    (hlc : 1 - lam * χ ≠ 0) (hdet : |stickyCoef σ lam χ κ φ| < 1) {c ε g : ℕ → Ω → ℝ}
    (hε : 𝔼.IsAR1 p ε) (hg : 𝔼.IsAR1 p g) (hεb : ∀ t ω, |ε t ω| ≤ M) (hgb : ∀ t ω, |g t ω| ≤ M)
    (hcb : BoundedProc c)
    (hc : ∀ t, c t = stickyCoef σ lam χ κ φ • 𝔼.E t (c (t + 1)) + eulerCoef σ lam χ • ε t -
      (eulerCoef σ lam χ * (φ - 1) * (κ * ζ)) • 𝔼.E t (g (t + 1)) +
      fiscalTerm ζ lam χ α • (g t - 𝔼.E t (g (t + 1)))) :
    ∀ t, c t = spEps σ p lam χ κ φ • ε t + spG ζ σ p lam χ κ φ α • g t := by
  set v := stickyCoef σ lam χ κ φ
  set a := eulerCoef σ lam χ
  set k := fiscalTerm ζ lam χ α * (1 - p) - a * (φ - 1) * (κ * ζ) * p
  set f : ℕ → Ω → ℝ := fun t => a • ε t + k • g t with hf
  have hforce : ∀ t, a • ε t - (a * (φ - 1) * (κ * ζ)) • 𝔼.E t (g (t + 1)) +
      fiscalTerm ζ lam χ α • (g t - 𝔼.E t (g (t + 1))) = f t := by
    intro t
    rw [hg.2 t, hf]
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hfb : ∀ t ω, |f t ω| ≤ |a| * M + |k| * M := by
    intro t ω
    simp only [hf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
    · exact hεb t ω
    · exact hgb t ω
  have hfa : 𝔼.Adapted f := by
    intro t
    simp only [hf, map_add, map_smul, hε.1 t, hg.1 t]
  obtain ⟨-, -, -, huniq⟩ := ForwardSolution.scalar_existsUnique 𝔼 (A := 1) (B := v)
    (by rwa [abs_one]) hfb hfa
  set z : ℕ → Ω → ℝ := fun t => spEps σ p lam χ κ φ • ε t + spG ζ σ p lam χ κ φ α • g t
    with hz
  have hzeq : ForwardSolution.ScalarEq 𝔼 1 v f z := by
    intro t
    rw [one_smul, ← hforce t]
    change spEps σ p lam χ κ φ • ε t + spG ζ σ p lam χ κ φ α • g t =
      v • 𝔼.E t (spEps σ p lam χ κ φ • ε (t + 1) + spG ζ σ p lam χ κ φ α • g (t + 1)) + _
    rw [sp_solution 𝔼 hD hlc hε hg t]
    abel
  have hzb : BoundedProc z := by
    refine ⟨|spEps σ p lam χ κ φ| * M + |spG ζ σ p lam χ κ φ α| * M, fun t ω => ?_⟩
    simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
    · exact hεb t ω
    · exact hgb t ω
  have hceq : ForwardSolution.ScalarEq 𝔼 1 v f c := by
    intro t
    rw [one_smul, ← hforce t, hc t]
    abel
  have := (huniq c hceq hcb).trans (huniq z hzeq hzb).symm
  intro t
  rw [this]

/-- Bilbiie, Ch 3, p. 18: in RANK (`λ = 0`, `α = 0`), with `ζ > 0`, `0 < p < 1`, `σκ > 0` and an
active rule `φ > 1`, the consumption multiplier is negative, so the output multiplier
`1 + spG` is below one. -/
theorem sp_rank_multiplier {ζ σ p χ κ φ : ℝ} (hζ : 0 < ζ) (hp0 : 0 < p) (hp1 : p < 1)
    (hσκ : 0 < σ * κ) (hφ : 1 < φ) :
    spG ζ σ p 0 χ κ φ 0 < 0 ∧ 1 + spG ζ σ p 0 χ κ φ 0 < 1 := by
  have hX : 0 < p * σ * κ * (φ - 1) := by
    have := mul_pos (mul_pos hp0 hσκ) (sub_pos.mpr hφ)
    linarith [show p * σ * κ * (φ - 1) = p * (σ * κ) * (φ - 1) by ring]
  have hneg : spG ζ σ p 0 χ κ φ 0 < 0 := by
    unfold spG spDen
    simp only [zero_mul, sub_zero, sub_self, mul_one, one_mul, zero_sub]
    apply div_neg_of_neg_of_pos
    · nlinarith
    · nlinarith
  exact ⟨hneg, by linarith⟩

/-- Bilbiie, Ch 3, p. 18 (made precise): with `D > 0`, `λχ < 1`, `ζ > 0` and
`p(1-λ)σκ(φ-1) > 0` (persistent spending, active rule), the monetary response lowers the
consumption multiplier below its fixed-rate value `F = ζ(λχ-α)/(1-λχ)` iff `α < 1`. -/
theorem sp_reduces_iff {ζ σ p lam χ κ φ α : ℝ} (hD : 0 < spDen σ p lam χ κ φ)
    (hlc : lam * χ < 1) (hζ : 0 < ζ) (hX : 0 < p * (1 - lam) * σ * κ * (φ - 1)) :
    spG ζ σ p lam χ κ φ α < fiscalTerm ζ lam χ α ↔ α < 1 := by
  have h1 : 0 < 1 - lam * χ := by linarith
  have e : fiscalTerm ζ lam χ α - spG ζ σ p lam χ κ φ α =
      p * (1 - lam) * σ * κ * (φ - 1) * ζ * (1 - α) / ((1 - lam * χ) * spDen σ p lam χ κ φ) := by
    unfold fiscalTerm spG
    set D := spDen σ p lam χ κ φ with hDdef
    field_simp
    rw [hDdef, spDen]
    ring
  rw [← sub_pos, e, div_pos_iff_of_pos_right (mul_pos h1 hD),
    mul_pos_iff_of_pos_left (mul_pos hX hζ), sub_pos]

/-- Bilbiie, Ch 3, p. 19: with `ζ > 0` and `D > 0`, the consumption multiplier under the Taylor
rule is positive iff `p(1-λ)σκ(φ-1) < (λχ-α)(1-p)`: "`χ - α/λ` sufficiently high". -/
theorem sp_positive_iff {ζ σ p lam χ κ φ α : ℝ} (hζ : 0 < ζ) (hD : 0 < spDen σ p lam χ κ φ) :
    0 < spG ζ σ p lam χ κ φ α ↔ p * (1 - lam) * σ * κ * (φ - 1) < (lam * χ - α) * (1 - p) := by
  unfold spG
  rw [div_pos_iff_of_pos_right hD, mul_pos_iff_of_pos_left hζ, sub_pos]

end Bilbiie.TANK
