/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBTHANK.CyclicalRisk
import BLBTHANK.Determinacy
import BLBRANKCross.ForwardGuidance

/-!
# Catch 22: no puzzle, no amplification?

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 4, "Catch 22: No Puzzle, No Amplification?",
pp. 22–25, and footnote 10. Under an exogenous nominal rate `i*` and `π = κc`, THANK consumption
obeys `c_t = v₀ E_t c_{t+1} - a i*_t`, `v₀ = δ + κa`, `a = σ(1-λ)/(1-λχ)`; iterating, an
announced cut at `t+T` moves `c_t` by `a v₀ᵀ`, which falls with the horizon iff `0 < v₀ < 1`.
The iteration and the response are the Ch 2 results (`BLBRANKCross`, `fg_iterate`,
`fg_response`) with `v₀` and `a`.

## Main results

* `v0`, `cz_euler` (p. 23): the Euler-IS equation under an exogenous rate.
* `cz_iterate`, `cz_response` (p. 23): `c_t = v₀ᵀE_t c_{t+T} - a∑ v₀ʲE_t i*_{t+j}` and the
  response `a v₀ᵀ ε` to a cut `ε` announced for `t+T`.
* `cz_strictAnti_iff` (p. 23): the response falls with the horizon iff `0 < v₀ < 1`.
* `cz_v0_peg` (p. 23): `v₀ < 1` is the peg-determinacy condition of p. 21.
* `cz_v0_lt_one_iff` (p. 23, an exact iff where the book says "sufficient"): for `s ≤ 1`,
  `λ < 1`, `λχ < 1`, `σκ ≥ 0`, `v₀ < 1` iff `s < 1` and `χ < 1 - σκ(1-λ)/(1-s)`;
  `cz_bound_lt_one`: the bound is below one when `σκ > 0`.
* `cz_catch22`, `cz_cure_needs_procyclical` (pp. 23–24): countercyclical inequality (`χ ≥ 1`)
  never cures the puzzle: the cure needs procyclical inequality (the book's "sufficient
  countercyclical inequality" on p. 24 is a misprint); `cz_procyclical_not_sufficient`:
  procyclical inequality alone is not enough.
* `cz_mns` (fn 10, p. 24): with i.i.d. risk (`1-s = λ`) and fixed low-state income (`χ = 0`),
  the puzzle is cured iff `σκ(1-λ) < λ`.
* `cz_risk_cure_iff`, `cz_risk_cure_needs_procyclical`, `cz_risk_cure_exists` (pp. 24–25): with
  cyclical risk the fixed-price coefficient `δ̃ + η` is below one iff `η < 1 - δ̃`; when `χ > 1`
  this needs `η < 0`, i.e. procyclical risk; for every `χ`, sufficiently procyclical risk works.
* `eq_4_3` (eq. (3), p. 25): `c = δ̃E c' + ηc - ar` iff `c = δ̃/(1-η) E c' - a/(1-η) r`.
* `cz_eq3_conditions`, `cz_resolved_iff`, `cz_interval_signs`, `cz_interval_nonempty_iff`
  (p. 25): with `1 - η > 0`, discounting and amplification hold iff
  `η ∈ (λ(1-χ)/(1-λχ), (1-χ)(1-s̃)/(1-λχ))` (an iff where the book writes `⟹`); in that interval
  `η < 0` if `χ > 1` and `η > 0` if `χ < 1`: one of inequality and risk must be procyclical, the
  other countercyclical.

## Departures

* p. 23: the forward-guidance cure condition is stated as "sufficient"; it is necessary and
  sufficient (`cz_v0_lt_one_iff`).
* p. 24: "sufficient countercyclical inequality" should read procyclical (`cz_catch22`).
* pp. 22–23: the book writes `θ` for `σ`.
* pp. 24–25: the cyclical-risk statement "the coefficient on expected consumption is less than
  one" is about `δ̃ + η` at fixed prices (`κ = 0`); with a Phillips curve add `κa`.
-/

namespace Bilbiie.THANK

open Cochrane.KeynesianStickyPrices Bilbiie.TANK

/-- Bilbiie, Ch 4, p. 23: the coefficient on `E_t c_{t+1}` under an exogenous rate,
`v₀ = δ + κσ(1-λ)/(1-λχ)`. -/
noncomputable def v0 (s σ lam χ κ : ℝ) : ℝ := delta s lam χ + κ * eulerCoef σ lam χ

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 4, p. 23: with `π_t = κc_t`, the THANK Euler-IS equation
`c_t = δE_t c_{t+1} - a(i*_t - E_t π_{t+1})` reads `c_t = v₀ E_t c_{t+1} - a i*_t`. -/
theorem cz_euler {s σ lam χ κ : ℝ} {c π i : ℕ → Ω → ℝ} (hpc : ∀ t, π t = κ • c t)
    (heu : ∀ t, c t = delta s lam χ • 𝔼.E t (c (t + 1)) -
      eulerCoef σ lam χ • (i t - 𝔼.E t (π (t + 1)))) (t : ℕ) :
    c t = v0 s σ lam χ κ • 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • i t := by
  rw [heu t, hpc (t + 1), map_smul, v0]
  module

/-- Bilbiie, Ch 4, p. 23: iterating `T` periods,
`c_t = v₀ᵀ E_t c_{t+T} - a ∑_{j<T} v₀ʲ E_t i*_{t+j}` (Ch 2 `fg_iterate`). -/
theorem cz_iterate {s σ lam χ κ : ℝ} {c i : ℕ → Ω → ℝ} (hi : 𝔼.Adapted i)
    (hc : ∀ t, c t = v0 s σ lam χ κ • 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • i t) (t T : ℕ) :
    c t = v0 s σ lam χ κ ^ T • 𝔼.E t (c (t + T)) -
      eulerCoef σ lam χ • ∑ j ∈ Finset.range T, v0 s σ lam χ κ ^ j • 𝔼.E t (i (t + j)) :=
  RANKCross.fg_iterate 𝔼 hi hc t T

/-- Bilbiie, Ch 4, p. 23: a cut `ε` in `i*_{t+T}` (horizon `N > T`, same terminal expectation)
raises `c_t` by `∂c_t/∂(-i*_{t+T}) · ε = σ(1-λ)/(1-λχ) v₀ᵀ ε` (Ch 2 `fg_response`). -/
theorem cz_response {s σ lam χ κ ε : ℝ} {c c' i i' : ℕ → Ω → ℝ} (hi : 𝔼.Adapted i)
    (hi' : 𝔼.Adapted i')
    (hc : ∀ t, c t = v0 s σ lam χ κ • 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • i t)
    (hc' : ∀ t, c' t = v0 s σ lam χ κ • 𝔼.E t (c' (t + 1)) - eulerCoef σ lam χ • i' t)
    {t T N : ℕ} (hTN : T < N)
    (hcut : ∀ j < N, i' (t + j) = i (t + j) - fun _ => if j = T then ε else 0)
    (hterm : 𝔼.E t (c' (t + N)) = 𝔼.E t (c (t + N))) :
    c' t - c t = fun _ => eulerCoef σ lam χ * v0 s σ lam χ κ ^ T * ε :=
  RANKCross.fg_response 𝔼 hi hi' hc hc' hTN hcut hterm

/-- Bilbiie, Ch 4, p. 23: for `a > 0` and `ε > 0` the response `a vᵀ ε` is strictly decreasing in
the horizon `T` iff `0 < v < 1`: the forward-guidance puzzle is solved exactly then. -/
theorem cz_strictAnti_iff {a v ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    StrictAnti (fun T : ℕ => a * v ^ T * ε) ↔ 0 < v ∧ v < 1 := by
  have hae : 0 < a * ε := mul_pos ha hε
  constructor
  · intro h
    have h1 := h (Nat.lt_succ_self 0)
    have h2 := h (Nat.lt_succ_self 1)
    simp only [pow_zero, pow_one] at h1 h2
    have hv1 : v < 1 := by nlinarith
    refine ⟨?_, hv1⟩
    by_contra hc
    nlinarith [mul_nonneg (mul_nonneg hae.le (not_lt.mp hc |> neg_nonneg.mpr)) (by linarith :
      (0 : ℝ) ≤ 1 - v)]
  · rintro ⟨hv0, hv1⟩ m n hmn
    have := pow_lt_pow_right_of_lt_one₀ hv0 hv1 hmn
    simp only
    nlinarith

/-- Bilbiie, Ch 4, p. 23: `v₀` is the coefficient of the one-equation model under a peg
(`φ = 0`), so curing the puzzle and determinacy under a peg are the same condition. -/
theorem cz_v0_peg (s σ lam χ κ : ℝ) :
    delta s lam χ + κ * eulerCoef σ lam χ = v0 s σ lam χ κ := rfl

/-- Bilbiie, Ch 4, p. 23: `v₀ = 1 + [(χ-1)(1-s) + σκ(1-λ)]/(1-λχ)`. -/
theorem cz_v0_eq (s σ lam χ κ : ℝ) :
    v0 s σ lam χ κ = 1 + ((χ - 1) * (1 - s) + σ * κ * (1 - lam)) / (1 - lam * χ) := by
  unfold v0 delta eulerCoef
  field_simp
  ring

/-- Bilbiie, Ch 4, p. 23 (an exact iff; the book says "sufficient"): for `s ≤ 1`, `λ < 1`,
`λχ < 1` and `σκ ≥ 0`, the puzzle is cured (`v₀ < 1`) iff there is risk (`s < 1`) and
`χ < 1 - σκ(1-λ)/(1-s)`. -/
theorem cz_v0_lt_one_iff {s σ lam χ κ : ℝ} (hs : s ≤ 1) (hlam : lam < 1) (hlc : lam * χ < 1)
    (hσκ : 0 ≤ σ * κ) :
    v0 s σ lam χ κ < 1 ↔ s < 1 ∧ χ < 1 - σ * κ * (1 - lam) / (1 - s) := by
  have hK : 0 < 1 - lam * χ := by linarith
  rw [cz_v0_eq, add_lt_iff_neg_left, div_neg_iff]
  have hm : 0 ≤ σ * κ * (1 - lam) := mul_nonneg hσκ (by linarith)
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith
    · rcases hs.lt_or_eq with hs1 | hs1
      · refine ⟨hs1, ?_⟩
        have h1 : 0 < 1 - s := by linarith
        rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ h1]
        linarith
      · subst hs1
        simp at h
        linarith
  · rintro ⟨hs1, h⟩
    have h1 : 0 < 1 - s := by linarith
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ h1] at h
    exact Or.inr ⟨by linarith, hK⟩

/-- Bilbiie, Ch 4, p. 23: with `σκ > 0`, `λ < 1` and risk `s < 1`, the bound
`1 - σκ(1-λ)/(1-s)` is below one. -/
theorem cz_bound_lt_one {s σ lam κ : ℝ} (hσκ : 0 < σ * κ) (hlam : lam < 1) (hs : s < 1) :
    1 - σ * κ * (1 - lam) / (1 - s) < 1 := by
  have : 0 < σ * κ * (1 - lam) / (1 - s) :=
    div_pos (mul_pos hσκ (by linarith)) (by linarith)
  linarith

/-- Bilbiie, Ch 4, pp. 23–24 (the Catch-22, corrected wording): under the maintained signs, the
forward-guidance puzzle can be cured only with procyclical inequality: `v₀ < 1` implies
`χ < 1`. -/
theorem cz_cure_needs_procyclical {s σ lam χ κ : ℝ} (hs : s ≤ 1) (hlam : lam < 1)
    (hlc : lam * χ < 1) (hσκ : 0 ≤ σ * κ) (hv : v0 s σ lam χ κ < 1) : χ < 1 := by
  obtain ⟨hs1, h⟩ := (cz_v0_lt_one_iff hs hlam hlc hσκ).mp hv
  have : 0 ≤ σ * κ * (1 - lam) / (1 - s) := div_nonneg (mul_nonneg hσκ (by linarith))
    (by linarith)
  linarith

/-- Bilbiie, Ch 4, pp. 23–24 (the Catch-22): countercyclical inequality (`χ ≥ 1`, needed for
amplification) never cures the puzzle (`v₀ ≥ 1`); p. 24's "sufficient countercyclical
inequality" should read procyclical. -/
theorem cz_catch22 {s σ lam χ κ : ℝ} (hs : s ≤ 1) (hlam : lam < 1) (hlc : lam * χ < 1)
    (hσκ : 0 ≤ σ * κ) (hχ : 1 ≤ χ) : 1 ≤ v0 s σ lam χ κ := by
  by_contra h
  have := cz_cure_needs_procyclical hs hlam hlc hσκ (not_le.mp h)
  linarith

/-- Bilbiie, Ch 4, p. 24: procyclical inequality alone is not enough: with `s = 1/2`, `λ = 0`,
`χ = 1/2`, `σ = κ = 1`, `v₀ = 7/4 > 1`. -/
theorem cz_procyclical_not_sufficient : 1 < v0 (1 / 2) 1 0 (1 / 2) 1 := by
  norm_num [v0, delta, eulerCoef]

/-- Bilbiie, Ch 4, fn 10, p. 24 (McKay–Nakamura–Steinsson): with i.i.d. unemployment risk
(`1 - s = λ`, `mk_iid`) and fixed income in the low state (`χ = 0`), for `0 < λ < 1` and
`σκ ≥ 0`, the puzzle is cured iff `σκ(1-λ) < λ`. -/
theorem cz_mns {σ lam κ : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (hσκ : 0 ≤ σ * κ) :
    v0 (1 - lam) σ lam 0 κ < 1 ↔ σ * κ * (1 - lam) < lam := by
  rw [cz_v0_lt_one_iff (by linarith) hl1 (by simp) hσκ]
  simp only [sub_sub_cancel]
  constructor
  · rintro ⟨-, h⟩
    rw [lt_sub_iff_add_lt, zero_add, div_lt_one hl0] at h
    exact h
  · intro h
    refine ⟨by linarith, ?_⟩
    rw [lt_sub_iff_add_lt, zero_add, div_lt_one hl0]
    exact h

/-- Bilbiie, Ch 4, pp. 24–25: with cyclical risk and fixed prices, the coefficient `δ̃ + η` is
below one iff `η < 1 - δ̃`. -/
theorem cz_risk_cure_iff (Dt η : ℝ) : Dt + η < 1 ↔ η < 1 - Dt := by
  constructor <;> intro h <;> linarith

/-- Bilbiie, Ch 4, p. 25: with countercyclical inequality (`χ > 1`, so `δ̃ > 1` when `1-s̃ > 0`
and `λχ < 1`), the cure `δ̃ + η < 1` needs `η < 1 - δ̃ < 0`: procyclical risk. -/
theorem cz_risk_cure_needs_procyclical {s lam χ G η : ℝ} (hst : 0 < 1 - sTilde s G)
    (hlc : lam * χ < 1) (hχ : 1 < χ) (hc : deltaTilde s lam χ G + η < 1) :
    1 < deltaTilde s lam χ G ∧ η < 0 := by
  have h : 1 < deltaTilde s lam χ G := by
    unfold deltaTilde
    have : 0 < (χ - 1) * (1 - sTilde s G) / (1 - lam * χ) :=
      div_pos (mul_pos (by linarith) hst) (by linarith)
    linarith
  exact ⟨h, by linarith⟩

/-- Bilbiie, Ch 4, p. 25: for any `χ`, sufficiently procyclical risk cures the puzzle: with
`Γ > 1` (`G > 1`) and the maintained signs there is a threshold `ē` such that every
`s_Y Y < ē` gives `δ̃ + η < 1`. -/
theorem cz_risk_cure_exists {s σ lam χ G : ℝ} (hs1 : s < 1) (hG : 1 < G) (hσ : 0 < σ)
    (hlam : lam < 1) (hlc : lam * χ < 1) :
    ∃ eb : ℝ, ∀ e < eb, deltaTilde s lam χ G + eta e s σ lam χ G < 1 := by
  set K := 1 / (1 - s) * (1 - G⁻¹) * (1 - sTilde s G) * σ * (1 - lam) / (1 - lam * χ)
  have hK : 0 < K := cr_eta_coef_pos hs1 hG hσ hlam hlc
  refine ⟨(1 - deltaTilde s lam χ G) / K, fun e he => ?_⟩
  rw [cr_eta_eq_mul]
  rw [lt_div_iff₀ hK] at he
  linarith

/-- Bilbiie, Ch 4, eq. (3), p. 25: when the probability of becoming constrained depends on
today's output, `c_t = δ̃ E_t c_{t+1} + η c_t - a r_t`, which (for `η ≠ 1`) is
`c_t = δ̃/(1-η) E_t c_{t+1} - a/(1-η) r_t`. -/
theorem eq_4_3 {Dt η a c Ec r : ℝ} (hη : 1 - η ≠ 0) :
    c = Dt * Ec + η * c - a * r ↔ c = Dt / (1 - η) * Ec - a / (1 - η) * r := by
  constructor
  · intro h
    field_simp
    linear_combination h
  · intro h
    have h' : (1 - η) * c = Dt * Ec - a * r := by rw [h]; field_simp
    linear_combination h'

/-- Bilbiie, Ch 4, p. 25: with `1 - η > 0`, eq. (3) discounts (`δ̃/(1-η) < 1`) iff
`δ̃ < 1 - η`, and amplifies relative to RANK (`a/(1-η) > σ`, `σ > 0`) iff
`1 - η < (1-λ)/(1-λχ)`. -/
theorem cz_eq3_conditions {Dt η σ lam χ : ℝ} (hη : 0 < 1 - η) (hσ : 0 < σ)
    (hlc : 1 - lam * χ ≠ 0) :
    (Dt / (1 - η) < 1 ↔ Dt < 1 - η) ∧
      (σ < eulerCoef σ lam χ / (1 - η) ↔ 1 - η < (1 - lam) / (1 - lam * χ)) := by
  refine ⟨div_lt_one hη, ?_⟩
  rw [lt_div_iff₀ hη]
  have : eulerCoef σ lam χ = σ * ((1 - lam) / (1 - lam * χ)) := by
    unfold eulerCoef; field_simp
  rw [this]
  exact mul_lt_mul_iff_of_pos_left hσ

/-- Bilbiie, Ch 4, p. 25 (an iff where the book writes `⟹`): for `λχ ≠ 1`,
`δ̃ < 1 - η` and `1 - η < (1-λ)/(1-λχ)` iff
`η ∈ (λ(1-χ)/(1-λχ), (1-χ)(1-s̃)/(1-λχ))`. -/
theorem cz_resolved_iff {s lam χ G η : ℝ} (hlc : 1 - lam * χ ≠ 0) :
    (deltaTilde s lam χ G < 1 - η ∧ 1 - η < (1 - lam) / (1 - lam * χ)) ↔
      lam * (1 - χ) / (1 - lam * χ) < η ∧
        η < (1 - χ) * (1 - sTilde s G) / (1 - lam * χ) := by
  have e1 : 1 - deltaTilde s lam χ G = (1 - χ) * (1 - sTilde s G) / (1 - lam * χ) := by
    unfold deltaTilde; field_simp; ring
  have e2 : 1 - (1 - lam) / (1 - lam * χ) = lam * (1 - χ) / (1 - lam * χ) := by
    field_simp; ring
  rw [← e1, ← e2]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Bilbiie, Ch 4, p. 25: on the resolving interval (with `1 - s̃ > 0`, `λχ < 1`),
`η < 0` (procyclical risk) when inequality is countercyclical (`χ > 1`), and `η > 0`
(countercyclical risk) when inequality is procyclical (`χ < 1`) and `λ > 0`. -/
theorem cz_interval_signs {s lam χ G η : ℝ} (hst : 0 < 1 - sTilde s G)
    (hlc : lam * χ < 1)
    (hI : lam * (1 - χ) / (1 - lam * χ) < η ∧ η < (1 - χ) * (1 - sTilde s G) / (1 - lam * χ)) :
    (1 < χ → η < 0) ∧ (χ < 1 → 0 < lam → 0 < η) := by
  have hK : 0 < 1 - lam * χ := by linarith
  refine ⟨fun hχ => ?_, fun hχ hl => ?_⟩
  · have : (1 - χ) * (1 - sTilde s G) / (1 - lam * χ) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hst) hK
    linarith [hI.2]
  · have : 0 < lam * (1 - χ) / (1 - lam * χ) := div_pos (mul_pos hl (by linarith)) hK
    linarith [hI.1]

/-- Bilbiie, Ch 4, p. 25: the resolving interval is nonempty iff `(1-χ)(1-s̃-λ) > 0` (for
`λχ < 1`); in particular it is empty in the Campbell–Mankiw case `χ = 1`. -/
theorem cz_interval_nonempty_iff {s lam χ G : ℝ} (hlc : lam * χ < 1) :
    lam * (1 - χ) / (1 - lam * χ) < (1 - χ) * (1 - sTilde s G) / (1 - lam * χ) ↔
      0 < (1 - χ) * (1 - sTilde s G - lam) := by
  have hK : 0 < 1 - lam * χ := by linarith
  rw [div_lt_div_iff_of_pos_right hK]
  constructor <;> intro h <;> linarith

end Bilbiie.THANK
