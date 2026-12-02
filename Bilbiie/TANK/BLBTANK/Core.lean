/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import KeynesianStickyPrices.Expectations
import BLBRANKCross.KeynesianCross

/-!
# The TANK core: `λ`, `χ`, the saver/hand-to-mouth split, the aggregate Euler equation

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 3, pp. 2–12. This module holds the objects
of the two-agent New Keynesian (TANK) model that later chapters reuse, under generic names:

* `chi ϕ τD lam = 1 + ϕ(1 - τ^D/λ)`, the elasticity of hand-to-mouth income to aggregate
  income (p. 5); `zeta ϕ σ = ϕ/(ϕ + σ⁻¹)`, the elasticity of hand-to-mouth consumption to a
  transfer (p. 15, the book's `1/(1+(ϕσ)⁻¹)`, written so that it is also right at `ϕ = 0`);
* `saverCoef lam χ = (1-λχ)/(1-λ)` (p. 6), `ineqCoef lam χ = (1-χ)/(1-λ)` (eq. (1), p. 6);
* `eulerCoef σ lam χ = σ(1-λ)/(1-λχ)`, the interest-rate elasticity of the aggregate Euler
  equation (p. 8);
* the NK-cross objects with persistence `p` (pp. 11–12): `peSlope = ω`, `peShift = Ω_D`,
  `totalEffect = Ω`.

Here `lam` stands for the book's `λ` (a reserved token in Lean) and `ϕ` for the inverse Frisch
elasticity. Rational expectations are the `ExpectationSystem` of the Cochrane
`KeynesianStickyPrices` project (linear, monotone, constant-preserving operators `E_t` with the
law of iterated expectations), as in the Ch 2 project `BLBRANKCross`.

## Main results

* `core_lam_mul_chi`, `core_chi_eq_one_iff`, `core_one_lt_chi_iff`, `core_chi_lt_one_iff`
  (pp. 5–8): `λχ = λ(1+ϕ) - ϕτ^D`; `χ = 1` iff `ϕ = 0` or `τ^D = λ`; `χ > 1` iff `τ^D < λ`.
* `core_saver_split` (p. 6): `c^S = (1-λχ)/(1-λ) c`.
* `core_agg_euler_iff` (p. 8, p. 16): given the split `c^H = χ c + s`, the saver Euler equation
  holds iff the aggregate Euler equation
  `c_t = E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t + λ/(1-λχ) (s_t - E_t s_{t+1})` does.
* `core_eulerCoef_pos_iff`, `core_eulerCoef_neg_iff` (p. 8 fn 4, p. 13): the elasticity is
  positive iff `λχ < 1`, negative iff `λχ > 1`.
* `core_pe_curve` (p. 11, p. 16): the saver consumption function aggregates to the TANK PE curve
  `c_t = [1-β(1-λχ)] ŷ_t - (1-λ)βσ r_t + β(1-λχ) E_t c_{t+1} + βλ(s_t - E_t s_{t+1})`.
* `core_peSlope_eq_kc`, `core_peShift_eq_kc`, `core_totalEffect_eq_kc` (pp. 11–12): the TANK
  NK cross is the RANK cross of Ch 2 with discount factor `β(1-λχ)` and elasticity
  `σ(1-λ)/(1-λχ)`; `core_totalEffect_eq_div`: `Ω = Ω_D/(1-ω)`; `core_rank`: `λ = 0` is RANK.
-/

namespace Bilbiie.TANK

open Cochrane.KeynesianStickyPrices

/-- Bilbiie, Ch 3, p. 5: the elasticity of hand-to-mouth income (and consumption) to aggregate
income, `χ = 1 + ϕ(1 - τ^D/λ)`. -/
noncomputable def chi (ϕ τD lam : ℝ) : ℝ := 1 + ϕ * (1 - τD / lam)

/-- Bilbiie, Ch 3, p. 15: the elasticity of hand-to-mouth consumption to a transfer,
`ζ = 1/(1 + (ϕσ)⁻¹)`, written as `ϕ/(ϕ + σ⁻¹)` (equal for `ϕσ ≠ 0`, see `core_zeta_eq`). -/
noncomputable def zeta (ϕ σ : ℝ) : ℝ := ϕ / (ϕ + σ⁻¹)

/-- Bilbiie, Ch 3, p. 6: the elasticity of saver consumption to aggregate income,
`(1-λχ)/(1-λ)`. -/
noncomputable def saverCoef (lam χ : ℝ) : ℝ := (1 - lam * χ) / (1 - lam)

/-- Bilbiie, Ch 3, eq. (1), p. 6: the elasticity of income inequality `y^S - y^H` to aggregate
income, `(1-χ)/(1-λ)`. -/
noncomputable def ineqCoef (lam χ : ℝ) : ℝ := (1 - χ) / (1 - lam)

/-- Bilbiie, Ch 3, p. 8: the real-rate elasticity of the TANK aggregate Euler equation,
`σ(1-λ)/(1-λχ)`. -/
noncomputable def eulerCoef (σ lam χ : ℝ) : ℝ := σ * (1 - lam) / (1 - lam * χ)

/-- Bilbiie, Ch 3, p. 12: the slope of the TANK PE curve (the aggregate MPC, the indirect share),
`ω = (1 - β(1-λχ))/(1 - βp(1-λχ))`. -/
noncomputable def peSlope (β p lam χ : ℝ) : ℝ :=
  (1 - β * (1 - lam * χ)) / (1 - β * p * (1 - lam * χ))

/-- Bilbiie, Ch 3, p. 12: the shift of the TANK PE curve (the direct effect),
`Ω_D = σβ(1-λ)/(1 - βp(1-λχ))`. -/
noncomputable def peShift (σ β p lam χ : ℝ) : ℝ :=
  σ * β * (1 - lam) / (1 - β * p * (1 - lam * χ))

/-- Bilbiie, Ch 3, p. 11: the total effect of a real-rate cut of persistence `p`,
`Ω = σ/(1-p) · (1-λ)/(1-λχ)`. -/
noncomputable def totalEffect (σ p lam χ : ℝ) : ℝ := σ / (1 - p) * ((1 - lam) / (1 - lam * χ))

/-- Bilbiie, Ch 3, pp. 7–8: `λχ = λ(1+ϕ) - ϕτ^D` (for `λ ≠ 0`); at fixed `τ^D`, `λχ` is affine
in `λ` with slope `1+ϕ`. -/
theorem core_lam_mul_chi {ϕ τD lam : ℝ} (hlam : lam ≠ 0) :
    lam * chi ϕ τD lam = lam * (1 + ϕ) - ϕ * τD := by
  unfold chi; field_simp; ring

/-- Bilbiie, Ch 3, pp. 7–8: the Campbell–Mankiw benchmark `χ = 1` obtains exactly when `ϕ = 0`
(infinitely elastic labour supply) or `τ^D = λ` (uniform redistribution of profits). -/
theorem core_chi_eq_one_iff {ϕ τD lam : ℝ} (hlam : lam ≠ 0) :
    chi ϕ τD lam = 1 ↔ ϕ = 0 ∨ τD = lam := by
  unfold chi
  constructor
  · intro h
    have h' : ϕ * (1 - τD / lam) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact Or.inl h0
    · right
      have : τD / lam = 1 := by linarith
      rwa [div_eq_one_iff_eq hlam] at this
  · rintro (h | h)
    · rw [h]; ring
    · rw [h, div_self hlam]; ring

/-- Bilbiie, Ch 3, p. 7: with an upward-sloping labour supply (`ϕ > 0`) and `λ > 0`,
`χ > 1` iff `τ^D < λ`. -/
theorem core_one_lt_chi_iff {ϕ τD lam : ℝ} (hϕ : 0 < ϕ) (hlam : 0 < lam) :
    1 < chi ϕ τD lam ↔ τD < lam := by
  unfold chi
  rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_left hϕ, sub_pos, div_lt_one hlam]

/-- Bilbiie, Ch 3, p. 7: with `ϕ > 0` and `λ > 0`, `χ < 1` iff `τ^D > λ` ("sufficiently
redistributive" fiscal policy). -/
theorem core_chi_lt_one_iff {ϕ τD lam : ℝ} (hϕ : 0 < ϕ) (hlam : 0 < lam) :
    chi ϕ τD lam < 1 ↔ lam < τD := by
  unfold chi
  constructor
  · intro h
    have h1 : ϕ * (1 - τD / lam) < 0 := by linarith
    have h2 : 1 - τD / lam < 0 := by
      by_contra hc
      linarith [mul_nonneg hϕ.le (not_lt.mp hc)]
    rw [sub_neg, one_lt_div hlam] at h2
    exact h2
  · intro h
    have h2 : 1 - τD / lam < 0 := by rw [sub_neg, one_lt_div hlam]; exact h
    nlinarith

/-- Bilbiie, Ch 3, p. 15: `ϕ/(ϕ + σ⁻¹) = 1/(1 + (ϕσ)⁻¹)` when `ϕ ≠ 0`, `σ ≠ 0` and
`ϕσ + 1 ≠ 0`. -/
theorem core_zeta_eq {ϕ σ : ℝ} (hϕ : ϕ ≠ 0) (hσ : σ ≠ 0) (h1 : ϕ * σ + 1 ≠ 0) :
    zeta ϕ σ = 1 / (1 + (ϕ * σ)⁻¹) := by
  have h2 : ϕ + σ⁻¹ ≠ 0 := by
    intro h
    apply h1
    field_simp at h
    linear_combination h
  unfold zeta
  field_simp

/-- Bilbiie, Ch 3, p. 6: substituting `c^H = χ c` into `c = λc^H + (1-λ)c^S` gives
`c^S = (1-λχ)/(1-λ) c` (for `λ ≠ 1`). -/
theorem core_saver_split {lam χ c cH cS : ℝ} (hlam : lam ≠ 1) (hagg : c = lam * cH + (1 - lam) * cS)
    (hH : cH = χ * c) : cS = saverCoef lam χ * c := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  unfold saverCoef
  field_simp
  rw [hH] at hagg
  linear_combination -hagg

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 3, p. 8 and p. 16: with `c_t = λc^H_t + (1-λ)c^S_t` and hand-to-mouth
consumption `c^H_t = χ c_t + s_t` (`s` the part not proportional to aggregate consumption, e.g.
fiscal transfers), the saver Euler equation `c^S_t = E_t c^S_{t+1} - σ r_t` holds at every date
iff the aggregate Euler equation
`c_t = E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t + λ/(1-λχ) (s_t - E_t s_{t+1})` does (`λ ≠ 1`,
`λχ ≠ 1`). -/
theorem core_agg_euler_iff {σ lam χ : ℝ} (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0)
    {c cH cS s r : ℕ → Ω → ℝ} (hagg : ∀ t, c t = lam • cH t + (1 - lam) • cS t)
    (hH : ∀ t, cH t = χ • c t + s t) :
    (∀ t, cS t = 𝔼.E t (cS (t + 1)) - σ • r t) ↔
      ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t +
        (lam / (1 - lam * χ)) • (s t - 𝔼.E t (s (t + 1))) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have hS : ∀ u, cS u = (1 - lam)⁻¹ • ((1 - lam * χ) • c u - lam • s u) := by
    intro u
    funext ω
    have ha := congrFun (hagg u) ω
    have hh := congrFun (hH u) ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha hh ⊢
    field_simp
    rw [hh] at ha
    linear_combination -ha
  have hE : ∀ t, 𝔼.E t (cS (t + 1)) =
      (1 - lam)⁻¹ • ((1 - lam * χ) • 𝔼.E t (c (t + 1)) - lam • 𝔼.E t (s (t + 1))) := by
    intro t
    rw [hS (t + 1), map_smul, map_sub, map_smul, map_smul]
  refine forall_congr' fun t => ?_
  rw [hS t, hE t, funext_iff, funext_iff]
  refine forall_congr' fun ω => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eulerCoef]
  constructor
  · intro h
    field_simp at h ⊢
    linear_combination h
  · intro h
    field_simp at h ⊢
    linear_combination h

/-- Bilbiie, Ch 3, p. 8: in RANK (`λ = 0`) the aggregate Euler elasticity is `σ`. -/
theorem core_eulerCoef_zero (σ χ : ℝ) : eulerCoef σ 0 χ = σ := by
  simp [eulerCoef]

/-- Bilbiie, Ch 3, p. 8, fn 4: for `σ > 0` and `λ < 1`, the aggregate Euler elasticity is
positive (rate cuts raise consumption) iff `λχ < 1`. -/
theorem core_eulerCoef_pos_iff {σ lam χ : ℝ} (hσ : 0 < σ) (hlam : lam < 1) :
    0 < eulerCoef σ lam χ ↔ lam * χ < 1 := by
  have hnum : 0 < σ * (1 - lam) := mul_pos hσ (by linarith)
  unfold eulerCoef
  constructor
  · intro h
    by_contra hc
    have : σ * (1 - lam) / (1 - lam * χ) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hnum.le (by linarith [not_lt.mp hc])
    linarith
  · intro h
    exact div_pos hnum (by linarith)

/-- Bilbiie, Ch 3, p. 13: for `σ > 0` and `λ < 1`, the aggregate Euler elasticity is negative
(inverted aggregate-demand logic: a higher real rate raises consumption) iff `λχ > 1`. -/
theorem core_eulerCoef_neg_iff {σ lam χ : ℝ} (hσ : 0 < σ) (hlam : lam < 1) :
    eulerCoef σ lam χ < 0 ↔ 1 < lam * χ := by
  have hnum : 0 < σ * (1 - lam) := mul_pos hσ (by linarith)
  unfold eulerCoef
  constructor
  · intro h
    by_contra hc
    have : 0 ≤ σ * (1 - lam) / (1 - lam * χ) := div_nonneg hnum.le (by linarith [not_lt.mp hc])
    linarith
  · intro h
    exact div_neg_of_pos_of_neg hnum (by linarith)

/-- Bilbiie, Ch 3, p. 11 and p. 16 (derivation "in the Appendix", not available; done here):
the saver consumption function `c^S_t = (1-β) y^S_t - σβ r_t + β E_t c^S_{t+1}`, aggregation
`c = λc^H + (1-λ)c^S`, `ŷ = λy^H + (1-λ)y^S`, hand-to-mouth consumption `c^H_t = y^H_t`
with `c^H_t = χ ŷ_t + s_t` today and `E_t c^H_{t+1} = χ E_t c_{t+1} + E_t s_{t+1}` tomorrow
give the TANK PE curve
`c_t = [1-β(1-λχ)] ŷ_t - (1-λ)βσ r_t + β(1-λχ) E_t c_{t+1} + βλ(s_t - E_t s_{t+1})`. -/
theorem core_pe_curve {σ β lam χ : ℝ} {c cH cS yhat yH yS s r : ℕ → Ω → ℝ} {t : ℕ}
    (hS : cS t = (1 - β) • yS t - (σ * β) • r t + β • 𝔼.E t (cS (t + 1)))
    (hagg : ∀ u, c u = lam • cH u + (1 - lam) • cS u)
    (hy : yhat t = lam • yH t + (1 - lam) • yS t) (hHy : cH t = yH t)
    (hH : cH t = χ • yhat t + s t)
    (hH1 : 𝔼.E t (cH (t + 1)) = χ • 𝔼.E t (c (t + 1)) + 𝔼.E t (s (t + 1))) :
    c t = (1 - β * (1 - lam * χ)) • yhat t - ((1 - lam) * β * σ) • r t +
      (β * (1 - lam * χ)) • 𝔼.E t (c (t + 1)) + (β * lam) • (s t - 𝔼.E t (s (t + 1))) := by
  have hE : 𝔼.E t (c (t + 1)) = lam • 𝔼.E t (cH (t + 1)) + (1 - lam) • 𝔼.E t (cS (t + 1)) := by
    rw [hagg (t + 1), map_add, map_smul, map_smul]
  funext ω
  have e1 := congrFun hS ω
  have e2 := congrFun (hagg t) ω
  have e3 := congrFun hy ω
  have e4 := congrFun hHy ω
  have e5 := congrFun hH ω
  have e6 := congrFun hH1 ω
  have e7 := congrFun hE ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3 e4 e5 e6 e7 ⊢
  linear_combination e2 + (1 - lam) * e1 - (1 - β) * e3 - β * e7 + (1 - β) * lam * e4 +
    β * lam * e5 - β * lam * e6

/-- Bilbiie, Ch 3, p. 12: the TANK PE slope is the RANK slope of Ch 2 at the effective discount
factor `β(1-λχ)`: `ω = (1-β')/(1-β'p)` with `β' = β(1-λχ)`. -/
theorem core_peSlope_eq_kc (β p lam χ : ℝ) :
    peSlope β p lam χ = RANKCross.kc_omega (β * (1 - lam * χ)) p := by
  unfold peSlope RANKCross.kc_omega
  ring_nf

/-- Bilbiie, Ch 3, p. 12: the TANK PE shift is the RANK shift of Ch 2 at the effective discount
factor `β(1-λχ)` and the aggregate Euler elasticity `σ(1-λ)/(1-λχ)` (for `λχ ≠ 1`). -/
theorem core_peShift_eq_kc {σ β p lam χ : ℝ} (hlc : 1 - lam * χ ≠ 0) :
    peShift σ β p lam χ =
      RANKCross.kc_OmegaD (eulerCoef σ lam χ) (β * (1 - lam * χ)) p := by
  unfold peShift RANKCross.kc_OmegaD eulerCoef
  rw [show β * (1 - lam * χ) * p = β * p * (1 - lam * χ) by ring]
  field_simp

/-- Bilbiie, Ch 3, p. 11: the TANK total effect is the RANK total multiplier of Ch 2 at the
effective discount factor `β(1-λχ)` and elasticity `σ(1-λ)/(1-λχ)`; in particular it equals
`σ(1-λ)/(1-λχ)/(1-p)` (Ch 2 `kc_Omega_eq`). -/
theorem core_totalEffect_eq_kc {σ β p lam χ : ℝ} (hβ : β ≠ 0) (hlc : 1 - lam * χ ≠ 0)
    (hp : p ≠ 1) (hβp : 1 - β * p * (1 - lam * χ) ≠ 0) :
    totalEffect σ p lam χ =
      RANKCross.kc_Omega (eulerCoef σ lam χ) (β * (1 - lam * χ)) p := by
  have hp' : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  rw [RANKCross.kc_Omega_eq (mul_ne_zero hβ hlc) hp
    (by rw [show β * (1 - lam * χ) * p = β * p * (1 - lam * χ) by ring]; exact hβp)]
  unfold totalEffect eulerCoef
  field_simp

/-- Bilbiie, Ch 3, pp. 11–12: the TANK NK cross: the total effect is the shift divided by one
minus the slope, `Ω = Ω_D/(1-ω)`. -/
theorem core_totalEffect_eq_div {σ β p lam χ : ℝ} (hβ : β ≠ 0) (hlc : 1 - lam * χ ≠ 0)
    (hp : p ≠ 1) (hβp : 1 - β * p * (1 - lam * χ) ≠ 0) :
    totalEffect σ p lam χ = peShift σ β p lam χ / (1 - peSlope β p lam χ) := by
  rw [core_totalEffect_eq_kc hβ hlc hp hβp, core_peShift_eq_kc hlc, core_peSlope_eq_kc]
  rfl

/-- Bilbiie, Ch 3, pp. 8–11: with no hand-to-mouth agents (`λ = 0`) every TANK object is its
RANK counterpart of Ch 2: `ω`, `Ω_D` as in Ch 2, `Ω = σ/(1-p)` and the Euler elasticity `σ`. -/
theorem core_rank (σ β p χ : ℝ) :
    peSlope β p 0 χ = RANKCross.kc_omega β p ∧ peShift σ β p 0 χ = RANKCross.kc_OmegaD σ β p ∧
      totalEffect σ p 0 χ = σ / (1 - p) ∧ eulerCoef σ 0 χ = σ := by
  refine ⟨?_, ?_, ?_, core_eulerCoef_zero σ χ⟩ <;>
    simp [peSlope, peShift, totalEffect, RANKCross.kc_omega, RANKCross.kc_OmegaD]

end Bilbiie.TANK
