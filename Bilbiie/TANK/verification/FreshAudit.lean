import KeynesianStickyPrices.Expectations
import BLBRANKCross.KeynesianCross
import Mathlib.Analysis.SpecificLimits.Basic
import BLBRANKCross.ConsumptionFunction
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Basic.Sign.Basic
import KeynesianStickyPrices.ForwardSolution
import BLBRANKCross.ForwardGuidance
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Deriving aggregate demand in TANK

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 3, "Two-Agent New Keynesian Model" and
"Deriving Aggregate Demand in TANK", pp. 2–8, Table 1. From the log-linear equilibrium conditions
(the hand-to-mouth budget `c^H = w + n^H + (τ^D/λ) d`, labour supply `ϕ n^j = w - σ⁻¹ c^j`,
profits `d = -w`, goods and labour market clearing and `y = n`) the hand-to-mouth consume
`c^H = χ y` with `χ = 1 + ϕ(1 - τ^D/λ)`, the savers `c^S = (1-λχ)/(1-λ) y`, and income
inequality is `γ^y = (1-χ)/(1-λ) y` (eq. (1)).

## Main results

* `ad_agg_labour`, `ad_wage` (p. 4): the aggregate labour supply `ϕ n = w - σ⁻¹ c` and
  `w = (ϕ + σ⁻¹) c`.
* `ad_profits_countercyclical` (p. 3, correction): `d = -(ϕ+σ⁻¹) c`, so profits are
  countercyclical (the book prints "procyclical").
* `ad_hand_to_mouth_budget`, `ad_cH_eq_chi` (p. 5): `(1+(ϕσ)⁻¹) c^H = (1 - τ^D/λ + ϕ⁻¹) w` and
  `c^H = y^H = χ y`; the second needs only `ϕ + σ⁻¹ ≠ 0`, so it also covers `ϕ = 0`.
* `ad_cS_eq`, `eq_3_1` (p. 6): `c^S = (1-λχ)/(1-λ) y` and `γ^y = (1-χ)/(1-λ) y`.
* `ad_saverCoef_lt_one_iff`, `ad_countercyclical_iff`, `ad_procyclical_iff` (p. 6): the saver
  elasticity is below one iff `χ > 1`; inequality is countercyclical iff `χ > 1`, procyclical iff
  `χ < 1`.
* `ad_chi_strictAnti` (p. 7): `χ` falls strictly with the profit tax `τ^D` when `ϕ > 0`.
* `ad_campbell_mankiw` (pp. 7–8): at `χ = 1` both types move one-for-one and `γ^y = 0`.
* `ad_chi_neg_example` (p. 6): `χ` need not be positive (`ϕ = 2`, `τ^D = 1`, `λ = 1/2` give
  `χ = -1`).

## Departures

* p. 3: "profits will be procyclical" should be countercyclical (`ad_profits_countercyclical`).
* p. 5: the book divides by `ϕ`; `ad_cH_eq_chi` holds whenever `ϕ + σ⁻¹ ≠ 0`, including the
  Campbell–Mankiw case `ϕ = 0` discussed on p. 8.
-/

namespace Bilbiie.TANK

/-- Bilbiie, Ch 3, p. 4: aggregating the labour supplies `ϕ n^j = w - σ⁻¹ c^j` with weights
`λ`, `1-λ` gives the aggregate labour supply `ϕ n = w - σ⁻¹ c`. -/
theorem ad_agg_labour {ϕ σ lam w c cH cS n nH nS : ℝ} (hH : ϕ * nH = w - σ⁻¹ * cH)
    (hS : ϕ * nS = w - σ⁻¹ * cS) (hc : c = lam * cH + (1 - lam) * cS)
    (hn : n = lam * nH + (1 - lam) * nS) : ϕ * n = w - σ⁻¹ * c := by
  rw [hn, hc]
  linear_combination lam * hH + (1 - lam) * hS

/-- Bilbiie, Ch 3, p. 4: with the aggregate labour supply and `y = c = n`, the real wage is
`w = (ϕ + σ⁻¹) c`. -/
theorem ad_wage {ϕ σ w c n y : ℝ} (hn : ϕ * n = w - σ⁻¹ * c) (hyc : y = c) (hyn : y = n) :
    w = (ϕ + σ⁻¹) * c := by
  rw [← hyn, hyc] at hn
  linear_combination -hn

/-- Bilbiie, Ch 3, p. 3 (corrected): profits `d = -w` with `w = (ϕ+σ⁻¹) c` are
`d = -(ϕ+σ⁻¹) c`; for `ϕ ≥ 0`, `σ > 0` the coefficient is negative, so profits are
countercyclical (the book says "procyclical"): they fall whenever consumption rises. -/
theorem ad_profits_countercyclical {ϕ σ w c d : ℝ} (hϕ : 0 ≤ ϕ) (hσ : 0 < σ) (hd : d = -w)
    (hw : w = (ϕ + σ⁻¹) * c) : d = -(ϕ + σ⁻¹) * c ∧ -(ϕ + σ⁻¹) < 0 ∧ (0 < c → d < 0) := by
  have hpos : 0 < ϕ + σ⁻¹ := add_pos_of_nonneg_of_pos hϕ (inv_pos.mpr hσ)
  refine ⟨by rw [hd, hw]; ring, by linarith, fun hc => ?_⟩
  rw [hd, hw]
  nlinarith

/-- Bilbiie, Ch 3, p. 5: substituting the labour supply `ϕ n^H = w - σ⁻¹ c^H` and profits
`d = -w` into the hand-to-mouth budget `c^H = w + n^H + (τ^D/λ) d` gives
`(1 + (ϕσ)⁻¹) c^H = (1 - τ^D/λ + ϕ⁻¹) w` (for `ϕ ≠ 0`). -/
theorem ad_hand_to_mouth_budget {ϕ σ τD lam w cH nH d : ℝ} (hϕ : ϕ ≠ 0)
    (hb : cH = w + nH + τD / lam * d) (hls : ϕ * nH = w - σ⁻¹ * cH) (hd : d = -w) :
    (1 + (ϕ * σ)⁻¹) * cH = (1 - τD / lam + ϕ⁻¹) * w := by
  have hinv : ϕ⁻¹ * ϕ = 1 := inv_mul_cancel₀ hϕ
  linear_combination hb + ϕ⁻¹ * hls + τD / lam * hd - nH * hinv

/-- Bilbiie, Ch 3, p. 5: the hand-to-mouth budget, their labour supply, `d = -w`, the
aggregate labour supply and `y = c = n` give `c^H = χ y` with `χ = 1 + ϕ(1 - τ^D/λ)`, whenever
`ϕ + σ⁻¹ ≠ 0` (in particular also for `ϕ = 0`, where the book's division by `ϕ` fails). -/
theorem ad_cH_eq_chi {ϕ σ τD lam w c cH nH n d y : ℝ} (hden : ϕ + σ⁻¹ ≠ 0)
    (hb : cH = w + nH + τD / lam * d) (hls : ϕ * nH = w - σ⁻¹ * cH) (hd : d = -w)
    (hn : ϕ * n = w - σ⁻¹ * c) (hyc : y = c) (hyn : y = n) : cH = chi ϕ τD lam * y := by
  have hw := ad_wage hn hyc hyn
  have key : (ϕ + σ⁻¹) * (cH - chi ϕ τD lam * y) = 0 := by
    rw [hyc]
    unfold chi
    rw [hd] at hb
    linear_combination ϕ * hb + hls + (1 + ϕ * (1 - τD / lam)) * hw
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hden
  · linarith

/-- Bilbiie, Ch 3, p. 6: with `c^H = χ y`, `c = y` and `c = λc^H + (1-λ)c^S`, savers consume
`c^S = (1-λχ)/(1-λ) y` (for `λ ≠ 1`). -/
theorem ad_cS_eq {lam χ c y cH cS : ℝ} (hlam : lam ≠ 1) (hc : c = lam * cH + (1 - lam) * cS)
    (hH : cH = χ * y) (hyc : y = c) : cS = saverCoef lam χ * y := by
  rw [hyc] at hH ⊢
  exact core_saver_split hlam hc hH

/-- Bilbiie, Ch 3, eq. (1), p. 6: since each type consumes its income (`y^j = c^j`),
income inequality is `γ^y = y^S - y^H = (1-χ)/(1-λ) y` (for `λ ≠ 1`). -/
theorem eq_3_1 {lam χ y yH yS : ℝ} (hlam : lam ≠ 1) (hH : yH = χ * y)
    (hS : yS = saverCoef lam χ * y) : yS - yH = ineqCoef lam χ * y := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  rw [hH, hS]
  unfold saverCoef ineqCoef
  field_simp
  ring

/-- Bilbiie, Ch 3, p. 6: for `0 < λ < 1`, the elasticity of saver consumption to aggregate
income is below one iff `χ > 1`. -/
theorem ad_saverCoef_lt_one_iff {lam χ : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    saverCoef lam χ < 1 ↔ 1 < χ := by
  unfold saverCoef
  rw [div_lt_one (by linarith)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Bilbiie, Ch 3, p. 6: for `λ < 1`, income inequality is countercyclical (`γ^y` falls with
`y`) iff `χ > 1`. -/
theorem ad_countercyclical_iff {lam χ : ℝ} (hlam : lam < 1) : ineqCoef lam χ < 0 ↔ 1 < χ := by
  unfold ineqCoef
  rw [div_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inr ⟨by linarith, by linarith⟩

/-- Bilbiie, Ch 3, p. 6: for `λ < 1`, income inequality is procyclical iff `χ < 1`. -/
theorem ad_procyclical_iff {lam χ : ℝ} (hlam : lam < 1) : 0 < ineqCoef lam χ ↔ χ < 1 := by
  unfold ineqCoef
  rw [div_pos_iff_of_pos_right (by linarith)]
  constructor <;> intro h <;> linarith

/-- Bilbiie, Ch 3, p. 7: with `ϕ > 0` and `λ > 0`, `χ` is strictly decreasing in the profit
tax `τ^D`: more redistribution of profits makes the hand-to-mouth internalise the fall in
profits. -/
theorem ad_chi_strictAnti {ϕ lam : ℝ} (hϕ : 0 < ϕ) (hlam : 0 < lam) :
    StrictAnti fun τD => chi ϕ τD lam := by
  intro a b hab
  unfold chi
  have : a / lam < b / lam := div_lt_div_of_pos_right hab hlam
  nlinarith

/-- Bilbiie, Ch 3, pp. 7–8: in the Campbell–Mankiw benchmark `χ = 1` both types' consumption
moves one-for-one with aggregate income and income inequality is acyclical (`λ ≠ 1`). -/
theorem ad_campbell_mankiw {lam : ℝ} (hlam : lam ≠ 1) :
    saverCoef lam 1 = 1 ∧ ineqCoef lam 1 = 0 := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  refine ⟨?_, by simp [ineqCoef]⟩
  unfold saverCoef
  rw [mul_one, div_self h1]

/-- Bilbiie, Ch 3, p. 6 (side condition): `χ` can be negative: `ϕ = 2`, `τ^D = 1`, `λ = 1/2`
give `χ = -1` (then `λχ = -1/2 < 1`). -/
theorem ad_chi_neg_example : chi 2 1 (1 / 2) = -1 ∧ (1 / 2 : ℝ) * chi 2 1 (1 / 2) < 1 := by
  unfold chi
  norm_num

end Bilbiie.TANK

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The aggregate Euler equation: the primitive "master equation" of TANK

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 3, "The Aggregate(d) Euler Equation", pp. 8–10.
Substituting `c^S = (1-λχ)/(1-λ) c` into the saver Euler equation gives the TANK aggregate Euler
equation `c_t = E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t`; written with consumption inequality
`γ = c^S - c^H` it is eq. (2), `c_t = E_t c_{t+1} - σ r_t - λ(γ_t - E_t γ_{t+1})`, which holds
whatever model determines inequality. Expectations are the `ExpectationSystem` of the Cochrane
`KeynesianStickyPrices` project.

## Main results

* `ae_aggregate_euler` (p. 8): given `c^H = χ c`, the saver Euler equation holds iff the
  aggregate Euler equation does.
* `eq_3_2` (p. 9): for any `c^H`, `c^S` with `c = λc^H + (1-λ)c^S` and `γ = c^S - c^H`, the saver
  Euler equation is equivalent to eq. (2) — no condition on `λ`, `χ` or on what determines `γ`.
* `ae_eq2_iff_euler` (p. 9): with the TANK inequality `γ = (1-χ)/(1-λ) c`, eq. (2) is the same
  equation as the aggregate Euler equation (`λ ≠ 1`, `λχ ≠ 1`).
* `ae_amplification_iff` (pp. 9–10): for `0 < λ < 1` and `λχ < 1`, the aggregate elasticity
  exceeds `σ` iff inequality is countercyclical (iff `χ > 1`).
* `ae_hasSum_keynesian` (p. 9): `σ(1-λ)/(1-λχ) = ∑ₙ σ(1-λ)(λχ)ⁿ` for `|λχ| < 1`: the Keynesian
  multiplier with "MPC" `λχ`.

## Departures

* p. 9 writes the distributional wedge of eq. (2) as `λ̃(γ_t - E_t γ_{t+1})` in the text after
  printing `λ(γ_t - E_t γ_{t+1})` in the equation; the coefficient is `λ` (`eq_3_2`; `λ̃` is a
  Ch 4 object).
-/

namespace Bilbiie.TANK

open Cochrane.KeynesianStickyPrices

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 3, p. 8: with `c = λc^H + (1-λ)c^S` and `c^H = χ c`, the saver Euler equation
`c^S_t = E_t c^S_{t+1} - σ r_t` holds at every date iff the TANK aggregate Euler equation
`c_t = E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t` does (for `λ ≠ 1`, `λχ ≠ 1`). -/
theorem ae_aggregate_euler {σ lam χ : ℝ} (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0)
    {c cH cS r : ℕ → Ω → ℝ} (hagg : ∀ t, c t = lam • cH t + (1 - lam) • cS t)
    (hH : ∀ t, cH t = χ • c t) :
    (∀ t, cS t = 𝔼.E t (cS (t + 1)) - σ • r t) ↔
      ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t := by
  have h := core_agg_euler_iff 𝔼 (σ := σ) (r := r) hlam hlc hagg (s := 0)
    (fun t => by rw [hH t, Pi.zero_apply, add_zero])
  simp only [Pi.zero_apply, map_zero, sub_zero, smul_zero, add_zero] at h
  exact h

/-- Bilbiie, Ch 3, eq. (2), p. 9: with `c = λc^H + (1-λ)c^S` and consumption inequality
`γ = c^S - c^H`, the saver Euler equation holds at every date iff
`c_t = E_t c_{t+1} - σ r_t - λ(γ_t - E_t γ_{t+1})`. No restriction on `λ`, `χ`, or on the model
that determines `γ` is needed: the wedge has coefficient exactly `λ`. -/
theorem eq_3_2 {σ lam : ℝ} {c cH cS γ r : ℕ → Ω → ℝ}
    (hagg : ∀ t, c t = lam • cH t + (1 - lam) • cS t) (hγ : ∀ t, γ t = cS t - cH t) :
    (∀ t, cS t = 𝔼.E t (cS (t + 1)) - σ • r t) ↔
      ∀ t, c t = 𝔼.E t (c (t + 1)) - σ • r t - lam • (γ t - 𝔼.E t (γ (t + 1))) := by
  have hS : ∀ u, cS u = c u + lam • γ u := by
    intro u
    rw [hagg u, hγ u]
    module
  refine forall_congr' fun t => ?_
  have hE : 𝔼.E t (cS (t + 1)) = 𝔼.E t (c (t + 1)) + lam • 𝔼.E t (γ (t + 1)) := by
    rw [hS (t + 1), map_add, map_smul]
  rw [hS t, hE, funext_iff, funext_iff]
  refine forall_congr' fun ω => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- Bilbiie, Ch 3, p. 9: with the TANK inequality `γ_t = (1-χ)/(1-λ) c_t` (eq. (1)), eq. (2)
holds at every date iff the aggregate Euler equation `c_t = E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t`
does (`λ ≠ 1`, `λχ ≠ 1`): "the exact same amplification mechanism". -/
theorem ae_eq2_iff_euler {σ lam χ : ℝ} (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0)
    {c γ r : ℕ → Ω → ℝ} (hγ : ∀ t, γ t = ineqCoef lam χ • c t) :
    (∀ t, c t = 𝔼.E t (c (t + 1)) - σ • r t - lam • (γ t - 𝔼.E t (γ (t + 1)))) ↔
      ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have hg : (1 - lam) * ineqCoef lam χ = 1 - χ := by unfold ineqCoef; field_simp
  have ha : eulerCoef σ lam χ * (1 - lam * χ) = σ * (1 - lam) := by unfold eulerCoef; field_simp
  refine forall_congr' fun t => ?_
  have hE : 𝔼.E t (γ (t + 1)) = ineqCoef lam χ • 𝔼.E t (c (t + 1)) := by
    rw [hγ (t + 1), map_smul]
  rw [hγ t, hE, funext_iff, funext_iff]
  refine forall_congr' fun ω => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  set C := c t ω
  set EC := 𝔼.E t (c (t + 1)) ω
  set R := r t ω
  set g := ineqCoef lam χ
  set a := eulerCoef σ lam χ
  constructor
  · intro h
    have h2 : (1 - lam * χ) * (C - (EC - a * R)) = 0 := by
      linear_combination (1 - lam) * h - lam * (C - EC) * hg + R * ha
    rcases mul_eq_zero.mp h2 with h0 | h0
    · exact absurd h0 hlc
    · linarith
  · intro h
    have h3 : (1 - lam) * (C - (EC - σ * R - lam * (g * C - g * EC))) = 0 := by
      linear_combination (1 - lam * χ) * h - R * ha + lam * (C - EC) * hg
    rcases mul_eq_zero.mp h3 with h0 | h0
    · exact absurd h0 h1
    · linarith

/-- Bilbiie, Ch 3, pp. 9–10: for `0 < λ < 1`, `λχ < 1` and `σ > 0`, the aggregate Euler
elasticity `σ(1-λ)/(1-λχ)` exceeds the RANK `σ` (amplification) iff income inequality is
countercyclical (`ad_countercyclical_iff`: iff `χ > 1`). -/
theorem ae_amplification_iff {σ lam χ : ℝ} (hσ : 0 < σ) (h0 : 0 < lam) (h1 : lam < 1)
    (hlc : lam * χ < 1) :
    σ < eulerCoef σ lam χ ↔ ineqCoef lam χ < 0 := by
  rw [ad_countercyclical_iff h1]
  unfold eulerCoef
  rw [lt_div_iff₀ (by linarith)]
  constructor
  · intro h
    have : lam * (χ - 1) > 0 := by nlinarith
    nlinarith
  · intro h
    have : 0 < lam * (χ - 1) := mul_pos h0 (by linarith)
    nlinarith [mul_pos hσ this]

/-- Bilbiie, Ch 3, p. 9: the factor `1/(1-λχ)` on the real rate is a Keynesian multiplier with
"MPC" `λχ`: for `|λχ| < 1`, `σ(1-λ)/(1-λχ) = ∑ₙ σ(1-λ)(λχ)ⁿ`. -/
theorem ae_hasSum_keynesian {σ lam χ : ℝ} (h : |lam * χ| < 1) :
    HasSum (fun n : ℕ => σ * (1 - lam) * (lam * χ) ^ n) (eulerCoef σ lam χ) := by
  have := (hasSum_geometric_of_abs_lt_one h).mul_left (σ * (1 - lam))
  rw [eulerCoef, div_eq_mul_inv]
  exact this

end Bilbiie.TANK

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The TANK New Keynesian cross: amplification, dampening, and the PE/GE decomposition

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 3, "(New) Keynesian Cross Representation",
pp. 10–13. Aggregating the saver consumption function gives the TANK planned-expenditure (PE)
curve `c_t = [1-β(1-λχ)] ŷ_t - (1-λ)βσ r_t + β(1-λχ) E_t c_{t+1}`; with persistence `p` its slope
is `ω` (the indirect, general-equilibrium share), its shift `Ω_D` (the direct effect), and the
total effect of a rate cut is `Ω = σ/(1-p) · (1-λ)/(1-λχ)`.

## Main results

* `nkc_pe_curve` (p. 11): the PE curve from the saver consumption function.
* `nkc_pe_guess`, `nkc_pe_ar1` (pp. 11–12): with the guess `E_t c_{t+1} = p c_t`, or derived
  for AR(1) income and rates (via Ch 2 `cf_pe_curve_ar1`), `c = ω ŷ - Ω_D r`.
* `nkc_equilibrium`, `nkc_hasSum_rounds` (p. 11): with `c = ŷ`, `c = Ω(-r)`; the rounds
  `ωⁿ Ω_D` sum to `Ω`.
* `nkc_amplification_iff`, `nkc_dampening_iff` (p. 11): `Ω > σ/(1-p)` (RANK) iff `χ > 1`,
  `Ω < σ/(1-p)` iff `χ < 1` (`0 < λ < 1`, `λχ < 1`).
* `nkc_totalEffect_lt_iff_fixed_chi`, `nkc_totalEffect_hasDerivAt_fixed_chi` (p. 11): at fixed
  `χ`, `Ω` rises with `λ` iff `χ > 1`; `∂Ω/∂λ = σ(χ-1)/((1-p)(1-λχ)²)`.
* `nkc_fixed_tau_hasDerivAt`, `nkc_fixed_tau_sign`, `nkc_fixed_tau_lt_iff`,
  `nkc_fixed_tau_example` (p. 11, which primitive is fixed): holding the profit tax `τ^D` fixed
  instead, `∂Ω/∂λ = σϕ(1-τ^D)/((1-p)(1+ϕτ^D-λ(1+ϕ))²)`, so `sign(∂Ω/∂λ) = sign(1-τ^D)`, and `Ω`
  can rise with `λ` while `χ < 1`.
* `nkc_peSlope_lt_iff`, `nkc_indirect_share_fixed_chi`, `nkc_indirect_share_counterexample`,
  `nkc_indirect_share_fixed_tau`, `nkc_more_ge_than_rank` (p. 12, corrected): `ω` depends on
  `λχ` only and increases with it; at fixed `χ` it increases with `λ` iff `χ > 0` (the book says
  "regardless of the value of `χ`"); at fixed `τ^D` it always increases with `λ`.
* `nkc_shares` (p. 12): `ω = Ω_I/Ω` (indirect share) and `Ω_D/Ω = 1 - ω` (direct share).
* `nkc_omega_iid`, `nkc_omega_iid_eq_iff`, `nkc_omega_iid_tendsto` (p. 12, corrected): for
  `p = 0`, `ω = λχ + (1-β)(1-λχ)`, which equals `λχ` only if `β = 1` or `λχ = 1` (the book:
  "literally identical"); `ω → λχ` as `β → 1`.
* `nkc_direct_lt_rank_iff` (pp. 12–13): the direct effect is weaker than in RANK iff
  `1 - βp(1-χ) > 0` (e.g. whenever `χ ≥ 0`).

## Departures

* p. 12: "literally identical" is an approximation: `ω|_{p=0} - λχ = (1-β)(1-λχ) > 0`.
* p. 12: "increasing in `λ` regardless of the value of `χ`" holds at fixed `χ` only for `χ > 0`;
  it holds unconditionally at fixed `τ^D` (`ϕ ≥ 0`).
* p. 11: "increasing in `λ` when `χ > 1`" is the fixed-`χ` statement; at fixed `τ^D` the sign of
  `∂Ω/∂λ` is that of `1 - τ^D`.
-/

namespace Bilbiie.TANK

open Cochrane.KeynesianStickyPrices Filter Topology

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 3, p. 11: the saver consumption function `c^S_t = (1-β)y^S_t - σβ r_t +
β E_t c^S_{t+1}`, aggregation, `c^H_t = y^H_t = χ ŷ_t` and `E_t c^H_{t+1} = χ E_t c_{t+1}` give
the TANK PE curve `c_t = [1-β(1-λχ)] ŷ_t - (1-λ)βσ r_t + β(1-λχ) E_t c_{t+1}`. -/
theorem nkc_pe_curve {σ β lam χ : ℝ} {c cH cS yhat yH yS r : ℕ → Ω → ℝ} {t : ℕ}
    (hS : cS t = (1 - β) • yS t - (σ * β) • r t + β • 𝔼.E t (cS (t + 1)))
    (hagg : ∀ u, c u = lam • cH u + (1 - lam) • cS u)
    (hy : yhat t = lam • yH t + (1 - lam) • yS t) (hHy : cH t = yH t)
    (hH : cH t = χ • yhat t) (hH1 : 𝔼.E t (cH (t + 1)) = χ • 𝔼.E t (c (t + 1))) :
    c t = (1 - β * (1 - lam * χ)) • yhat t - ((1 - lam) * β * σ) • r t +
      (β * (1 - lam * χ)) • 𝔼.E t (c (t + 1)) := by
  have h := core_pe_curve 𝔼 (s := 0) hS hagg hy hHy (by rw [hH, Pi.zero_apply, add_zero])
    (by rw [hH1, Pi.zero_apply, map_zero, add_zero])
  simpa only [Pi.zero_apply, map_zero, sub_zero, smul_zero, add_zero] using h

/-- Bilbiie, Ch 3, pp. 11–12: with the persistence guess `E_t c_{t+1} = p c_t`, the PE curve is
`c = ω ŷ - Ω_D r` (for `1 - βp(1-λχ) ≠ 0`). -/
theorem nkc_pe_guess {σ β p lam χ c c' y r : ℝ} (hD : 1 - β * p * (1 - lam * χ) ≠ 0)
    (hpe : c = (1 - β * (1 - lam * χ)) * y - (1 - lam) * β * σ * r + β * (1 - lam * χ) * c')
    (hguess : c' = p * c) : c = peSlope β p lam χ * y - peShift σ β p lam χ * r := by
  rw [hguess] at hpe
  unfold peSlope peShift
  set D := 1 - β * p * (1 - lam * χ) with hDdef
  field_simp
  rw [hDdef]
  linear_combination hpe

/-- Bilbiie, Ch 3, pp. 11–12: with income and the real rate bounded AR(1) processes of
persistence `p ≤ 1` and `0 ≤ β(1-λχ) < 1`, every bounded solution of the TANK PE curve is
`c_t = ω ŷ_t - Ω_D r_t`, and it satisfies `E_t c_{t+1} = p c_t` (the TANK PE curve is the Ch 2
consumption function at `β' = β(1-λχ)`, `σ' = σ(1-λ)/(1-λχ)`). -/
theorem nkc_pe_ar1 {σ β p lam χ M : ℝ} (hb0 : 0 ≤ β * (1 - lam * χ))
    (hb1 : β * (1 - lam * χ) < 1) (hp : p ≤ 1) (hlc : 1 - lam * χ ≠ 0) {c yhat r : ℕ → Ω → ℝ}
    (hyb : ∀ t ω, |yhat t ω| ≤ M) (hrb : ∀ t ω, |r t ω| ≤ M) (hy : 𝔼.IsAR1 p yhat)
    (hr : 𝔼.IsAR1 p r) (hcb : BoundedProc c)
    (hpe : ∀ t, c t = (1 - β * (1 - lam * χ)) • yhat t - ((1 - lam) * β * σ) • r t +
      (β * (1 - lam * χ)) • 𝔼.E t (c (t + 1))) :
    (∀ t, c t = peSlope β p lam χ • yhat t - peShift σ β p lam χ • r t) ∧
      ∀ t, 𝔼.E t (c (t + 1)) = p • c t := by
  have hcoef : (1 - lam) * β * σ = eulerCoef σ lam χ * (β * (1 - lam * χ)) := by
    unfold eulerCoef; field_simp
  have hrec : ∀ t, c t = (1 - β * (1 - lam * χ)) • yhat t -
      (eulerCoef σ lam χ * (β * (1 - lam * χ))) • r t +
      (β * (1 - lam * χ)) • 𝔼.E t (c (t + 1)) := fun t => by rw [← hcoef]; exact hpe t
  have heq := RANKCross.cf_recursive_unique 𝔼 hb0 hb1 hyb hrb hy.1 hr.1 hrec hcb
  obtain ⟨h1, h2⟩ := RANKCross.cf_pe_curve_ar1 𝔼 (σ := eulerCoef σ lam χ) hb0 hb1 hp hyb hrb
    hy hr
  refine ⟨fun t => ?_, fun t => by rw [heq]; exact h2 t⟩
  rw [heq, h1 t, core_peSlope_eq_kc, core_peShift_eq_kc hlc]
  rfl

/-- Bilbiie, Ch 3, p. 11: in the TANK NK cross, the PE curve `c = ω y - Ω_D r` and the
equilibrium condition `c = y` give `c = Ω (-r)` with `Ω = σ/(1-p) · (1-λ)/(1-λχ)`. -/
theorem nkc_equilibrium {σ β p lam χ c y r : ℝ} (hβ : β ≠ 0) (hlc : 1 - lam * χ ≠ 0)
    (hp : p ≠ 1) (hβp : 1 - β * p * (1 - lam * χ) ≠ 0) (hω : peSlope β p lam χ ≠ 1)
    (hpe : c = peSlope β p lam χ * y - peShift σ β p lam χ * r) (herc : c = y) :
    c = totalEffect σ p lam χ * (-r) := by
  rw [core_peSlope_eq_kc] at hω hpe
  rw [core_peShift_eq_kc hlc] at hpe
  rw [core_totalEffect_eq_kc hβ hlc hp hβp]
  exact RANKCross.kc_equilibrium hω hpe herc

/-- Bilbiie, Ch 3, p. 11: the TANK multiplier as rounds of spending: for `0 < β(1-λχ) < 1` and
`p < 1`, `∑ₙ ωⁿ Ω_D = Ω`. -/
theorem nkc_hasSum_rounds {σ β p lam χ : ℝ} (hb0 : 0 < β * (1 - lam * χ))
    (hb1 : β * (1 - lam * χ) < 1) (hp : p < 1) :
    HasSum (fun n : ℕ => peSlope β p lam χ ^ n * peShift σ β p lam χ) (totalEffect σ p lam χ) := by
  have hβ : β ≠ 0 := fun h => by simp [h] at hb0
  have hlc : 1 - lam * χ ≠ 0 := fun h => by simp [h] at hb0
  have hβp : 1 - β * p * (1 - lam * χ) ≠ 0 := by nlinarith
  have := RANKCross.kc_hasSum_rounds (σ := eulerCoef σ lam χ) hb0 hb1 hp
  rw [← core_peSlope_eq_kc, ← core_peShift_eq_kc hlc, ← core_totalEffect_eq_kc hβ hlc hp.ne hβp]
    at this
  exact this

/-- Bilbiie, Ch 3, p. 11: for `σ > 0`, `p < 1`, `0 < λ < 1` and `λχ < 1`, TANK amplifies the
response to a rate cut relative to RANK (`Ω > σ/(1-p)`) iff `χ > 1` (countercyclical income
inequality); `λ < 1` is not needed. -/
theorem nkc_amplification_iff {σ p lam χ : ℝ} (hσ : 0 < σ) (hp : p < 1) (h0 : 0 < lam)
    (hlc : lam * χ < 1) : σ / (1 - p) < totalEffect σ p lam χ ↔ 1 < χ := by
  have hK : 0 < σ / (1 - p) := div_pos hσ (by linarith)
  unfold totalEffect
  rw [lt_mul_iff_one_lt_right hK, one_lt_div (by linarith)]
  constructor
  · intro h; by_contra hc; nlinarith [not_lt.mp hc]
  · intro h; nlinarith

/-- Bilbiie, Ch 3, p. 11: under the same conditions TANK dampens the response relative to RANK
(`Ω < σ/(1-p)`) iff `χ < 1` (procyclical income inequality). -/
theorem nkc_dampening_iff {σ p lam χ : ℝ} (hσ : 0 < σ) (hp : p < 1) (h0 : 0 < lam)
    (hlc : lam * χ < 1) : totalEffect σ p lam χ < σ / (1 - p) ↔ χ < 1 := by
  have hK : 0 < σ / (1 - p) := div_pos hσ (by linarith)
  unfold totalEffect
  rw [mul_lt_iff_lt_one_right hK, div_lt_one (by linarith)]
  constructor
  · intro h; by_contra hc; nlinarith [not_lt.mp hc]
  · intro h; nlinarith

/-- Bilbiie, Ch 3, p. 11 (at fixed `χ`): `Ω(λ₂) - Ω(λ₁) = σ/(1-p) · (χ-1)(λ₂-λ₁)/((1-λ₁χ)(1-λ₂χ))`.
-/
theorem nkc_totalEffect_sub_fixed_chi {σ p l1 l2 χ : ℝ} (h1 : 1 - l1 * χ ≠ 0)
    (h2 : 1 - l2 * χ ≠ 0) :
    totalEffect σ p l2 χ - totalEffect σ p l1 χ =
      σ / (1 - p) * ((χ - 1) * (l2 - l1) / ((1 - l1 * χ) * (1 - l2 * χ))) := by
  unfold totalEffect
  rw [← mul_sub]
  congr 1
  set D1 := 1 - l1 * χ with hD1
  set D2 := 1 - l2 * χ with hD2
  field_simp
  rw [hD1, hD2]
  ring

/-- Bilbiie, Ch 3, p. 11: holding `χ` fixed (`σ > 0`, `p < 1`, `λ₁ < λ₂`, `λᵢχ < 1`), the total
effect `Ω` is larger at the larger hand-to-mouth share iff `χ > 1`. -/
theorem nkc_totalEffect_lt_iff_fixed_chi {σ p l1 l2 χ : ℝ} (hσ : 0 < σ) (hp : p < 1)
    (hl : l1 < l2) (h1 : l1 * χ < 1) (h2 : l2 * χ < 1) :
    totalEffect σ p l1 χ < totalEffect σ p l2 χ ↔ 1 < χ := by
  have hK : 0 < σ / (1 - p) := div_pos hσ (by linarith)
  have hD : 0 < (1 - l1 * χ) * (1 - l2 * χ) := mul_pos (by linarith) (by linarith)
  rw [← sub_pos, nkc_totalEffect_sub_fixed_chi (by linarith) (by linarith),
    mul_pos_iff_of_pos_left hK, div_pos_iff_of_pos_right hD,
    mul_pos_iff_of_pos_right (by linarith), sub_pos]

/-- Bilbiie, Ch 3, p. 11 (at fixed `χ`): `∂Ω/∂λ = σ/(1-p) · (χ-1)/(1-λχ)²`, positive iff
`χ > 1` (for `σ/(1-p) > 0`). -/
theorem nkc_totalEffect_hasDerivAt_fixed_chi {σ p χ l : ℝ} (hl : 1 - l * χ ≠ 0) :
    HasDerivAt (fun l => totalEffect σ p l χ) (σ / (1 - p) * ((χ - 1) / (1 - l * χ) ^ 2)) l := by
  have hf : HasDerivAt (fun l : ℝ => 1 - l) (-1) l := by
    simpa using (hasDerivAt_id l).const_sub 1
  have hg : HasDerivAt (fun l : ℝ => 1 - l * χ) (-χ) l := by
    simpa using ((hasDerivAt_id l).mul_const χ).const_sub 1
  have := (hf.div hg hl).const_mul (σ / (1 - p))
  convert this using 1
  · funext y
    simp only [totalEffect, Pi.div_apply]
  · ring

/-- Bilbiie, Ch 3, pp. 7, 11 (fixed `τ^D`): with `χ = 1 + ϕ(1 - τ^D/λ)` and `λ ≠ 0`,
`Ω = σ/(1-p) · (1-λ)/(1 + ϕτ^D - λ(1+ϕ))`. -/
theorem nkc_totalEffect_fixed_tau {σ p ϕ τD l : ℝ} (hl : l ≠ 0) :
    totalEffect σ p l (chi ϕ τD l) = σ / (1 - p) * ((1 - l) / (1 + ϕ * τD - l * (1 + ϕ))) := by
  unfold totalEffect
  rw [show 1 - l * chi ϕ τD l = 1 + ϕ * τD - l * (1 + ϕ) by rw [core_lam_mul_chi hl]; ring]

/-- Bilbiie, Ch 3, p. 11 (fixed `τ^D`; survey item, checked numerically there, proved here):
holding the profit tax fixed, `∂Ω/∂λ = σ/(1-p) · ϕ(1-τ^D)/(1 + ϕτ^D - λ(1+ϕ))²` (`λ ≠ 0`,
`1 - λχ ≠ 0`). -/
theorem nkc_fixed_tau_hasDerivAt {σ p ϕ τD l : ℝ} (hl : l ≠ 0)
    (hD : 1 + ϕ * τD - l * (1 + ϕ) ≠ 0) :
    HasDerivAt (fun l => totalEffect σ p l (chi ϕ τD l))
      (σ / (1 - p) * (ϕ * (1 - τD) / (1 + ϕ * τD - l * (1 + ϕ)) ^ 2)) l := by
  have hf : HasDerivAt (fun l : ℝ => 1 - l) (-1) l := by
    simpa using (hasDerivAt_id l).const_sub 1
  have hg : HasDerivAt (fun l : ℝ => 1 + ϕ * τD - l * (1 + ϕ)) (-(1 + ϕ)) l := by
    simpa using ((hasDerivAt_id l).mul_const (1 + ϕ)).const_sub (1 + ϕ * τD)
  have h := (hf.div hg hD).const_mul (σ / (1 - p))
  have h' : HasDerivAt (fun l => σ / (1 - p) * ((1 - l) / (1 + ϕ * τD - l * (1 + ϕ))))
      (σ / (1 - p) * (ϕ * (1 - τD) / (1 + ϕ * τD - l * (1 + ϕ)) ^ 2)) l := by
    convert h using 1
    ring
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hl] with y hy
  exact nkc_totalEffect_fixed_tau hy

/-- Bilbiie, Ch 3, p. 11 (fixed `τ^D`): for `ϕ > 0`, `σ > 0`, `p < 1` and `1 - λχ ≠ 0`,
`sign(∂Ω/∂λ) = sign(1 - τ^D)`: the hand-to-mouth share raises the total effect iff `τ^D < 1`,
whatever the sign of `χ - 1`. -/
theorem nkc_fixed_tau_sign {σ p ϕ τD l : ℝ} (hσ : 0 < σ) (hp : p < 1) (hϕ : 0 < ϕ)
    (hD : 1 + ϕ * τD - l * (1 + ϕ) ≠ 0) :
    SignType.sign (σ / (1 - p) * (ϕ * (1 - τD) / (1 + ϕ * τD - l * (1 + ϕ)) ^ 2)) =
      SignType.sign (1 - τD) := by
  have hK : 0 < σ / (1 - p) * ϕ / (1 + ϕ * τD - l * (1 + ϕ)) ^ 2 :=
    div_pos (mul_pos (div_pos hσ (by linarith)) hϕ) (by positivity)
  rw [show σ / (1 - p) * (ϕ * (1 - τD) / (1 + ϕ * τD - l * (1 + ϕ)) ^ 2) =
      σ / (1 - p) * ϕ / (1 + ϕ * τD - l * (1 + ϕ)) ^ 2 * (1 - τD) by ring,
    sign_mul, sign_pos hK, one_mul]

/-- Bilbiie, Ch 3, p. 11 (fixed `τ^D`): for `0 < λ₁ < λ₂`, `ϕ > 0`, `σ > 0`, `p < 1` and
`1 - λᵢχ(λᵢ) > 0`, the total effect is larger at `λ₂` iff `τ^D < 1`. -/
theorem nkc_fixed_tau_lt_iff {σ p ϕ τD l1 l2 : ℝ} (hσ : 0 < σ) (hp : p < 1) (hϕ : 0 < ϕ)
    (h0 : 0 < l1) (hl : l1 < l2) (h1 : 0 < 1 + ϕ * τD - l1 * (1 + ϕ))
    (h2 : 0 < 1 + ϕ * τD - l2 * (1 + ϕ)) :
    totalEffect σ p l1 (chi ϕ τD l1) < totalEffect σ p l2 (chi ϕ τD l2) ↔ τD < 1 := by
  have hK : 0 < σ / (1 - p) := div_pos hσ (by linarith)
  rw [nkc_totalEffect_fixed_tau h0.ne', nkc_totalEffect_fixed_tau (by linarith : l2 ≠ 0),
    ← sub_pos, ← mul_sub, mul_pos_iff_of_pos_left hK]
  rw [show (1 - l2) / (1 + ϕ * τD - l2 * (1 + ϕ)) - (1 - l1) / (1 + ϕ * τD - l1 * (1 + ϕ)) =
      ϕ * (l2 - l1) * (1 - τD) /
        ((1 + ϕ * τD - l1 * (1 + ϕ)) * (1 + ϕ * τD - l2 * (1 + ϕ))) by
    set D1 := 1 + ϕ * τD - l1 * (1 + ϕ) with hD1
    set D2 := 1 + ϕ * τD - l2 * (1 + ϕ) with hD2
    field_simp
    rw [hD1, hD2]
    ring]
  rw [div_pos_iff_of_pos_right (mul_pos h1 h2),
    mul_pos_iff_of_pos_left (mul_pos hϕ (by linarith)), sub_pos]

/-- Bilbiie, Ch 3, p. 11 (fixed `τ^D`, an instance): with `ϕ = 1`, `τ^D = 9/10`, the
hand-to-mouth income elasticity is below one at `λ = 3/5` and at `λ = 7/10` (dampening relative to
RANK), yet `Ω` is larger at `λ = 7/10`: at fixed `τ^D`, "increasing in `λ`" does not need
`χ > 1`. -/
theorem nkc_fixed_tau_example {σ p : ℝ} (hσ : 0 < σ) (hp : p < 1) :
    chi 1 (9 / 10) (3 / 5) < 1 ∧ chi 1 (9 / 10) (7 / 10) < 1 ∧
      totalEffect σ p (3 / 5) (chi 1 (9 / 10) (3 / 5)) <
        totalEffect σ p (7 / 10) (chi 1 (9 / 10) (7 / 10)) := by
  refine ⟨by unfold chi; norm_num, by unfold chi; norm_num, ?_⟩
  exact (nkc_fixed_tau_lt_iff hσ hp one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mpr (by norm_num)

/-- Bilbiie, Ch 3, p. 12: `ω` depends on `(λ, χ)` only through `λχ`:
`ω(λ₂,χ₂) - ω(λ₁,χ₁) = β(1-p)(λ₂χ₂ - λ₁χ₁)/(D₁D₂)` with `Dᵢ = 1 - βp(1-λᵢχᵢ)`. -/
theorem nkc_peSlope_sub {β p l1 l2 χ1 χ2 : ℝ} (h1 : 1 - β * p * (1 - l1 * χ1) ≠ 0)
    (h2 : 1 - β * p * (1 - l2 * χ2) ≠ 0) :
    peSlope β p l2 χ2 - peSlope β p l1 χ1 = β * (1 - p) * (l2 * χ2 - l1 * χ1) /
      ((1 - β * p * (1 - l1 * χ1)) * (1 - β * p * (1 - l2 * χ2))) := by
  unfold peSlope
  set D1 := 1 - β * p * (1 - l1 * χ1) with hD1
  set D2 := 1 - β * p * (1 - l2 * χ2) with hD2
  field_simp
  rw [hD1, hD2]
  ring

/-- Bilbiie, Ch 3, p. 12: for `β(1-p) > 0` and positive denominators, `ω` is strictly increasing
in `λχ`: `ω(λ₁,χ₁) < ω(λ₂,χ₂) ↔ λ₁χ₁ < λ₂χ₂`. -/
theorem nkc_peSlope_lt_iff {β p l1 l2 χ1 χ2 : ℝ} (hβp : 0 < β * (1 - p))
    (h1 : 0 < 1 - β * p * (1 - l1 * χ1)) (h2 : 0 < 1 - β * p * (1 - l2 * χ2)) :
    peSlope β p l1 χ1 < peSlope β p l2 χ2 ↔ l1 * χ1 < l2 * χ2 := by
  rw [← sub_pos, nkc_peSlope_sub h1.ne' h2.ne', div_pos_iff_of_pos_right (mul_pos h1 h2),
    mul_pos_iff_of_pos_left hβp, sub_pos]

/-- Bilbiie, Ch 3, p. 12 (corrected): holding `χ` fixed (`λ₁ < λ₂`), the indirect share `ω`
rises with the hand-to-mouth share iff `χ > 0` — not "regardless of the value of `χ`". -/
theorem nkc_indirect_share_fixed_chi {β p l1 l2 χ : ℝ} (hβp : 0 < β * (1 - p)) (hl : l1 < l2)
    (h1 : 0 < 1 - β * p * (1 - l1 * χ)) (h2 : 0 < 1 - β * p * (1 - l2 * χ)) :
    peSlope β p l1 χ < peSlope β p l2 χ ↔ 0 < χ := by
  rw [nkc_peSlope_lt_iff hβp h1 h2, ← sub_pos, ← sub_mul, mul_pos_iff_of_pos_left (by linarith)]

/-- Bilbiie, Ch 3, p. 12 (counterexample): at `β = 1/2`, `p = 0` and fixed `χ = -1` (attained by
`ϕ = 2`, `τ^D = 1`, `λ = 1/2`), the indirect share falls from `1/2` at `λ = 0` to `1/4` at
`λ = 1/2`. -/
theorem nkc_indirect_share_counterexample :
    chi 2 1 (1 / 2) = -1 ∧ peSlope (1 / 2) 0 0 (-1) = 1 / 2 ∧
      peSlope (1 / 2) 0 (1 / 2) (-1) = 1 / 4 := by
  refine ⟨by unfold chi; norm_num, by unfold peSlope; norm_num, by unfold peSlope; norm_num⟩

/-- Bilbiie, Ch 3, p. 12 (true version): holding the profit tax `τ^D` fixed, with `ϕ ≥ 0`,
`β(1-p) > 0` and `0 < λ₁ < λ₂`, the indirect share always rises with `λ`, whatever `χ`. -/
theorem nkc_indirect_share_fixed_tau {β p ϕ τD l1 l2 : ℝ} (hβp : 0 < β * (1 - p)) (hϕ : 0 ≤ ϕ)
    (h0 : 0 < l1) (hl : l1 < l2) (h1 : 0 < 1 - β * p * (1 - l1 * chi ϕ τD l1))
    (h2 : 0 < 1 - β * p * (1 - l2 * chi ϕ τD l2)) :
    peSlope β p l1 (chi ϕ τD l1) < peSlope β p l2 (chi ϕ τD l2) := by
  rw [nkc_peSlope_lt_iff hβp h1 h2, core_lam_mul_chi h0.ne',
    core_lam_mul_chi (by linarith : l2 ≠ 0)]
  nlinarith

/-- Bilbiie, Ch 3, p. 12: TANK is "more general equilibrium" than RANK (`ω_TANK > ω_RANK`) iff
`χ > 0` (for `λ > 0`, `β(1-p) > 0`, positive denominators). -/
theorem nkc_more_ge_than_rank {β p lam χ : ℝ} (hβp : 0 < β * (1 - p)) (h0 : 0 < lam)
    (h1 : 0 < 1 - β * p) (h2 : 0 < 1 - β * p * (1 - lam * χ)) :
    peSlope β p 0 χ < peSlope β p lam χ ↔ 0 < χ := by
  exact nkc_indirect_share_fixed_chi hβp h0 (by simpa using h1) h2

/-- Bilbiie, Ch 3, p. 12: `ω = Ω_I/Ω` is the indirect share (`Ω_I = Ω - Ω_D`) and
`Ω_D/Ω = 1 - ω` the direct share (`Ω ≠ 0`, `ω ≠ 1`). -/
theorem nkc_shares {σ β p lam χ : ℝ} (hβ : β ≠ 0) (hlc : 1 - lam * χ ≠ 0) (hp : p ≠ 1)
    (hβp : 1 - β * p * (1 - lam * χ) ≠ 0) (hω : peSlope β p lam χ ≠ 1)
    (hΩ : totalEffect σ p lam χ ≠ 0) :
    peSlope β p lam χ = (totalEffect σ p lam χ - peShift σ β p lam χ) / totalEffect σ p lam χ ∧
      peShift σ β p lam χ / totalEffect σ p lam χ = 1 - peSlope β p lam χ := by
  have h1 : 1 - peSlope β p lam χ ≠ 0 := sub_ne_zero.mpr (Ne.symm hω)
  have hdiv := core_totalEffect_eq_div (σ := σ) hβ hlc hp hβp
  have hD : peShift σ β p lam χ = (1 - peSlope β p lam χ) * totalEffect σ p lam χ := by
    rw [hdiv]; field_simp
  constructor
  · rw [hD]; field_simp; ring
  · rw [hD]; field_simp

/-- Bilbiie, Ch 3, p. 12: for purely transitory shocks (`p = 0`),
`ω = 1 - β(1-λχ) = λχ + (1-β)(1-λχ)`. -/
theorem nkc_omega_iid (β lam χ : ℝ) :
    peSlope β 0 lam χ = lam * χ + (1 - β) * (1 - lam * χ) := by
  unfold peSlope
  simp only [mul_zero, zero_mul, sub_zero, div_one]
  ring

/-- Bilbiie, Ch 3, p. 12 (corrected): for `p = 0`, `ω` equals the "aggregate MPC" `λχ` iff
`β = 1` or `λχ = 1`; so for `β < 1` and `λχ < 1` it is never "literally identical" to `λχ`
(it exceeds it by `(1-β)(1-λχ) > 0`). -/
theorem nkc_omega_iid_eq_iff (β lam χ : ℝ) :
    peSlope β 0 lam χ = lam * χ ↔ β = 1 ∨ lam * χ = 1 := by
  rw [nkc_omega_iid, add_eq_left, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)),
    eq_comm (a := (1 : ℝ))]

/-- Bilbiie, Ch 3, p. 12: what is true of "literally identical": for `p = 0`, `ω → λχ` as
`β → 1`. -/
theorem nkc_omega_iid_tendsto (lam χ : ℝ) :
    Tendsto (fun β => peSlope β 0 lam χ) (𝓝 1) (𝓝 (lam * χ)) := by
  have h : (fun β => peSlope β 0 lam χ) = fun β => lam * χ + (1 - β) * (1 - lam * χ) := by
    funext β; exact nkc_omega_iid β lam χ
  rw [h]
  have : Tendsto (fun β : ℝ => lam * χ + (1 - β) * (1 - lam * χ)) (𝓝 1)
      (𝓝 (lam * χ + (1 - 1) * (1 - lam * χ))) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.sub tendsto_id).mul tendsto_const_nhds)
  simpa using this

/-- Bilbiie, Ch 3, pp. 12–13: the direct (intertemporal-substitution) effect is weaker in TANK
than in RANK, `Ω_D(λ) < Ω_D(0)`, iff `1 - βp(1-χ) > 0` (for `λ > 0`, `σβ > 0` and positive
denominators); this holds e.g. whenever `χ ≥ 0`, `0 ≤ βp < 1`. -/
theorem nkc_direct_lt_rank_iff {σ β p lam χ : ℝ} (hσβ : 0 < σ * β) (h0 : 0 < lam)
    (hD0 : 0 < 1 - β * p) (hD : 0 < 1 - β * p * (1 - lam * χ)) :
    peShift σ β p lam χ < peShift σ β p 0 χ ↔ 0 < 1 - β * p * (1 - χ) := by
  have e : peShift σ β p 0 χ - peShift σ β p lam χ =
      σ * β * lam * (1 - β * p * (1 - χ)) / ((1 - β * p) * (1 - β * p * (1 - lam * χ))) := by
    unfold peShift
    simp only [zero_mul, sub_zero, mul_one]
    field_simp
    ring
  rw [← sub_pos, e, div_pos_iff_of_pos_right (mul_pos hD0 hD),
    mul_pos_iff_of_pos_left (mul_pos hσβ h0)]

end Bilbiie.TANK

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Fiscal multipliers according to TANK

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 3, "Fiscal Multipliers According to TANK",
pp. 14–17. Wasteful spending `g` is financed by lump-sum taxes, of which the hand-to-mouth pay a
share `α`. Then `w = (ϕ+σ⁻¹)c + ϕg`, `c^H = χc + χζg - ζt^H`, and with `t^H = (α/λ)g` the
hand-to-mouth consume `c^H = χŷ + ζ(χ - α/λ)g`. The PE curve and the aggregate Euler-IS acquire
the fiscal term `λζ(χ - α/λ)(g_t - E_t g_{t+1})`, and with a fixed real rate the output multiplier
is `M = 1 + λζ/(1-λχ)·(χ - α/λ)`, which splits into a uniform-tax part and a pure-transfer part.

## Main results

* `fm_tax_split`, `fm_wage`, `fm_cH`, `fm_cH_disposable` (pp. 14–15).
* `fm_pe_curve`, `fm_euler_is` (p. 16): the fiscal PE curve and aggregate Euler-IS.
* `fm_multiplier_eq`, `fm_multiplier_solves`, `fm_multiplier_guess` (p. 16, fn 7): with a fixed
  real rate, `c = (M-1)g` solves the Euler-IS for every spending process (persistence is
  irrelevant), and is forced under the persistence guess; `y = M g`.
* `fm_cons_multiplier_pos_iff` (p. 16): the consumption multiplier is positive iff `χ > α/λ`.
* `fm_decomposition`, `fm_uniform_eq`, `fm_uniform_gt_one_iff`, `fm_uniform_cm` (pp. 16–17).
* `fm_transfer_pos_iff`, `fm_transfer_cm`, `fm_transfer_eq`, `fm_transfer_hasDerivAt`,
  `fm_transfer_lt_iff`, `fm_transfer_increasing_dampening`, `fm_transfer_counterexample`
  (p. 17): the transfer multiplier is positive iff `α < λ`; it is present at `χ = 1`; it is
  increasing in `λ` iff `ζ(1-αχ) > 0` — the book's proviso `α < λ` is not the relevant condition
  (it suffices with `0 ≤ χ < 1`, but not in general).
* `fm_pe_slope_strictMono_chi`, `fm_pe_shift_strictMono_chi`, `fm_pe_shift_strictAnti_alpha`
  (p. 17, corrected): `χ` raises the slope and the shift of the PE curve, and a lower `α` raises
  the shift, unconditionally — the provisos "`χ > 1`" and "`α < λ`" are not needed.

## Departures

* p. 17: "`Ω_Transfer` is still increasing in `λ` provided that taxation is progressive
  (`α < λ`)": the derivative is `ζ(1-αχ)/(1-λχ)²`; the sign is that of `1 - αχ`, which `α < λ`
  does not control when `χ < 0` (`fm_transfer_counterexample`).
* p. 17: the PE-curve shift `βλζ(χ - α/λ)(1-p)` is increasing in `χ` and decreasing in `α`
  without the stated provisos.
* The book calls the multipliers `Ω_Uniform`, `Ω_Transfer`; here `multUniform`, `multTransfer`.
-/

namespace Bilbiie.TANK

open Cochrane.KeynesianStickyPrices Filter Topology

/-- Bilbiie, Ch 3, p. 16: the output multiplier with a fixed real rate,
`M = 1 + λζ/(1-λχ)·(χ - α/λ)`. -/
noncomputable def multiplier (ζ lam χ α : ℝ) : ℝ := 1 + lam * ζ / (1 - lam * χ) * (χ - α / lam)

/-- Bilbiie, Ch 3, p. 17: the multiplier with uniform taxation (`α = λ`),
`Ω_Uniform = 1 + λζ/(1-λχ)·(χ - 1)`. -/
noncomputable def multUniform (ζ lam χ : ℝ) : ℝ := 1 + lam * ζ / (1 - lam * χ) * (χ - 1)

/-- Bilbiie, Ch 3, p. 17: the multiplier of a pure redistributive transfer from S to H,
`Ω_Transfer = λζ/(1-λχ)·(1 - α/λ)`. -/
noncomputable def multTransfer (ζ lam χ α : ℝ) : ℝ := lam * ζ / (1 - lam * χ) * (1 - α / lam)

/-- Bilbiie, Ch 3, p. 16: the consumption multiplier `M - 1 = ζ(λχ - α)/(1-λχ)` (division-free
in `λ`, so that it also makes sense at `λ = 0`). -/
noncomputable def fiscalTerm (ζ lam χ α : ℝ) : ℝ := ζ * (lam * χ - α) / (1 - lam * χ)

/-- Bilbiie, Ch 3, p. 14: with `λt^H = αt` and a balanced budget `t = g`,
`t^H = (α/λ)t = g - (1 - α/λ)g`: a uniform tax plus an exogenous redistribution (`λ ≠ 0`). -/
theorem fm_tax_split {lam α t g tH : ℝ} (hlam : lam ≠ 0) (hH : lam * tH = α * t) (hb : t = g) :
    tH = α / lam * t ∧ tH = g - (1 - α / lam) * g := by
  have h1 : tH = α / lam * t := by field_simp; linear_combination hH
  exact ⟨h1, by rw [h1, hb]; ring⟩

/-- Bilbiie, Ch 3, p. 15: with spending, the aggregate labour supply `ϕn = w - σ⁻¹c` and
`y = c + g = n` give `w = (ϕ+σ⁻¹)c + ϕg`. -/
theorem fm_wage {ϕ σ w c n y g : ℝ} (hn : ϕ * n = w - σ⁻¹ * c) (hy : y = c + g) (hyn : y = n) :
    w = (ϕ + σ⁻¹) * c + ϕ * g := by
  rw [← hyn, hy] at hn
  linear_combination -hn

/-- Bilbiie, Ch 3, p. 15: the hand-to-mouth budget with taxes `c^H = w + n^H + (τ^D/λ)d - t^H`,
their labour supply, `d = -w` and `w = (ϕ+σ⁻¹)c + ϕg` give `c^H = χc + χζg - ζt^H` (for
`ϕ + σ⁻¹ ≠ 0`). -/
theorem fm_cH {ϕ σ τD lam w c g cH nH d tH : ℝ} (hden : ϕ + σ⁻¹ ≠ 0)
    (hb : cH = w + nH + τD / lam * d - tH) (hls : ϕ * nH = w - σ⁻¹ * cH) (hd : d = -w)
    (hw : w = (ϕ + σ⁻¹) * c + ϕ * g) :
    cH = chi ϕ τD lam * c + chi ϕ τD lam * zeta ϕ σ * g - zeta ϕ σ * tH := by
  have hz : (ϕ + σ⁻¹) * zeta ϕ σ = ϕ := by
    unfold zeta; rw [mul_comm]; exact div_mul_cancel₀ ϕ hden
  have key : (ϕ + σ⁻¹) *
      (cH - (chi ϕ τD lam * c + chi ϕ τD lam * zeta ϕ σ * g - zeta ϕ σ * tH)) = 0 := by
    unfold chi at *
    linear_combination ϕ * hb + hls + ϕ * (τD / lam) * hd + (1 + ϕ * (1 - τD / lam)) * hw -
      (1 + ϕ * (1 - τD / lam)) * g * hz + tH * hz
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hden
  · linarith

/-- Bilbiie, Ch 3, p. 15: with `t^H = (α/λ)g` and disposable income `ŷ = y - t = c`, the
hand-to-mouth consume `c^H = χŷ + ζ(χ - α/λ)g`. -/
theorem fm_cH_disposable {χ ζ lam α c g tH yhat cH : ℝ} (hH : cH = χ * c + χ * ζ * g - ζ * tH)
    (htH : tH = α / lam * g) (hyhat : yhat = c) : cH = χ * yhat + ζ * (χ - α / lam) * g := by
  rw [hH, htH, hyhat]; ring

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 3, p. 16: the saver consumption function on disposable income, aggregation and
`c^H_t = χŷ_t + ζ(χ - α/λ)g_t` (today; in expectation tomorrow with `ŷ = c`) give the fiscal PE
curve `c_t = [1-β(1-λχ)]ŷ_t - (1-λ)βσ r_t + β(1-λχ)E_t c_{t+1} +
βλζ(χ - α/λ)(g_t - E_t g_{t+1})`. -/
theorem fm_pe_curve {σ β lam χ ζ α : ℝ} {c cH cS yhat yH yS g r : ℕ → Ω → ℝ} {t : ℕ}
    (hS : cS t = (1 - β) • yS t - (σ * β) • r t + β • 𝔼.E t (cS (t + 1)))
    (hagg : ∀ u, c u = lam • cH u + (1 - lam) • cS u)
    (hy : yhat t = lam • yH t + (1 - lam) • yS t) (hHy : cH t = yH t)
    (hH : cH t = χ • yhat t + (ζ * (χ - α / lam)) • g t)
    (hH1 : 𝔼.E t (cH (t + 1)) =
      χ • 𝔼.E t (c (t + 1)) + (ζ * (χ - α / lam)) • 𝔼.E t (g (t + 1))) :
    c t = (1 - β * (1 - lam * χ)) • yhat t - ((1 - lam) * β * σ) • r t +
      (β * (1 - lam * χ)) • 𝔼.E t (c (t + 1)) +
      (β * lam * ζ * (χ - α / lam)) • (g t - 𝔼.E t (g (t + 1))) := by
  have h := core_pe_curve 𝔼 (s := fun u => (ζ * (χ - α / lam)) • g u) hS hagg hy hHy hH
    (by rw [hH1, map_smul])
  rw [h]
  funext ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_smul]
  ring

/-- Bilbiie, Ch 3, p. 16: with `c^H_t = χc_t + ζ(χ - α/λ)g_t`, the saver Euler equation holds
at every date iff the aggregate Euler-IS
`c_t = E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t + λζ/(1-λχ)·(χ - α/λ)(g_t - E_t g_{t+1})` does. -/
theorem fm_euler_is {σ lam χ ζ α : ℝ} (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0)
    {c cH cS g r : ℕ → Ω → ℝ} (hagg : ∀ t, c t = lam • cH t + (1 - lam) • cS t)
    (hH : ∀ t, cH t = χ • c t + (ζ * (χ - α / lam)) • g t) :
    (∀ t, cS t = 𝔼.E t (cS (t + 1)) - σ • r t) ↔
      ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t +
        (lam * ζ / (1 - lam * χ) * (χ - α / lam)) • (g t - 𝔼.E t (g (t + 1))) := by
  rw [core_agg_euler_iff 𝔼 hlam hlc hagg (s := fun u => (ζ * (χ - α / lam)) • g u) hH]
  refine forall_congr' fun t => ?_
  have e : (lam / (1 - lam * χ)) • ((ζ * (χ - α / lam)) • g t -
      𝔼.E t ((ζ * (χ - α / lam)) • g (t + 1))) =
      (lam * ζ / (1 - lam * χ) * (χ - α / lam)) • (g t - 𝔼.E t (g (t + 1))) := by
    rw [map_smul, ← smul_sub, smul_smul]
    congr 1
    ring
  rw [e]

/-- Bilbiie, Ch 3, p. 16: `M = 1 + ζ(λχ - α)/(1-λχ)` (for `λ ≠ 0`). -/
theorem fm_multiplier_eq {ζ lam χ α : ℝ} (hlam : lam ≠ 0) :
    multiplier ζ lam χ α = 1 + fiscalTerm ζ lam χ α := by
  have e : lam * (χ - α / lam) = lam * χ - α := by field_simp
  unfold multiplier fiscalTerm
  rw [div_mul_eq_mul_div, mul_comm lam ζ, mul_assoc, e]

/-- Bilbiie, Ch 3, p. 16 and fn 7: with a fixed real rate (`r = 0`), consumption `c = (M-1)g`
solves the aggregate Euler-IS for every spending process `g`, whatever its persistence, and
output `y = c + g` is `M g`. -/
theorem fm_multiplier_solves {ζ lam χ α σ : ℝ} (hlam : lam ≠ 0) (g : ℕ → Ω → ℝ) :
    (∀ t, fiscalTerm ζ lam χ α • g t = 𝔼.E t (fiscalTerm ζ lam χ α • g (t + 1)) -
      eulerCoef σ lam χ • (0 : Ω → ℝ) +
      (lam * ζ / (1 - lam * χ) * (χ - α / lam)) • (g t - 𝔼.E t (g (t + 1)))) ∧
      ∀ t, fiscalTerm ζ lam χ α • g t + g t = multiplier ζ lam χ α • g t := by
  have hF : lam * ζ / (1 - lam * χ) * (χ - α / lam) = fiscalTerm ζ lam χ α := by
    have := fm_multiplier_eq (ζ := ζ) (χ := χ) (α := α) hlam
    unfold multiplier at this
    linarith
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [hF, map_smul, smul_zero, sub_zero, smul_sub]
    abel
  · rw [fm_multiplier_eq hlam, add_smul, one_smul, add_comm]

/-- Bilbiie, Ch 3, p. 16: under the persistence guesses `E_t c_{t+1} = pc_t`,
`E_t g_{t+1} = pg_t` with `p ≠ 1` and a fixed real rate, the Euler-IS forces `c = (M-1)g` and
`y = c + g = Mg`, for every `p`. -/
theorem fm_multiplier_guess {ζ lam χ α p c g : ℝ} (hlam : lam ≠ 0) (hp : p ≠ 1)
    (heu : c = p * c + lam * ζ / (1 - lam * χ) * (χ - α / lam) * (g - p * g)) :
    c = fiscalTerm ζ lam χ α * g ∧ c + g = multiplier ζ lam χ α * g := by
  have hp' : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have hF : lam * ζ / (1 - lam * χ) * (χ - α / lam) = fiscalTerm ζ lam χ α := by
    have := fm_multiplier_eq (ζ := ζ) (χ := χ) (α := α) hlam
    unfold multiplier at this
    linarith
  rw [hF] at heu
  have hc : c = fiscalTerm ζ lam χ α * g := by
    have : (1 - p) * (c - fiscalTerm ζ lam χ α * g) = 0 := by linear_combination heu
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hp'
    · linarith
  refine ⟨hc, ?_⟩
  rw [hc, fm_multiplier_eq hlam]
  ring

/-- Bilbiie, Ch 3, p. 16: for `λ > 0`, `ζ > 0` and `λχ < 1`, the consumption multiplier
`M - 1` is positive iff `χ > α/λ`. -/
theorem fm_cons_multiplier_pos_iff {ζ lam χ α : ℝ} (hζ : 0 < ζ) (hlam : 0 < lam)
    (hlc : lam * χ < 1) : 1 < multiplier ζ lam χ α ↔ α / lam < χ := by
  unfold multiplier
  rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_left (div_pos (mul_pos hlam hζ) (by linarith)),
    sub_pos]

/-- Bilbiie, Ch 3, p. 16: the decomposition
`M = 1 + λζ/(1-λχ)[(χ-1) + (1-α/λ)] = Ω_Uniform + Ω_Transfer`. -/
theorem fm_decomposition (ζ lam χ α : ℝ) :
    multiplier ζ lam χ α = 1 + lam * ζ / (1 - lam * χ) * ((χ - 1) + (1 - α / lam)) ∧
      multiplier ζ lam χ α = multUniform ζ lam χ + multTransfer ζ lam χ α := by
  unfold multiplier multUniform multTransfer
  constructor <;> ring

/-- Bilbiie, Ch 3, p. 17: with uniform taxation `α = λ` (`λ ≠ 0`) the multiplier is
`Ω_Uniform` and the transfer part vanishes. -/
theorem fm_uniform_eq {ζ lam χ : ℝ} (hlam : lam ≠ 0) :
    multiplier ζ lam χ lam = multUniform ζ lam χ ∧ multTransfer ζ lam χ lam = 0 := by
  unfold multiplier multUniform multTransfer
  rw [div_self hlam]
  constructor <;> ring

/-- Bilbiie, Ch 3, p. 17: with uniform taxation TANK has a larger fiscal multiplier than RANK
(`Ω_Uniform > 1`) iff `χ > 1` (for `λ > 0`, `ζ > 0`, `λχ < 1`). -/
theorem fm_uniform_gt_one_iff {ζ lam χ : ℝ} (hζ : 0 < ζ) (hlam : 0 < lam) (hlc : lam * χ < 1) :
    1 < multUniform ζ lam χ ↔ 1 < χ := by
  unfold multUniform
  rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_left (div_pos (mul_pos hlam hζ) (by linarith)),
    sub_pos]

/-- Bilbiie, Ch 3, p. 17: in the Campbell–Mankiw benchmark `χ = 1`, `Ω_Uniform = 1`. -/
theorem fm_uniform_cm (ζ lam : ℝ) : multUniform ζ lam 1 = 1 := by
  simp [multUniform]

/-- Bilbiie, Ch 3, p. 17: the transfer multiplier is positive iff the transfer is progressive,
`α < λ` (for `λ > 0`, `ζ > 0`, `λχ < 1`). -/
theorem fm_transfer_pos_iff {ζ lam χ α : ℝ} (hζ : 0 < ζ) (hlam : 0 < lam) (hlc : lam * χ < 1) :
    0 < multTransfer ζ lam χ α ↔ α < lam := by
  unfold multTransfer
  rw [mul_pos_iff_of_pos_left (div_pos (mul_pos hlam hζ) (by linarith)), sub_pos,
    div_lt_one hlam]

/-- Bilbiie, Ch 3, p. 17: `Ω_Transfer = ζ(λ - α)/(1-λχ)` for `λ ≠ 0`. -/
theorem fm_transfer_eq {ζ lam χ α : ℝ} (hlam : lam ≠ 0) :
    multTransfer ζ lam χ α = ζ * (lam - α) / (1 - lam * χ) := by
  have e : lam * (1 - α / lam) = lam - α := by field_simp
  unfold multTransfer
  rw [div_mul_eq_mul_div, mul_comm lam ζ, mul_assoc, e]

/-- Bilbiie, Ch 3, p. 17: the transfer multiplier survives in the Campbell–Mankiw benchmark:
at `χ = 1` it is `ζ(λ-α)/(1-λ)`, nonzero whenever `ζ ≠ 0`, `α ≠ λ`, `0 ≠ λ ≠ 1`. -/
theorem fm_transfer_cm {ζ lam α : ℝ} (hζ : ζ ≠ 0) (h0 : lam ≠ 0) (h1 : lam ≠ 1) (hα : α ≠ lam) :
    multTransfer ζ lam 1 α = ζ * (lam - α) / (1 - lam) ∧ multTransfer ζ lam 1 α ≠ 0 := by
  rw [fm_transfer_eq h0, mul_one]
  refine ⟨rfl, div_ne_zero (mul_ne_zero hζ (sub_ne_zero.mpr (Ne.symm hα)))
    (sub_ne_zero.mpr (Ne.symm h1))⟩

/-- Bilbiie, Ch 3, p. 17: at fixed `χ` and `α`, `∂Ω_Transfer/∂λ = ζ(1-αχ)/(1-λχ)²` (for
`λ ≠ 0`, `1 - λχ ≠ 0`). -/
theorem fm_transfer_hasDerivAt {ζ χ α l : ℝ} (hl : l ≠ 0) (hD : 1 - l * χ ≠ 0) :
    HasDerivAt (fun l => multTransfer ζ l χ α) (ζ * (1 - α * χ) / (1 - l * χ) ^ 2) l := by
  have hf : HasDerivAt (fun l : ℝ => ζ * (l - α)) ζ l := by
    simpa using ((hasDerivAt_id l).sub_const α).const_mul ζ
  have hg : HasDerivAt (fun l : ℝ => 1 - l * χ) (-χ) l := by
    simpa using ((hasDerivAt_id l).mul_const χ).const_sub 1
  have h : HasDerivAt (fun l => ζ * (l - α) / (1 - l * χ)) (ζ * (1 - α * χ) / (1 - l * χ) ^ 2)
      l := by
    convert hf.div hg hD using 1
    ring
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hl] with y hy
  exact fm_transfer_eq hy

/-- Bilbiie, Ch 3, p. 17 (corrected): for `0 < λ₁ < λ₂` with `λᵢχ < 1`, the transfer multiplier
is larger at `λ₂` iff `ζ(1-αχ) > 0` — a condition on `αχ`, not on `α < λ`. -/
theorem fm_transfer_lt_iff {ζ χ α l1 l2 : ℝ} (h0 : 0 < l1) (hl : l1 < l2) (h1 : l1 * χ < 1)
    (h2 : l2 * χ < 1) :
    multTransfer ζ l1 χ α < multTransfer ζ l2 χ α ↔ 0 < ζ * (1 - α * χ) := by
  rw [fm_transfer_eq h0.ne', fm_transfer_eq (by linarith : l2 ≠ 0), ← sub_pos]
  have hD1 : 0 < 1 - l1 * χ := by linarith
  have hD2 : 0 < 1 - l2 * χ := by linarith
  rw [show ζ * (l2 - α) / (1 - l2 * χ) - ζ * (l1 - α) / (1 - l1 * χ) =
      ζ * (1 - α * χ) * (l2 - l1) / ((1 - l1 * χ) * (1 - l2 * χ)) by
    set D1 := 1 - l1 * χ with e1
    set D2 := 1 - l2 * χ with e2
    field_simp
    rw [e1, e2]
    ring]
  rw [div_pos_iff_of_pos_right (mul_pos hD1 hD2), mul_pos_iff_of_pos_right (by linarith)]

/-- Bilbiie, Ch 3, p. 17 (the book's case, made precise): in the dampening case `0 ≤ χ < 1`, with
`ζ > 0` and `α < 1` (e.g. `α < λ < 1`), the transfer multiplier is increasing in `λ` on
`0 < λ₁ < λ₂ < 1`. -/
theorem fm_transfer_increasing_dampening {ζ χ α l1 l2 : ℝ} (hζ : 0 < ζ) (hχ0 : 0 ≤ χ)
    (hχ1 : χ < 1) (hα : α < 1) (h0 : 0 < l1) (hl : l1 < l2) (h2 : l2 < 1) :
    multTransfer ζ l1 χ α < multTransfer ζ l2 χ α := by
  have hl2 : l2 * χ < 1 := by nlinarith
  rw [fm_transfer_lt_iff h0 hl (by nlinarith) hl2]
  refine mul_pos hζ ?_
  rcases le_or_gt α 0 with h | h
  · nlinarith
  · nlinarith

/-- Bilbiie, Ch 3, p. 17 (counterexample to "still increasing in `λ` provided `α < λ`"): with
`ζ = 1/2`, `χ = -1 < 1` (dampening) and `α = -2`, progressive at both `λ = 1/4` and `λ = 1/2`,
the transfer multiplier falls from `9/10` to `5/6`. -/
theorem fm_transfer_counterexample :
    multTransfer (1 / 2) (1 / 4) (-1) (-2) = 9 / 10 ∧
      multTransfer (1 / 2) (1 / 2) (-1) (-2) = 5 / 6 ∧ (-2 : ℝ) < 1 / 4 ∧
      (1 / 2 : ℝ) * (-1) < 1 := by
  unfold multTransfer
  norm_num

/-- Bilbiie, Ch 3, p. 17: `χ` increases the slope `1 - β(1-λχ)` of the PE curve (for `βλ > 0`).
-/
theorem fm_pe_slope_strictMono_chi {β lam : ℝ} (h : 0 < β * lam) :
    StrictMono fun χ : ℝ => 1 - β * (1 - lam * χ) := by
  intro a b hab
  simp only
  nlinarith

/-- Bilbiie, Ch 3, p. 17 (corrected): the shift of the PE curve caused by spending of
persistence `p`, `βλζ(χ - α/λ)(1-p)` per unit of `g`, is strictly increasing in `χ` whenever
`βλζ(1-p) > 0` — for every `χ`, not only "provided that `χ > 1`". -/
theorem fm_pe_shift_strictMono_chi {β lam ζ α p : ℝ} (h : 0 < β * lam * ζ * (1 - p)) :
    StrictMono fun χ : ℝ => β * lam * ζ * (χ - α / lam) * (1 - p) := by
  intro a b hab
  simp only
  nlinarith

/-- Bilbiie, Ch 3, p. 17 (corrected): the shift `βλζ(χ - α/λ)(1-p)` is strictly decreasing in
`α` whenever `βζ(1-p) > 0` and `λ > 0` — for every `α`, not only "provided that `α < λ`". -/
theorem fm_pe_shift_strictAnti_alpha {β lam ζ χ p : ℝ} (h : 0 < β * ζ * (1 - p))
    (hlam : 0 < lam) : StrictAnti fun α : ℝ => β * lam * ζ * (χ - α / lam) * (1 - p) := by
  intro a b hab
  simp only
  have e : ∀ x : ℝ, β * lam * ζ * (χ - x / lam) * (1 - p) =
      β * ζ * (1 - p) * (lam * χ - x) := by
    intro x; field_simp
  rw [e, e]
  nlinarith

end Bilbiie.TANK

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Forward guidance in TANK: still a puzzle

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 3, "Forward Guidance: Still a puzzle", p. 19.
The TANK aggregate Euler equation `c_t = E_t c_{t+1} - a r_t`, `a = σ(1-λ)/(1-λχ)`, still has a
unit coefficient on `E_t c_{t+1}`. The forward-guidance results of Ch 2 (`BLBRANKCross`,
`fg_iterate`, `fg_response`, `fg_euler_is`, `fg_effect_strictMono_iff`) therefore apply with `σ`
replaced by `a`. With a given real-rate path an announced cut at `t+T` moves `c_t` by `aε`
whatever `T`; with the static Phillips curve `π = κc` and a nominal peg the coefficient becomes
`1 + κa`, and the effect `a(1+κa)ᵀε` grows with the horizon — the puzzle — exactly when
`κa > 0`, i.e. under the maintained `λχ < 1`.

## Main results

* `tfg_iterate`, `tfg_response` (p. 19): the `T`-step iteration; a cut `ε` in `r_{t+T}` raises
  `c_t` by `aε` for every `T`.
* `tfg_peg_euler`, `tfg_peg_coef` (p. 19): under a peg the coefficient on `E_t c_{t+1}` is
  `1 + κa`, the sticky-price coefficient of `StickyPrices` at `φ = 0`.
* `tfg_puzzle` (p. 19): for `λχ < 1`, `σ > 0`, `ε > 0`, `κ ≥ 0`, the effect is strictly
  increasing in `T` iff `κa > 0`.
* `tfg_inverted_decay` (p. 19, qualification): with inverted logic (`λχ > 1`) and
  `-1 < κa < 0`, the size of the effect strictly falls with the horizon.

## Departures

* p. 19 states the puzzle for TANK without restriction; it is a statement for the region
  `λχ < 1` maintained since p. 8, fn 4. In the inverted region the effect decays with the
  horizon (`tfg_inverted_decay`).
-/

namespace Bilbiie.TANK

open Cochrane.KeynesianStickyPrices

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 3, p. 19: iterating the TANK aggregate Euler equation `T` periods,
`c_t = E_t c_{t+T} - a ∑_{j<T} E_t r_{t+j}` (Ch 2 `fg_iterate` with unit coefficient). -/
theorem tfg_iterate {σ lam χ : ℝ} {c r : ℕ → Ω → ℝ} (hr : 𝔼.Adapted r)
    (hc : ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t) (t T : ℕ) :
    c t = 𝔼.E t (c (t + T)) - eulerCoef σ lam χ • ∑ j ∈ Finset.range T, 𝔼.E t (r (t + j)) := by
  have h := RANKCross.fg_iterate 𝔼 (v := 1) hr (fun t => by rw [one_smul]; exact hc t) t T
  simpa only [one_pow, one_smul] using h

/-- Bilbiie, Ch 3, p. 19: with a given real-rate path, a cut `ε` in `r_{t+T}` (horizon `N > T`,
same terminal expectation) raises `c_t` by `aε`, `a = σ(1-λ)/(1-λχ)`, whatever the horizon `T`.
-/
theorem tfg_response {σ lam χ ε : ℝ} {c c' r r' : ℕ → Ω → ℝ} (hr : 𝔼.Adapted r)
    (hr' : 𝔼.Adapted r') (hc : ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t)
    (hc' : ∀ t, c' t = 𝔼.E t (c' (t + 1)) - eulerCoef σ lam χ • r' t) {t T N : ℕ}
    (hTN : T < N) (hcut : ∀ j < N, r' (t + j) = r (t + j) - fun _ => if j = T then ε else 0)
    (hterm : 𝔼.E t (c' (t + N)) = 𝔼.E t (c (t + N))) :
    c' t - c t = fun _ => eulerCoef σ lam χ * ε := by
  have h := RANKCross.fg_response 𝔼 (v := 1) hr hr' (fun t => by rw [one_smul]; exact hc t)
    (fun t => by rw [one_smul]; exact hc' t) hTN hcut hterm
  simpa only [one_pow, mul_one] using h

/-- Bilbiie, Ch 3, p. 19 (with the Ch 2 peg experiment): with `π_t = κc_t` and the Euler-IS
`c_t = E_t c_{t+1} - a(i_t - E_t π_{t+1})`, `c_t = (1 + κa) E_t c_{t+1} - a i_t`. -/
theorem tfg_peg_euler {σ lam χ κ : ℝ} {c π i : ℕ → Ω → ℝ} (hpc : ∀ t, π t = κ • c t)
    (heu : ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • (i t - 𝔼.E t (π (t + 1))))
    (t : ℕ) :
    c t = RANKCross.fg_v0 κ (eulerCoef σ lam χ) • 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • i t :=
  RANKCross.fg_euler_is 𝔼 hpc heu t

/-- Bilbiie, Ch 3, pp. 18–19: a peg is the rule `φ = 0`: the sticky-price coefficient
`1 - aκ(φ-1)` at `φ = 0` is the peg coefficient `1 + κa`. -/
theorem tfg_peg_coef (σ lam χ κ : ℝ) :
    stickyCoef σ lam χ κ 0 = RANKCross.fg_v0 κ (eulerCoef σ lam χ) := by
  unfold stickyCoef RANKCross.fg_v0
  ring

/-- Bilbiie, Ch 3, p. 19: forward guidance is still a puzzle: for `σ > 0`, `λ < 1`, `λχ < 1`,
`ε > 0` and `κ ≥ 0`, the effect `a(1+κa)ᵀε` of a cut announced for `t+T` is strictly increasing
in the horizon iff `κa > 0` (Ch 2 `fg_effect_strictMono_iff` with `σ` replaced by `a`). -/
theorem tfg_puzzle {σ lam χ κ ε : ℝ} (hσ : 0 < σ) (hlam : lam < 1) (hlc : lam * χ < 1)
    (hε : 0 < ε) (hκ : 0 ≤ κ) :
    StrictMono (fun T : ℕ => eulerCoef σ lam χ * RANKCross.fg_v0 κ (eulerCoef σ lam χ) ^ T * ε) ↔
      0 < κ * eulerCoef σ lam χ :=
  RANKCross.fg_effect_strictMono_iff ((core_eulerCoef_pos_iff hσ hlam).mpr hlc) hε hκ

/-- Bilbiie, Ch 3, p. 19 (qualification): with inverted aggregate-demand logic (`σ > 0`,
`λ < 1`, `λχ > 1`), `κ > 0` and `κa > -1`, the size `|a(1+κa)ᵀε|` of the forward-guidance
effect strictly falls with the horizon `T` (for `ε ≠ 0`): no puzzle there. -/
theorem tfg_inverted_decay {σ lam χ κ ε : ℝ} (hσ : 0 < σ) (hlam : lam < 1) (hlc : 1 < lam * χ)
    (hκ : 0 < κ) (hv : -1 < κ * eulerCoef σ lam χ) (hε : ε ≠ 0) :
    StrictAnti
      (fun T : ℕ => |eulerCoef σ lam χ * RANKCross.fg_v0 κ (eulerCoef σ lam χ) ^ T * ε|) := by
  have ha : eulerCoef σ lam χ < 0 := (core_eulerCoef_neg_iff hσ hlam).mpr hlc
  have hv0 : 0 < RANKCross.fg_v0 κ (eulerCoef σ lam χ) := by
    unfold RANKCross.fg_v0; linarith
  have hv1 : RANKCross.fg_v0 κ (eulerCoef σ lam χ) < 1 := by
    unfold RANKCross.fg_v0; nlinarith
  have hK : 0 < |eulerCoef σ lam χ| * |ε| := mul_pos (abs_pos.mpr ha.ne) (abs_pos.mpr hε)
  intro m n hmn
  simp only [abs_mul, abs_pow, abs_of_pos hv0]
  have := pow_lt_pow_right_of_lt_one₀ hv0 hv1 hmn
  nlinarith

end Bilbiie.TANK

set_option linter.style.longLine false
#print axioms Bilbiie.TANK.chi
#print axioms Bilbiie.TANK.zeta
#print axioms Bilbiie.TANK.saverCoef
#print axioms Bilbiie.TANK.ineqCoef
#print axioms Bilbiie.TANK.eulerCoef
#print axioms Bilbiie.TANK.peSlope
#print axioms Bilbiie.TANK.peShift
#print axioms Bilbiie.TANK.totalEffect
#print axioms Bilbiie.TANK.core_lam_mul_chi
#print axioms Bilbiie.TANK.core_chi_eq_one_iff
#print axioms Bilbiie.TANK.core_one_lt_chi_iff
#print axioms Bilbiie.TANK.core_chi_lt_one_iff
#print axioms Bilbiie.TANK.core_zeta_eq
#print axioms Bilbiie.TANK.core_saver_split
#print axioms Bilbiie.TANK.core_agg_euler_iff
#print axioms Bilbiie.TANK.core_eulerCoef_zero
#print axioms Bilbiie.TANK.core_eulerCoef_pos_iff
#print axioms Bilbiie.TANK.core_eulerCoef_neg_iff
#print axioms Bilbiie.TANK.core_pe_curve
#print axioms Bilbiie.TANK.core_peSlope_eq_kc
#print axioms Bilbiie.TANK.core_peShift_eq_kc
#print axioms Bilbiie.TANK.core_totalEffect_eq_kc
#print axioms Bilbiie.TANK.core_totalEffect_eq_div
#print axioms Bilbiie.TANK.core_rank
#print axioms Bilbiie.TANK.ad_agg_labour
#print axioms Bilbiie.TANK.ad_wage
#print axioms Bilbiie.TANK.ad_profits_countercyclical
#print axioms Bilbiie.TANK.ad_hand_to_mouth_budget
#print axioms Bilbiie.TANK.ad_cH_eq_chi
#print axioms Bilbiie.TANK.ad_cS_eq
#print axioms Bilbiie.TANK.eq_3_1
#print axioms Bilbiie.TANK.ad_saverCoef_lt_one_iff
#print axioms Bilbiie.TANK.ad_countercyclical_iff
#print axioms Bilbiie.TANK.ad_procyclical_iff
#print axioms Bilbiie.TANK.ad_chi_strictAnti
#print axioms Bilbiie.TANK.ad_campbell_mankiw
#print axioms Bilbiie.TANK.ad_chi_neg_example
#print axioms Bilbiie.TANK.ae_aggregate_euler
#print axioms Bilbiie.TANK.eq_3_2
#print axioms Bilbiie.TANK.ae_eq2_iff_euler
#print axioms Bilbiie.TANK.ae_amplification_iff
#print axioms Bilbiie.TANK.ae_hasSum_keynesian
#print axioms Bilbiie.TANK.nkc_pe_curve
#print axioms Bilbiie.TANK.nkc_pe_guess
#print axioms Bilbiie.TANK.nkc_pe_ar1
#print axioms Bilbiie.TANK.nkc_equilibrium
#print axioms Bilbiie.TANK.nkc_hasSum_rounds
#print axioms Bilbiie.TANK.nkc_amplification_iff
#print axioms Bilbiie.TANK.nkc_dampening_iff
#print axioms Bilbiie.TANK.nkc_totalEffect_sub_fixed_chi
#print axioms Bilbiie.TANK.nkc_totalEffect_lt_iff_fixed_chi
#print axioms Bilbiie.TANK.nkc_totalEffect_hasDerivAt_fixed_chi
#print axioms Bilbiie.TANK.nkc_totalEffect_fixed_tau
#print axioms Bilbiie.TANK.nkc_fixed_tau_hasDerivAt
#print axioms Bilbiie.TANK.nkc_fixed_tau_sign
#print axioms Bilbiie.TANK.nkc_fixed_tau_lt_iff
#print axioms Bilbiie.TANK.nkc_fixed_tau_example
#print axioms Bilbiie.TANK.nkc_peSlope_sub
#print axioms Bilbiie.TANK.nkc_peSlope_lt_iff
#print axioms Bilbiie.TANK.nkc_indirect_share_fixed_chi
#print axioms Bilbiie.TANK.nkc_indirect_share_counterexample
#print axioms Bilbiie.TANK.nkc_indirect_share_fixed_tau
#print axioms Bilbiie.TANK.nkc_more_ge_than_rank
#print axioms Bilbiie.TANK.nkc_shares
#print axioms Bilbiie.TANK.nkc_omega_iid
#print axioms Bilbiie.TANK.nkc_omega_iid_eq_iff
#print axioms Bilbiie.TANK.nkc_omega_iid_tendsto
#print axioms Bilbiie.TANK.nkc_direct_lt_rank_iff
#print axioms Bilbiie.TANK.multiplier
#print axioms Bilbiie.TANK.multUniform
#print axioms Bilbiie.TANK.multTransfer
#print axioms Bilbiie.TANK.fiscalTerm
#print axioms Bilbiie.TANK.fm_tax_split
#print axioms Bilbiie.TANK.fm_wage
#print axioms Bilbiie.TANK.fm_cH
#print axioms Bilbiie.TANK.fm_cH_disposable
#print axioms Bilbiie.TANK.fm_pe_curve
#print axioms Bilbiie.TANK.fm_euler_is
#print axioms Bilbiie.TANK.fm_multiplier_eq
#print axioms Bilbiie.TANK.fm_multiplier_solves
#print axioms Bilbiie.TANK.fm_multiplier_guess
#print axioms Bilbiie.TANK.fm_cons_multiplier_pos_iff
#print axioms Bilbiie.TANK.fm_decomposition
#print axioms Bilbiie.TANK.fm_uniform_eq
#print axioms Bilbiie.TANK.fm_uniform_gt_one_iff
#print axioms Bilbiie.TANK.fm_uniform_cm
#print axioms Bilbiie.TANK.fm_transfer_pos_iff
#print axioms Bilbiie.TANK.fm_transfer_eq
#print axioms Bilbiie.TANK.fm_transfer_cm
#print axioms Bilbiie.TANK.fm_transfer_hasDerivAt
#print axioms Bilbiie.TANK.fm_transfer_lt_iff
#print axioms Bilbiie.TANK.fm_transfer_increasing_dampening
#print axioms Bilbiie.TANK.fm_transfer_counterexample
#print axioms Bilbiie.TANK.fm_pe_slope_strictMono_chi
#print axioms Bilbiie.TANK.fm_pe_shift_strictMono_chi
#print axioms Bilbiie.TANK.fm_pe_shift_strictAnti_alpha
#print axioms Bilbiie.TANK.stickyCoef
#print axioms Bilbiie.TANK.spDen
#print axioms Bilbiie.TANK.spEps
#print axioms Bilbiie.TANK.spG
#print axioms Bilbiie.TANK.sp_euler_is
#print axioms Bilbiie.TANK.sp_scalarEq_iff
#print axioms Bilbiie.TANK.sp_determinate_iff
#print axioms Bilbiie.TANK.sp_abs_lt_one_iff
#print axioms Bilbiie.TANK.sp_taylor_principle
#print axioms Bilbiie.TANK.sp_inverted_taylor_principle
#print axioms Bilbiie.TANK.sp_inverted_needs_passive
#print axioms Bilbiie.TANK.sp_inverted_lam_iff
#print axioms Bilbiie.TANK.sp_solution
#print axioms Bilbiie.TANK.sp_solution_unique
#print axioms Bilbiie.TANK.sp_rank_multiplier
#print axioms Bilbiie.TANK.sp_reduces_iff
#print axioms Bilbiie.TANK.sp_positive_iff
#print axioms Bilbiie.TANK.tfg_iterate
#print axioms Bilbiie.TANK.tfg_response
#print axioms Bilbiie.TANK.tfg_peg_euler
#print axioms Bilbiie.TANK.tfg_peg_coef
#print axioms Bilbiie.TANK.tfg_puzzle
#print axioms Bilbiie.TANK.tfg_inverted_decay
