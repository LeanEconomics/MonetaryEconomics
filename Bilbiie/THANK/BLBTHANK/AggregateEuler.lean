/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBTANK.Core
import BLBTHANK.Markov

/-!
# The THANK aggregate Euler equation: discounting and compounding, the NK cross

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 4, "Aggregate Demand in THANK" and
"Approximating HANK", pp. 8–12. With `c^H = χy`, `c^S = (1-λχ)/(1-λ) y` (the TANK split, Ch 3)
and the log-linear self-insurance Euler equation `c^S_t = s E_t c^S_{t+1} + (1-s) E_t c^H_{t+1}
- σ r_t`, aggregate consumption obeys
`c_t = δ E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t`, `δ = 1 + (χ-1)(1-s)/(1-λχ)`.

Rational expectations are the `ExpectationSystem` of the Cochrane `KeynesianStickyPrices`
project, as in the Ch 2 and Ch 3 projects; `lam` stands for `λ`. The TANK objects (`saverCoef`,
`eulerCoef`, `peSlope`, `peShift`, `totalEffect`) come from `BLBTANK.Core`.

## Main results

* `ae_agg_euler_iff` (p. 8): the self-insurance Euler equation is equivalent to the aggregate
  Euler equation with coefficient `δ`.
* `ae_delta_tank`, `ae_delta_eq_one_iff`, `ae_one_lt_delta_iff`, `ae_delta_lt_one_iff`
  (pp. 8–9): `δ = 1` iff `s = 1` (TANK) or `χ = 1`; compounding `δ > 1` iff `χ > 1` and
  discounting `δ < 1` iff `χ < 1` (for `s < 1`, `λχ < 1`).
* `ae_oscillating_delta`, `ae_oscillating_euler`, `ae_oscillating_one_lt_iff`,
  `ae_oscillating_printed_false` (pp. 9–10): oscillating THANK (`s = h = 0`, `λ = 1/2`) has
  `δ = χ/(2-χ)` and real-rate coefficient `σ/(2-χ)`; the printed `χ/(1-χ)` is wrong.
* `ae_delta_mul` and `ae_pe_curve` (p. 10): the saver consumption function with self-insurance
  aggregates to the THANK PE curve
  `c_t = [1-β(1-λχ)] y_t - (1-λ)βσ r_t + βδ(1-λχ) E_t c_{t+1}`; `ae_pe_equilibrium`: at
  `y = c` it is the aggregate Euler equation.
* `ae_table1_Omega`, `ae_table1_solution`, `ae_table1_omega`, `ae_table1_cross` (Table 1,
  p. 10): `Ω_THANK = σ/(1-δp)·(1-λ)/(1-λχ)` and `ω_THANK = (1-β(1-λχ))/(1-βδp(1-λχ))` are the
  TANK objects at persistence `δp`; `ae_table1_p_zero`: they coincide with TANK for `p = 0`;
  `ae_table1_Omega_gt_iff`, `ae_table1_omega_gt_iff` (p. 11): THANK exceeds TANK iff `δ > 1`.
* `ae_table2_kmv_tank`, `ae_table2_mns_one`, `ae_table2_mns_twenty` (Table 2, p. 11): exact
  arithmetic on the printed implied parameters.

## Departures

* p. 10: the oscillating-THANK Euler equation is printed `c_t = χ/(1-χ) E_t c_{t+1} -
  σ/(2-χ)`; the coefficient is `χ/(2-χ)` (as the next display says) and `r_t` is missing.
* p. 10: the PE curve is stated without derivation; it is derived here from the saver
  consumption function `c^S_t = (1-β)y^S_t - σβr_t + βE_t[s c^S_{t+1} + (1-s)c^H_{t+1}]`, the
  THANK analogue of the TANK one (Ch 3, p. 11).
* Table 2 (MNS row): under the reading `Ω^F_T/Ω* = (1-λ)/(1-λχ)·δ^T` (the fixed-real-rate
  forward-guidance response of p. 23 relative to RANK's `σ`), the printed implied parameters
  `χ = 0.3`, `λ = 0.21`, `1-s = 0.04` give `0.818` for `T = 1` (printed 0.8) but `0.460` for
  `T = 20` (printed 0.4). The KMV THANK row needs the shock persistence, which is not printed.
-/

namespace Bilbiie.THANK

open Cochrane.KeynesianStickyPrices Bilbiie.TANK

/-- Bilbiie, Ch 4, p. 8: the coefficient on expected future consumption in the THANK aggregate
Euler equation, `δ = 1 + (χ-1)(1-s)/(1-λχ)`. -/
noncomputable def delta (s lam χ : ℝ) : ℝ := 1 + (χ - 1) * (1 - s) / (1 - lam * χ)

/-- Bilbiie, Ch 4, p. 10: `δ(1-λχ) = s(1-λχ) + (1-s)(1-λ)χ` (for `λχ ≠ 1`): the THANK
coefficient averages the saver and hand-to-mouth elasticities with the transition weights. -/
theorem ae_delta_mul {s lam χ : ℝ} (hlc : 1 - lam * χ ≠ 0) :
    delta s lam χ * (1 - lam * χ) = s * (1 - lam * χ) + (1 - s) * (1 - lam) * χ := by
  unfold delta
  rw [add_mul, div_mul_cancel₀ _ hlc]
  ring

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 4, p. 8: with `c = λc^H + (1-λ)c^S` and `c^H = χc` at every date, the
self-insurance Euler equation `c^S_t = s E_t c^S_{t+1} + (1-s) E_t c^H_{t+1} - σ r_t` holds at
every date iff the aggregate Euler equation `c_t = δ E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t` does
(`λ ≠ 1`, `λχ ≠ 1`). -/
theorem ae_agg_euler_iff {s σ lam χ : ℝ} (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0)
    {c cH cS r : ℕ → Ω → ℝ} (hagg : ∀ t, c t = lam • cH t + (1 - lam) • cS t)
    (hH : ∀ t, cH t = χ • c t) :
    (∀ t, cS t = s • 𝔼.E t (cS (t + 1)) + (1 - s) • 𝔼.E t (cH (t + 1)) - σ • r t) ↔
      ∀ t, c t = delta s lam χ • 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have hS : ∀ u, cS u = saverCoef lam χ • c u := by
    intro u
    funext ω
    have ha := congrFun (hagg u) ω
    have hh := congrFun (hH u) ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hh ⊢
    exact core_saver_split hlam ha hh
  have hsc : saverCoef lam χ * (1 - lam) = 1 - lam * χ := by
    unfold saverCoef; field_simp
  have hδ := ae_delta_mul (s := s) hlc
  have ha : eulerCoef σ lam χ * (1 - lam * χ) = σ * (1 - lam) := by
    unfold eulerCoef; field_simp
  refine forall_congr' fun t => ?_
  rw [hS t, hS (t + 1), hH (t + 1), map_smul, map_smul, funext_iff, funext_iff]
  refine forall_congr' fun ω => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  set E := 𝔼.E t (c (t + 1)) ω
  set sc := saverCoef lam χ
  set D := delta s lam χ
  set a := eulerCoef σ lam χ
  constructor
  · intro h
    apply mul_left_cancel₀ hlc
    linear_combination (1 - lam) * h - c t ω * hsc + s * E * hsc - E * hδ + r t ω * ha
  · intro h
    apply mul_left_cancel₀ h1
    linear_combination (1 - lam * χ) * h + E * hδ - r t ω * ha + c t ω * hsc - s * E * hsc

/-- Bilbiie, Ch 4, pp. 5, 8: in TANK (`s = 1`, no idiosyncratic risk) `δ = 1`. -/
theorem ae_delta_tank (lam χ : ℝ) : delta 1 lam χ = 1 := by
  simp [delta]

/-- Bilbiie, Ch 4, pp. 8–9: `δ = 1` iff there is no risk (`s = 1`) or no cyclical inequality
(`χ = 1`). -/
theorem ae_delta_eq_one_iff {s lam χ : ℝ} (hlc : 1 - lam * χ ≠ 0) :
    delta s lam χ = 1 ↔ s = 1 ∨ χ = 1 := by
  unfold delta
  rw [add_eq_left, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inr h
    · exact Or.inl h.symm
    · exact absurd h hlc
  · rintro (h | h)
    · exact Or.inl (Or.inr h.symm)
    · exact Or.inl (Or.inl h)

/-- Bilbiie, Ch 4, pp. 8–9: with risk (`s < 1`) and `λχ < 1`, THANK compounds (`δ > 1`) iff
inequality is countercyclical (`χ > 1`). -/
theorem ae_one_lt_delta_iff {s lam χ : ℝ} (hs : s < 1) (hlc : lam * χ < 1) :
    1 < delta s lam χ ↔ 1 < χ := by
  unfold delta
  rw [lt_add_iff_pos_right, div_pos_iff_of_pos_right (by linarith),
    mul_pos_iff_of_pos_right (by linarith), sub_pos]

/-- Bilbiie, Ch 4, p. 9: with risk (`s < 1`) and `λχ < 1`, THANK discounts (`δ < 1`) iff
inequality is procyclical (`χ < 1`). -/
theorem ae_delta_lt_one_iff {s lam χ : ℝ} (hs : s < 1) (hlc : lam * χ < 1) :
    delta s lam χ < 1 ↔ χ < 1 := by
  unfold delta
  rw [add_lt_iff_neg_left, div_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith
    · by_contra hc
      have : 0 ≤ (χ - 1) * (1 - s) := mul_nonneg (by linarith) (by linarith)
      linarith
  · intro h
    exact Or.inr ⟨mul_neg_of_neg_of_pos (by linarith) (by linarith), by linarith⟩

/-- Bilbiie, Ch 4, p. 9: oscillating THANK (`s = h = 0`, so `λ = 1/2`) has
`δ = χ/(2-χ)` (for `χ ≠ 2`). -/
theorem ae_oscillating_delta {χ : ℝ} (hχ : χ ≠ 2) :
    delta 0 (lamStat 0 0) χ = χ / (2 - χ) := by
  have h2 : 2 - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm hχ)
  rw [mk_oscillating]
  unfold delta
  have h3 : 1 - 1 / 2 * χ ≠ 0 := by
    intro h; apply h2; linear_combination 2 * h
  field_simp
  ring

/-- Bilbiie, Ch 4, p. 10 (corrected): the oscillating-THANK aggregate Euler equation is
`c_t = χ/(2-χ) E_t c_{t+1} - σ/(2-χ) r_t`: its coefficients are `δ` and `σ(1-λ)/(1-λχ)` at
`s = 0`, `λ = 1/2`. -/
theorem ae_oscillating_euler {σ χ : ℝ} (hχ : χ ≠ 2) :
    delta 0 (lamStat 0 0) χ = χ / (2 - χ) ∧ eulerCoef σ (lamStat 0 0) χ = σ / (2 - χ) := by
  refine ⟨ae_oscillating_delta hχ, ?_⟩
  have h2 : 2 - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm hχ)
  rw [mk_oscillating]
  unfold eulerCoef
  have h3 : 1 - 1 / 2 * χ ≠ 0 := by
    intro h; apply h2; linear_combination 2 * h
  field_simp
  ring

/-- Bilbiie, Ch 4, p. 10: even without risk, oscillating THANK compounds iff `χ > 1` and
discounts iff `χ < 1` (in the region `χ < 2`, i.e. `λχ < 1`). -/
theorem ae_oscillating_one_lt_iff {χ : ℝ} (hχ : χ < 2) :
    (1 < χ / (2 - χ) ↔ 1 < χ) ∧ (χ / (2 - χ) < 1 ↔ χ < 1) := by
  have h2 : 0 < 2 - χ := by linarith
  rw [one_lt_div h2, div_lt_one h2]
  constructor <;> constructor <;> intro h <;> linarith

/-- Bilbiie, Ch 4, p. 10 (printed error): the printed coefficient `χ/(1-χ)` differs from the true
`χ/(2-χ)` whenever `χ ∉ {0, 1, 2}`. -/
theorem ae_oscillating_printed_false {χ : ℝ} (h0 : χ ≠ 0) (h1 : χ ≠ 1) (h2 : χ ≠ 2) :
    χ / (1 - χ) ≠ χ / (2 - χ) := by
  have a1 : 1 - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have a2 : 2 - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
  rw [Ne, div_eq_div_iff a1 a2]
  intro h
  apply h0
  linear_combination h

/-- Bilbiie, Ch 4, p. 10: the saver consumption function with self-insurance,
`c^S_t = (1-β) y^S_t - σβ r_t + β E_t[s c^S_{t+1} + (1-s) c^H_{t+1}]`, aggregation
`c = λc^H + (1-λ)c^S` (today and tomorrow), `y = λy^H + (1-λ)y^S`, `c^H_t = y^H_t = χ y_t` and
`E_t c^H_{t+1} = χ E_t c_{t+1}` give the THANK PE curve
`c_t = [1-β(1-λχ)] y_t - (1-λ)βσ r_t + βδ(1-λχ) E_t c_{t+1}` (`λ ≠ 1`, `λχ ≠ 1`). -/
theorem ae_pe_curve {s σ β lam χ : ℝ} (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0)
    {c cH cS y yH yS r : ℕ → Ω → ℝ} {t : ℕ}
    (hS : cS t = (1 - β) • yS t - (σ * β) • r t +
      β • (s • 𝔼.E t (cS (t + 1)) + (1 - s) • 𝔼.E t (cH (t + 1))))
    (hagg : ∀ u, c u = lam • cH u + (1 - lam) • cS u)
    (hy : y t = lam • yH t + (1 - lam) • yS t) (hHy : cH t = yH t) (hH : cH t = χ • y t)
    (hH1 : 𝔼.E t (cH (t + 1)) = χ • 𝔼.E t (c (t + 1))) :
    c t = (1 - β * (1 - lam * χ)) • y t - ((1 - lam) * β * σ) • r t +
      (β * delta s lam χ * (1 - lam * χ)) • 𝔼.E t (c (t + 1)) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have hE : 𝔼.E t (c (t + 1)) = lam • 𝔼.E t (cH (t + 1)) + (1 - lam) • 𝔼.E t (cS (t + 1)) := by
    rw [hagg (t + 1), map_add, map_smul, map_smul]
  have hd := ae_delta_mul (s := s) hlc
  funext ω
  have e1 := congrFun hS ω
  have e2 := congrFun (hagg t) ω
  have e3 := congrFun hy ω
  have e4 := congrFun hHy ω
  have e5 := congrFun hH ω
  have e6 := congrFun hH1 ω
  have e7 := congrFun hE ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3 e4 e5 e6 e7 ⊢
  set D := delta s lam χ
  have eS : (1 - lam) * 𝔼.E t (cS (t + 1)) ω = (1 - lam * χ) * 𝔼.E t (c (t + 1)) ω := by
    linear_combination -e7 - lam * e6
  linear_combination e2 + (1 - lam) * e1 - (1 - β) * e3 + (1 - β) * lam * e4 + β * lam * e5 +
    β * s * eS + β * (1 - s) * (1 - lam) * e6 - β * 𝔼.E t (c (t + 1)) ω * hd

/-- Bilbiie, Ch 4, p. 10: in equilibrium (`y = c`) the THANK PE curve is the aggregate Euler
equation `c_t = δ E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t` (`β ≠ 0`, `λχ ≠ 1`). -/
theorem ae_pe_equilibrium {s σ β lam χ : ℝ} (hβ : β ≠ 0) (hlc : 1 - lam * χ ≠ 0)
    {c r : ℕ → Ω → ℝ} {t : ℕ} :
    c t = (1 - β * (1 - lam * χ)) • c t - ((1 - lam) * β * σ) • r t +
      (β * delta s lam χ * (1 - lam * χ)) • 𝔼.E t (c (t + 1)) ↔
      c t = delta s lam χ • 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t := by
  rw [funext_iff, funext_iff]
  refine forall_congr' fun ω => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eulerCoef]
  have hb : β * (1 - lam * χ) ≠ 0 := mul_ne_zero hβ hlc
  constructor
  · intro h
    field_simp
    apply mul_left_cancel₀ hb
    linear_combination (1 - lam * χ) * h
  · intro h
    rw [h]
    field_simp
    ring

/-- Bilbiie, Ch 4, Table 1, p. 10: the THANK total effect of a real-rate cut of persistence `p`
solves `Ω = δpΩ + σ(1-λ)/(1-λχ)`, so `Ω = σ/(1-δp)·(1-λ)/(1-λχ)`: the TANK total effect at
persistence `δp` (for `δp ≠ 1`, `λχ ≠ 1`). -/
theorem ae_table1_Omega {s σ p lam χ Om : ℝ} (hdp : delta s lam χ * p ≠ 1)
    (hlc : 1 - lam * χ ≠ 0) :
    Om = delta s lam χ * p * Om + eulerCoef σ lam χ ↔
      Om = totalEffect σ (delta s lam χ * p) lam χ := by
  have h1 : 1 - delta s lam χ * p ≠ 0 := sub_ne_zero.mpr (Ne.symm hdp)
  have ha : eulerCoef σ lam χ * (1 - lam * χ) = σ * (1 - lam) := by
    unfold eulerCoef; field_simp
  have hT : totalEffect σ (delta s lam χ * p) lam χ * ((1 - delta s lam χ * p) * (1 - lam * χ))
      = σ * (1 - lam) := by
    unfold totalEffect; field_simp
  have hk : (1 - delta s lam χ * p) * (1 - lam * χ) ≠ 0 := mul_ne_zero h1 hlc
  set D := delta s lam χ
  set a := eulerCoef σ lam χ
  set T := totalEffect σ (D * p) lam χ
  constructor
  · intro h
    apply mul_right_cancel₀ hk
    linear_combination (1 - lam * χ) * h + ha - hT
  · intro h
    apply mul_right_cancel₀ hlc
    rw [h]
    linear_combination hT - ha

/-- Bilbiie, Ch 4, Table 1, p. 10: for an AR(1) real-rate cut `r = -ε` of persistence `p`,
`c = Ω ε` with `Ω = σ/(1-δp)·(1-λ)/(1-λχ)` solves the THANK aggregate Euler equation. -/
theorem ae_table1_solution {s σ p lam χ : ℝ} (hdp : delta s lam χ * p ≠ 1)
    (hlc : 1 - lam * χ ≠ 0) {ε : ℕ → Ω → ℝ} (hε : 𝔼.IsAR1 p ε) (t : ℕ) :
    totalEffect σ (delta s lam χ * p) lam χ • ε t =
      delta s lam χ • 𝔼.E t (totalEffect σ (delta s lam χ * p) lam χ • ε (t + 1)) -
        eulerCoef σ lam χ • (-ε t) := by
  have hO := (ae_table1_Omega (σ := σ) (Om := totalEffect σ (delta s lam χ * p) lam χ) hdp
    hlc).mpr rfl
  rw [map_smul, hε.2 t]
  funext ω
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination ε t ω * hO

/-- Bilbiie, Ch 4, Table 1, p. 10: with `E_t c_{t+1} = p c_t` the THANK PE curve reads
`c = ω y - Ω_D r` with the indirect share `ω = (1-β(1-λχ))/(1-βδp(1-λχ))` and direct effect
`Ω_D = σβ(1-λ)/(1-βδp(1-λχ))`: the TANK objects at persistence `δp`. -/
theorem ae_table1_omega {s σ β p lam χ c y r : ℝ}
    (hD : 1 - β * (delta s lam χ * p) * (1 - lam * χ) ≠ 0)
    (hpe : c = (1 - β * (1 - lam * χ)) * y - (1 - lam) * β * σ * r +
      β * delta s lam χ * (1 - lam * χ) * (p * c)) :
    c = peSlope β (delta s lam χ * p) lam χ * y - peShift σ β (delta s lam χ * p) lam χ * r := by
  unfold peSlope peShift
  set D := delta s lam χ
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, eq_div_iff hD]
  linear_combination hpe

/-- Bilbiie, Ch 4, Table 1, pp. 10–11: the THANK NK cross: `Ω = Ω_D/(1-ω)` at persistence `δp`
(`β ≠ 0`, `λχ ≠ 1`, `δp ≠ 1`, `1-βδp(1-λχ) ≠ 0`). -/
theorem ae_table1_cross {s σ β p lam χ : ℝ} (hβ : β ≠ 0) (hlc : 1 - lam * χ ≠ 0)
    (hdp : delta s lam χ * p ≠ 1) (hD : 1 - β * (delta s lam χ * p) * (1 - lam * χ) ≠ 0) :
    totalEffect σ (delta s lam χ * p) lam χ =
      peShift σ β (delta s lam χ * p) lam χ / (1 - peSlope β (delta s lam χ * p) lam χ) :=
  core_totalEffect_eq_div hβ hlc hdp hD

/-- Bilbiie, Ch 4, p. 11: for a purely transitory shock (`p = 0`) the THANK multiplier and
indirect share are the TANK ones. -/
theorem ae_table1_p_zero (s σ β lam χ : ℝ) :
    totalEffect σ (delta s lam χ * 0) lam χ = totalEffect σ 0 lam χ ∧
      peSlope β (delta s lam χ * 0) lam χ = peSlope β 0 lam χ := by
  simp

/-- Bilbiie, Ch 4, p. 11: for a persistent shock (`0 < p < 1`, `δp < 1`) and `σ > 0`, `λ < 1`,
`λχ < 1`, the THANK multiplier exceeds the TANK one iff `δ > 1`: `δ` acts like extra
persistence. -/
theorem ae_table1_Omega_gt_iff {s σ p lam χ : ℝ} (hσ : 0 < σ) (hlam : lam < 1)
    (hlc : lam * χ < 1) (hp0 : 0 < p) (hp1 : p < 1) (hdp : delta s lam χ * p < 1) :
    totalEffect σ p lam χ < totalEffect σ (delta s lam χ * p) lam χ ↔ 1 < delta s lam χ := by
  have ha : 0 < (1 - lam) / (1 - lam * χ) := div_pos (by linarith) (by linarith)
  unfold totalEffect
  rw [mul_lt_mul_iff_of_pos_right ha, div_lt_div_iff_of_pos_left hσ (by linarith)
    (by linarith)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Bilbiie, Ch 4, p. 11: with `0 < β(1-λχ) < 1`, `p > 0` and `βδp(1-λχ) < 1`, the THANK
indirect share exceeds the TANK one iff `δ > 1`. -/
theorem ae_table1_omega_gt_iff {s β p lam χ : ℝ} (hB0 : 0 < β * (1 - lam * χ))
    (hB1 : β * (1 - lam * χ) < 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hdp : β * (delta s lam χ * p) * (1 - lam * χ) < 1) :
    peSlope β p lam χ < peSlope β (delta s lam χ * p) lam χ ↔ 1 < delta s lam χ := by
  have hBp : 0 < 1 - β * p * (1 - lam * χ) := by nlinarith
  have hpos : 0 < β * (1 - lam * χ) * p := mul_pos hB0 hp0
  unfold peSlope
  rw [div_lt_div_iff_of_pos_left (by linarith) hBp (by linarith)]
  set D := delta s lam χ
  constructor
  · intro h
    by_contra hc
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp hc) hpos.le]
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h hpos]

/-- Bilbiie, Ch 4, Table 2, p. 11 (KMV row, TANK): the implied `χ = 1.48`, `λ = 0.41` give the
multiplier ratio `Ω/Ω* = (1-λ)/(1-λχ) ∈ (1.50, 1.501)`, matching the printed `1.5`. -/
theorem ae_table2_kmv_tank :
    1.5 < eulerCoef 1 0.41 1.48 ∧ eulerCoef 1 0.41 1.48 < 1.501 := by
  norm_num [eulerCoef]

/-- Bilbiie, Ch 4, Table 2, p. 11 (MNS row, THANK, one period ahead): with `χ = 0.3`,
`λ = 0.21`, `1-s = 0.04`, `(1-λ)/(1-λχ)·δ ∈ (0.81, 0.82)` (printed `0.8`). -/
theorem ae_table2_mns_one :
    0.81 < eulerCoef 1 0.21 0.3 * delta 0.96 0.21 0.3 ∧
      eulerCoef 1 0.21 0.3 * delta 0.96 0.21 0.3 < 0.82 := by
  norm_num [eulerCoef, delta]

/-- Bilbiie, Ch 4, Table 2, p. 11 (MNS row, THANK, twenty periods ahead): with the same
parameters, `(1-λ)/(1-λχ)·δ²⁰ ∈ (0.45, 0.47)`, not the printed `0.4`. -/
theorem ae_table2_mns_twenty :
    0.45 < eulerCoef 1 0.21 0.3 * delta 0.96 0.21 0.3 ^ 20 ∧
      eulerCoef 1 0.21 0.3 * delta 0.96 0.21 0.3 ^ 20 < 0.47 := by
  norm_num [eulerCoef, delta]

end Bilbiie.THANK
