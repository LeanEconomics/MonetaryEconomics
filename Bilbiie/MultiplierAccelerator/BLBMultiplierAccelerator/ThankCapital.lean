/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBMultiplierAccelerator.SimpleModel
import BLBTHANK.CatchTwentyTwo

/-!
# THANK with capital: compounding, forward guidance and determinacy

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 6, "Policy Implications: Determinacy and
Forward Guidance", pp. 9–11. With idiosyncratic risk the savers' self-insurance Euler equation is
`c^S_t = s E_t c^S_{t+1} + (1-s) E_t c^H_{t+1} - r_t`; with the simple model's `c^H = χy`,
`i = ηy` and goods-market clearing, aggregate consumption obeys `c_t = Θ E_t c_{t+1} - Ω r_t`,
`Θ = 1 + (1-s)(χa-1)/(1-λχa)`, `Ω = (1-λ)/(1-λχa)`, `a = (1-I_Y)/(1-ηI_Y)`. This is the Ch 4
THANK aggregate Euler equation (`Bilbiie.THANK.ae_agg_euler_iff`) at effective cyclicality `χa`
and `σ = 1`: `Θ = δ(s, λ, χa)`.

Rational expectations are the `ExpectationSystem` of the Cochrane `KeynesianStickyPrices`
project. Forward guidance uses the Ch 2 iteration (`Bilbiie.RANKCross.fg_iterate`,
`fg_response`); determinacy uses the Ch 4 one-equation THANK results (`dt_one_equation`,
`dt_determinate_iff`, `dt_hank_taylor_iff`), which rest on the scalar determinacy theorem of
the Cochrane project.

## Main results

* `tk_thetaK_eq`, `tk_agg_euler_iff` (p. 9): the aggregate Euler equation with `Θ` and `Ω`.
* `tk_one_lt_theta_iff`, `tk_chi_accel_iff`, `tk_compounding_iff` (p. 9): compounding `Θ > 1` iff
  `χa > 1` iff `η > 1 + (1-χ)(1-I_Y)/I_Y` (an iff where the book writes `⇒`).
* `tk_compounding_acyclical`, `tk_fg_puzzle_procyclical` (p. 10): compounding (hence the
  forward-guidance puzzle) with acyclical (`χ = 1`, `η > 1`) or procyclical (`χ = 1/2`) income
  inequality.
* `tk_fg_iterate`, `tk_fg_response` (p. 10): `∂c_t/∂(-r_{t+T}) = Θᵀ Ω`.
* `tk_fg_strictMono_iff` (p. 10): the response increases with the horizon iff `Θ > 1` (printed
  "`Ω > 1`"); `tk_omega_iff_theta`: with risk (`s < 1`) and `λ > 0` the two are equivalent;
  `tk_omega_printed_tank`: without risk `Ω > 1` does not make the response increase.
* `tk_one_equation`, `tk_determinate_iff` (p. 10): with `r_t + E_t π_{t+1} = φ_π π_t` and
  `π_t = κc_t`, `(1 + φκΩ)c_t = (Θ + κΩ)E_t c_{t+1}`, determinate iff `|Θ + κΩ| < |1 + φκΩ|`.
* `tk_taylor_iff`, `tk_taylor_principle_K` (p. 10): `φ_π > 1 + (Θ-1)/(κΩ)` under explicit
  conditions on the primitives; `tk_determinacy_two_branch`: the full condition also admits
  `φ_π < -1 - (Θ+1)/(κΩ)`.
* `tk_threshold_gt_one_iff` (p. 11): the threshold exceeds the Taylor principle iff `Θ > 1`, iff
  `η > 1 + (1-χ)(1-I_Y)/I_Y`.

## Departures

* p. 10: "sufficiently procyclical such that `Ω > 1`" should read `Θ > 1`; under the section's
  maintained assumptions (`λ > 0`, `s < 1`, `1 - λχa > 0`) the two conditions are equivalent
  (`tk_omega_iff_theta`), but `Ω` is the impact multiplier, not the growth rate of the response.
* p. 10: "the coefficient on expected consumption must be less than one" — in absolute value; the
  printed threshold is the exact condition only for `1 + φκΩ ≥ 0`
  (`tk_determinacy_two_branch`).
* p. 9: the compounding condition is an iff, not only `⇒`.
-/

namespace Bilbiie.MultiplierAccelerator

open Cochrane.KeynesianStickyPrices Bilbiie.TANK Bilbiie.THANK

/-- Bilbiie, Ch 6, p. 9: the coefficient on expected consumption,
`Θ = 1 + (1-s)(χa-1)/(1-λχa)`. -/
noncomputable def thetaK (s lam χ IY η : ℝ) : ℝ :=
  1 + (1 - s) * (χ * accel IY η - 1) / (1 - lam * χ * accel IY η)

/-- Bilbiie, Ch 6, p. 9: `Θ` is the Ch 4 THANK coefficient `δ` at effective cyclicality `χa`. -/
theorem tk_thetaK_eq (s lam χ IY η : ℝ) : thetaK s lam χ IY η = delta s lam (χ * accel IY η) := by
  unfold thetaK delta
  ring

/-- Bilbiie, Ch 6, p. 9: without risk (`s = 1`) `Θ = 1`. -/
theorem tk_theta_tank (lam χ IY η : ℝ) : thetaK 1 lam χ IY η = 1 := by
  simp [thetaK]

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 6, p. 9: with `c = λc^H + (1-λ)c^S`, `c^H = χy`, goods-market clearing and
`i = ηy`, the self-insurance Euler equation
`c^S_t = s E_t c^S_{t+1} + (1-s) E_t c^H_{t+1} - r_t` holds at every date iff
`c_t = Θ E_t c_{t+1} - Ω r_t` does (for `λ ≠ 1`, `1 - ηI_Y ≠ 0`, `1 - λχa ≠ 0`). -/
theorem tk_agg_euler_iff {s lam χ IY η : ℝ} (hlam : lam ≠ 1) (hηI : 1 - η * IY ≠ 0)
    (hlc : 1 - lam * χ * accel IY η ≠ 0) {y c cH cS i r : ℕ → Ω → ℝ}
    (hagg : ∀ t, c t = lam • cH t + (1 - lam) • cS t) (hH : ∀ t, cH t = χ • y t)
    (hg : ∀ t, y t = (1 - IY) • c t + IY • i t) (hi : ∀ t, i t = η • y t) :
    (∀ t, cS t = s • 𝔼.E t (cS (t + 1)) + (1 - s) • 𝔼.E t (cH (t + 1)) - r t) ↔
      ∀ t, c t = thetaK s lam χ IY η • 𝔼.E t (c (t + 1)) - multKY lam χ IY η • r t := by
  have hlc' : 1 - lam * (χ * accel IY η) ≠ 0 := by rwa [← mul_assoc]
  have h := ae_agg_euler_iff 𝔼 (s := s) (σ := 1) (r := r) hlam hlc' hagg (sm_htm_eq hηI hH hg hi)
  simp only [one_smul] at h
  rw [tk_thetaK_eq, sm_multKY_eq]
  exact h

/-- Bilbiie, Ch 6, p. 9: with risk (`s < 1`) and `λχa < 1`, compounding `Θ > 1` iff `χa > 1`. -/
theorem tk_one_lt_theta_iff {s lam χ IY η : ℝ} (hs : s < 1) (hlc : lam * χ * accel IY η < 1) :
    1 < thetaK s lam χ IY η ↔ 1 < χ * accel IY η := by
  rw [tk_thetaK_eq]
  exact ae_one_lt_delta_iff hs (by rwa [← mul_assoc])

/-- Bilbiie, Ch 6, p. 9: for `I_Y > 0` and `1 - ηI_Y > 0`, `χa > 1` iff
`η > 1 + (1-χ)(1-I_Y)/I_Y`. -/
theorem tk_chi_accel_iff {χ IY η : ℝ} (hI : 0 < IY) (hηI : 0 < 1 - η * IY) :
    1 < χ * accel IY η ↔ 1 + (1 - χ) * (1 - IY) / IY < η := by
  unfold accel
  rw [mul_div_assoc', one_lt_div hηI, ← lt_sub_iff_add_lt', div_lt_iff₀ hI]
  constructor <;> intro h <;> linarith

/-- Bilbiie, Ch 6, p. 9: compounding. With risk, `λχa < 1`, `I_Y > 0` and `1 - ηI_Y > 0`,
`Θ > 1` iff investment is procyclical enough, `η > 1 + (1-χ)(1-I_Y)/I_Y`. -/
theorem tk_compounding_iff {s lam χ IY η : ℝ} (hs : s < 1) (hlc : lam * χ * accel IY η < 1)
    (hI : 0 < IY) (hηI : 0 < 1 - η * IY) :
    1 < thetaK s lam χ IY η ↔ 1 + (1 - χ) * (1 - IY) / IY < η :=
  (tk_one_lt_theta_iff hs hlc).trans (tk_chi_accel_iff hI hηI)

/-- Bilbiie, Ch 6, p. 10: with acyclical income inequality (`χ = 1`) and `η > 1`, the model
compounds (`s < 1`, `λa < 1`, `I_Y > 0`, `1 - ηI_Y > 0`). -/
theorem tk_compounding_acyclical {s lam IY η : ℝ} (hs : s < 1) (hla : lam * accel IY η < 1)
    (hI : 0 < IY) (hηI : 0 < 1 - η * IY) (hη : 1 < η) : 1 < thetaK s lam 1 IY η := by
  rw [tk_compounding_iff hs (by rwa [mul_one]) hI hηI]
  simpa using hη

/-- Bilbiie, Ch 6, p. 10: compounding with procyclical income inequality: at `χ = 1/2`,
`s = 1/2`, `λ = 1/5`, `I_Y = 1/2`, `η = 9/5` (so `1 - ηI_Y = 1/10 > 0`, `a = 5`,
`λχa = 1/2 < 1`) `Θ = 5/2 > 1`. -/
theorem tk_fg_puzzle_procyclical :
    0 < 1 - (9 / 5 : ℝ) * (1 / 2) ∧ (1 / 5 : ℝ) * (1 / 2) * accel (1 / 2) (9 / 5) < 1 ∧
      thetaK (1 / 2) (1 / 5) (1 / 2) (1 / 2) (9 / 5) = 5 / 2 := by
  unfold thetaK accel
  norm_num

/-- Bilbiie, Ch 6, p. 10: iterating `c_t = Θ E_t c_{t+1} - Ω r_t` for `T` periods,
`c_t = Θᵀ E_t c_{t+T} - Ω ∑_{j<T} Θʲ E_t r_{t+j}` (Ch 2 `fg_iterate`). -/
theorem tk_fg_iterate {s lam χ IY η : ℝ} {c r : ℕ → Ω → ℝ} (hr : 𝔼.Adapted r)
    (hc : ∀ t, c t = thetaK s lam χ IY η • 𝔼.E t (c (t + 1)) - multKY lam χ IY η • r t)
    (t T : ℕ) :
    c t = thetaK s lam χ IY η ^ T • 𝔼.E t (c (t + T)) -
      multKY lam χ IY η • ∑ j ∈ Finset.range T, thetaK s lam χ IY η ^ j • 𝔼.E t (r (t + j)) :=
  Bilbiie.RANKCross.fg_iterate 𝔼 hr hc t T

/-- Bilbiie, Ch 6, p. 10: an announced cut `ε` in `r_{t+T}` (horizon `N > T`, same terminal
expectation) raises `c_t` by `Ω Θᵀ ε`: `∂c_t/∂(-r_{t+T}) = ΘᵀΩ` (Ch 2 `fg_response`). -/
theorem tk_fg_response {s lam χ IY η ε : ℝ} {c c' r r' : ℕ → Ω → ℝ} (hr : 𝔼.Adapted r)
    (hr' : 𝔼.Adapted r')
    (hc : ∀ t, c t = thetaK s lam χ IY η • 𝔼.E t (c (t + 1)) - multKY lam χ IY η • r t)
    (hc' : ∀ t, c' t = thetaK s lam χ IY η • 𝔼.E t (c' (t + 1)) - multKY lam χ IY η • r' t)
    {t T N : ℕ} (hTN : T < N)
    (hcut : ∀ j < N, r' (t + j) = r (t + j) - fun _ => if j = T then ε else 0)
    (hterm : 𝔼.E t (c' (t + N)) = 𝔼.E t (c (t + N))) :
    c' t - c t = fun _ => multKY lam χ IY η * thetaK s lam χ IY η ^ T * ε :=
  Bilbiie.RANKCross.fg_response 𝔼 hr hr' hc hc' hTN hcut hterm

/-- Bilbiie, Ch 6, p. 10: for `Ω > 0` and a cut `ε > 0`, the response `ΩΘᵀε` is strictly
increasing in the horizon `T` iff `Θ > 1` (the book prints "`Ω > 1`"). -/
theorem tk_fg_strictMono_iff {θ w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) :
    StrictMono (fun T : ℕ => w * θ ^ T * ε) ↔ 1 < θ := by
  have hwe : 0 < w * ε := mul_pos hw hε
  constructor
  · intro h
    have h1 := h (Nat.lt_succ_self 0)
    simp only [pow_zero, pow_one] at h1
    nlinarith
  · intro h m n hmn
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ h hmn) hw) hε

/-- Bilbiie, Ch 6, p. 10: for `λ > 0` and `1 - λχa > 0`, `Ω > 1` iff `χa > 1`. -/
theorem tk_omega_gt_one_iff {lam χ IY η : ℝ} (hl0 : 0 < lam) (hA : 0 < 1 - lam * χ * accel IY η) :
    1 < multKY lam χ IY η ↔ 1 < χ * accel IY η := by
  rw [multKY, one_lt_div hA, mul_assoc]
  constructor
  · intro h
    by_contra hc
    nlinarith [not_lt.mp hc]
  · intro h
    nlinarith

/-- Bilbiie, Ch 6, p. 10: with risk (`s < 1`), `λ > 0` and `1 - λχa > 0`, the printed condition
`Ω > 1` is equivalent to the correct one, `Θ > 1`. -/
theorem tk_omega_iff_theta {s lam χ IY η : ℝ} (hl0 : 0 < lam) (hs : s < 1)
    (hA : 0 < 1 - lam * χ * accel IY η) :
    1 < multKY lam χ IY η ↔ 1 < thetaK s lam χ IY η :=
  (tk_omega_gt_one_iff hl0 hA).trans (tk_one_lt_theta_iff hs (by linarith)).symm

/-- Bilbiie, Ch 6, p. 10: `Ω > 1` alone does not make the response increase with the horizon:
without risk (`s = 1`) at `λ = I_Y = 1/2`, `χ = 1`, `η = 5/4`, `Ω = 3/2 > 1` but `Θ = 1` and the
response `ΩΘᵀ` is constant. -/
theorem tk_omega_printed_tank :
    multKY (1 / 2) 1 (1 / 2) (5 / 4) = 3 / 2 ∧
      ¬ StrictMono (fun T : ℕ => multKY (1 / 2) 1 (1 / 2) (5 / 4) * thetaK 1 (1 / 2) 1 (1 / 2)
        (5 / 4) ^ T * 1) := by
  refine ⟨by unfold multKY accel; norm_num, fun h => ?_⟩
  have h1 := h (Nat.lt_succ_self 0)
  simp only [tk_theta_tank, one_pow] at h1
  exact lt_irrefl _ h1

/-- Bilbiie, Ch 6, p. 10: substituting the rule `r_t + E_t π_{t+1} = φ_π π_t` and the static
Phillips curve `π_t = κc_t` into `c_t = Θ E_t c_{t+1} - Ω r_t` gives
`(1 + φ_π κΩ) c_t = (Θ + κΩ) E_t c_{t+1}` (Ch 4 `dt_one_equation`). -/
theorem tk_one_equation {s lam χ IY η κ φ : ℝ} {c π r : ℕ → Ω → ℝ}
    (heu : ∀ t, c t = thetaK s lam χ IY η • 𝔼.E t (c (t + 1)) - multKY lam χ IY η • r t)
    (hrule : ∀ t, r t + 𝔼.E t (π (t + 1)) = φ • π t) (hpc : ∀ t, π t = κ • c t) :
    ForwardSolution.ScalarEq 𝔼 (1 + φ * κ * multKY lam χ IY η)
      (thetaK s lam χ IY η + κ * multKY lam χ IY η) 0 c :=
  dt_one_equation 𝔼 (i := fun t => φ • π t)
    (fun t => by rw [← eq_sub_of_add_eq (hrule t)]; exact heu t) hpc (fun _ => rfl)

/-- Bilbiie, Ch 6, p. 10: the equilibrium is determinate (exactly one bounded solution for every
bounded adapted forcing) iff `|Θ + κΩ| < |1 + φ_π κΩ|` (Ch 4 `dt_determinate_iff`). -/
theorem tk_determinate_iff [Nonempty Ω] {s lam χ IY η κ φ : ℝ}
    (hAB : 1 + φ * κ * multKY lam χ IY η ≠ 0 ∨ thetaK s lam χ IY η + κ * multKY lam χ IY η ≠ 0) :
    (∀ f : ℕ → Ω → ℝ, BoundedProc f → 𝔼.Adapted f →
      ∃! z, BoundedProc z ∧ ForwardSolution.ScalarEq 𝔼 (1 + φ * κ * multKY lam χ IY η)
        (thetaK s lam χ IY η + κ * multKY lam χ IY η) f z) ↔
      |thetaK s lam χ IY η + κ * multKY lam χ IY η| < |1 + φ * κ * multKY lam χ IY η| :=
  dt_determinate_iff 𝔼 hAB

/-- Bilbiie, Ch 6, p. 10: for `κ > 0`, `Ω > 0`, `φ_π ≥ 0` and `Θ + κΩ ≥ 0`, determinacy iff
`φ_π > 1 + (Θ-1)/(κΩ)` (Ch 4 `dt_hank_taylor_iff`). -/
theorem tk_taylor_iff {s lam χ IY η κ φ : ℝ} (hκ : 0 < κ) (hw : 0 < multKY lam χ IY η)
    (hφ : 0 ≤ φ) (hv : 0 ≤ thetaK s lam χ IY η + κ * multKY lam χ IY η) :
    |thetaK s lam χ IY η + κ * multKY lam χ IY η| < |1 + φ * κ * multKY lam χ IY η| ↔
      1 + (thetaK s lam χ IY η - 1) / (κ * multKY lam χ IY η) < φ :=
  dt_hank_taylor_iff hκ hw hφ hv

/-- Bilbiie, Ch 6, p. 9: for `0 ≤ s ≤ 1`, `λ ≤ 1`, `χa ≥ 0` and `1 - λχa > 0`, `Θ ≥ 0`. -/
theorem tk_theta_nonneg {s lam χ IY η : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hl1 : lam ≤ 1)
    (hx : 0 ≤ χ * accel IY η) (hA : 0 < 1 - lam * χ * accel IY η) :
    0 ≤ thetaK s lam χ IY η := by
  have hA' : 0 < 1 - lam * (χ * accel IY η) := by rwa [← mul_assoc]
  have h := ae_delta_mul (s := s) hA'.ne'
  rw [tk_thetaK_eq]
  have hr : 0 ≤ s * (1 - lam * (χ * accel IY η)) + (1 - s) * (1 - lam) * (χ * accel IY η) :=
    add_nonneg (mul_nonneg hs0 hA'.le) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hx)
  by_contra hc
  nlinarith [not_le.mp hc]

/-- Bilbiie, Ch 6, p. 10: the determinacy condition from primitives. For `κ > 0`, `φ_π ≥ 0`,
`0 ≤ s ≤ 1`, `0 ≤ λ < 1`, `χ ≥ 0`, `0 < I_Y < 1`, `1 - ηI_Y > 0` and `1 - λχa > 0`, the
equilibrium is determinate iff `φ_π > 1 + (Θ-1)/(κΩ)`. -/
theorem tk_taylor_principle_K {s lam χ IY η κ φ : ℝ} (hκ : 0 < κ) (hφ : 0 ≤ φ) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hl1 : lam < 1) (hχ : 0 ≤ χ) (hI1 : IY < 1) (hηI : 0 < 1 - η * IY)
    (hA : 0 < 1 - lam * χ * accel IY η) :
    |thetaK s lam χ IY η + κ * multKY lam χ IY η| < |1 + φ * κ * multKY lam χ IY η| ↔
      1 + (thetaK s lam χ IY η - 1) / (κ * multKY lam χ IY η) < φ := by
  have ha : 0 < accel IY η := div_pos (by linarith) hηI
  have hw : 0 < multKY lam χ IY η := div_pos (by linarith) hA
  have hθ := tk_theta_nonneg hs0 hs1 hl1.le (mul_nonneg hχ ha.le) hA
  exact tk_taylor_iff hκ hw hφ (add_nonneg hθ (mul_pos hκ hw).le)

/-- Bilbiie, Ch 6, p. 10: the full determinacy region. For `κΩ > 0` and `Θ + κΩ ≥ 0`,
`|Θ + κΩ| < |1 + φκΩ|` iff `φ > 1 + (Θ-1)/(κΩ)` or `φ < -1 - (Θ+1)/(κΩ)`; the book records only
the first branch. -/
theorem tk_determinacy_two_branch {θ w κ φ : ℝ} (hkw : 0 < κ * w) (hv : 0 ≤ θ + κ * w) :
    |θ + κ * w| < |1 + φ * κ * w| ↔
      1 + (θ - 1) / (κ * w) < φ ∨ φ < -1 - (θ + 1) / (κ * w) := by
  have e1 : 1 + (θ - 1) / (κ * w) = (κ * w + θ - 1) / (κ * w) := by
    rw [eq_div_iff hkw.ne', add_mul, div_mul_cancel₀ _ hkw.ne']
    ring
  have e2 : -1 - (θ + 1) / (κ * w) = (-(κ * w) - (θ + 1)) / (κ * w) := by
    rw [eq_div_iff hkw.ne', sub_mul, div_mul_cancel₀ _ hkw.ne']
    ring
  rw [abs_of_nonneg hv, lt_abs, e1, e2, div_lt_iff₀ hkw, lt_div_iff₀ hkw]
  constructor
  · rintro (h | h)
    · left
      linarith
    · right
      linarith
  · rintro (h | h)
    · left
      linarith
    · right
      linarith

/-- Bilbiie, Ch 6, p. 11: for `κΩ > 0` the determinacy threshold exceeds the Taylor principle iff
`Θ > 1`; with risk, `λχa < 1`, `I_Y > 0` and `1 - ηI_Y > 0`, iff
`η > 1 + (1-χ)(1-I_Y)/I_Y`. -/
theorem tk_threshold_gt_one_iff {s lam χ IY η κ : ℝ} (hkw : 0 < κ * multKY lam χ IY η)
    (hs : s < 1) (hlc : lam * χ * accel IY η < 1) (hI : 0 < IY) (hηI : 0 < 1 - η * IY) :
    (1 < 1 + (thetaK s lam χ IY η - 1) / (κ * multKY lam χ IY η) ↔ 1 < thetaK s lam χ IY η) ∧
      (1 < thetaK s lam χ IY η ↔ 1 + (1 - χ) * (1 - IY) / IY < η) := by
  refine ⟨?_, tk_compounding_iff hs hlc hI hηI⟩
  rw [lt_add_iff_pos_right, div_pos_iff_of_pos_right hkw, sub_pos]

end Bilbiie.MultiplierAccelerator
