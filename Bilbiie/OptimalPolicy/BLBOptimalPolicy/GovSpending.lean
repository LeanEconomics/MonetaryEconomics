/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBOptimalPolicy.Separation
import BLBTANK.FiscalMultipliers

/-!
# Government spending with unequal tax incidence: cost-pull shocks and optimal spending

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 8, "Government Spending", "Optimal Monetary
Policy with Exogenous Government Spending" and "Optimal Monetary and Fiscal Policy with
Endogenous Government Spending", pp. 19–23. Spending `G = T` is financed by lump-sum taxes, a
share `α` paid by the hand-to-mouth; `g̃ = g/(1-G_Y)`, `ϕ̃ = ϕ(1-G_Y)`,
`z̃ = (1 + (ϕ̃σ)⁻¹)⁻¹ = ϕ̃/(ϕ̃+σ⁻¹)`.

The loss with spending, `Φ̃` and the `Ψ` of p. 22 are not printed (Bilbiie, Monacelli and Perotti
2024 is not available). For exogenous spending we take the loss of the transfers case with
`ϕ̃` for `ϕ`, `z̃` for `z` and the welfare-relevant gap `x = c + z̃g̃` (the Phillips curve of
fn 17); it reproduces the printed `c + z̃g̃` and `γ` exactly. For endogenous spending the printed
first-order condition is taken as given and `Ψ > 0` is a free parameter.

## Main results

* `gs_tax_split`, `gs_tax_printed_false` (p. 19): `t^H = (α/λ)g = g - (1-α/λ)g`; the printed
  budget `λT^H + (1-λ)T^H` would force `α = λ`.
* `gs_flex` (p. 20): flexible prices give `c* = -z̃g̃`.
* `gs_cH_ch3`, `gs_cH_printed_false` (p. 20): `c^H = χc + z̃(χ - α/λ)g̃`, but the printed middle
  step `χc - z̃t^H` drops the wage effect `χz̃g̃` of spending.
* `gs_gamma`, `gs_agg_euler`, `gs_ad_equivalence`, `gs_no_equivalence` (p. 20): inequality, the
  aggregate Euler equation (reusing the Ch 3 `fm_euler_is`), the AD equivalence as an iff, and
  no equivalence iff `χ = α/λ`.
* `gs_c_star_star` (p. 22): `c** = c* + (1-α/λ)/(1-χ) z̃g̃ = -(χ-α/λ)/(χ-1) z̃g̃`.
* `gs_exog_solution`, `gs_exog_pi`, `gs_exog_pi_printed_false`, `gs_exog_signs` (p. 21): the
  optimal gap `c + z̃g̃ = -(1-α/λ)(χ-1) λ/(1-λ) Φ̃/(1+σϕ̃) g̃` and `γ` as printed, but
  `π = κ/(1-βp)(c + z̃g̃)` without the printed extra `Φ̃`; progressive taxes and `χ > 1` bring a
  negative gap and deflation.
* `gs_endog_foc`, `gs_endog_consistent`, `gs_uniform_separation`, `gs_g_sign`,
  `gs_countercyclical`, `gs_printed_chi_lt_one_false`, `gs_regressive_procyclical`
  (pp. 22–23): the printed solution satisfies the printed first-order condition for every `Ψ`;
  uniform incidence gives `g̃ = 0`; the sign of `g̃` is that of `(1-α/λ)(χ-1)`; spending is
  countercyclical for `α < λ` and `χ > 1` (the printed "`χ < 1`" is wrong: then it is
  procyclical).
-/

namespace Bilbiie.OptimalPolicy

open Gali.DiscretionCommitment Gali.DiscretionCommitment.LossAndCostPush Bilbiie.TANK

/-- Bilbiie, Ch 8, p. 19: with `λt^H = αt` and `t = g` (`λ ≠ 0`), `t^H = (α/λ)g`, which
decomposes into the uniform part `g` minus the exogenous redistribution `(1-α/λ)t`. -/
theorem gs_tax_split {lam α t g tH : ℝ} (hlam : lam ≠ 0) (hH : lam * tH = α * t) (hb : t = g) :
    tH = α / lam * g ∧ tH = g - (1 - α / lam) * t := by
  have h : tH = α / lam * g := by rw [← hb]; field_simp; linarith
  exact ⟨h, by rw [h, hb]; ring⟩

/-- Bilbiie, Ch 8, p. 19 (**the printed budget is wrong**): `G = T = λT^H + (1-λ)T^H` (for
`T^S`) together with `λT^H = αT`, `T ≠ 0`, would force `α = λ`: no non-uniform incidence. -/
theorem gs_tax_printed_false {lam α T TH : ℝ} (hT : T ≠ 0) (hb : T = lam * TH + (1 - lam) * TH)
    (hH : lam * TH = α * T) : α = lam := by
  have h1 : T = TH := by linarith
  rw [← h1] at hH
  have : (lam - α) * T = 0 := by linarith
  have := (mul_eq_zero.mp this).resolve_right hT
  linarith

/-- Bilbiie, Ch 8, p. 20 (**flexible prices with spending**): with output
`y = (1-G_Y)c + g` (`g` in units of steady-state output), the wage `w = ϕy + σ⁻¹c` and constant
marginal cost `w = 0`, consumption is `c* = -z̃g̃`, `z̃ = ϕ̃/(ϕ̃+σ⁻¹)`, `ϕ̃ = ϕ(1-G_Y)`,
`g̃ = g/(1-G_Y)`. -/
theorem gs_flex {ϕ σ GY c g y w : ℝ} (hG : 1 - GY ≠ 0) (hden : ϕ * (1 - GY) + σ⁻¹ ≠ 0)
    (hy : y = (1 - GY) * c + g) (hw : w = ϕ * y + σ⁻¹ * c) (hw0 : w = 0) :
    c = -(zeta (ϕ * (1 - GY)) σ * (g / (1 - GY))) := by
  unfold zeta
  rw [hw0, hy] at hw
  have hc : c = -(ϕ * g) / (ϕ * (1 - GY) + σ⁻¹) := by rw [eq_div_iff hden]; linarith
  rw [hc]
  field_simp

/-- Bilbiie, Ch 8, p. 20 via Ch 3, p. 15: the Ch 3 derivation (`fm_cH`, `fm_cH_disposable`)
gives hand-to-mouth consumption `c^H = χc + ζ(χ - α/λ)g` from the budget with taxes
`c^H = w + n^H + (τ^D/λ)d - t^H`, labour supply, `d = -w`, the wage `w = (ϕ+σ⁻¹)c + ϕg` and
`t^H = (α/λ)g`. -/
theorem gs_cH_ch3 {ϕ σ τD lam α w c g cH nH d tH : ℝ} (hden : ϕ + σ⁻¹ ≠ 0)
    (hb : cH = w + nH + τD / lam * d - tH) (hls : ϕ * nH = w - σ⁻¹ * cH) (hd : d = -w)
    (hw : w = (ϕ + σ⁻¹) * c + ϕ * g) (htH : tH = α / lam * g) :
    cH = chi ϕ τD lam * c + zeta ϕ σ * (chi ϕ τD lam - α / lam) * g :=
  fm_cH_disposable (fm_cH hden hb hls hd hw) htH rfl

/-- Bilbiie, Ch 8, p. 20 (**the printed middle step**): `χc - z̃t^H` with `t^H = (α/λ)g̃` is not
`χc + z̃(χ - α/λ)g̃`: the two differ by `χz̃g̃`, the wage effect of spending; the right-hand side
is `χc + χz̃g̃ - z̃t^H`. -/
theorem gs_cH_printed_false (χ zt lam α c g : ℝ) :
    (χ * c + zt * (χ - α / lam) * g) - (χ * c - zt * (α / lam * g)) = χ * zt * g ∧
      χ * c + zt * (χ - α / lam) * g = χ * c + χ * zt * g - zt * (α / lam * g) := by
  constructor <;> ring

/-- Bilbiie, Ch 8, pp. 20–22: with `c = λc^H + (1-λ)c^S` and `c^H = χc + z̃(χ - α/λ)g̃`,
inequality is `γ = ((1-χ)c - z̃(χ-α/λ)g̃)/(1-λ)`, and in terms of the gap `x = c + z̃g̃`,
`γ = (1-χ)/(1-λ) x - z̃(1-α/λ)/(1-λ) g̃`: spending acts as transfers `f = (1-α/λ)g̃`. -/
theorem gs_gamma {lam χ zt α c cH cS g : ℝ} (hlam : lam ≠ 1)
    (hagg : c = lam * cH + (1 - lam) * cS) (hH : cH = χ * c + zt * (χ - α / lam) * g) :
    cS - cH = ((1 - χ) * c - zt * (χ - α / lam) * g) / (1 - lam) ∧
      cS - cH = (1 - χ) / (1 - lam) * (c + zt * g) - zt / (1 - lam) * ((1 - α / lam) * g) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have e := tr_gamma hlam hagg (f := (χ - α / lam) * g) (z := zt) (χ := χ)
    (by rw [hH]; ring)
  constructor
  · rw [e]; field_simp
  · rw [e]; field_simp; ring

/-- Bilbiie, Ch 8, p. 22 (**perfect insurance with spending**): with `c* = -z̃g̃`,
`c** = c* + (1-α/λ)/(1-χ) z̃g̃ = -(χ-α/λ)/(χ-1) z̃g̃`, and `γ = 0` iff `c = c**` (`χ ≠ 1`,
`λ ≠ 1`). -/
theorem gs_c_star_star {lam χ zt α c g : ℝ} (hlam : lam ≠ 1) (hχ : χ ≠ 1) :
    -(zt * g) + (1 - α / lam) / (1 - χ) * (zt * g) = -((χ - α / lam) / (χ - 1)) * (zt * g) ∧
      (((1 - χ) * c - zt * (χ - α / lam) * g) / (1 - lam) = 0 ↔
        c = -((χ - α / lam) / (χ - 1)) * (zt * g)) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have h2 : χ - 1 ≠ 0 := sub_ne_zero.mpr hχ
  have h3 : 1 - χ ≠ 0 := fun h => h2 (by linarith)
  refine ⟨by field_simp; ring, ?_⟩
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp
    ring

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 8, p. 20 (**the aggregate Euler equation with spending**, via the Ch 3
`fm_euler_is`): with `c^H_t = χc_t + z̃(χ - α/λ)g̃_t`, the saver Euler equation holds iff
`c_t = E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t + λz̃/(1-λχ)(χ - α/λ)(g̃_t - E_t g̃_{t+1})`. -/
theorem gs_agg_euler {σ lam χ zt α : ℝ} (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0)
    {c cH cS g r : ℕ → Ω → ℝ} (hagg : ∀ t, c t = lam • cH t + (1 - lam) • cS t)
    (hH : ∀ t, cH t = χ • c t + (zt * (χ - α / lam)) • g t) :
    (∀ t, cS t = 𝔼.E t (cS (t + 1)) - σ • r t) ↔
      ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t +
        (lam * zt / (1 - lam * χ) * (χ - α / lam)) • (g t - 𝔼.E t (g (t + 1))) :=
  fm_euler_is (toCochrane 𝔼) hlam hlc hagg hH

/-- Bilbiie, Ch 8, p. 20 (**monetary–fiscal AD equivalence with spending**, as an iff): a
consumption path supported by real rates `r` (no spending) is supported by spending `g̃` at a
zero real rate iff `σ(1-λ)(-r_t) = λz̃(χ - α/λ)(g̃_t - E_t g̃_{t+1})` at every date. -/
theorem gs_ad_equivalence {σ lam χ zt α : ℝ} (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0)
    {c g r : ℕ → Ω → ℝ}
    (hr : ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t +
      (lam * (zt * (χ - α / lam)) / (1 - lam * χ)) • (0 - 𝔼.E t 0)) :
    (∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • (0 : Ω → ℝ) +
        (lam * (zt * (χ - α / lam)) / (1 - lam * χ)) • (g t - 𝔼.E t (g (t + 1)))) ↔
      ∀ t, (σ * (1 - lam)) • (-r t) = (lam * (zt * (χ - α / lam))) • (g t - 𝔼.E t (g (t + 1))) :=
  tr_ad_equivalence 𝔼 hlam hlc hr

/-- Bilbiie, Ch 8, p. 20 ("if `χ = α/λ`, then there can be no equivalence"): the spending
coefficient `λz̃(χ - α/λ)` vanishes iff `χ = α/λ` (`λ, z̃ ≠ 0`), and then no spending path can
replace a nonzero real rate (`σ ≠ 0`, `λ ≠ 1`). -/
theorem gs_no_equivalence {σ lam χ zt α : ℝ} (hl0 : lam ≠ 0) (hl1 : lam ≠ 1) (hσ : σ ≠ 0)
    (hz : zt ≠ 0) :
    (lam * (zt * (χ - α / lam)) = 0 ↔ χ = α / lam) ∧
      (χ = α / lam → ∀ r G : ℝ, r ≠ 0 →
        (σ * (1 - lam)) * (-r) ≠ lam * (zt * (χ - α / lam)) * G) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hl1)
  have key : lam * (zt * (χ - α / lam)) = 0 ↔ χ = α / lam := by
    constructor
    · intro h
      have := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hl0)).resolve_left hz
      linarith
    · intro h; rw [h]; ring
  refine ⟨key, fun h r G hr => ?_⟩
  rw [key.mpr h, zero_mul]
  exact mul_ne_zero (mul_ne_zero hσ h1) (neg_ne_zero.mpr hr)

/-- Bilbiie, Ch 8, p. 21 (**optimal monetary policy with exogenous spending**, existence and
uniqueness): with the transfers loss at `ϕ̃` and `z̃ = ϕ̃/(ϕ̃+σ⁻¹)`, the welfare-relevant gap
`x = c + z̃g̃`, `κ = θ(ϕ̃+σ⁻¹)/ψ`, and inequality `γ = (1-χ)/(1-λ)x - z̃/(1-λ)(1-α/λ)g̃`, the
unique bounded discretionary equilibrium is that of the transfers case with `f = (1-α/λ)g̃`:
`x = (1-α/λ) c_f g̃ + c_u u`, `π = (1-α/λ) π_f g̃ + π_u u` (at `ϕ̃`). -/
theorem gs_exog_solution {β p θ lam χ ϕt σ ψ κ α : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hϕ : 0 < ϕt) (hσ : 0 < σ) (hψ : 0 < ψ) (hθ : 0 ≤ θ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hp1 : p < 1) (hκ : κ = kappaT θ σ ϕt ψ) {g u x infl : ℕ → Ω → ℝ} (hg : 𝔼.IsAR1 p g)
    (hu : 𝔼.IsAR1 p u) (hgb : BoundedProc g) (hub : BoundedProc u) (hxb : BoundedProc x)
    (hpb : BoundedProc infl) :
    IneqDiscretionEq 𝔼 β κ (alphaY σ ϕt ψ) (alphaGamma lam σ ϕt ψ) ((1 - χ) / (1 - lam)) u
        (fun t => (-(zeta ϕt σ / (1 - lam))) • ((1 - α / lam) • g t)) x infl ↔
      x = (fun t => ((1 - α / lam) * exCf β p κ θ lam χ ϕt σ) • g t +
          exCu β p κ θ lam χ ϕt σ • u t) ∧
        infl = (fun t => ((1 - α / lam) * exPf β p κ θ lam χ ϕt σ) • g t +
          exPu β p κ θ lam χ ϕt σ • u t) := by
  have hf : 𝔼.IsAR1 p (fun t => (1 - α / lam) • g t) := by
    have := dlq_isAR1_lin 𝔼 (a := 1 - α / lam) (b := 0) hg hg
    simpa only [zero_smul, add_zero] using this
  have hfb : BoundedProc (fun t => (1 - α / lam) • g t) := by
    have := dlq_bounded_lin (Ω := Ω) (a := 1 - α / lam) (b := 0) hgb hgb
    simpa only [zero_smul, add_zero] using this
  rw [ex_solution 𝔼 h0 h1 hϕ hσ hψ hθ hβ0 hβ1 hp1 hκ hf hu hfb hub hxb hpb]
  simp only [smul_smul, mul_comm]

/-- Bilbiie, Ch 8, p. 21: under the optimal policy without cost-push shocks, the spending
coefficients are the printed `c + z̃g̃ = -(1-α/λ)(χ-1) λ/(1-λ) Φ̃/(1+σϕ̃) g̃` and
`γ = -(1-α/λ)(1 + κθ/(1-βp)) z̃Φ̃/(1-λ) g̃`, while inflation is
`π = κ/(1-βp) (c + z̃g̃)` (**corrected**: no factor `Φ̃`). -/
theorem gs_exog_pi {β p κ θ lam χ ϕt σ α : ℝ} (hβp : β * p < 1) :
    (1 - α / lam) * exCf β p κ θ lam χ ϕt σ =
        -(1 - α / lam) * (χ - 1) * (lam / (1 - lam)) *
          (phiEx β p κ θ lam χ ϕt σ / (1 + σ * ϕt)) ∧
      (1 - α / lam) * exGf β p κ θ lam χ ϕt σ =
        -(1 - α / lam) * (1 + κ * θ / (1 - β * p)) *
          (zeta ϕt σ * phiEx β p κ θ lam χ ϕt σ / (1 - lam)) ∧
      (1 - α / lam) * exPf β p κ θ lam χ ϕt σ =
        κ / (1 - β * p) * ((1 - α / lam) * exCf β p κ θ lam χ ϕt σ) := by
  have hD : 1 - β * p ≠ 0 := by linarith
  unfold exCf exGf exPf
  refine ⟨by ring, by ring, ?_⟩
  field_simp

/-- Bilbiie, Ch 8, p. 21 (**the printed inflation has an extra `Φ̃`**): if the gap is nonzero and
`κθ > 0` (so `0 < Φ̃ < 1`), `κΦ̃/(1-βp)(c + z̃g̃) ≠ κ/(1-βp)(c + z̃g̃)` (`κ ≠ 0`). -/
theorem gs_exog_pi_printed_false {β p κ θ lam χ ϕt σ x : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hϕ : 0 < ϕt) (hσ : 0 < σ) (hκθ : 0 < κ * θ) (hβp : β * p < 1) (hκ : κ ≠ 0)
    (hx : x ≠ 0) :
    κ * phiEx β p κ θ lam χ ϕt σ / (1 - β * p) * x ≠ κ / (1 - β * p) * x := by
  have hD : 0 < 1 - β * p := by linarith
  have hl : 0 < 1 - lam := by linarith
  have hΦ := ex_phi_pos (χ := χ) hl0 hl1 hϕ hσ hκθ.le hβp
  have hΦ1 : phiEx β p κ θ lam χ ϕt σ < 1 := by
    unfold phiEx
    apply inv_lt_one_of_one_lt₀
    have : 0 < κ * θ / (1 - β * p) := div_pos hκθ hD
    have : 0 ≤ lam * (χ - 1) ^ 2 / ((1 - lam) * ϕt * σ) := by positivity
    linarith
  intro h
  have h2 : κ / (1 - β * p) * x * (phiEx β p κ θ lam χ ϕt σ - 1) = 0 := by
    rw [mul_div_assoc] at h
    linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · exact (div_ne_zero hκ hD.ne') h4
    · exact hx h4
  · linarith

/-- Bilbiie, Ch 8, p. 21 (**signs**): with progressive taxation `α < λ` and `χ > 1`, a rise in
spending brings a negative output gap and a deflation (`κ > 0`, `Φ̃ > 0`); spending acts as a
"cost-pull" shock. -/
theorem gs_exog_signs {β p κ θ lam χ ϕt σ α : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hϕ : 0 < ϕt)
    (hσ : 0 < σ) (hκ : 0 < κ) (hβp : β * p < 1) (hΦ : 0 < phiEx β p κ θ lam χ ϕt σ)
    (hα : α < lam) (hχ : 1 < χ) :
    (1 - α / lam) * exCf β p κ θ lam χ ϕt σ < 0 ∧ (1 - α / lam) * exPf β p κ θ lam χ ϕt σ < 0 := by
  have hk : 0 < 1 - α / lam := by rw [sub_pos, div_lt_one h0]; exact hα
  obtain ⟨h2, h3⟩ := (ex_signs h0 h1 hϕ hσ hκ hβp hΦ).1 hχ
  exact ⟨mul_neg_of_pos_of_neg hk h2, mul_neg_of_pos_of_neg hk h3⟩

/-- Bilbiie, Ch 8, p. 22: the printed solution with endogenous spending,
`g̃ = (1-α/λ)(χ-1)Ψu`. -/
noncomputable def gsG (lam α χ Ψ u : ℝ) : ℝ := (1 - α / lam) * (χ - 1) * Ψ * u

/-- Bilbiie, Ch 8, p. 22: `c = -[(1-λ)/λ (z̃ + σσ̃_G⁻¹) + z̃(1-α/λ)(χ - α/λ)]Ψu`. -/
noncomputable def gsC (lam α χ zt σ σG Ψ u : ℝ) : ℝ :=
  -((1 - lam) / lam * (zt + σ * σG⁻¹) + zt * (1 - α / lam) * (χ - α / lam)) * Ψ * u

/-- Bilbiie, Ch 8, p. 22 (**the first-order condition**): the printed condition
`g̃ = -(1-α/λ)(χ-1) λ/(1-λ) σ̃_G/(z̃σ̃_G + σ) (c + (χ-α/λ)/(χ-1) z̃g̃)` says that spending is
proportional to the consumption gap relative to perfect insurance, `c - c**`. -/
theorem gs_endog_foc (lam α χ zt c g : ℝ) :
    c + (χ - α / lam) / (χ - 1) * (zt * g) = c - -((χ - α / lam) / (χ - 1)) * (zt * g) := by
  ring

/-- Bilbiie, Ch 8, p. 22 (**internal consistency**): for every `Ψ` and `u`, the printed
`g̃^opt`, `c` and `γ = (χ-1)/λ (z̃ + σσ̃_G⁻¹)Ψu` satisfy the printed first-order condition and the
inequality identity `γ = ((1-χ)c - z̃(χ-α/λ)g̃)/(1-λ)` (`λ ≠ 0, 1`, `χ ≠ 1`, `σ̃_G ≠ 0`,
`z̃σ̃_G + σ ≠ 0`). -/
theorem gs_endog_consistent {lam α χ zt σ σG Ψ u : ℝ} (hl0 : lam ≠ 0) (hl1 : lam ≠ 1)
    (hχ : χ ≠ 1) (hG : σG ≠ 0) (hzG : zt * σG + σ ≠ 0) :
    gsG lam α χ Ψ u = -(1 - α / lam) * (χ - 1) * (lam / (1 - lam)) * (σG / (zt * σG + σ)) *
        (gsC lam α χ zt σ σG Ψ u + (χ - α / lam) / (χ - 1) * (zt * gsG lam α χ Ψ u)) ∧
      ((1 - χ) * gsC lam α χ zt σ σG Ψ u - zt * (χ - α / lam) * gsG lam α χ Ψ u) / (1 - lam) =
        (χ - 1) / lam * (zt + σ * σG⁻¹) * Ψ * u := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hl1)
  have h2 : χ - 1 ≠ 0 := sub_ne_zero.mpr hχ
  have hzG' : σG * zt + σ ≠ 0 := by rwa [mul_comm] at hzG
  unfold gsG gsC
  constructor
  · field_simp; ring
  · field_simp; ring

/-- Bilbiie, Ch 8, p. 22 (**separation with uniform incidence**): if `α = λ` the printed
first-order condition forces `g̃ = 0` whatever `c`. -/
theorem gs_uniform_separation {lam χ zt σ σG c g : ℝ} (hl0 : lam ≠ 0)
    (hfoc : g = -(1 - lam / lam) * (χ - 1) * (lam / (1 - lam)) * (σG / (zt * σG + σ)) *
      (c + (χ - lam / lam) / (χ - 1) * (zt * g))) : g = 0 := by
  rw [hfoc, div_self hl0]
  ring

/-- Bilbiie, Ch 8, p. 22 ("the sign determined by `(1-α/λ)(χ-1)`"): for `Ψ > 0` and a positive
cost-push shock, `g̃^opt > 0` iff `(1-α/λ)(χ-1) > 0`. -/
theorem gs_g_sign {lam α χ Ψ u : ℝ} (hΨ : 0 < Ψ) (hu : 0 < u) :
    0 < gsG lam α χ Ψ u ↔ 0 < (1 - α / lam) * (χ - 1) := by
  unfold gsG
  constructor
  · intro h
    by_contra hc
    have hc' : (1 - α / lam) * (χ - 1) ≤ 0 := le_of_not_gt hc
    have : (1 - α / lam) * (χ - 1) * Ψ * u ≤ 0 := by
      have := mul_nonneg hΨ.le hu.le
      nlinarith
    linarith
  · intro h
    positivity

/-- Bilbiie, Ch 8, pp. 22–23 (**countercyclical spending**, corrected condition): with
progressive taxation `α < λ` and countercyclical inequality `χ > 1` (`0 < λ`, `z̃ + σσ̃_G⁻¹ > 0`,
`Ψ > 0`), a positive cost-push shock lowers consumption and raises spending. -/
theorem gs_countercyclical {lam α χ zt σ σG Ψ u : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hz : 0 < zt) (hzG : 0 < zt + σ * σG⁻¹) (hΨ : 0 < Ψ) (hu : 0 < u) (hα : α < lam)
    (hχ : 1 < χ) : gsC lam α χ zt σ σG Ψ u < 0 ∧ 0 < gsG lam α χ Ψ u := by
  have hk : 0 < 1 - α / lam := by rw [sub_pos, div_lt_one h0]; exact hα
  have hαl : α / lam < 1 := by rw [div_lt_one h0]; exact hα
  have hc : 0 < χ - α / lam := by linarith
  have hl : 0 < (1 - lam) / lam := div_pos (by linarith) h0
  unfold gsC gsG
  constructor
  · have : 0 < ((1 - lam) / lam * (zt + σ * σG⁻¹) + zt * (1 - α / lam) * (χ - α / lam)) := by
      positivity
    have := mul_pos (mul_pos this hΨ) hu
    linarith
  · have : 0 < χ - 1 := by linarith
    positivity

/-- Bilbiie, Ch 8, p. 23 (**the printed condition is wrong**): with progressive taxation but
procyclical inequality `χ < 1` (the printed condition), at `λ = 1/2`, `α = 1/4`, `χ = 3/4`,
`z̃ = 1/2`, `σ = σ̃_G = Ψ = u = 1`, both consumption and spending fall after a positive cost-push
shock: spending is procyclical, not countercyclical. -/
theorem gs_printed_chi_lt_one_false :
    gsC (1 / 2) (1 / 4) (3 / 4) (1 / 2) 1 1 1 1 < 0 ∧ gsG (1 / 2) (1 / 4) (3 / 4) 1 1 < 0 := by
  unfold gsC gsG
  norm_num

/-- Bilbiie, Ch 8, p. 23 ("when taxation is regressive (`α > λ`) … optimal government spending in
response to a cost-push shock must be procyclical"): with `α > λ > 0`, `χ > 1`, `Ψ, u > 0` and
the bracket of `c` positive (so consumption falls), spending falls too. -/
theorem gs_regressive_procyclical {lam α χ zt σ σG Ψ u : ℝ} (h0 : 0 < lam) (hα : lam < α)
    (hχ : 1 < χ) (hΨ : 0 < Ψ) (hu : 0 < u)
    (hbr : 0 < (1 - lam) / lam * (zt + σ * σG⁻¹) + zt * (1 - α / lam) * (χ - α / lam)) :
    gsC lam α χ zt σ σG Ψ u < 0 ∧ gsG lam α χ Ψ u < 0 := by
  have hk : 1 - α / lam < 0 := by rw [sub_neg, one_lt_div h0]; exact hα
  unfold gsC gsG
  constructor
  · have := mul_pos (mul_pos hbr hΨ) hu
    linarith
  · have : (1 - α / lam) * (χ - 1) < 0 := mul_neg_of_neg_of_pos hk (by linarith)
    have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos this hΨ) hu
    linarith

end Bilbiie.OptimalPolicy
