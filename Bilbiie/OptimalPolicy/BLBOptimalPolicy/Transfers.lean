/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBOptimalPolicy.THANKPolicy

/-!
# TANK with transfers: inequality, the aggregate Euler equation, flexible prices and perfect
insurance

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 8, "Stabilisation vs Redistribution" and
"Transfers Only", pp. 9–16 (after Bilbiie, Monacelli and Perotti 2024). Transfers `f` from savers
to the hand-to-mouth (`t^H = -f`, `t^S = λ/(1-λ) f`) break the proportionality of inequality
and output, and with it divine coincidence. `χ = 1 + ϕ(1 - τ^D/λ)` and
`z = ϕ/(ϕ + σ⁻¹) = (1 + (ϕσ)⁻¹)⁻¹` are the Ch 3 core objects `chi` and `zeta`.

## Main results

* `tr_tax_split` (p. 11): `λt^H = -(1-λ)t^S`.
* `tr_cH` (p. 12, **corrected**): the hand-to-mouth budget with the labour term `+n^H`, labour
  supply and the wage give `c^H = χc + zf`; `tr_cH_printed_false`: without `n^H`, as printed,
  this fails.
* `tr_cS`, `tr_gamma` (p. 12): `c^S = ((1-λχ)c - λzf)/(1-λ)`,
  `γ = c^S - c^H = (1-χ)/(1-λ)c - z/(1-λ) f` (printed `c^S - c^S`, `tr_gamma_printed_false`);
  `tr_gamma_mono`: decreasing in transfers, and in consumption iff `χ > 1`.
* `tr_agg_euler` (p. 13): the saver Euler equation is equivalent to
  `c_t = E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t + λz/(1-λχ)(f_t - E_t f_{t+1})` (via `BLBTANK`).
* `tr_ad_equivalence` (p. 13, **the monetary–fiscal AD equivalence**, as an iff): a consumption
  path supported by real rates `r` (no transfers) is supported by transfers `f` (zero real
  rate) iff `σ(1-λ)(-r_t) = λz(f_t - E_t f_{t+1})` at every date.
* `tr_flex` (p. 14): flexible prices give `c* = 0`, `γ* = -z/(1-λ) f`;
  `tr_perfect_insurance`: `γ = 0` iff `c = c** = -z/(χ-1) f` (fn 15's `c**` misses `f`).
* `tr_pi_star_star` (p. 14): with AR(1) transfers, the unique bounded inflation at the
  perfect-insurance allocation is `π** = -κ/(1-βp) · z/(χ-1) f`; `tr_recession_deflation`:
  for `χ > 1`, positive transfers give a recession and a deflation.
* `tr_loss_rewrite`, `tr_alpha_consistent` (pp. 4, 15): the loss `π² + (ϕ+σ⁻¹)/ψ c²
  + (σz)⁻¹/ψ λ(1-λ)γ²` equals `π² + (ϕ+σ⁻¹)/ψ c² + (σz)⁻¹/ψ λ(χ-1)²/(1-λ) (c - c**)²`, and its
  inequality weight is the `α_γ` of p. 4.
-/

namespace Bilbiie.OptimalPolicy

open Gali.DiscretionCommitment Gali.DiscretionCommitment.LossAndCostPush
  Gali.DiscretionCommitment.Discretion Bilbiie.TANK

/-- Bilbiie, Ch 8, p. 11: with no spending and no net taxes, `λT^H + (1-λ)T^S = 0`; in
log-deviations `t^H = -f` gives `t^S = λ/(1-λ) f` (`λ ≠ 1`). -/
theorem tr_tax_split {lam tH tS f : ℝ} (hlam : lam ≠ 1) (hb : lam * tH + (1 - lam) * tS = 0)
    (hH : tH = -f) : tS = lam / (1 - lam) * f := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  field_simp
  rw [hH] at hb
  linarith

/-- Bilbiie, Ch 8, p. 12 (**corrected**): the log-linear hand-to-mouth budget
`c^H = (1 - τ^D/λ)w + n^H - t^H` (the labour term `n^H` is missing in print), labour supply
`w = ϕn^H + σ⁻¹c^H`, the aggregate wage `w = (ϕ + σ⁻¹)c` and `t^H = -f` give
`c^H = χc + zf`, `χ = 1 + ϕ(1 - τ^D/λ)`, `z = ϕ/(ϕ + σ⁻¹)` (for `ϕ + σ⁻¹ ≠ 0`). -/
theorem tr_cH {ϕ σ τD lam w c cH nH tH f : ℝ} (hden : ϕ + σ⁻¹ ≠ 0)
    (hb : cH = (1 - τD / lam) * w + nH - tH) (hls : w = ϕ * nH + σ⁻¹ * cH)
    (hw : w = (ϕ + σ⁻¹) * c) (htH : tH = -f) :
    cH = chi ϕ τD lam * c + zeta ϕ σ * f := by
  have hz : (ϕ + σ⁻¹) * zeta ϕ σ = ϕ := by
    unfold zeta; rw [mul_comm]; exact div_mul_cancel₀ ϕ hden
  have key : (ϕ + σ⁻¹) * (cH - (chi ϕ τD lam * c + zeta ϕ σ * f)) = 0 := by
    unfold chi
    rw [htH] at hb
    linear_combination ϕ * hb - hls + (1 + ϕ * (1 - τD / lam)) * hw - f * hz
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hden
  · linarith

/-- Bilbiie, Ch 8, p. 12 (**the printed budget fails**): with `c^H = (1 - τ^D/λ)w - t^H` (no
`n^H`), at `ϕ = σ = 1`, `τ^D = 0`, `λ = 1/2`, `c = 0`, `f = 1` the printed budget and the
wage force `c^H = 1` (whatever the labour supply), while the printed result `c^H = χc + zf`
gives `1/2`. -/
theorem tr_cH_printed_false {w cH : ℝ} (hb : cH = (1 - 0 / (1 / 2)) * w - (-1))
    (hw : w = (1 + (1 : ℝ)⁻¹) * 0) :
    cH = 1 ∧ chi 1 0 (1 / 2) * 0 + zeta 1 1 * 1 = 1 / 2 := by
  refine ⟨by rw [hw] at hb; linarith, ?_⟩
  unfold chi zeta
  norm_num

/-- Bilbiie, Ch 8, p. 12: goods-market clearing `c = λc^H + (1-λ)c^S` and `c^H = χc + zf` give
`c^S = (1-λχ)/(1-λ) c - λ/(1-λ) z f` (`λ ≠ 1`). -/
theorem tr_cS {lam χ z c cH cS f : ℝ} (hlam : lam ≠ 1) (hagg : c = lam * cH + (1 - lam) * cS)
    (hH : cH = χ * c + z * f) : cS = (1 - lam * χ) / (1 - lam) * c - lam / (1 - lam) * z * f := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  field_simp
  rw [hH] at hagg
  linear_combination -hagg

/-- Bilbiie, Ch 8, p. 12 (**corrected**: printed `γ ≡ c^S - c^S`): income inequality is
`γ = c^S - c^H = (1-χ)/(1-λ) c - z/(1-λ) f` (`λ ≠ 1`). -/
theorem tr_gamma {lam χ z c cH cS f : ℝ} (hlam : lam ≠ 1) (hagg : c = lam * cH + (1 - lam) * cS)
    (hH : cH = χ * c + z * f) : cS - cH = (1 - χ) / (1 - lam) * c - z / (1 - lam) * f := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  rw [tr_cS hlam hagg hH, hH]
  field_simp
  ring

/-- Bilbiie, Ch 8, p. 12 (the printed definition): `c^S - c^S = 0`, while inequality
`(1-χ)/(1-λ)c - z/(1-λ)f` is not identically zero (e.g. `c = 0`, `f = 1`, `z = 1`, `λ = 0`). -/
theorem tr_gamma_printed_false (cS χ : ℝ) :
    cS - cS = 0 ∧ (1 - χ) / (1 - 0) * 0 - 1 / (1 - 0) * 1 ≠ (0 : ℝ) := by
  norm_num

/-- Bilbiie, Ch 8, p. 12: inequality `γ = (1-χ)/(1-λ)c - z/(1-λ)f` is strictly decreasing in
transfers (`z > 0`, `λ < 1`), and strictly decreasing in aggregate consumption iff `χ > 1`. -/
theorem tr_gamma_mono {lam χ z : ℝ} (hlam : lam < 1) (hz : 0 < z) (c : ℝ) :
    StrictAnti (fun f => (1 - χ) / (1 - lam) * c - z / (1 - lam) * f) ∧
      (∀ f, StrictAnti (fun c => (1 - χ) / (1 - lam) * c - z / (1 - lam) * f) ↔ 1 < χ) := by
  have h1 : 0 < 1 - lam := by linarith
  refine ⟨fun a b hab => ?_, fun f => ⟨fun h => ?_, fun h a b hab => ?_⟩⟩
  · have : 0 < z / (1 - lam) := div_pos hz h1
    simp only
    nlinarith
  · have := h (show (0 : ℝ) < 1 by norm_num)
    simp only [mul_zero, mul_one, zero_sub] at this
    have h2 : (1 - χ) / (1 - lam) < 0 := by linarith
    rw [div_neg_iff] at h2
    rcases h2 with h2 | h2
    · linarith [h2.2]
    · linarith [h2.1]
  · have : (1 - χ) / (1 - lam) < 0 := div_neg_of_neg_of_pos (by linarith) h1
    simp only
    nlinarith

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 8, p. 13: with `c = λc^H + (1-λ)c^S` and `c^H = χc + zf`, the saver Euler
equation `c^S_t = E_t c^S_{t+1} - σ r_t` holds at every date iff the aggregate Euler equation
`c_t = E_t c_{t+1} - σ(1-λ)/(1-λχ) r_t + λz/(1-λχ)(f_t - E_t f_{t+1})` does (the Ch 3 core
result `core_agg_euler_iff` with forcing `zf`). -/
theorem tr_agg_euler {σ lam χ z : ℝ} (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0)
    {c cH cS f r : ℕ → Ω → ℝ} (hagg : ∀ t, c t = lam • cH t + (1 - lam) • cS t)
    (hH : ∀ t, cH t = χ • c t + z • f t) :
    (∀ t, cS t = 𝔼.E t (cS (t + 1)) - σ • r t) ↔
      ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t +
        (lam * z / (1 - lam * χ)) • (f t - 𝔼.E t (f (t + 1))) := by
  have key := core_agg_euler_iff (toCochrane 𝔼) (σ := σ) (r := r) hlam hlc hagg
    (s := fun u => z • f u) hH
  refine key.trans (forall_congr' fun t => ?_)
  change _ = 𝔼.E t (c (t + 1)) - _ + (lam / (1 - lam * χ)) • (z • f t - 𝔼.E t (z • f (t + 1)))
    ↔ _
  rw [map_smul, ← smul_sub, smul_smul, div_mul_eq_mul_div]

/-- Bilbiie, Ch 8, p. 13 (**the monetary–fiscal aggregate-demand equivalence**, as an iff):
let `c` satisfy the aggregate Euler equation with real rates `r` and no transfers. Then `c` also
satisfies it with a zero real rate and transfers `f` iff `σ(1-λ)(-r_t) = λz(f_t - E_t f_{t+1})`
at every date (`λ ≠ 1`, `λχ ≠ 1`). -/
theorem tr_ad_equivalence {σ lam χ z : ℝ} (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0)
    {c f r : ℕ → Ω → ℝ}
    (hr : ∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • r t +
      (lam * z / (1 - lam * χ)) • (0 - 𝔼.E t 0)) :
    (∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • (0 : Ω → ℝ) +
        (lam * z / (1 - lam * χ)) • (f t - 𝔼.E t (f (t + 1)))) ↔
      ∀ t, (σ * (1 - lam)) • (-r t) = (lam * z) • (f t - 𝔼.E t (f (t + 1))) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  refine forall_congr' fun t => ?_
  have hrt := hr t
  rw [funext_iff, funext_iff]
  rw [funext_iff] at hrt
  refine forall_congr' fun ω => ?_
  have h := hrt ω
  simp only [map_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Pi.neg_apply, eulerCoef, sub_zero, mul_zero, add_zero] at h ⊢
  constructor
  · intro e
    field_simp at h e
    linear_combination e - h
  · intro e
    field_simp at h ⊢
    linear_combination h + e

/-- Bilbiie, Ch 8, p. 14 (**flexible prices**): constant marginal cost `w = 0` and
`w = (ϕ + σ⁻¹)c` give `c* = 0`, and then `γ* = -z/(1-λ) f`. -/
theorem tr_flex {ϕ σ lam χ z w c f : ℝ} (hden : ϕ + σ⁻¹ ≠ 0) (hw0 : w = 0)
    (hw : w = (ϕ + σ⁻¹) * c) :
    c = 0 ∧ (1 - χ) / (1 - lam) * c - z / (1 - lam) * f = -(z / (1 - lam)) * f := by
  have hc : c = 0 := by
    rw [hw0] at hw
    rcases mul_eq_zero.mp hw.symm with h | h
    · exact absurd h hden
    · exact h
  refine ⟨hc, ?_⟩
  rw [hc]; ring

/-- Bilbiie, Ch 8, p. 14 and fn 15 (**perfect insurance**, corrected: fn 15 omits `f_t`):
`γ = 0` iff `c = c** = -z/(χ-1) f` (`χ ≠ 1`, `λ ≠ 1`). -/
theorem tr_perfect_insurance {lam χ z c f : ℝ} (hlam : lam ≠ 1) (hχ : χ ≠ 1) :
    (1 - χ) / (1 - lam) * c - z / (1 - lam) * f = 0 ↔ c = -(z / (χ - 1)) * f := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have h2 : χ - 1 ≠ 0 := sub_ne_zero.mpr hχ
  constructor
  · intro h
    field_simp at h ⊢
    linear_combination -h
  · intro h
    rw [h]
    field_simp
    ring

/-- Bilbiie, Ch 8, p. 14 (**perfect-insurance inflation**): with transfers AR(1) of persistence
`p < 1` (bounded) and consumption at its perfect-insurance level `c** = -z/(χ-1) f`, the unique
bounded inflation solving `π_t = β E_t π_{t+1} + κ c**_t` is
`π** = -κ/(1-βp) · z/(χ-1) f` (`0 ≤ β < 1`). -/
theorem tr_pi_star_star {β κ χ z p : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hp1 : p < 1)
    {f infl : ℕ → Ω → ℝ} (hf : 𝔼.IsAR1 p f) (hfb : BoundedProc f) (hpb : BoundedProc infl) :
    NKPC 𝔼 β κ (fun t => (-(z / (χ - 1))) • f t) 0 infl ↔
      infl = fun t => (-(κ / (1 - β * p)) * (z / (χ - 1))) • f t := by
  have hu : 𝔼.IsAR1 p (fun t => (κ * -(z / (χ - 1))) • f t) := by
    have := dlq_isAR1_lin 𝔼 (a := κ * -(z / (χ - 1))) (b := 0) hf hf
    simpa only [zero_smul, add_zero] using this
  have hub : BoundedProc (fun t => (κ * -(z / (χ - 1))) • f t) := by
    have := dlq_bounded_lin (Ω := Ω) (a := κ * -(z / (χ - 1))) (b := 0) hfb hfb
    simpa only [zero_smul, add_zero] using this
  have hN : NKPC 𝔼 β κ (fun t => (-(z / (χ - 1))) • f t) 0 infl ↔
      NKPC 𝔼 β κ 0 (fun t => (κ * -(z / (χ - 1))) • f t) infl := by
    refine forall_congr' fun t => ?_
    simp only [Pi.zero_apply, smul_zero, add_zero, smul_smul]
  rw [hN, zeroGap_iff 𝔼 hβ0 hβ1 hp1 hu hub hpb]
  have hβp : 1 - β * p ≠ 0 := by nlinarith
  constructor <;> intro h <;> rw [h] <;> funext t <;> rw [smul_smul] <;> congr 1 <;>
    field_simp

/-- Bilbiie, Ch 8, p. 14 ("when income inequality is countercyclical, positive transfers lead to
a deflation and a recession under perfect insurance"): for `χ > 1`, `z > 0`, `κ > 0`, `βp < 1`
and `f > 0`, both `c** = -z/(χ-1) f` and `π** = -κ/(1-βp) · z/(χ-1) f` are negative. -/
theorem tr_recession_deflation {β κ χ z p f : ℝ} (hχ : 1 < χ) (hz : 0 < z) (hκ : 0 < κ)
    (hβp : β * p < 1) (hf : 0 < f) :
    -(z / (χ - 1)) * f < 0 ∧ -(κ / (1 - β * p)) * (z / (χ - 1)) * f < 0 := by
  have h1 : 0 < z / (χ - 1) := div_pos hz (by linarith)
  have h2 : 0 < κ / (1 - β * p) := div_pos hκ (by linarith)
  constructor
  · nlinarith
  · have := mul_pos (mul_pos h2 h1) hf
    nlinarith

/-- Bilbiie, Ch 8, p. 15: the loss with transfers,
`π² + (ϕ+σ⁻¹)/ψ c² + (σz)⁻¹/ψ λ(1-λ)γ²` (a definition: its derivation in Bilbiie, Monacelli and
Perotti (2024) is not available). -/
noncomputable def transferLoss (lam σ ϕ ψ z π c γ : ℝ) : ℝ :=
  π ^ 2 + (ϕ + σ⁻¹) / ψ * c ^ 2 + (σ * z)⁻¹ / ψ * (lam * (1 - lam)) * γ ^ 2

/-- Bilbiie, Ch 8, pp. 15–16 and fn 15: substituting `γ = (1-χ)/(1-λ)c - z/(1-λ)f`, the loss is
`π² + (ϕ+σ⁻¹)/ψ c² + (σz)⁻¹/ψ λ(χ-1)²/(1-λ) (c + z/(χ-1) f)²`, i.e. the last term is
`(c - c**)²` (`χ ≠ 1`, `λ ≠ 1`). -/
theorem tr_loss_rewrite {lam χ σ ϕ ψ z infl c f : ℝ} (hlam : lam ≠ 1) (hχ : χ ≠ 1) :
    transferLoss lam σ ϕ ψ z infl c ((1 - χ) / (1 - lam) * c - z / (1 - lam) * f) =
      infl ^ 2 + (ϕ + σ⁻¹) / ψ * c ^ 2 +
        (σ * z)⁻¹ / ψ * (lam * (χ - 1) ^ 2 / (1 - lam)) * (c - (-(z / (χ - 1)) * f)) ^ 2 := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have h2 : χ - 1 ≠ 0 := sub_ne_zero.mpr hχ
  unfold transferLoss
  field_simp
  ring

/-- Bilbiie, Ch 8, p. 4 vs p. 15 (**the two welfare criteria agree**): with `z = ϕ/(ϕ+σ⁻¹)`,
the output weight `(ϕ+σ⁻¹)/ψ` is `α_y` and the inequality weight `(σz)⁻¹λ(1-λ)/ψ` is
`α_γ = λ(1-λ)σ⁻¹ϕ⁻¹α_y` (`ϕ, σ ≠ 0`). -/
theorem tr_alpha_consistent {lam σ ϕ ψ : ℝ} (hϕ : ϕ ≠ 0) (hσ : σ ≠ 0) :
    (ϕ + σ⁻¹) / ψ = alphaY σ ϕ ψ ∧
      (σ * zeta ϕ σ)⁻¹ / ψ * (lam * (1 - lam)) = alphaGamma lam σ ϕ ψ := by
  refine ⟨by unfold alphaY; ring, ?_⟩
  unfold zeta alphaGamma alphaY
  field_simp
  ring

end Bilbiie.OptimalPolicy
