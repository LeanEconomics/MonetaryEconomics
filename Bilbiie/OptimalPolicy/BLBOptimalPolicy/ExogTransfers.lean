/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBOptimalPolicy.Transfers

/-!
# Optimal monetary policy with exogenous transfers

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 8, "Optimal Monetary Policy with Exogenous
Transfers", pp. 15–16. The central bank minimises, under discretion,
`π² + (ϕ+σ⁻¹)/ψ c² + (σz)⁻¹/ψ λ(1-λ)γ²` subject to `π_t = β E_t π_{t+1} + κ c_t + u_t`, with
`γ = (1-χ)/(1-λ)c - z/(1-λ)f`, `κ = θ(ϕ+σ⁻¹)/ψ`, and transfers `f` and cost-push shocks `u`
AR(1) with the same persistence `p`. This is the generic problem of `DiscretionLQ` with
`A = α_y`, `B = α_γ`, `g = (1-χ)/(1-λ)` and `h = -z/(1-λ) f`.

## Main results

* `ex_phi_pos`: `Φ = [1 + κθ/(1-βp) + λ(χ-1)²/((1-λ)ϕσ)]⁻¹ > 0`.
* `ex_two_shock`, `ex_coeffs`: coefficient identities for a candidate linear in `(f, u)` give the
  Phillips curve and the first-order condition (the verification step), and the printed
  coefficients satisfy them.
* `ex_solution` (**existence and uniqueness**): the unique bounded discretionary equilibrium is
  `c = -λ/(1-λ) (χ-1)/(1+σϕ) Φ f - θ/(1-βp) Φ u`,
  `π = -λ/(1-λ) (χ-1)/(1+σϕ) κΦ/(1-βp) f + (1 + λ(χ-1)²/((1-λ)ϕσ)) Φ/(1-βp) u`, all five printed
  coefficients being correct except for `γ`'s; `ex_gamma`: inequality is
  `γ = -z/(1-λ)(1 + κθ/(1-βp)) Φ f + (χ-1)/(1-λ) θ/(1-βp) Φ u` (**corrected**: printed `κϕ`
  for `κθ` and `Φ_t` for `Φ`), `ex_gamma_printed_false`.
* `ex_signs`: for `χ > 1` positive transfers bring a recession and a deflation; for `χ < 1` an
  expansion and inflation; zero inflation is optimal without cost-push shocks iff `χ = 1`
  (p. 16).
-/

namespace Bilbiie.OptimalPolicy

open Gali.DiscretionCommitment Gali.DiscretionCommitment.LossAndCostPush
  Gali.DiscretionCommitment.Discretion Bilbiie.TANK

/-- Bilbiie, Ch 8, p. 14: the TANK Phillips-curve slope `κ = θ(ϕ+σ⁻¹)/ψ`. -/
noncomputable def kappaT (θ σ ϕ ψ : ℝ) : ℝ := θ / ψ * (ϕ + σ⁻¹)

/-- Bilbiie, Ch 8, p. 16: `Φ = [1 + κθ/(1-βp) + λ(χ-1)²/((1-λ)ϕσ)]⁻¹`. -/
noncomputable def phiEx (β p κ θ lam χ ϕ σ : ℝ) : ℝ :=
  (1 + κ * θ / (1 - β * p) + lam * (χ - 1) ^ 2 / ((1 - lam) * ϕ * σ))⁻¹

/-- Bilbiie, Ch 8, p. 16: `Φ > 0` for `0 ≤ λ < 1`, `ϕ, σ > 0`, `κθ ≥ 0`, `βp < 1`. -/
theorem ex_phi_pos {β p κ θ lam χ ϕ σ : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (hϕ : 0 < ϕ)
    (hσ : 0 < σ) (hκθ : 0 ≤ κ * θ) (hβp : β * p < 1) : 0 < phiEx β p κ θ lam χ ϕ σ := by
  have hD : 0 < 1 - β * p := by linarith
  have hl : 0 < 1 - lam := by linarith
  unfold phiEx
  positivity

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 8, pp. 15–16 (**verification with two AR(1) shocks**): if `f`, `u` are AR(1) with
persistence `p` and the coefficients satisfy `π_f = βpπ_f + κc_f`, `π_u = βpπ_u + κc_u + 1`,
`κπ_f + Ac_f + Bg(gc_f + a) = 0` and `κπ_u + Ac_u + Bg²c_u = 0`, then `c = c_f f + c_u u`,
`π = π_f f + π_u u` satisfy the Phillips curve with shock `u` and the first-order condition with
`h = a f`. -/
theorem ex_two_shock {β κ A B g p a cf cu pf pu : ℝ} {f u : ℕ → Ω → ℝ} (hf : 𝔼.IsAR1 p f)
    (hu : 𝔼.IsAR1 p u) (n1 : pf = β * p * pf + κ * cf) (n2 : pu = β * p * pu + κ * cu + 1)
    (o1 : κ * pf + A * cf + B * g * (g * cf + a) = 0)
    (o2 : κ * pu + A * cu + B * g * (g * cu) = 0) :
    NKPC 𝔼 β κ (fun t => cf • f t + cu • u t) u (fun t => pf • f t + pu • u t) ∧
      IneqFOC κ A B g (fun t => a • f t) (fun t => cf • f t + cu • u t)
        (fun t => pf • f t + pu • u t) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [map_add, map_smul, map_smul, hf.2 t, hu.2 t]
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination f t ω * n1 + u t ω * n2
  · funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination f t ω * o1 + u t ω * o2

/-- Bilbiie, Ch 8, p. 16: the coefficient of `f` in consumption,
`c_f = -λ/(1-λ) (χ-1)/(1+σϕ) Φ`. -/
noncomputable def exCf (β p κ θ lam χ ϕ σ : ℝ) : ℝ :=
  -(lam / (1 - lam)) * ((χ - 1) / (1 + σ * ϕ)) * phiEx β p κ θ lam χ ϕ σ

/-- Bilbiie, Ch 8, p. 16: the coefficient of `u` in consumption, `c_u = -θ/(1-βp) Φ`. -/
noncomputable def exCu (β p κ θ lam χ ϕ σ : ℝ) : ℝ :=
  -(θ / (1 - β * p)) * phiEx β p κ θ lam χ ϕ σ

/-- Bilbiie, Ch 8, p. 16: the coefficient of `f` in inflation,
`π_f = -λ/(1-λ) (χ-1)/(1+σϕ) κΦ/(1-βp)`. -/
noncomputable def exPf (β p κ θ lam χ ϕ σ : ℝ) : ℝ :=
  -(lam / (1 - lam)) * ((χ - 1) / (1 + σ * ϕ)) * (κ * phiEx β p κ θ lam χ ϕ σ / (1 - β * p))

/-- Bilbiie, Ch 8, p. 16: the coefficient of `u` in inflation,
`π_u = (1 + λ(χ-1)²/((1-λ)ϕσ)) Φ/(1-βp)`. -/
noncomputable def exPu (β p κ θ lam χ ϕ σ : ℝ) : ℝ :=
  (1 + lam * (χ - 1) ^ 2 / ((1 - lam) * ϕ * σ)) * (phiEx β p κ θ lam χ ϕ σ / (1 - β * p))

/-- Bilbiie, Ch 8, p. 16 (**the coefficient identities**): with `κ = θ(ϕ+σ⁻¹)/ψ` and
`z = ϕ/(ϕ+σ⁻¹)`, the four printed coefficients satisfy the Phillips curve and the first-order
conditions of the transfers problem (`A = α_y`, `B = α_γ`, `g = (1-χ)/(1-λ)`,
`h = -z/(1-λ) f`). -/
theorem ex_coeffs {β p θ lam χ ϕ σ ψ κ : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (hϕ : 0 < ϕ)
    (hσ : 0 < σ) (hψ : 0 < ψ) (hθ : 0 ≤ θ) (hβp : β * p < 1) (hκ : κ = kappaT θ σ ϕ ψ) :
    exPf β p κ θ lam χ ϕ σ = β * p * exPf β p κ θ lam χ ϕ σ + κ * exCf β p κ θ lam χ ϕ σ ∧
      exPu β p κ θ lam χ ϕ σ = β * p * exPu β p κ θ lam χ ϕ σ + κ * exCu β p κ θ lam χ ϕ σ + 1 ∧
      κ * exPf β p κ θ lam χ ϕ σ + alphaY σ ϕ ψ * exCf β p κ θ lam χ ϕ σ +
          alphaGamma lam σ ϕ ψ * ((1 - χ) / (1 - lam)) *
            ((1 - χ) / (1 - lam) * exCf β p κ θ lam χ ϕ σ + -(zeta ϕ σ / (1 - lam))) = 0 ∧
      κ * exPu β p κ θ lam χ ϕ σ + alphaY σ ϕ ψ * exCu β p κ θ lam χ ϕ σ +
          alphaGamma lam σ ϕ ψ * ((1 - χ) / (1 - lam)) *
            ((1 - χ) / (1 - lam) * exCu β p κ θ lam χ ϕ σ) = 0 := by
  have hD : 0 < 1 - β * p := by linarith
  have hDne : 1 - β * p ≠ 0 := hD.ne'
  have hl : 0 < 1 - lam := by linarith
  have hlne : 1 - lam ≠ 0 := hl.ne'
  have hκθ : 0 ≤ κ * θ := by rw [hκ, kappaT]; positivity
  have hΦ := ex_phi_pos (χ := χ) h0 h1 hϕ hσ hκθ hβp
  have hΦe : phiEx β p κ θ lam χ ϕ σ *
      (1 + κ * θ / (1 - β * p) + lam * (χ - 1) ^ 2 / ((1 - lam) * ϕ * σ)) = 1 := by
    have : (phiEx β p κ θ lam χ ϕ σ)⁻¹ =
        1 + κ * θ / (1 - β * p) + lam * (χ - 1) ^ 2 / ((1 - lam) * ϕ * σ) := by
      unfold phiEx; rw [inv_inv]
    rw [← this]; exact mul_inv_cancel₀ hΦ.ne'
  unfold exPf exPu exCf exCu
  generalize phiEx β p κ θ lam χ ϕ σ = Φ at hΦe ⊢
  set L := lam * (χ - 1) ^ 2 / ((1 - lam) * ϕ * σ) with hL
  set Kf := lam / (1 - lam) * ((χ - 1) / (1 + σ * ϕ)) with hKf
  set A := alphaY σ ϕ ψ with hA
  set B := alphaGamma lam σ ϕ ψ with hB
  set g := (1 - χ) / (1 - lam) with hg
  have e1 : (1 - β * p) * (1 - β * p)⁻¹ = 1 := mul_inv_cancel₀ hDne
  have hκA : κ = θ * A := by rw [hκ, hA, kappaT, alphaY]; ring
  have hBg2 : B * g * g = A * L := by
    rw [hB, hg, hA, hL, alphaGamma]
    field_simp
    ring
  have hσϕ : 1 + σ * ϕ ≠ 0 := by positivity
  have hBgz : B * g * (zeta ϕ σ / (1 - lam)) = -(A * Kf) := by
    rw [hB, hg, hA, hKf, alphaGamma, zeta]
    have : ϕ + σ⁻¹ ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    ring
  · linear_combination hΦe + (1 + L) * Φ * e1
  · linear_combination (-(A * Kf)) * hΦe + (-(Kf * Φ)) * hBg2 - hBgz +
      (-(Kf * Φ * κ / (1 - β * p))) * hκA
  · linear_combination ((1 + L) * (Φ / (1 - β * p))) * hκA + (-(θ / (1 - β * p)) * Φ) * hBg2

/-- Bilbiie, Ch 8, p. 16 (**existence and uniqueness**): with `0 < λ < 1`, `σ, ϕ, ψ > 0`,
`θ ≥ 0`, `0 ≤ β < 1`, `κ = θ(ϕ+σ⁻¹)/ψ`, and bounded AR(1) transfers `f` and cost-push shocks
`u` of common persistence `p < 1`, bounded `(c, π)` form a discretionary equilibrium of the
transfers problem iff `c = c_f f + c_u u` and `π = π_f f + π_u u` with the printed
coefficients. -/
theorem ex_solution {β p θ lam χ ϕ σ ψ κ : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hϕ : 0 < ϕ)
    (hσ : 0 < σ) (hψ : 0 < ψ) (hθ : 0 ≤ θ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hp1 : p < 1)
    (hκ : κ = kappaT θ σ ϕ ψ) {f u c infl : ℕ → Ω → ℝ} (hf : 𝔼.IsAR1 p f) (hu : 𝔼.IsAR1 p u)
    (hfb : BoundedProc f) (hub : BoundedProc u) (hcb : BoundedProc c)
    (hpb : BoundedProc infl) :
    IneqDiscretionEq 𝔼 β κ (alphaY σ ϕ ψ) (alphaGamma lam σ ϕ ψ) ((1 - χ) / (1 - lam)) u
        (fun t => (-(zeta ϕ σ / (1 - lam))) • f t) c infl ↔
      c = (fun t => exCf β p κ θ lam χ ϕ σ • f t + exCu β p κ θ lam χ ϕ σ • u t) ∧
        infl = (fun t => exPf β p κ θ lam χ ϕ σ • f t + exPu β p κ θ lam χ ϕ σ • u t) := by
  have hβp : β * p < 1 := by nlinarith
  obtain ⟨n1, n2, o1, o2⟩ := ex_coeffs (χ := χ) h0.le h1 hϕ hσ hψ hθ hβp hκ
  obtain ⟨hN, hF⟩ := ex_two_shock 𝔼 hf hu n1 n2 o1 o2
  have hh : 𝔼.IsAR1 p (fun t => (-(zeta ϕ σ / (1 - lam))) • f t) := by
    have := dlq_isAR1_lin 𝔼 (a := -(zeta ϕ σ / (1 - lam))) (b := 0) hf hf
    simpa only [zero_smul, add_zero] using this
  have hhb : BoundedProc (fun t => (-(zeta ϕ σ / (1 - lam))) • f t) := by
    have := dlq_bounded_lin (Ω := Ω) (a := -(zeta ϕ σ / (1 - lam))) (b := 0) hfb hfb
    simpa only [zero_smul, add_zero] using this
  exact dlq_unique_of_foc 𝔼 (thank_weight_pos h0 h1 hσ hϕ hψ) hβ0 hβ1 hp1 hu hh hub hhb hcb hpb
    (dlq_bounded_lin hfb hub) (dlq_bounded_lin hfb hub) hN hF

/-- Bilbiie, Ch 8, p. 16 (**corrected**): the coefficient of `f` in inequality,
`γ_f = -z/(1-λ) (1 + κθ/(1-βp)) Φ` (printed with `κϕ` in place of `κθ`). -/
noncomputable def exGf (β p κ θ lam χ ϕ σ : ℝ) : ℝ :=
  -(zeta ϕ σ / (1 - lam)) * (1 + κ * θ / (1 - β * p)) * phiEx β p κ θ lam χ ϕ σ

/-- Bilbiie, Ch 8, p. 16: the coefficient of `u` in inequality, `γ_u = (χ-1)/(1-λ) θ/(1-βp) Φ`
(printed with `Φ_t`). -/
noncomputable def exGu (β p κ θ lam χ ϕ σ : ℝ) : ℝ :=
  (χ - 1) / (1 - lam) * (θ / (1 - β * p)) * phiEx β p κ θ lam χ ϕ σ

/-- Bilbiie, Ch 8, p. 16 (**inequality under the optimal policy**, corrected): with
`γ = (1-χ)/(1-λ)c - z/(1-λ)f` and the optimal `c`, `γ = γ_f f + γ_u u`. -/
theorem ex_gamma {β p θ lam χ ϕ σ ψ κ : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (hϕ : 0 < ϕ)
    (hσ : 0 < σ) (hψ : 0 < ψ) (hθ : 0 ≤ θ) (hβp : β * p < 1) (hκ : κ = kappaT θ σ ϕ ψ)
    (f u : ℝ) :
    (1 - χ) / (1 - lam) * (exCf β p κ θ lam χ ϕ σ * f + exCu β p κ θ lam χ ϕ σ * u) -
        zeta ϕ σ / (1 - lam) * f =
      exGf β p κ θ lam χ ϕ σ * f + exGu β p κ θ lam χ ϕ σ * u := by
  have hD : 0 < 1 - β * p := by linarith
  have hl : 0 < 1 - lam := by linarith
  have hκθ : 0 ≤ κ * θ := by rw [hκ, kappaT]; positivity
  have hΦ := ex_phi_pos (χ := χ) h0 h1 hϕ hσ hκθ hβp
  have hΦe : phiEx β p κ θ lam χ ϕ σ *
      (1 + κ * θ / (1 - β * p) + lam * (χ - 1) ^ 2 / ((1 - lam) * ϕ * σ)) = 1 := by
    have : (phiEx β p κ θ lam χ ϕ σ)⁻¹ =
        1 + κ * θ / (1 - β * p) + lam * (χ - 1) ^ 2 / ((1 - lam) * ϕ * σ) := by
      unfold phiEx; rw [inv_inv]
    rw [← this]; exact mul_inv_cancel₀ hΦ.ne'
  unfold exCf exCu exGf exGu
  generalize phiEx β p κ θ lam χ ϕ σ = Φ at hΦe ⊢
  have hzL : (1 - χ) / (1 - lam) * (-(lam / (1 - lam)) * ((χ - 1) / (1 + σ * ϕ))) =
      zeta ϕ σ / (1 - lam) * (lam * (χ - 1) ^ 2 / ((1 - lam) * ϕ * σ)) := by
    have : ϕ + σ⁻¹ ≠ 0 := by positivity
    have : 1 + σ * ϕ ≠ 0 := by positivity
    unfold zeta
    field_simp
    ring
  linear_combination (Φ * f) * hzL + (zeta ϕ σ / (1 - lam) * f) * hΦe

/-- Bilbiie, Ch 8, p. 16 (**the printed `γ_f` is wrong**): with `κϕ` in place of `κθ` the
coefficient differs from the true one by `-z/(1-λ) · κ(θ-ϕ)/(1-βp) · Φ`, which is nonzero
whenever `z, κ, Φ ≠ 0` and `θ ≠ ϕ` (e.g. the survey's `θ = 6`, `ϕ = 1.5`). -/
theorem ex_gamma_printed_false {β p κ θ lam χ ϕ σ : ℝ} (hβp : β * p < 1) (hl : lam < 1)
    (hz : zeta ϕ σ ≠ 0) (hκ : κ ≠ 0) (hΦ : phiEx β p κ θ lam χ ϕ σ ≠ 0) (hθϕ : θ ≠ ϕ) :
    exGf β p κ θ lam χ ϕ σ -
        -(zeta ϕ σ / (1 - lam)) * (1 + κ * ϕ / (1 - β * p)) * phiEx β p κ θ lam χ ϕ σ ≠ 0 := by
  have hD : 1 - β * p ≠ 0 := by linarith
  have hl' : 1 - lam ≠ 0 := by linarith
  have hs : θ - ϕ ≠ 0 := sub_ne_zero.mpr hθϕ
  unfold exGf
  have e : -(zeta ϕ σ / (1 - lam)) * (1 + κ * θ / (1 - β * p)) * phiEx β p κ θ lam χ ϕ σ -
      -(zeta ϕ σ / (1 - lam)) * (1 + κ * ϕ / (1 - β * p)) * phiEx β p κ θ lam χ ϕ σ =
      -(zeta ϕ σ * κ * (θ - ϕ) * phiEx β p κ θ lam χ ϕ σ) / ((1 - lam) * (1 - β * p)) := by
    field_simp; ring
  rw [e]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hz hκ) hs) hΦ))
    (mul_ne_zero hl' hD)

/-- Bilbiie, Ch 8, p. 16 (**signs**): for `0 < λ < 1`, `σ, ϕ > 0`, `κ > 0`, `Φ > 0`, `βp < 1`:
when `χ > 1` the central bank answers positive transfers with a recession and a deflation
(`c_f, π_f < 0`); when `χ < 1` with an expansion and inflation; and zero inflation is optimal in
the absence of cost-push shocks (`π_f = 0`) iff `χ = 1`. -/
theorem ex_signs {β p κ θ lam χ ϕ σ : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hϕ : 0 < ϕ)
    (hσ : 0 < σ) (hκ : 0 < κ) (hβp : β * p < 1) (hΦ : 0 < phiEx β p κ θ lam χ ϕ σ) :
    (1 < χ → exCf β p κ θ lam χ ϕ σ < 0 ∧ exPf β p κ θ lam χ ϕ σ < 0) ∧
      (χ < 1 → 0 < exCf β p κ θ lam χ ϕ σ ∧ 0 < exPf β p κ θ lam χ ϕ σ) ∧
      (exPf β p κ θ lam χ ϕ σ = 0 ↔ χ = 1) := by
  have hD : 0 < 1 - β * p := by linarith
  have hl : 0 < 1 - lam := by linarith
  have hk : 0 < lam / (1 - lam) := div_pos h0 hl
  have hs : 0 < 1 + σ * ϕ := by positivity
  have hkD : 0 < κ * phiEx β p κ θ lam χ ϕ σ / (1 - β * p) := by positivity
  unfold exCf exPf
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have : 0 < (χ - 1) / (1 + σ * ϕ) := div_pos (by linarith) hs
    constructor
    · have := mul_pos (mul_pos hk this) hΦ; nlinarith
    · have := mul_pos (mul_pos hk this) hkD; nlinarith
  · have : (χ - 1) / (1 + σ * ϕ) < 0 := div_neg_of_neg_of_pos (by linarith) hs
    constructor
    · have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk this) hΦ; nlinarith
    · have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk this) hkD; nlinarith
  · constructor
    · intro h
      have h2 : (χ - 1) / (1 + σ * ϕ) = 0 := by
        rcases mul_eq_zero.mp h with h3 | h3
        · rcases mul_eq_zero.mp h3 with h4 | h4
          · exact absurd h4 (by linarith)
          · exact h4
        · exact absurd h3 hkD.ne'
      rcases div_eq_zero_iff.mp h2 with h3 | h3
      · linarith
      · exact absurd h3 hs.ne'
    · intro h; rw [h]; simp

end Bilbiie.OptimalPolicy
