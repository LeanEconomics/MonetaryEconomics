/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBOptimalPolicy.DiscretionLQ
import DiscretionCommitment.Commitment
import BLBTANK.AggregateDemand
import BLBTHANK.AggregateEuler

/-!
# Optimal monetary policy in THANK: the inequality motive and divine coincidence

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 8, "Optimal Policy in THANK", pp. 4–6.
The welfare criterion (1), `π² + α_y y² + α_γ γ²` with `α_y = (σ⁻¹ + ϕ)/ψ` and
`α_γ = λ(1-λ)σ⁻¹ϕ⁻¹α_y`, is taken as a definition: its second-order derivation (Bilbiie 2008,
2024) is in an appendix that is not available. Inequality is proportional to output (2),
`γ = (1-χ)/(1-λ) y` (the Ch 3 eq. (1), reused from `BLBTANK`).

## Main results

* `eq_8_2`, `thank_loss_subst`: substituting (2) into (1) gives
  `π² + α_y (1 + λ/(1-λ) σ⁻¹ϕ⁻¹ (χ-1)²) y²` (p. 5).
* `thank_weight_ge`, `thank_weight_gt_iff`, `thank_weight_symm`: the output weight is at least the
  RANK weight `α_y`, strictly iff `χ ≠ 1`, and depends on `χ` only through `(χ-1)²`: the sign of
  the cyclicality of inequality is irrelevant (p. 6).
* `thank_divine_coincidence`, `thank_zero_minimises`: without cost-push shocks the unique bounded
  discretionary equilibrium is `π = y = γ = 0`, the global minimum of the loss (p. 5).
* `thank_targeting_rule`: under discretion, `π_t = -(α_y/κ)(1 + λ/(1-λ)σ⁻¹ϕ⁻¹(χ-1)²) y_t`
  (p. 6, necessary and sufficient), and `thank_disc_solution` the unique bounded solution with an
  AR(1) cost-push shock.
* `thank_more_inflation_less_output`: for `χ ≠ 1`, more inflation and less output volatility than
  RANK, at every persistence (p. 6).
* `thank_commitment_plt`: under commitment the optimal plan is price-level targeting
  `y_t = -(κ/ϑ) p̂_t` (Galí's commitment theorem at the THANK weight, p. 6).
* `thank_risk_implementation`, `thank_rate_ar1`: the self-insurance Euler equation is not a
  constraint: for every probability `s` the optimal allocation is implemented by a real rate read
  off the THANK aggregate Euler equation (fn 10); at the divine-coincidence allocation that rate
  is zero for every `s`, but with persistent cost-push shocks it depends on `s` (fn 7 holds only
  in the first case).
-/

namespace Bilbiie.OptimalPolicy

open Gali.DiscretionCommitment Gali.DiscretionCommitment.LossAndCostPush
  Gali.DiscretionCommitment.Discretion Bilbiie.TANK Bilbiie.THANK

/-- Bilbiie, Ch 8, (1), p. 4: the RANK weight on output, `α_y = (σ⁻¹ + ϕ)/ψ`. -/
noncomputable def alphaY (σ ϕ ψ : ℝ) : ℝ := (σ⁻¹ + ϕ) / ψ

/-- Bilbiie, Ch 8, (1), p. 4: the weight on inequality, `α_γ = λ(1-λ)σ⁻¹ϕ⁻¹α_y`. -/
noncomputable def alphaGamma (lam σ ϕ ψ : ℝ) : ℝ := lam * (1 - lam) * σ⁻¹ * ϕ⁻¹ * alphaY σ ϕ ψ

/-- Bilbiie, Ch 8, (1), p. 4: the per-period loss `π² + α_y y² + α_γ γ²` (taken as a definition;
its derivation is in an appendix that is not available). -/
noncomputable def thankLoss (lam σ ϕ ψ infl y γ : ℝ) : ℝ :=
  infl ^ 2 + alphaY σ ϕ ψ * y ^ 2 + alphaGamma lam σ ϕ ψ * γ ^ 2

/-- Bilbiie, Ch 8, p. 5: the THANK output weight `α_y(1 + λ/(1-λ)σ⁻¹ϕ⁻¹(χ-1)²)`. -/
noncomputable def thankWeight (lam χ σ ϕ ψ : ℝ) : ℝ :=
  alphaY σ ϕ ψ * (1 + lam / (1 - lam) * σ⁻¹ * ϕ⁻¹ * (χ - 1) ^ 2)

/-- Bilbiie, Ch 8, eq. (2), p. 5: with `y^H = χ y` and `y^S = (1-λχ)/(1-λ) y`, income
inequality is `γ = y^S - y^H = (1-χ)/(1-λ) y` (the Ch 3 eq. (1)). -/
theorem eq_8_2 {lam χ y yH yS : ℝ} (hlam : lam ≠ 1) (hH : yH = χ * y)
    (hS : yS = saverCoef lam χ * y) : yS - yH = (1 - χ) / (1 - lam) * y :=
  eq_3_1 hlam hH hS

/-- Bilbiie, Ch 8, p. 5: the THANK weight is the effective weight `α_y + α_γ g²` of the generic
problem at `g = (1-χ)/(1-λ)`. -/
theorem thank_weight_eq {lam χ σ ϕ ψ : ℝ} (hlam : lam ≠ 1) :
    thankWeight lam χ σ ϕ ψ =
      ineqWeight (alphaY σ ϕ ψ) (alphaGamma lam σ ϕ ψ) ((1 - χ) / (1 - lam)) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  unfold thankWeight ineqWeight alphaGamma
  field_simp
  ring

/-- Bilbiie, Ch 8, p. 5 (substituting (2) into (1)): the per-period loss is
`π² + α_y(1 + λ/(1-λ)σ⁻¹ϕ⁻¹(χ-1)²) y²`. -/
theorem thank_loss_subst {lam χ σ ϕ ψ infl y : ℝ} (hlam : lam ≠ 1) :
    thankLoss lam σ ϕ ψ infl y ((1 - χ) / (1 - lam) * y) =
      infl ^ 2 + thankWeight lam χ σ ϕ ψ * y ^ 2 := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  unfold thankLoss thankWeight alphaGamma
  field_simp
  ring

/-- Bilbiie, Ch 8, p. 6: for `0 < λ < 1`, `σ, ϕ, ψ > 0`, the THANK weight is at least the RANK
weight `α_y > 0`. -/
theorem thank_weight_ge {lam χ σ ϕ ψ : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hσ : 0 < σ)
    (hϕ : 0 < ϕ) (hψ : 0 < ψ) :
    0 < alphaY σ ϕ ψ ∧ alphaY σ ϕ ψ ≤ thankWeight lam χ σ ϕ ψ := by
  have ha : 0 < alphaY σ ϕ ψ := by unfold alphaY; positivity
  have hl : 0 < 1 - lam := by linarith
  refine ⟨ha, ?_⟩
  unfold thankWeight
  have : 0 ≤ lam / (1 - lam) * σ⁻¹ * ϕ⁻¹ * (χ - 1) ^ 2 := by positivity
  nlinarith

/-- Bilbiie, Ch 8, p. 6 ("when `χ ≠ 1` the central bank places more weight on output"): the THANK
weight strictly exceeds `α_y` iff `χ ≠ 1`. -/
theorem thank_weight_gt_iff {lam χ σ ϕ ψ : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hσ : 0 < σ)
    (hϕ : 0 < ϕ) (hψ : 0 < ψ) :
    alphaY σ ϕ ψ < thankWeight lam χ σ ϕ ψ ↔ χ ≠ 1 := by
  have ha : 0 < alphaY σ ϕ ψ := (thank_weight_ge (χ := χ) h0 h1 hσ hϕ hψ).1
  have hl : 0 < 1 - lam := by linarith
  have hc : 0 < lam / (1 - lam) * σ⁻¹ * ϕ⁻¹ := by positivity
  unfold thankWeight
  constructor
  · intro h e
    rw [e] at h
    simp at h
  · intro e
    have : 0 < (χ - 1) ^ 2 := by
      have : χ - 1 ≠ 0 := sub_ne_zero.mpr e
      positivity
    nlinarith [mul_pos hc this]

/-- Bilbiie, Ch 8, p. 6 ("the sign of the cyclicality of income inequality is irrelevant"): the
weight depends on `χ` only through `(χ-1)²`, so pro- and countercyclical inequality of the same
size (`χ` and `2 - χ`) give the same optimal policy. -/
theorem thank_weight_symm (lam χ σ ϕ ψ : ℝ) :
    thankWeight lam (2 - χ) σ ϕ ψ = thankWeight lam χ σ ϕ ψ := by
  unfold thankWeight
  ring

/-- Bilbiie, Ch 8, pp. 4–5 (divine coincidence, the welfare side): for nonnegative weights the
loss is nonnegative and vanishes at `π = y = γ = 0`, its global minimum. -/
theorem thank_zero_minimises {lam σ ϕ ψ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hσ : 0 < σ)
    (hϕ : 0 < ϕ) (hψ : 0 < ψ) (infl y γ : ℝ) :
    thankLoss lam σ ϕ ψ 0 0 0 = 0 ∧ thankLoss lam σ ϕ ψ 0 0 0 ≤ thankLoss lam σ ϕ ψ infl y γ := by
  have ha : 0 < alphaY σ ϕ ψ := by unfold alphaY; positivity
  have hl : 0 ≤ 1 - lam := by linarith
  have hb : 0 ≤ alphaGamma lam σ ϕ ψ := by unfold alphaGamma; positivity
  unfold thankLoss
  refine ⟨by ring, ?_⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  positivity

/-- Positivity of the generic weight at the THANK parameters. -/
theorem thank_weight_pos {lam χ σ ϕ ψ : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hσ : 0 < σ)
    (hϕ : 0 < ϕ) (hψ : 0 < ψ) :
    0 < ineqWeight (alphaY σ ϕ ψ) (alphaGamma lam σ ϕ ψ) ((1 - χ) / (1 - lam)) := by
  rw [← thank_weight_eq h1.ne]
  obtain ⟨ha, hle⟩ := thank_weight_ge (χ := χ) h0 h1 hσ hϕ hψ
  linarith

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 8, p. 6 (the discretionary targeting rule, **necessary and sufficient**): with
`γ = (1-χ)/(1-λ) y`, a discretionary equilibrium of (1) subject to the Phillips curve is exactly
the Phillips curve together with `π_t = -(α_y/κ)(1 + λ/(1-λ)σ⁻¹ϕ⁻¹(χ-1)²) y_t` (`κ ≠ 0`). -/
theorem thank_targeting_rule {β κ lam χ σ ϕ ψ : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hσ : 0 < σ)
    (hϕ : 0 < ϕ) (hψ : 0 < ψ) (hκ : κ ≠ 0) {u y infl : ℕ → Ω → ℝ} :
    IneqDiscretionEq 𝔼 β κ (alphaY σ ϕ ψ) (alphaGamma lam σ ϕ ψ) ((1 - χ) / (1 - lam)) u 0
        y infl ↔
      NKPC 𝔼 β κ y u infl ∧ ∀ t, infl t = (-(thankWeight lam χ σ ϕ ψ / κ)) • y t := by
  rw [dlq_iff_foc 𝔼 (thank_weight_pos h0 h1 hσ hϕ hψ)]
  refine and_congr Iff.rfl (forall_congr' fun t => ?_)
  rw [funext_iff, funext_iff]
  refine forall_congr' fun ω => ?_
  have hW := thank_weight_eq (lam := lam) (χ := χ) (σ := σ) (ϕ := ϕ) (ψ := ψ) h1.ne
  unfold ineqWeight at hW
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero]
  constructor
  · intro e
    field_simp
    rw [hW]
    linear_combination e
  · intro e
    field_simp at e
    rw [hW] at e
    linear_combination e

/-- Bilbiie, Ch 8, p. 6 (**existence and uniqueness**): with a bounded AR(1) cost-push shock
(`p < 1`), the unique bounded discretionary equilibrium of the THANK problem is Galí's (5)–(6) at
the THANK weight: `π = Ψ_π(ϑ) u`, `y = Ψ_x(ϑ) u`, `ϑ = α_y(1 + λ/(1-λ)σ⁻¹ϕ⁻¹(χ-1)²)`. -/
theorem thank_disc_solution {β κ lam χ σ ϕ ψ p : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hσ : 0 < σ) (hϕ : 0 < ϕ) (hψ : 0 < ψ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hp1 : p < 1)
    {u y infl : ℕ → Ω → ℝ} (hu : 𝔼.IsAR1 p u) (hub : BoundedProc u) (hyb : BoundedProc y)
    (hpb : BoundedProc infl) :
    IneqDiscretionEq 𝔼 β κ (alphaY σ ϕ ψ) (alphaGamma lam σ ϕ ψ) ((1 - χ) / (1 - lam)) u 0
        y infl ↔
      infl = (fun t => psiPi β κ (thankWeight lam χ σ ϕ ψ) p • u t) ∧
        y = (fun t => psiX β κ (thankWeight lam χ σ ϕ ψ) p • u t) := by
  have h0p : 𝔼.IsAR1 p (0 : ℕ → Ω → ℝ) :=
    ⟨fun t => by simp, fun t => by simp⟩
  rw [dlq_iff_msv 𝔼 (thank_weight_pos h0 h1 hσ hϕ hψ) hβ0 hβ1 hp1 hu h0p hub
    ⟨0, fun _ _ => by simp⟩ hyb hpb, ← thank_weight_eq h1.ne]
  simp only [Pi.zero_apply, smul_zero, sub_zero]

/-- Bilbiie, Ch 8, p. 5 (**divine coincidence**): without cost-push shocks the unique bounded
discretionary equilibrium is `π = y = 0`, so inequality `γ = (1-χ)/(1-λ) y` is zero too: stabilising
inflation stabilises output and inequality "for free". -/
theorem thank_divine_coincidence {β κ lam χ σ ϕ ψ : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hσ : 0 < σ) (hϕ : 0 < ϕ) (hψ : 0 < ψ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {y infl : ℕ → Ω → ℝ} (hyb : BoundedProc y) (hpb : BoundedProc infl) :
    IneqDiscretionEq 𝔼 β κ (alphaY σ ϕ ψ) (alphaGamma lam σ ϕ ψ) ((1 - χ) / (1 - lam)) 0 0
        y infl ↔
      infl = 0 ∧ y = 0 ∧ ∀ t, ((1 - χ) / (1 - lam)) • y t = 0 := by
  have h0p : 𝔼.IsAR1 0 (0 : ℕ → Ω → ℝ) :=
    ⟨fun t => by simp, fun t => by simp⟩
  rw [thank_disc_solution 𝔼 h0 h1 hσ hϕ hψ hβ0 hβ1 (by norm_num) h0p ⟨0, fun _ _ => by simp⟩
    hyb hpb]
  constructor
  · rintro ⟨hp, hy⟩
    refine ⟨?_, ?_, fun t => ?_⟩
    · rw [hp]; funext t; simp
    · rw [hy]; funext t; simp
    · rw [hy]; simp
  · rintro ⟨hp, hy, -⟩
    refine ⟨?_, ?_⟩
    · rw [hp]; funext t; simp
    · rw [hy]; funext t; simp

/-- Galí's `Ψ_π = ϑ/(κ² + ϑ(1-βp))` is strictly increasing in the output weight `ϑ > 0` (for
`κ ≠ 0`, `βp < 1`), and `|Ψ_x| = |κ|/(κ² + ϑ(1-βp))` strictly decreasing. -/
theorem thank_psi_mono {β κ p ϑ₁ ϑ₂ : ℝ} (hκ : κ ≠ 0) (hβp : β * p < 1) (h1 : 0 < ϑ₁)
    (h12 : ϑ₁ < ϑ₂) :
    psiPi β κ ϑ₁ p < psiPi β κ ϑ₂ p ∧ |psiX β κ ϑ₂ p| < |psiX β κ ϑ₁ p| := by
  have hd : 0 < 1 - β * p := by linarith
  have hk : 0 < κ ^ 2 := by positivity
  have hD1 : 0 < κ ^ 2 + ϑ₁ * (1 - β * p) := by positivity
  have hD2 : 0 < κ ^ 2 + ϑ₂ * (1 - β * p) := by nlinarith
  unfold psiPi psiX
  constructor
  · rw [div_lt_div_iff₀ hD1 hD2]
    nlinarith
  · rw [abs_div, abs_div, abs_neg, abs_of_pos hD1, abs_of_pos hD2]
    have hka : 0 < |κ| := abs_pos.mpr hκ
    rw [div_lt_div_iff₀ hD2 hD1]
    nlinarith [mul_pos hka hd]

/-- Bilbiie, Ch 8, p. 6: for `χ ≠ 1` (and `κ ≠ 0`), optimal discretionary policy in THANK gives a
strictly larger inflation response and a strictly smaller output response to a cost-push shock
than RANK (`α_y` alone), at every persistence `p` with `βp < 1`. -/
theorem thank_more_inflation_less_output {β κ lam χ σ ϕ ψ p : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hσ : 0 < σ) (hϕ : 0 < ϕ) (hψ : 0 < ψ) (hκ : κ ≠ 0) (hβp : β * p < 1) (hχ : χ ≠ 1) :
    psiPi β κ (alphaY σ ϕ ψ) p < psiPi β κ (thankWeight lam χ σ ϕ ψ) p ∧
      |psiX β κ (thankWeight lam χ σ ϕ ψ) p| < |psiX β κ (alphaY σ ϕ ψ) p| :=
  thank_psi_mono hκ hβp (thank_weight_ge (χ := χ) h0 h1 hσ hϕ hψ).1
    ((thank_weight_gt_iff h0 h1 hσ hϕ hψ).mpr hχ)

/-- Bilbiie, Ch 8, p. 6 ("as in RANK, optimal policy under commitment amounts to price-level
targeting"): in the deterministic commitment problem with the THANK loss, a feasible path with
finite loss is optimal iff `y_t = -(κ/ϑ) p̂_t`, `ϑ` the THANK weight and `p̂` the price level
(Galí's commitment theorem, reused). -/
theorem thank_commitment_plt {β κ lam χ σ ϕ ψ M : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hσ : 0 < σ) (hϕ : 0 < ϕ) (hψ : 0 < ψ) (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : κ ≠ 0)
    {u : ℕ → ℝ} (hu : ∀ t, |u t| ≤ M) {infl y : ℕ → ℝ}
    (hf : Commitment.Det.Feasible β κ u infl y)
    (hl : Commitment.Det.FiniteLoss β (thankWeight lam χ σ ϕ ψ) infl y) :
    Commitment.Det.IsOptimal β κ (thankWeight lam χ σ ϕ ψ) u infl y ↔
      ∀ t, y t = -(κ / thankWeight lam χ σ ϕ ψ) * Commitment.priceGap infl t := by
  have hϑ : 0 < thankWeight lam χ σ ϕ ψ := by
    obtain ⟨ha, hle⟩ := thank_weight_ge (χ := χ) h0 h1 hσ hϕ hψ
    linarith
  exact (Commitment.Det.isOptimal_iff_foc hβ0 hβ1 hϑ hκ hu hf hl).2

/-- Bilbiie, Ch 8, fn 10 and p. 3 (**risk irrelevance**): the self-insurance Euler equation is not
a constraint. For every idiosyncratic-risk probability `s` (with `λ ≠ 1`, `λχ ≠ 1`, `σ ≠ 0`) and
every output path `y` (with `c^H = χ y`, `y = λc^H + (1-λ)c^S`), the real rate
`r_t = (δ E_t y_{t+1} - y_t)/(σ(1-λ)/(1-λχ))` makes the THANK self-insurance Euler equation hold:
whatever allocation is optimal is implemented residually. -/
theorem thank_risk_implementation {s σ lam χ : ℝ} (hσ : σ ≠ 0) (hlam : lam ≠ 1)
    (hlc : 1 - lam * χ ≠ 0) {y cH cS : ℕ → Ω → ℝ}
    (hagg : ∀ t, y t = lam • cH t + (1 - lam) • cS t) (hH : ∀ t, cH t = χ • y t) :
    ∀ t, cS t = s • 𝔼.E t (cS (t + 1)) + (1 - s) • 𝔼.E t (cH (t + 1)) -
      σ • ((eulerCoef σ lam χ)⁻¹ • (delta s lam χ • 𝔼.E t (y (t + 1)) - y t)) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have he : eulerCoef σ lam χ ≠ 0 := by
    unfold eulerCoef
    exact div_ne_zero (mul_ne_zero hσ h1) hlc
  refine (ae_agg_euler_iff (toCochrane 𝔼) (s := s) (σ := σ) hlam hlc hagg hH).mpr fun t => ?_
  change y t = delta s lam χ • 𝔼.E t (y (t + 1)) - eulerCoef σ lam χ • _
  rw [smul_smul, mul_inv_cancel₀ he, one_smul]
  abel

/-- Bilbiie, Ch 8, fn 7 and p. 5: if output follows `y_t = a u_t` with `u` AR(1) of persistence
`p`, the implementing real rate is `r_t = (δp - 1)/(σ(1-λ)/(1-λχ)) · a u_t`. It is zero for every
`s` at the divine-coincidence allocation (`a = 0`), and independent of `s` when `p = 0`; otherwise
it depends on `s` through `δ`. -/
theorem thank_rate_ar1 {s σ lam χ p a : ℝ} {u : ℕ → Ω → ℝ} (hu : 𝔼.IsAR1 p u) (t : ℕ) :
    (eulerCoef σ lam χ)⁻¹ • (delta s lam χ • 𝔼.E t ((fun t => a • u t) (t + 1)) - a • u t) =
      ((delta s lam χ * p - 1) / eulerCoef σ lam χ * a) • u t := by
  simp only [map_smul, hu.2 t, smul_smul, ← sub_smul]
  congr 1
  ring

end Bilbiie.OptimalPolicy
