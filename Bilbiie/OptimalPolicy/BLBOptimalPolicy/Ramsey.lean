/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Ramsey problem in the two-agent economy and zero steady-state inflation

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 8, "Optimal Policy in THANK", pp. 2–4. The
planner maximises `λU(C^H, N^H) + (1-λ)U(C^S, N^S)` subject to four constraints `Ξ₁`–`Ξ₄`:
equal wages, the hand-to-mouth budget, the resource constraint and the Rotemberg Phillips curve.
Utility is separable, `U_C(C)` and `U_N(N)` (with `U_N < 0`), and the real wage is
`W = -U_N/U_C`.

## Main results

* `rm_profits`, `rm_profits_printed_false`: profits are `D = (1 - ψπ²/2 - W)(λN^H + (1-λ)N^S)`;
  the printed `(λN^H + (1 - λN^S))` is a different expression (p. 3).
* `rm_xi1`, `rm_xi2`: equal wages and the hand-to-mouth budget give `Ξ₁ = 0`, `Ξ₂ = 0` exactly
  as printed.
* `rm_xi4_sign`, `rm_xi4_sign_counterexample`, `rm_xi4_bracket_false`: in `Ξ₄` the bracket is
  misplaced (as printed, `U_N/(U_C + 1 + τ^S)` is not invariant to rescaling utility), and with
  the bracket fixed the marginal-cost term is the **negative** of the Phillips curve of p. 11
  when `W = -U_N/U_C` (the convention of `Ξ₂`): the two agree only at the steady-state wage.
* `rm_ss_zero_inflation`: if an allocation with `π = 0` that satisfies the Ramsey constraints
  maximises steady-state welfare over the larger set allowed by the resource constraint alone,
  then it is a Ramsey steady state, and every Ramsey steady state with positive employment has
  `π = 0` (p. 4, "the Ramsey-optimal steady-state inflation rate is zero").
* `rm_ss_example`: a concrete economy (`U = C - N²/2`, the efficient subsidy
  `1 + τ^S = θ/(θ-1)`) satisfies those hypotheses, so the result is not vacuous; there every
  Ramsey steady state has zero inflation.
-/

namespace Bilbiie.OptimalPolicy

/-- Bilbiie, Ch 8, p. 3: Rotemberg profits with linear technology `Y = N`, adjustment costs and
labour-market clearing: `D = (1 - ψπ²/2 - W)(λN^H + (1-λ)N^S)`. -/
theorem rm_profits {lam ψ infl W nH nS Y D : ℝ} (hY : Y = lam * nH + (1 - lam) * nS)
    (hD : D = (1 - ψ / 2 * infl ^ 2) * Y - W * Y) :
    D = (1 - ψ / 2 * infl ^ 2 - W) * (lam * nH + (1 - lam) * nS) := by
  rw [hD, hY]; ring

/-- Bilbiie, Ch 8, p. 3 (printed profit formula): `(λN^H + (1 - λN^S))` differs from
`(λN^H + (1-λ)N^S)`, e.g. at `λ = 1/2`, `N^H = N^S = 1`. -/
theorem rm_profits_printed_false :
    ((1 : ℝ) / 2 * 1 + (1 - 1 / 2 * 1)) ≠ (1 / 2 * 1 + (1 - 1 / 2) * 1) + 1 / 2 ∧
      ((1 : ℝ) / 2 * 1 + (1 - 1 / 2) * 1) = 1 ∧ ((1 : ℝ) / 2 * 1 + (1 - 1 / 2 * 1)) = 1 := by
  norm_num

/-- Bilbiie, Ch 8, p. 3, `Ξ₁`: if both types face the same real wage `W = -U_N/U_C`, then
`U_N(N^S)/U_C(C^S) - U_N(N^H)/U_C(C^H) = 0`. -/
theorem rm_xi1 {W mS mH : ℝ} (hS : W = -mS) (hH : W = -mH) : mS - mH = 0 := by
  linarith

/-- Bilbiie, Ch 8, p. 3, `Ξ₂`: the hand-to-mouth budget `C^H = W N^H + (τ^D/λ) D`, with
`W = -m` (`m = U_N(N^H)/U_C(C^H)`) and the profits of `rm_profits`, is
`C^H + m N^H - (τ^D/λ)(1 - ψπ²/2 + m)(λN^H + (1-λ)N^S) = 0`, exactly as printed. -/
theorem rm_xi2 {lam ψ infl τD W m cH nH nS D : ℝ} (hb : cH = W * nH + τD / lam * D)
    (hW : W = -m) (hD : D = (1 - ψ / 2 * infl ^ 2 - W) * (lam * nH + (1 - lam) * nS)) :
    cH + m * nH - τD / lam * (1 - ψ / 2 * infl ^ 2 + m) * (lam * nH + (1 - lam) * nS) = 0 := by
  rw [hb, hD, hW]; ring

/-- Bilbiie, Ch 8, p. 3 vs p. 11, `Ξ₄` (**sign**): with the bracket fixed, the printed
marginal-cost term `((ε-1)/ψ)(ε/(ε-1) · U_N/U_C + 1 + τ^S)` equals
`-(ε/ψ)(W - (1+τ^S)(ε-1)/ε)` when `W = -U_N/U_C`: the negative of the p. 11 Phillips-curve term
`(ε/ψ)(W - (1+τ^S)(ε-1)/ε)`. The two agree iff `W = (1+τ^S)(ε-1)/ε` (the steady state). -/
theorem rm_xi4_sign {ε ψ τS W m : ℝ} (hε : ε - 1 ≠ 0) (hε0 : ε ≠ 0) (hψ : ψ ≠ 0)
    (hW : W = -m) :
    (ε - 1) / ψ * (ε / (ε - 1) * m + 1 + τS) = -(ε / ψ * (W - (1 + τS) * (ε - 1) / ε)) ∧
      ((ε - 1) / ψ * (ε / (ε - 1) * m + 1 + τS) = ε / ψ * (W - (1 + τS) * (ε - 1) / ε) ↔
        W = (1 + τS) * (ε - 1) / ε) := by
  have e1 : (ε - 1) / ψ * (ε / (ε - 1) * m + 1 + τS) = -(ε / ψ * (W - (1 + τS) * (ε - 1) / ε)) := by
    rw [hW]
    field_simp
    ring
  refine ⟨e1, ?_⟩
  rw [e1]
  constructor
  · intro h
    have h2 : ε / ψ * (W - (1 + τS) * (ε - 1) / ε) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (div_ne_zero hε0 hψ)
    · linarith
  · intro h
    rw [h]; ring

/-- Bilbiie, Ch 8, p. 3 (`Ξ₄` sign, a counterexample): at `ε = 2`, `ψ = 1`, `τ^S = 0`, `W = 1`
the printed term is `-1` while the p. 11 term is `1`. -/
theorem rm_xi4_sign_counterexample :
    ((2 : ℝ) - 1) / 1 * (2 / (2 - 1) * (-1) + 1 + 0) = -1 ∧
      (2 : ℝ) / 1 * (1 - (1 + 0) * (2 - 1) / 2) = 1 := by
  norm_num

/-- Bilbiie, Ch 8, p. 3 (`Ξ₄` bracket): the printed `U_N/(U_C + 1 + τ^S)` changes when utility is
rescaled (`(U_N, U_C) = (-1, 1)` vs `(-2, 2)`, same real wage `W = 1`), so it cannot be the
marginal-cost term; the bracket belongs after `U_N/U_C`. -/
theorem rm_xi4_bracket_false (τS : ℝ) (hτ : 0 < 1 + τS) :
    (-1 : ℝ) / (1 + 1 + τS) ≠ -2 / (2 + 1 + τS) ∧ (-1 : ℝ) / 1 = -2 / 2 := by
  refine ⟨fun h => ?_, by norm_num⟩
  have h1 : (1 : ℝ) + 1 + τS ≠ 0 := by linarith
  have h2 : (2 : ℝ) + 1 + τS ≠ 0 := by linarith
  field_simp at h
  linarith

/-- A steady-state allocation of the two-agent economy: consumption and hours of each type and
net inflation. -/
structure RamseySS where
  /-- Hand-to-mouth consumption `C^H`. -/
  cH : ℝ
  /-- Saver consumption `C^S`. -/
  cS : ℝ
  /-- Hand-to-mouth hours `N^H`. -/
  nH : ℝ
  /-- Saver hours `N^S`. -/
  nS : ℝ
  /-- Net inflation `π`. -/
  infl : ℝ

/-- Bilbiie, Ch 8, p. 2: steady-state welfare `λU(C^H, N^H) + (1-λ)U(C^S, N^S)`. -/
def ssWelfare (U : ℝ → ℝ → ℝ) (lam : ℝ) (a : RamseySS) : ℝ :=
  lam * U a.cH a.nH + (1 - lam) * U a.cS a.nS

/-- Bilbiie, Ch 8, p. 3, `Ξ₃` in the steady state, with nonnegative hours: the set the resource
constraint alone allows, `λC^H + (1-λ)C^S = (1 - ψπ²/2)(λN^H + (1-λ)N^S)`. -/
def ResourceSS (lam ψ : ℝ) (a : RamseySS) : Prop :=
  lam * a.cH + (1 - lam) * a.cS = (1 - ψ / 2 * a.infl ^ 2) * (lam * a.nH + (1 - lam) * a.nS) ∧
    0 ≤ a.nH ∧ 0 ≤ a.nS

/-- Bilbiie, Ch 8, pp. 3 and 11: the steady-state Ramsey constraints `Ξ₁`–`Ξ₄` (with `Ξ₄` in
the corrected form of p. 11: `π(1+π) = βπ(1+π) + (θ/ψ)(W - (1+τ^S)(θ-1)/θ)`, `W = -U_N/U_C`, and
`Λ = β`, `Y'/Y = 1` in the steady state), together with nonnegative hours. -/
def RamseyConstraintsSS (uC uN : ℝ → ℝ) (lam ψ θ τD τS β : ℝ) (a : RamseySS) : Prop :=
  uN a.nS / uC a.cS - uN a.nH / uC a.cH = 0 ∧
  a.cH + uN a.nH / uC a.cH * a.nH -
      τD / lam * (1 - ψ / 2 * a.infl ^ 2 + uN a.nH / uC a.cH) *
        (lam * a.nH + (1 - lam) * a.nS) = 0 ∧
  ResourceSS lam ψ a ∧
  a.infl * (1 + a.infl) = β * (a.infl * (1 + a.infl)) +
      θ / ψ * (-(uN a.nH / uC a.cH) - (1 + τS) * (θ - 1) / θ)

/-- Bilbiie, Ch 8, p. 4 (**zero steady-state inflation**, the general argument): let `F` be any
set of steady states inside the resource-feasible set, with `0 < λ < 1`, `ψ > 0` and utility
strictly increasing in consumption. If some `a⋆ ∈ F` maximises welfare over the
whole resource-feasible set, then `a⋆` maximises welfare over `F`, and every maximiser over `F`
has `π = 0` or zero employment: any `π ≠ 0` wastes `ψπ²/2` of output that could be consumed. -/
theorem rm_ss_zero_inflation {U : ℝ → ℝ → ℝ} {lam ψ : ℝ} {F : Set RamseySS} (h0 : 0 < lam)
    (h1 : lam < 1) (hψ : 0 < ψ) (hU : ∀ n, StrictMono fun c => U c n)
    (hF : ∀ a ∈ F, ResourceSS lam ψ a) {aStar : RamseySS} (haF : aStar ∈ F)
    (hmax : ∀ b, ResourceSS lam ψ b → ssWelfare U lam b ≤ ssWelfare U lam aStar) :
    (∀ b ∈ F, ssWelfare U lam b ≤ ssWelfare U lam aStar) ∧
      ∀ a ∈ F, (∀ b ∈ F, ssWelfare U lam b ≤ ssWelfare U lam a) →
        a.infl = 0 ∨ lam * a.nH + (1 - lam) * a.nS = 0 := by
  refine ⟨fun b hb => hmax b (hF b hb), fun a ha hamax => ?_⟩
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨hza, hN⟩ := hcon
  obtain ⟨hres, hnH, hnS⟩ := hF a ha
  have hNpos : 0 < lam * a.nH + (1 - lam) * a.nS := by
    have : 0 ≤ lam * a.nH + (1 - lam) * a.nS := by
      have : 0 < 1 - lam := by linarith
      positivity
    exact lt_of_le_of_ne this (Ne.symm hN)
  set δ := ψ / 2 * a.infl ^ 2 * (lam * a.nH + (1 - lam) * a.nS) with hδ
  have hδpos : 0 < δ := by
    have : 0 < a.infl ^ 2 := by positivity
    positivity
  let b : RamseySS := ⟨a.cH + δ, a.cS + δ, a.nH, a.nS, 0⟩
  have hb : ResourceSS lam ψ b := by
    refine ⟨?_, hnH, hnS⟩
    simp only [b]
    rw [hδ]
    linear_combination hres
  have hlt : ssWelfare U lam a < ssWelfare U lam b := by
    unfold ssWelfare
    simp only [b]
    have e1 := hU a.nH (show a.cH < a.cH + δ by linarith)
    have e2 := hU a.nS (show a.cS < a.cS + δ by linarith)
    simp only at e1 e2
    have : 0 < 1 - lam := by linarith
    nlinarith [mul_lt_mul_of_pos_left e1 h0, mul_lt_mul_of_pos_left e2 this]
  have := hamax aStar haF
  have := hmax b hb
  linarith

/-- Bilbiie, Ch 8, p. 4 (**an instance**): with `U(C, N) = C - N²/2` (`U_C = 1`, `U_N = -N`), the
efficient subsidy `τ^S = 1/(θ-1)` (`θ > 1`) and any `τ^D`, `β`, the allocation
`C^H = C^S = N^H = N^S = 1`, `π = 0` satisfies the Ramsey constraints and maximises welfare over
the resource-feasible set; hence (by `rm_ss_zero_inflation`) every Ramsey steady state has
`π = 0`. -/
theorem rm_ss_example {lam ψ θ τD β : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hψ : 0 < ψ)
    (hθ : 1 < θ) :
    let U : ℝ → ℝ → ℝ := fun c n => c - n ^ 2 / 2
    let F := {a | RamseyConstraintsSS (fun _ => 1) (fun n => -n) lam ψ θ τD (1 / (θ - 1)) β a}
    (⟨1, 1, 1, 1, 0⟩ : RamseySS) ∈ F ∧
      (∀ b, ResourceSS lam ψ b → ssWelfare U lam b ≤ ssWelfare U lam ⟨1, 1, 1, 1, 0⟩) ∧
      ∀ a ∈ F, (∀ b ∈ F, ssWelfare U lam b ≤ ssWelfare U lam a) → a.infl = 0 := by
  intro U F
  have hl : 0 < 1 - lam := by linarith
  have hθ1 : θ - 1 ≠ 0 := by linarith
  have hθ0 : θ ≠ 0 := by linarith
  have hmem : (⟨1, 1, 1, 1, 0⟩ : RamseySS) ∈ F := by
    refine ⟨by norm_num, ?_, ⟨by ring, by norm_num, by norm_num⟩, ?_⟩
    · simp only
      ring
    · simp only
      field_simp
      ring
  have hmax : ∀ b, ResourceSS lam ψ b → ssWelfare U lam b ≤ ssWelfare U lam ⟨1, 1, 1, 1, 0⟩ := by
    rintro ⟨cH, cS, nH, nS, infl⟩ ⟨hr, hnH, hnS⟩
    simp only at hr hnH hnS
    simp only [ssWelfare, U]
    have hN : 0 ≤ lam * nH + (1 - lam) * nS := by positivity
    have hw : 0 ≤ ψ / 2 * infl ^ 2 * (lam * nH + (1 - lam) * nS) := by positivity
    nlinarith [mul_nonneg h0.le (sq_nonneg (nH - 1)), mul_nonneg hl.le (sq_nonneg (nS - 1))]
  have hU : ∀ n, StrictMono fun c => U c n := fun n c₁ c₂ h => by
    simp only [U]; linarith
  have hgen := rm_ss_zero_inflation h0 h1 hψ hU (fun a ha => ha.2.2.1) hmem hmax
  refine ⟨hmem, hmax, fun a ha hamax => ?_⟩
  rcases hgen.2 a ha hamax with h | h
  · exact h
  · exfalso
    obtain ⟨hr, hnH, hnS⟩ := ha.2.2.1
    have hle := hamax _ hmem
    simp only [ssWelfare, U] at hle
    have hnH0 : a.nH = 0 := by nlinarith
    have hnS0 : a.nS = 0 := by nlinarith
    rw [hnH0, hnS0] at hle hr
    nlinarith

end Bilbiie.OptimalPolicy
