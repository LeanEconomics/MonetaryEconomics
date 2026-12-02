import Mathlib.Analysis.SpecialFunctions.Pow.Real
import DiscretionCommitment.Discretion
import BLBTANK.Core
import DiscretionCommitment.Commitment
import BLBTANK.AggregateDemand
import BLBTHANK.AggregateEuler
import BLBTANK.FiscalMultipliers
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Optimal monetary policy with a liquidity motive (Bilbiie–Ragot)

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 8, "Optimal Monetary Policy with a Liquidity
Motive", pp. 6–9. Money is the only liquid asset; the steady state has positive inequality
`Γ`, and the second-order loss acquires a linear term `-2λc^H(Γ^{1/σ} - 1)/ψ · c^H_t`. The loss
and the Ramsey solution are those of Bilbiie and Ragot (2021), not derived in the manuscript:
the loss is recorded as a definition, and the numerical optimum (`π* = -0.79%`) is not
formalisable; only its units are checked.

## Main results

* `lq_gamma_eq`, `lq_gamma_ge_one_iff`, `lq_gamma_eq_one_iff`: `Γ = ((1+π)/β - s)/(1-s)
  = 1 + i/(1-s)` with `1 + i = (1+π)/β`, and `Γ ≥ 1` iff `i ≥ 0`, `Γ = 1` iff `i = 0` (p. 8).
* `lq_friedman_rule`: the Friedman rule `π = β - 1` is `i = 0` and gives `Γ = 1` (pp. 7–8).
* `lq_linear_coef_eq_zero_iff`, `lq_linear_coef_neg`, `lq_linear_coef_strictAnti`: the
  liquidity-insurance coefficient vanishes iff `Γ = 1` (at the Friedman rule), is negative (a
  reward for hand-to-mouth consumption) when `Γ > 1`, and grows in magnitude with `Γ` (p. 8).
* `lq_consumption_inequality`: `γ^c = -(s-(1-λ))/λ · x` falls with liquidity iff `s > 1-λ`
  (p. 7).
* `lq_htm_budget`: helicopter drops raise `c^H` one for one, inflation erodes the real value of
  money balances (p. 7).
* `lq_units_inconsistent`: the printed `π* = -0.79%`, its annual value `-3.2%` and the Friedman
  rule `-2%` are not in consistent units (pp. 8–9).
-/

namespace Bilbiie.OptimalPolicy

/-- Bilbiie, Ch 8, p. 8: steady-state inequality `Γ = ((1+π)/β - s)/(1-s)`. -/
noncomputable def liqGamma (β s π : ℝ) : ℝ := ((1 + π) / β - s) / (1 - s)

/-- Bilbiie, Ch 8, p. 8: with the Fisher relation `1 + i = (1+π)/β`,
`Γ = 1 + i/(1-s)` (`s ≠ 1`). -/
theorem lq_gamma_eq {β s infl i : ℝ} (hs : s ≠ 1) (hF : 1 + i = (1 + infl) / β) :
    liqGamma β s infl = 1 + i / (1 - s) := by
  have h1 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  unfold liqGamma
  rw [← hF]
  field_simp
  ring

/-- Bilbiie, Ch 8, p. 8: `Γ ≥ 1` iff the nominal rate is nonnegative (`s < 1`). -/
theorem lq_gamma_ge_one_iff {β s infl i : ℝ} (hs : s < 1) (hF : 1 + i = (1 + infl) / β) :
    1 ≤ liqGamma β s infl ↔ 0 ≤ i := by
  have h1 : 0 < 1 - s := by linarith
  rw [lq_gamma_eq hs.ne hF, le_add_iff_nonneg_right]
  exact div_nonneg_iff.trans ⟨fun h => h.elim (fun h => h.1) (fun h => absurd h.2 (by linarith)),
    fun h => Or.inl ⟨h, h1.le⟩⟩

/-- Bilbiie, Ch 8, p. 8: `Γ = 1` (no steady-state inequality) iff `i = 0` (`s < 1`). -/
theorem lq_gamma_eq_one_iff {β s infl i : ℝ} (hs : s < 1) (hF : 1 + i = (1 + infl) / β) :
    liqGamma β s infl = 1 ↔ i = 0 := by
  have h1 : 1 - s ≠ 0 := by linarith
  rw [lq_gamma_eq hs.ne hF]
  constructor
  · intro h
    have : i / (1 - s) = 0 := by linarith
    rcases div_eq_zero_iff.mp this with h2 | h2
    · exact h2
    · exact absurd h2 h1
  · intro h; rw [h]; simp

/-- Bilbiie, Ch 8, pp. 7–8 (**the Friedman rule**): `π = β - 1` iff `i = 0` under
`1 + i = (1+π)/β` (`β ≠ 0`), and then `Γ = 1`: the liquidity-insurance motive vanishes. -/
theorem lq_friedman_rule {β s infl i : ℝ} (hβ : β ≠ 0) (hs : s < 1)
    (hF : 1 + i = (1 + infl) / β) :
    (infl = β - 1 ↔ i = 0) ∧ (infl = β - 1 → liqGamma β s infl = 1) := by
  have key : infl = β - 1 ↔ i = 0 := by
    constructor
    · intro h
      rw [h] at hF
      field_simp at hF
      have h2 : i * β = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_right hβ
    · intro h
      rw [h, add_zero, eq_div_iff hβ] at hF
      linarith
  exact ⟨key, fun h => (lq_gamma_eq_one_iff hs hF).mpr (key.mp h)⟩

/-- Bilbiie, Ch 8, p. 8: the coefficient of the novel linear term of the loss,
`-2λc^H(Γ^{1/σ} - 1)/ψ`. -/
noncomputable def liqCoef (lam cH σ ψ Γ : ℝ) : ℝ := -2 * lam * cH * (Γ ^ (1 / σ) - 1) / ψ

/-- Bilbiie, Ch 8, p. 8 ("the motive vanishes in the Friedman rule"): for `λ, c^H, ψ, σ > 0`
and `Γ > 0`, the linear coefficient is zero iff `Γ = 1`. -/
theorem lq_linear_coef_eq_zero_iff {lam cH σ ψ Γ : ℝ} (hl : 0 < lam) (hc : 0 < cH)
    (hσ : 0 < σ) (hψ : 0 < ψ) (hΓ : 0 < Γ) : liqCoef lam cH σ ψ Γ = 0 ↔ Γ = 1 := by
  have hs : 0 < 1 / σ := by positivity
  unfold liqCoef
  constructor
  · intro h
    have h2 : Γ ^ (1 / σ) - 1 = 0 := by
      rw [div_eq_zero_iff] at h
      rcases h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exfalso; have : 0 < 2 * lam * cH := by positivity
          nlinarith
        · exact h
      · exact absurd h hψ.ne'
    have h3 : Γ ^ (1 / σ) = 1 := by linarith
    rcases lt_trichotomy Γ 1 with h4 | h4 | h4
    · have := Real.rpow_lt_one hΓ.le h4 hs; linarith
    · exact h4
    · have := Real.one_lt_rpow h4 hs; linarith
  · intro h; rw [h, Real.one_rpow]; simp

/-- Bilbiie, Ch 8, p. 8: with positive steady-state inequality `Γ > 1` the linear term rewards
hand-to-mouth consumption: its coefficient is negative. -/
theorem lq_linear_coef_neg {lam cH σ ψ Γ : ℝ} (hl : 0 < lam) (hc : 0 < cH) (hσ : 0 < σ)
    (hψ : 0 < ψ) (hΓ : 1 < Γ) : liqCoef lam cH σ ψ Γ < 0 := by
  have hs : 0 < 1 / σ := by positivity
  have := Real.one_lt_rpow hΓ hs
  unfold liqCoef
  apply div_neg_of_neg_of_pos _ hψ
  have : 0 < 2 * lam * cH * (Γ ^ (1 / σ) - 1) := by
    have : 0 < Γ ^ (1 / σ) - 1 := by linarith
    positivity
  linarith

/-- Bilbiie, Ch 8, p. 8 ("the liquidity-insurance motive is stronger when steady-state
inequality is higher"): the coefficient is strictly decreasing (more negative) in `Γ > 0`. -/
theorem lq_linear_coef_strictAnti {lam cH σ ψ : ℝ} (hl : 0 < lam) (hc : 0 < cH) (hσ : 0 < σ)
    (hψ : 0 < ψ) : StrictAntiOn (liqCoef lam cH σ ψ) (Set.Ioi 0) := by
  intro Γ₁ h1 Γ₂ _ h12
  have hs : 0 < 1 / σ := by positivity
  have hr := Real.rpow_lt_rpow (le_of_lt h1) h12 hs
  unfold liqCoef
  rw [div_lt_div_iff_of_pos_right hψ]
  have : 0 < 2 * lam * cH := by positivity
  nlinarith

/-- Bilbiie, Ch 8, p. 7: consumption inequality `γ^c = -(s-(1-λ))/λ · x` is decreasing in
liquidity `x` iff `s > 1 - λ` (for `λ > 0`). -/
theorem lq_consumption_inequality {s lam : ℝ} (hl : 0 < lam) :
    StrictAnti (fun x : ℝ => -(s - (1 - lam)) / lam * x) ↔ 1 - lam < s := by
  constructor
  · intro h
    have := h (show (0 : ℝ) < 1 by norm_num)
    simp only [mul_zero, mul_one] at this
    have h2 : 0 < (s - (1 - lam)) / lam := by linarith [neg_div lam (s - (1 - lam))]
    have := (div_pos_iff.mp h2)
    rcases this with h3 | h3
    · linarith [h3.1]
    · linarith [h3.2]
  · intro h x y hxy
    have : 0 < (s - (1 - lam)) / lam := div_pos (by linarith) hl
    simp only [neg_div]
    nlinarith

/-- Bilbiie, Ch 8, p. 7: the hand-to-mouth budget `c^H = Y^H + X + (1-s)/λ · M/(1+π)`.
Helicopter drops `X` raise `c^H` one for one, and with positive money balances `M > 0`
(`s < 1`, `λ > 0`) inflation strictly lowers `c^H` on `π > -1`. -/
theorem lq_htm_budget {s lam YH M : ℝ} (hs : s < 1) (hl : 0 < lam) (hM : 0 < M) :
    (∀ X X' infl, (YH + X' + (1 - s) / lam * (M / (1 + infl))) -
        (YH + X + (1 - s) / lam * (M / (1 + infl))) = X' - X) ∧
      StrictAntiOn (fun infl => YH + 0 + (1 - s) / lam * (M / (1 + infl))) (Set.Ioi (-1)) := by
  refine ⟨fun X X' infl => by ring, fun a ha b hb hab => ?_⟩
  simp only [Set.mem_Ioi] at ha hb
  have hc : 0 < (1 - s) / lam := div_pos (by linarith) hl
  have ha' : 0 < 1 + a := by linarith
  have hb' : 0 < 1 + b := by linarith
  have : M / (1 + b) < M / (1 + a) := div_lt_div_of_pos_left hM ha' (by linarith)
  simp only
  nlinarith

/-- Bilbiie, Ch 8, pp. 8–9 (**units**): the printed optimal inflation `-0.79%`, "the long-run
annual inflation implied by `π*` (`-3.2%`)" and the Friedman rule `-2%` are inconsistent: read as
quarterly, `-0.79%` annualises to `-3.16%` (≈ `-3.2%`, also when compounded) — below the Friedman
rule `-2%`, contradicting "Friedman Rule ≤ π*"; read as annual, it is not `-3.2%`. -/
theorem lq_units_inconsistent :
    (4 : ℝ) * (-0.79) < -2 ∧ |(4 : ℝ) * (-0.79) - (-3.2)| < 0.05 ∧
      ((1 : ℝ) - 0.0079) ^ 4 - 1 < -0.02 ∧ (-0.79 : ℝ) ≠ -3.2 := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  rw [abs_lt]; constructor <;> norm_num

end Bilbiie.OptimalPolicy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# One discretionary linear–quadratic framework with an inequality motive

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 8, pp. 4–6, 15–18, 21: every optimal-policy
problem of the chapter minimises, period by period and taking expectations as given,
`π_t² + A x_t² + B γ_t²` subject to the Phillips curve `π_t = β E_t π_{t+1} + κ x_t + v_t`,
where inequality is affine in the gap, `γ_t = g x_t + h_t`, with `h` exogenous. This module
states that problem once and reduces it to Galí's discretionary problem
(`Gali.DiscretionCommitment.Discretion.DiscretionEq`) by completing the square:

`π² + A x² + B (g x + h)² = π² + ϑ (x + s h)² + A B h²/ϑ`, `ϑ = A + B g²`, `s = B g/ϑ`,

so the problem is Galí's with weight `ϑ`, gap `x + s h` and composite cost-push shock
`v − κ s h`. The four policy cases of the chapter (THANK, exogenous transfers, exogenous
government spending, and — through the same period lemma — exogenous interest rates) are
instances.

Rational expectations are the `ExpectationSystem` of Galí's `DiscretionCommitment` project
(linear, monotone, constant-preserving `E_t` with the tower property). `toCochrane` repackages
it as the (field-for-field identical) `ExpectationSystem` of Cochrane's `KeynesianStickyPrices`,
so that the Bilbiie Ch 3/Ch 4 results (stated for the latter) apply to the same operator.

## Main results

* `dlq_loss_decomp`: the completed square.
* `dlq_period_iff`: for `ϑ > 0`, `(π, x)` minimises the period loss on the line
  `π = κ x + υ` iff it is on the line and `κ π + A x + B g (g x + h) = 0` (necessary and
  sufficient).
* `dlq_iff_foc`, `dlq_iff_gali`: a discretionary equilibrium is exactly the NKPC plus that
  first-order condition at every date, and exactly Galí's discretionary equilibrium of the
  transformed problem.
* `dlq_iff_msv`, `dlq_msv_isEq`: with `v`, `h` bounded AR(1) of common persistence `p < 1`,
  the bounded discretionary equilibrium exists and is unique, in closed form.
* `dlq_unique_of_foc`: any bounded pair satisfying the NKPC and the first-order condition is
  the unique bounded discretionary equilibrium (the verification step used for every closed
  form of the chapter).
-/

namespace Bilbiie.OptimalPolicy

open Gali.DiscretionCommitment Gali.DiscretionCommitment.LossAndCostPush
  Gali.DiscretionCommitment.Discretion

/-- Bilbiie, Ch 8, p. 4 and p. 15: the period loss with an inequality term,
`π² + A x² + B γ²` with `γ = g x + h`. -/
def ineqLoss (A B g infl x h : ℝ) : ℝ := infl ^ 2 + A * x ^ 2 + B * (g * x + h) ^ 2

/-- Bilbiie, Ch 8, p. 5: the effective weight on the gap, `ϑ = A + B g²`. -/
def ineqWeight (A B g : ℝ) : ℝ := A + B * g ^ 2

/-- Bilbiie, Ch 8, p. 15: the shift of the gap that completes the square, `s = B g/ϑ`. -/
noncomputable def ineqShift (A B g : ℝ) : ℝ := B * g / ineqWeight A B g

/-- Bilbiie, Ch 8, pp. 4, 15 (completing the square): for `ϑ = A + B g² ≠ 0`,
`π² + A x² + B (g x + h)² = π² + ϑ (x + s h)² + A B h²/ϑ`. -/
theorem dlq_loss_decomp {A B g : ℝ} (hϑ : ineqWeight A B g ≠ 0) (infl x h : ℝ) :
    ineqLoss A B g infl x h = infl ^ 2 + ineqWeight A B g * (x + ineqShift A B g * h) ^ 2 +
      A * B * h ^ 2 / ineqWeight A B g := by
  unfold ineqShift
  unfold ineqWeight at *
  unfold ineqLoss
  field_simp
  ring

/-- Bilbiie, Ch 8, pp. 5, 15 (the period problem, necessary and sufficient): for
`ϑ = A + B g² > 0`, `(π, x)` minimises `π² + A x² + B (g x + h)²` on the line
`π = κ x + υ` iff it is on the line and satisfies the first-order condition
`κ π + A x + B g (g x + h) = 0`. Proved by reduction to Galí's period problem. -/
theorem dlq_period_iff {A B g κ υ h infl x : ℝ} (hϑ : 0 < ineqWeight A B g) :
    (infl = κ * x + υ ∧ ∀ infl' x', infl' = κ * x' + υ →
        ineqLoss A B g infl x h ≤ ineqLoss A B g infl' x' h) ↔
      (infl = κ * x + υ ∧ κ * infl + A * x + B * g * (g * x + h) = 0) := by
  have hne := hϑ.ne'
  set ϑ := ineqWeight A B g with hϑdef
  set s := ineqShift A B g with hsdef
  have hL := dlq_loss_decomp hne
  have key := @period_problem_iff κ ϑ (υ - κ * s * h) infl (x + s * h) hϑ
  have hfoc : x + s * h = -(κ / ϑ) * infl ↔ κ * infl + A * x + B * g * (g * x + h) = 0 := by
    rw [hsdef, ineqShift, ← hϑdef]
    constructor
    · intro h1
      field_simp at h1
      simp only [hϑdef, ineqWeight] at h1
      linear_combination h1
    · intro h1
      field_simp
      simp only [hϑdef, ineqWeight]
      linear_combination h1
  constructor
  · rintro ⟨hc, hmin⟩
    have h2 := key.mp ⟨by rw [hc]; ring, fun infl' x' hc' => by
      have := hmin infl' (x' - s * h) (by rw [hc']; ring)
      rw [hL, hL] at this
      have e : x' - s * h + s * h = x' := by ring
      rw [e] at this
      linarith⟩
    exact ⟨hc, hfoc.mp h2.2⟩
  · rintro ⟨hc, hf⟩
    have h2 := key.mpr ⟨by rw [hc]; ring, hfoc.mpr hf⟩
    refine ⟨hc, fun infl' x' hc' => ?_⟩
    have := h2.2 infl' (x' + s * h) (by rw [hc']; ring)
    rw [hL infl x h, hL infl' x' h]
    linarith

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- The Galí expectation system repackaged as the (field-for-field identical) expectation system
of Cochrane's `KeynesianStickyPrices` project, on which the Bilbiie Ch 3 and Ch 4 results are
stated. -/
def toCochrane : Cochrane.KeynesianStickyPrices.ExpectationSystem Ω where
  E := 𝔼.E
  const := 𝔼.const
  mono := 𝔼.mono
  tower := 𝔼.tower
  known := 𝔼.known

/-- Bilbiie, Ch 8, pp. 5, 15, 21: a **discretionary equilibrium** of the inequality-augmented
problem. The Phillips curve `π_t = β E_t π_{t+1} + κ x_t + v_t` holds and, at each date and in
each state, `(π_t, x_t)` minimises `π² + A x² + B (g x + h_t)²` on the line
`π = κ x + (β E_t π_{t+1} + v_t)`, taking expectations as given. -/
def IneqDiscretionEq (β κ A B g : ℝ) (v h x infl : ℕ → Ω → ℝ) : Prop :=
  NKPC 𝔼 β κ x v infl ∧ ∀ t ω, ∀ infl' x' : ℝ,
    infl' = κ * x' + (β * 𝔼.E t (infl (t + 1)) ω + v t ω) →
      ineqLoss A B g (infl t ω) (x t ω) (h t ω) ≤ ineqLoss A B g infl' x' (h t ω)

/-- Bilbiie, Ch 8, pp. 5, 15: the first-order (targeting) condition
`κ π_t + A x_t + B g γ_t = 0`, `γ_t = g x_t + h_t`, at every date. -/
def IneqFOC (κ A B g : ℝ) (h x infl : ℕ → Ω → ℝ) : Prop :=
  ∀ t, κ • infl t + A • x t + (B * g) • (g • x t + h t) = 0

/-- AR(1) processes with a common persistence form a vector space: `a v + b h` is AR(1). -/
theorem dlq_isAR1_lin {p a b : ℝ} {v h : ℕ → Ω → ℝ} (hv : 𝔼.IsAR1 p v) (hh : 𝔼.IsAR1 p h) :
    𝔼.IsAR1 p (fun t => a • v t + b • h t) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · simp only [map_add, map_smul, hv.1 t, hh.1 t]
  · simp only [map_add, map_smul, hv.2 t, hh.2 t, smul_smul, smul_add]
    rw [mul_comm a p, mul_comm b p]

/-- Linear combinations of bounded processes are bounded. -/
theorem dlq_bounded_lin {a b : ℝ} {v h : ℕ → Ω → ℝ} (hv : BoundedProc v) (hh : BoundedProc h) :
    BoundedProc (fun t => a • v t + b • h t) := by
  obtain ⟨M, hM⟩ := hv
  obtain ⟨N, hN⟩ := hh
  refine ⟨|a| * M + |b| * N, fun t ω => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * v t ω + b * h t ω| ≤ |a * v t ω| + |b * h t ω| := abs_add_le _ _
    _ = |a| * |v t ω| + |b| * |h t ω| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * M + |b| * N := add_le_add (mul_le_mul_of_nonneg_left (hM t ω) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hN t ω) (abs_nonneg _))

/-- Bilbiie, Ch 8, pp. 5, 15 (**necessary and sufficient**): for `ϑ = A + B g² > 0` a
discretionary equilibrium is exactly a pair satisfying the Phillips curve and the first-order
condition `κ π_t + A x_t + B g (g x_t + h_t) = 0` at every date. -/
theorem dlq_iff_foc {β κ A B g : ℝ} (hϑ : 0 < ineqWeight A B g) {v h x infl : ℕ → Ω → ℝ} :
    IneqDiscretionEq 𝔼 β κ A B g v h x infl ↔
      NKPC 𝔼 β κ x v infl ∧ IneqFOC κ A B g h x infl := by
  have hpt : ∀ (hn : NKPC 𝔼 β κ x v infl) t ω,
      infl t ω = κ * x t ω + (β * 𝔼.E t (infl (t + 1)) ω + v t ω) := fun hn t ω => by
    have := congrFun (hn t) ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  constructor
  · rintro ⟨hn, hmin⟩
    refine ⟨hn, fun t => funext fun ω => ?_⟩
    have := ((dlq_period_iff hϑ).mp ⟨hpt hn t ω, hmin t ω⟩).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact this
  · rintro ⟨hn, hf⟩
    refine ⟨hn, fun t ω => ((dlq_period_iff hϑ).mpr ⟨hpt hn t ω, ?_⟩).2⟩
    have := congrFun (hf t) ω
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this

/-- Bilbiie, Ch 8, pp. 5, 15 (**reduction to Galí**): the inequality-augmented discretionary
equilibrium is exactly Galí's discretionary equilibrium with weight `ϑ = A + B g²`, gap
`x + s h` and composite cost-push shock `v − κ s h`, `s = B g/ϑ`. -/
theorem dlq_iff_gali {β κ A B g : ℝ} (hϑ : 0 < ineqWeight A B g) {v h x infl : ℕ → Ω → ℝ} :
    IneqDiscretionEq 𝔼 β κ A B g v h x infl ↔
      DiscretionEq 𝔼 β κ (ineqWeight A B g)
        (fun t => v t - (κ * ineqShift A B g) • h t)
        (fun t => x t + ineqShift A B g • h t) infl := by
  have hne := hϑ.ne'
  rw [dlq_iff_foc 𝔼 hϑ, discretionEq_iff 𝔼 hϑ]
  have hN : NKPC 𝔼 β κ x v infl ↔ NKPC 𝔼 β κ (fun t => x t + ineqShift A B g • h t)
      (fun t => v t - (κ * ineqShift A B g) • h t) infl := by
    refine forall_congr' fun t => ?_
    rw [funext_iff, funext_iff]
    refine forall_congr' fun ω => ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> intro e <;> linear_combination e
  have hT : IneqFOC κ A B g h x infl ↔
      TargetingRule κ (ineqWeight A B g) (fun t => x t + ineqShift A B g • h t) infl := by
    refine forall_congr' fun t => ?_
    rw [funext_iff, funext_iff]
    refine forall_congr' fun ω => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ineqShift]
    unfold ineqWeight at hne ⊢
    constructor
    · intro e
      field_simp
      linear_combination e
    · intro e
      field_simp at e
      linear_combination e
  rw [hN, hT]

/-- Bilbiie, Ch 8, pp. 15–16, 21 (**existence and uniqueness with AR(1) shocks**): for
`ϑ = A + B g² > 0`, `0 ≤ β < 1` and bounded AR(1) `v`, `h` with common persistence `p < 1`,
bounded `(x, π)` form a discretionary equilibrium iff
`π = Ψ_π ũ`, `x = Ψ_x ũ − s h` with `ũ = v − κ s h` and Galí's
`Ψ_π = ϑ/(κ² + ϑ(1 − βp))`, `Ψ_x = −κ/(κ² + ϑ(1 − βp))`. -/
theorem dlq_iff_msv {β κ A B g p : ℝ} (hϑ : 0 < ineqWeight A B g) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hp1 : p < 1) {v h x infl : ℕ → Ω → ℝ} (hv : 𝔼.IsAR1 p v)
    (hh : 𝔼.IsAR1 p h) (hvb : BoundedProc v) (hhb : BoundedProc h) (hxb : BoundedProc x)
    (hpb : BoundedProc infl) :
    IneqDiscretionEq 𝔼 β κ A B g v h x infl ↔
      infl = (fun t => psiPi β κ (ineqWeight A B g) p •
          (v t - (κ * ineqShift A B g) • h t)) ∧
        x = (fun t => psiX β κ (ineqWeight A B g) p •
          (v t - (κ * ineqShift A B g) • h t) - ineqShift A B g • h t) := by
  set s := ineqShift A B g
  have hu : 𝔼.IsAR1 p (fun t => v t - (κ * s) • h t) := by
    have := dlq_isAR1_lin 𝔼 (a := 1) (b := -(κ * s)) hv hh
    simpa only [one_smul, neg_smul, ← sub_eq_add_neg] using this
  have hub : BoundedProc (fun t => v t - (κ * s) • h t) := by
    have := dlq_bounded_lin (Ω := Ω) (a := 1) (b := -(κ * s)) hvb hhb
    simpa only [one_smul, neg_smul, ← sub_eq_add_neg] using this
  have hxb' : BoundedProc (fun t => x t + s • h t) := by
    have := dlq_bounded_lin (Ω := Ω) (a := 1) (b := s) hxb hhb
    simpa only [one_smul] using this
  rw [dlq_iff_gali 𝔼 hϑ, discretionEq_iff_msv 𝔼 hϑ hβ0 hβ1 hp1 hu hub hxb' hpb]
  refine and_congr Iff.rfl ⟨fun e => funext fun t => ?_, fun e => funext fun t => ?_⟩
  · have := congrFun e t
    rw [← this]
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [e]
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Bilbiie, Ch 8, pp. 15–16 (**existence**): under the hypotheses of `dlq_iff_msv`, the
closed-form pair is a discretionary equilibrium. -/
theorem dlq_msv_isEq {β κ A B g p : ℝ} (hϑ : 0 < ineqWeight A B g) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hp1 : p < 1) {v h : ℕ → Ω → ℝ} (hv : 𝔼.IsAR1 p v) (hh : 𝔼.IsAR1 p h) :
    IneqDiscretionEq 𝔼 β κ A B g v h
      (fun t => psiX β κ (ineqWeight A B g) p •
          (v t - (κ * ineqShift A B g) • h t) - ineqShift A B g • h t)
      (fun t => psiPi β κ (ineqWeight A B g) p • (v t - (κ * ineqShift A B g) • h t)) := by
  set s := ineqShift A B g
  have hu : 𝔼.IsAR1 p (fun t => v t - (κ * s) • h t) := by
    have := dlq_isAR1_lin 𝔼 (a := 1) (b := -(κ * s)) hv hh
    simpa only [one_smul, neg_smul, ← sub_eq_add_neg] using this
  rw [dlq_iff_gali 𝔼 hϑ]
  have := discretion_msv_isEq 𝔼 (κ := κ) hϑ hβ0 hβ1 hp1 hu
  convert this using 2
  simp only [s]
  ring

/-- Bilbiie, Ch 8, pp. 15–16, 21 (**verification**): if a bounded candidate pair `(xc, infc)`
satisfies the Phillips curve and the first-order condition, then every bounded discretionary
equilibrium equals it, and it is one (AR(1) `v`, `h` with common persistence `p < 1`). -/
theorem dlq_unique_of_foc {β κ A B g p : ℝ} (hϑ : 0 < ineqWeight A B g) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hp1 : p < 1) {v h x infl xc infc : ℕ → Ω → ℝ} (hv : 𝔼.IsAR1 p v)
    (hh : 𝔼.IsAR1 p h) (hvb : BoundedProc v) (hhb : BoundedProc h) (hxb : BoundedProc x)
    (hpb : BoundedProc infl) (hxcb : BoundedProc xc) (hicb : BoundedProc infc)
    (hcN : NKPC 𝔼 β κ xc v infc) (hcF : IneqFOC κ A B g h xc infc) :
    IneqDiscretionEq 𝔼 β κ A B g v h x infl ↔ x = xc ∧ infl = infc := by
  have hc := (dlq_iff_msv 𝔼 hϑ hβ0 hβ1 hp1 hv hh hvb hhb hxcb hicb).mp
    ((dlq_iff_foc 𝔼 hϑ).mpr ⟨hcN, hcF⟩)
  rw [dlq_iff_msv 𝔼 hϑ hβ0 hβ1 hp1 hv hh hvb hhb hxb hpb, hc.1, hc.2]
  exact and_comm

end Bilbiie.OptimalPolicy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Optimal fiscal policy with an exogenous interest rate

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 8, "Optimal Fiscal Policy with Exogenous
Interest Rates", pp. 16–17. The nominal rate `i*` is exogenous and transfers `f` are chosen
under discretion; the aggregate Euler equation
`c_t = E_t c_{t+1} - σ(1-λ)/(1-λχ)(i*_t - E_t π_{t+1}) + λz/(1-λχ)(f_t - E_t f_{t+1})` is now a
constraint. Given expectations, `f` moves `c` one for one (`λz ≠ 0`), and along the Euler line
inequality is `γ = -c/λ + h` with `h` predetermined, so the period problem is the generic one of
`DiscretionLQ` with `g = -1/λ`.

## Main results

* `er_gamma_line`: along the Euler line, `(1-χ)/(1-λ) c - z/(1-λ) f = -c/λ + z e/((1-λ)b)`.
* `er_period_iff`: the period problem is solved iff `κπ + α_y c - (α_γ/λ) γ = 0` (necessary and
  sufficient); `er_iff_foc`: the discretionary equilibrium is the Phillips curve, the Euler
  equation and this first-order condition.
* `er_block_iff`: with AR(1) `i*` and `u` of persistence `p`, the coefficients of a solution
  linear in `(i*, u)` satisfy the three equations iff consumption has the printed coefficients
  `c_i = -σ(1-λ)/(1-p) Ψ`, `c_u = -(λθϕσ - pσ(1-λ)/(1-p))/(1-βp) Ψ` (with inflation from the
  Phillips curve and transfers from the Euler equation): existence and uniqueness among
  minimal-state-variable solutions.
* `er_fiscal_reaction`: for `p = 0` the fiscal reaction function
  `zf = -θϕσ(1-λχ)/D u + ((1+θκ)ϕσ + χ - 1)/D σ(1-λ) i*`, `D = (1+θκ)ϕσλ + 1 - λ`, as printed;
  `er_tax_on_htm`: a positive cost-push shock brings a tax on the hand-to-mouth iff `λχ < 1`, and
  a recession.
* `er_psi_neg_example`: `Ψ` is not positive in general (the book does not assume it).
-/

namespace Bilbiie.OptimalPolicy

open Gali.DiscretionCommitment Gali.DiscretionCommitment.LossAndCostPush Bilbiie.TANK

/-- Bilbiie, Ch 8, p. 15: the transfers loss as a function of `(π, c, f)`:
`π² + A c² + B ((1-χ)/(1-λ) c - z/(1-λ) f)²`. -/
noncomputable def fiscalLoss (A B lam χ z infl c f : ℝ) : ℝ :=
  infl ^ 2 + A * c ^ 2 + B * ((1 - χ) / (1 - lam) * c - z / (1 - lam) * f) ^ 2

/-- Bilbiie, Ch 8, p. 17: on the Euler line `c = e + b f` with `b = λz/(1-λχ)`, inequality is
`(1-χ)/(1-λ) c - z/(1-λ) f = -c/λ + z e/((1-λ) b)` (`λ ≠ 0, 1`, `z ≠ 0`, `λχ ≠ 1`). -/
theorem er_gamma_line {lam χ z e b c f : ℝ} (hl0 : lam ≠ 0) (hl1 : 1 - lam ≠ 0) (hz : z ≠ 0)
    (hlc : 1 - lam * χ ≠ 0) (hb : b = lam * z / (1 - lam * χ)) (hc : c = e + b * f) :
    (1 - χ) / (1 - lam) * c - z / (1 - lam) * f = -(1 / lam) * c + z * e / ((1 - lam) * b) := by
  have hbne : b ≠ 0 := by rw [hb]; exact div_ne_zero (mul_ne_zero hl0 hz) hlc
  have hf : f = (c - e) / b := by field_simp; linarith
  rw [hf, hb]
  field_simp
  ring

/-- Bilbiie, Ch 8, p. 17 (**the period problem with an exogenous rate**, necessary and
sufficient): with `ϑ = A + B/λ² > 0`, a triple `(π, c, f)` minimises the loss over the
Phillips-curve line `π = κc + υ` and the Euler line `c = e + b f` (`b = λz/(1-λχ)`) iff it lies on
both and `κπ + A c - (B/λ) γ = 0`, `γ = (1-χ)/(1-λ) c - z/(1-λ) f`. -/
theorem er_period_iff {A B κ υ lam χ z e b infl c f : ℝ} (hl0 : lam ≠ 0) (hl1 : 1 - lam ≠ 0)
    (hz : z ≠ 0) (hlc : 1 - lam * χ ≠ 0) (hb : b = lam * z / (1 - lam * χ))
    (hϑ : 0 < ineqWeight A B (-(1 / lam))) :
    (infl = κ * c + υ ∧ c = e + b * f ∧ ∀ infl' c' f', infl' = κ * c' + υ → c' = e + b * f' →
        fiscalLoss A B lam χ z infl c f ≤ fiscalLoss A B lam χ z infl' c' f') ↔
      (infl = κ * c + υ ∧ c = e + b * f ∧
        κ * infl + A * c - B / lam * ((1 - χ) / (1 - lam) * c - z / (1 - lam) * f) = 0) := by
  have hbne : b ≠ 0 := by rw [hb]; exact div_ne_zero (mul_ne_zero hl0 hz) hlc
  set h := z * e / ((1 - lam) * b)
  have hL : ∀ p' c' f', c' = e + b * f' →
      fiscalLoss A B lam χ z p' c' f' = ineqLoss A B (-(1 / lam)) p' c' h := by
    intro p' c' f' hc'
    unfold fiscalLoss ineqLoss
    rw [er_gamma_line hl0 hl1 hz hlc hb hc']
  constructor
  · rintro ⟨hp, hc, hmin⟩
    refine ⟨hp, hc, ?_⟩
    have := ((dlq_period_iff (h := h) (υ := υ) (κ := κ) hϑ).mp ⟨hp, fun p' x' hp' => by
      have hc' : x' = e + b * ((x' - e) / b) := by field_simp; ring
      rw [← hL infl c f hc, ← hL p' x' _ hc']
      exact hmin p' x' _ hp' hc'⟩).2
    rw [er_gamma_line hl0 hl1 hz hlc hb hc]
    linear_combination this
  · rintro ⟨hp, hc, hf⟩
    refine ⟨hp, hc, fun p' c' f' hp' hc' => ?_⟩
    have key := ((dlq_period_iff (h := h) (υ := υ) (κ := κ) hϑ).mpr ⟨hp, by
      rw [er_gamma_line hl0 hl1 hz hlc hb hc] at hf
      linear_combination hf⟩).2 p' c' hp'
    rw [hL infl c f hc, hL p' c' f' hc']
    exact key

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 8, pp. 16–17: a **discretionary equilibrium with an exogenous rate** `i*`: the
Phillips curve and the aggregate Euler equation hold and, at each date and state, `(π, c, f)`
minimises the loss over the two constraint lines, taking expectations as given. -/
def FiscalDiscretionEq (β κ A B σ lam χ z : ℝ) (istar u c infl f : ℕ → Ω → ℝ) : Prop :=
  NKPC 𝔼 β κ c u infl ∧
  (∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • (istar t - 𝔼.E t (infl (t + 1))) +
    (lam * z / (1 - lam * χ)) • (f t - 𝔼.E t (f (t + 1)))) ∧
  ∀ t ω, ∀ infl' c' f' : ℝ, infl' = κ * c' + (β * 𝔼.E t (infl (t + 1)) ω + u t ω) →
    c' = (𝔼.E t (c (t + 1)) ω - eulerCoef σ lam χ * (istar t ω - 𝔼.E t (infl (t + 1)) ω) -
      lam * z / (1 - lam * χ) * 𝔼.E t (f (t + 1)) ω) + lam * z / (1 - lam * χ) * f' →
    fiscalLoss A B lam χ z (infl t ω) (c t ω) (f t ω) ≤ fiscalLoss A B lam χ z infl' c' f'

/-- Bilbiie, Ch 8, p. 17 (**necessary and sufficient**): the discretionary equilibrium with an
exogenous rate is exactly the Phillips curve, the Euler equation and the first-order condition
`κπ_t + A c_t - (B/λ) γ_t = 0` at every date. -/
theorem er_iff_foc {β κ A B σ lam χ z : ℝ} (hl0 : lam ≠ 0) (hl1 : 1 - lam ≠ 0) (hz : z ≠ 0)
    (hlc : 1 - lam * χ ≠ 0) (hϑ : 0 < ineqWeight A B (-(1 / lam)))
    {istar u c infl f : ℕ → Ω → ℝ} :
    FiscalDiscretionEq 𝔼 β κ A B σ lam χ z istar u c infl f ↔
      NKPC 𝔼 β κ c u infl ∧
      (∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • (istar t - 𝔼.E t (infl (t + 1))) +
        (lam * z / (1 - lam * χ)) • (f t - 𝔼.E t (f (t + 1)))) ∧
      ∀ t, κ • infl t + A • c t -
        (B / lam) • (((1 - χ) / (1 - lam)) • c t - (z / (1 - lam)) • f t) = 0 := by
  have hpt : ∀ (hn : NKPC 𝔼 β κ c u infl) t ω,
      infl t ω = κ * c t ω + (β * 𝔼.E t (infl (t + 1)) ω + u t ω) := fun hn t ω => by
    have := congrFun (hn t) ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hct : ∀ (he : ∀ t, c t = 𝔼.E t (c (t + 1)) -
      eulerCoef σ lam χ • (istar t - 𝔼.E t (infl (t + 1))) +
        (lam * z / (1 - lam * χ)) • (f t - 𝔼.E t (f (t + 1)))) t ω,
      c t ω = (𝔼.E t (c (t + 1)) ω - eulerCoef σ lam χ * (istar t ω - 𝔼.E t (infl (t + 1)) ω) -
        lam * z / (1 - lam * χ) * 𝔼.E t (f (t + 1)) ω) + lam * z / (1 - lam * χ) * f t ω :=
    fun he t ω => by
      have := congrFun (he t) ω
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith
  constructor
  · rintro ⟨hn, he, hmin⟩
    refine ⟨hn, he, fun t => funext fun ω => ?_⟩
    have := ((er_period_iff hl0 hl1 hz hlc rfl hϑ).mp ⟨hpt hn t ω, hct he t ω, hmin t ω⟩).2.2
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact this
  · rintro ⟨hn, he, hf⟩
    refine ⟨hn, he, fun t ω => ((er_period_iff hl0 hl1 hz hlc rfl hϑ).mpr
      ⟨hpt hn t ω, hct he t ω, ?_⟩).2.2⟩
    have := congrFun (hf t) ω
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this

/-- Bilbiie, Ch 8, p. 17: `Ψ = [λϕσ(1 + κθ/(1-βp)) + (1-λ)(1 - pσ/(1-p) · κ/(1-βp))]⁻¹`. -/
noncomputable def psiEr (β p κ θ lam ϕ σ : ℝ) : ℝ :=
  (lam * ϕ * σ * (1 + κ * θ / (1 - β * p)) +
    (1 - lam) * (1 - p * (σ / (1 - p)) * (κ / (1 - β * p))))⁻¹

/-- Bilbiie, Ch 8, p. 17: the coefficient of `i*` in consumption, `c_i = -σ(1-λ)/(1-p) Ψ`. -/
noncomputable def erCi (β p κ θ lam ϕ σ : ℝ) : ℝ :=
  -(σ * (1 - lam) / (1 - p)) * psiEr β p κ θ lam ϕ σ

/-- Bilbiie, Ch 8, p. 17: the coefficient of `u` in consumption,
`c_u = -(λθϕσ - pσ/(1-p)(1-λ))/(1-βp) Ψ`. -/
noncomputable def erCu (β p κ θ lam ϕ σ : ℝ) : ℝ :=
  -((lam * θ * ϕ * σ - p * (σ / (1 - p)) * (1 - lam)) / (1 - β * p)) * psiEr β p κ θ lam ϕ σ

/-- Bilbiie, Ch 8, p. 17 (**the minimal-state-variable solution, existence and uniqueness**):
let `i*`, `u` be AR(1) with persistence `p ≠ 1` and look for coefficients `(c, π, f)` of one shock
(`ι = 1, υ = 0` for `i*`; `ι = 0, υ = 1` for `u`). The Phillips curve
`(1-βp)π = κc + υ`, the Euler equation `(1-p)c = -a(ι - pπ) + b(1-p)f` and the first-order
condition hold iff `c = c_i ι + c_u υ` (the printed coefficients), `π = (κc + υ)/(1-βp)` and
`f = ((1-p)c + a(ι - pπ))/(b(1-p))`, provided `Ψ⁻¹ ≠ 0`. Here `κ = θ(ϕ+σ⁻¹)/ψ`,
`a = σ(1-λ)/(1-λχ)`, `b = λz/(1-λχ)`, `A = α_y`, `B = α_γ`. -/
theorem er_block_iff {β p θ lam χ ϕ σ ψ κ ι υ c infl f : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hϕ : 0 < ϕ) (hσ : 0 < σ) (hψ : 0 < ψ) (hlc : 1 - lam * χ ≠ 0) (hD : 1 - β * p ≠ 0)
    (hp : 1 - p ≠ 0) (hκ : κ = kappaT θ σ ϕ ψ) (hΨ : (psiEr β p κ θ lam ϕ σ)⁻¹ ≠ 0) :
    ((1 - β * p) * infl = κ * c + υ ∧
      (1 - p) * c = -(eulerCoef σ lam χ * (ι - p * infl)) +
        lam * zeta ϕ σ / (1 - lam * χ) * ((1 - p) * f) ∧
      κ * infl + alphaY σ ϕ ψ * c - alphaGamma lam σ ϕ ψ / lam *
        ((1 - χ) / (1 - lam) * c - zeta ϕ σ / (1 - lam) * f) = 0) ↔
      (c = erCi β p κ θ lam ϕ σ * ι + erCu β p κ θ lam ϕ σ * υ ∧
        infl = (κ * c + υ) / (1 - β * p) ∧
        f = ((1 - p) * c + eulerCoef σ lam χ * (ι - p * infl)) /
          (lam * zeta ϕ σ / (1 - lam * χ) * (1 - p))) := by
  have hl1 : 1 - lam ≠ 0 := by linarith
  have hl0 : lam ≠ 0 := h0.ne'
  have hz : zeta ϕ σ ≠ 0 := by unfold zeta; positivity
  have hb : lam * zeta ϕ σ / (1 - lam * χ) * (1 - p) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero hl0 hz) hlc) hp
  have hden : ϕ + σ⁻¹ ≠ 0 := by positivity
  have hA : alphaY σ ϕ ψ ≠ 0 := by unfold alphaY; positivity
  set P := (psiEr β p κ θ lam ϕ σ)⁻¹ with hP
  have hPdef : P = lam * ϕ * σ * (1 + κ * θ / (1 - β * p)) +
      (1 - lam) * (1 - p * (σ / (1 - p)) * (κ / (1 - β * p))) := by
    rw [hP, psiEr, inv_inv]
  -- the first-order condition is a nonzero multiple of a linear equation in `c`
  have key : ∀ c infl f, (1 - β * p) * infl = κ * c + υ →
      (1 - p) * c = -(eulerCoef σ lam χ * (ι - p * infl)) +
        lam * zeta ϕ σ / (1 - lam * χ) * ((1 - p) * f) →
      κ * infl + alphaY σ ϕ ψ * c - alphaGamma lam σ ϕ ψ / lam *
          ((1 - χ) / (1 - lam) * c - zeta ϕ σ / (1 - lam) * f) =
        alphaY σ ϕ ψ / (lam * σ * ϕ) * (P * c + (1 - lam) * σ * ι / (1 - p) +
          (lam * σ * ϕ * θ - (1 - lam) * σ * p / (1 - p)) * υ / (1 - β * p)) := by
    intro c infl f hN hE
    have hπ : infl = (κ * c + υ) / (1 - β * p) := by field_simp; linarith
    have hf : f = ((1 - p) * c + eulerCoef σ lam χ * (ι - p * infl)) /
        (lam * zeta ϕ σ / (1 - lam * χ) * (1 - p)) := by
      field_simp
      field_simp at hE
      linarith
    rw [hf, hπ, hPdef, hκ]
    unfold alphaGamma alphaY zeta eulerCoef kappaT
    field_simp
    ring
  have hfac : alphaY σ ϕ ψ / (lam * σ * ϕ) ≠ 0 := div_ne_zero hA (by positivity)
  have hsolve : ∀ c, P * c + (1 - lam) * σ * ι / (1 - p) +
      (lam * σ * ϕ * θ - (1 - lam) * σ * p / (1 - p)) * υ / (1 - β * p) = 0 ↔
      c = erCi β p κ θ lam ϕ σ * ι + erCu β p κ θ lam ϕ σ * υ := by
    intro c
    have hΨ' : psiEr β p κ θ lam ϕ σ = P⁻¹ := by rw [hP, inv_inv]
    unfold erCi erCu
    rw [hΨ']
    constructor
    · intro e
      have hc : c = -((1 - lam) * σ * ι / (1 - p) +
          (lam * σ * ϕ * θ - (1 - lam) * σ * p / (1 - p)) * υ / (1 - β * p)) / P := by
        rw [eq_div_iff hΨ]; linarith
      rw [hc]
      field_simp
      ring
    · intro e
      rw [e]
      field_simp
      ring
  constructor
  · rintro ⟨hN, hE, hF⟩
    have hπ : infl = (κ * c + υ) / (1 - β * p) := by field_simp; linarith
    refine ⟨?_, hπ, ?_⟩
    · rw [key c infl f hN hE] at hF
      exact (hsolve c).mp ((mul_eq_zero.mp hF).resolve_left hfac)
    · field_simp
      field_simp at hE
      linarith
  · rintro ⟨hc, hπ, hf⟩
    have hN : (1 - β * p) * infl = κ * c + υ := by rw [hπ]; field_simp
    have hE : (1 - p) * c = -(eulerCoef σ lam χ * (ι - p * infl)) +
        lam * zeta ϕ σ / (1 - lam * χ) * ((1 - p) * f) := by
      rw [hf]; field_simp; ring
    refine ⟨hN, hE, ?_⟩
    rw [key c infl f hN hE, (hsolve c).mpr hc, mul_zero]

/-- Bilbiie, Ch 8, p. 17 (**the fiscal reaction function**, `p = 0`): with `p = 0` the optimal
transfers satisfy `z f = -θϕσ(1-λχ)/D · u + ((1+θκ)ϕσ + χ - 1)/D · σ(1-λ) i*`,
`D = (1+θκ)ϕσλ + 1 - λ`, i.e. for each shock block `zf = -θϕσ(1-λχ)/D υ + ((1+θκ)ϕσ + χ - 1)/D
σ(1-λ) ι`. -/
theorem er_fiscal_reaction {θ lam χ ϕ σ ψ κ ι υ c infl f : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hϕ : 0 < ϕ) (hσ : 0 < σ) (hψ : 0 < ψ) (hθ : 0 ≤ θ) (hlc : 1 - lam * χ ≠ 0)
    (hκ : κ = kappaT θ σ ϕ ψ)
    (hc : c = erCi 0 0 κ θ lam ϕ σ * ι + erCu 0 0 κ θ lam ϕ σ * υ)
    (hf : f = ((1 - 0) * c + eulerCoef σ lam χ * (ι - 0 * infl)) /
      (lam * zeta ϕ σ / (1 - lam * χ) * (1 - 0))) :
    zeta ϕ σ * f = -(θ * ϕ * σ * (1 - lam * χ) / ((1 + θ * κ) * ϕ * σ * lam + 1 - lam)) * υ +
      ((1 + θ * κ) * ϕ * σ + χ - 1) / ((1 + θ * κ) * ϕ * σ * lam + 1 - lam) *
        (σ * (1 - lam)) * ι := by
  have hl1 : 0 < 1 - lam := by linarith
  have hl0 : lam ≠ 0 := h0.ne'
  have hz : zeta ϕ σ ≠ 0 := by unfold zeta; positivity
  have hκ0 : 0 ≤ κ := by rw [hκ, kappaT]; positivity
  have hDpos : 0 < (1 + θ * κ) * ϕ * σ * lam + 1 - lam := by
    have : 0 ≤ θ * κ := mul_nonneg hθ hκ0
    nlinarith [mul_pos (mul_pos hϕ hσ) h0]
  have hpsi : psiEr 0 0 κ θ lam ϕ σ = ((1 + θ * κ) * ϕ * σ * lam + 1 - lam)⁻¹ := by
    unfold psiEr; congr 1; ring
  have hDne : 1 - lam + lam * θ * ϕ * σ * κ + lam * ϕ * σ ≠ 0 := by nlinarith
  rw [hf, hc]
  unfold erCi erCu eulerCoef
  rw [hpsi]
  have hinv : (1 - lam + lam * θ * ϕ * σ * κ + lam * ϕ * σ) *
      (1 - lam + lam * θ * ϕ * σ * κ + lam * ϕ * σ)⁻¹ = 1 := mul_inv_cancel₀ hDne
  field_simp
  linear_combination (-(1 - lam) * ι) * hinv

/-- Bilbiie, Ch 8, p. 17 ("a positive cost-push shock … the fiscal policymaker optimally
responds by introducing a tax on hand-to-mouth households. This leads to a recession"): at
`p = 0` the response of `zf` to `u` is negative iff `λχ < 1`, and consumption falls,
`c_u = -λθϕσ Ψ < 0` (for `θ > 0`). -/
theorem er_tax_on_htm {θ lam χ ϕ σ ψ κ : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hϕ : 0 < ϕ)
    (hσ : 0 < σ) (hψ : 0 < ψ) (hθ : 0 < θ) (hκ : κ = kappaT θ σ ϕ ψ) :
    (-(θ * ϕ * σ * (1 - lam * χ) / ((1 + θ * κ) * ϕ * σ * lam + 1 - lam)) < 0 ↔
      lam * χ < 1) ∧ erCu 0 0 κ θ lam ϕ σ < 0 := by
  have hl1 : 0 < 1 - lam := by linarith
  have hκ0 : 0 < κ := by rw [hκ, kappaT]; positivity
  have hDpos : 0 < (1 + θ * κ) * ϕ * σ * lam + 1 - lam := by
    nlinarith [mul_pos (mul_pos hϕ hσ) h0, mul_pos hθ hκ0]
  have hpsi : psiEr 0 0 κ θ lam ϕ σ = ((1 + θ * κ) * ϕ * σ * lam + 1 - lam)⁻¹ := by
    unfold psiEr; congr 1; ring
  constructor
  · rw [neg_lt_zero]
    constructor
    · intro h
      have h2 := (div_pos_iff.mp h)
      rcases h2 with h2 | h2
      · have := h2.1
        have hpos : 0 < θ * ϕ * σ := by positivity
        by_contra hc
        have hc' : 1 ≤ lam * χ := not_lt.mp hc
        nlinarith
      · linarith [h2.2]
    · intro h
      apply div_pos _ hDpos
      have : 0 < 1 - lam * χ := by linarith
      positivity
  · unfold erCu
    rw [hpsi]
    have : 0 < (lam * θ * ϕ * σ - 0 * (σ / (1 - 0)) * (1 - lam)) / (1 - 0 * 0) := by
      simp only [zero_mul, sub_zero, mul_zero]
      positivity
    have := inv_pos.mpr hDpos
    nlinarith

/-- Bilbiie, Ch 8, p. 17: `Ψ` need not be positive: at `λ = 1/2`, `σ = ϕ = θ = 1`, `κ = 1`,
`β = 1/2`, `p = 9/10`, `Ψ⁻¹ = -69/11`. -/
theorem er_psi_neg_example : (psiEr (1 / 2) (9 / 10) 1 1 (1 / 2) 1 1)⁻¹ = -69 / 11 := by
  unfold psiEr
  rw [inv_inv]
  norm_num

end Bilbiie.OptimalPolicy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Optimal policy with endogenous transfers: the separation principle

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 8, "Optimal Policy with Endogenous Transfers:
Separation Principles", pp. 17–19. With both the interest rate and transfers chosen under
discretion, the Euler equation does not bind (the rate implements any consumption level) and
transfers set inequality freely: two instruments for two targets (Tinbergen).

## Main results

* `sep_period_iff` (necessary and sufficient): the period problem is solved iff `γ = 0`
  (perfect insurance) and `κπ + α_y c = 0` (the RANK targeting rule); `sep_iff_foc`: the
  discretionary equilibrium is the Phillips curve, the Euler equation and these two rules;
  `sep_transfer_rule`: `γ = 0` iff `c + z/(χ-1) f = 0` (p. 18).
* `sep_solution` (**existence and uniqueness**): with a bounded AR(1) cost-push shock the
  unique bounded solution is the RANK one, `c = -θ/(θκ + 1 - βp) u`, `π = u/(θκ + 1 - βp)`,
  and `f = (χ-1)/z · θ/(θκ + 1 - βp) u` (p. 18).
* `sep_rate`: given perfect insurance, the Euler equation holds iff
  `i_t = E_t π_{t+1} + σ⁻¹(E_t c_{t+1} - c_t) = E_t π_{t+1} + σ⁻¹ z/(χ-1)(f_t - E_t f_{t+1})`:
  the RANK instrument rule, free of distributional terms; `sep_rate_ar1`: it equals
  `(p + σ⁻¹θ(1-p))/(θκ + 1 - βp) u` (p. 18).
* `sep_transfer_sign`: for `χ > 1` a positive cost-push shock calls for a positive transfer to the
  hand-to-mouth (p. 18).
-/

namespace Bilbiie.OptimalPolicy

open Gali.DiscretionCommitment Gali.DiscretionCommitment.LossAndCostPush
  Gali.DiscretionCommitment.Discretion Bilbiie.TANK

/-- Bilbiie, Ch 8, pp. 17–18 (**the period problem with two instruments**, necessary and
sufficient): with `A, B > 0` and `z ≠ 0`, `(π, c, f)` minimises
`π² + A c² + B((1-χ)/(1-λ)c - z/(1-λ)f)²` over the Phillips-curve line `π = κc + υ` (with `f`
free) iff it is on the line, `γ = 0` and `κπ + A c = 0`. -/
theorem sep_period_iff {A B κ υ lam χ z infl c f : ℝ} (hA : 0 < A) (hB : 0 < B) (hz : z ≠ 0)
    (hl1 : 1 - lam ≠ 0) :
    (infl = κ * c + υ ∧ ∀ infl' c' f', infl' = κ * c' + υ →
        fiscalLoss A B lam χ z infl c f ≤ fiscalLoss A B lam χ z infl' c' f') ↔
      (infl = κ * c + υ ∧ (1 - χ) / (1 - lam) * c - z / (1 - lam) * f = 0 ∧
        κ * infl + A * c = 0) := by
  have hγ0 : ∀ c', (1 - χ) / (1 - lam) * c' - z / (1 - lam) * ((1 - χ) * c' / z) = 0 := by
    intro c'; field_simp; ring
  have hL0 : ∀ p' c', fiscalLoss A B lam χ z p' c' ((1 - χ) * c' / z) = p' ^ 2 + A * c' ^ 2 := by
    intro p' c'; unfold fiscalLoss; rw [hγ0]; ring
  have hge : ∀ p' c' f', p' ^ 2 + A * c' ^ 2 ≤ fiscalLoss A B lam χ z p' c' f' := by
    intro p' c' f'; unfold fiscalLoss
    have := mul_nonneg hB.le (sq_nonneg ((1 - χ) / (1 - lam) * c' - z / (1 - lam) * f'))
    linarith
  have hgal := @period_problem_iff κ A υ infl c hA
  constructor
  · rintro ⟨hp, hmin⟩
    have hγ : (1 - χ) / (1 - lam) * c - z / (1 - lam) * f = 0 := by
      have h1 := hmin infl c ((1 - χ) * c / z) hp
      rw [hL0] at h1
      unfold fiscalLoss at h1
      have h2 : B * ((1 - χ) / (1 - lam) * c - z / (1 - lam) * f) ^ 2 ≤ 0 := by linarith
      have h3 : ((1 - χ) / (1 - lam) * c - z / (1 - lam) * f) ^ 2 ≤ 0 := by
        by_contra hc
        have := mul_pos hB (lt_of_not_ge hc)
        linarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h3 (sq_nonneg _))
    have hg := (hgal.mp ⟨hp, fun p' c' hp' => by
      have h1 := hmin p' c' ((1 - χ) * c' / z) hp'
      rw [hL0] at h1
      unfold fiscalLoss at h1
      rw [hγ] at h1
      linarith⟩).2
    refine ⟨hp, hγ, ?_⟩
    field_simp at hg
    linarith
  · rintro ⟨hp, hγ, hf⟩
    have hg := (hgal.mpr ⟨hp, by field_simp; linarith⟩).2
    refine ⟨hp, fun p' c' f' hp' => ?_⟩
    calc fiscalLoss A B lam χ z infl c f = infl ^ 2 + A * c ^ 2 := by
          unfold fiscalLoss; rw [hγ]; ring
      _ ≤ p' ^ 2 + A * c' ^ 2 := hg p' c' hp'
      _ ≤ _ := hge p' c' f'

/-- Bilbiie, Ch 8, p. 18 (the targeting rule for transfers): `γ = 0` iff `c + z/(χ-1) f = 0`
(`χ ≠ 1`, `λ ≠ 1`). -/
theorem sep_transfer_rule {lam χ z c f : ℝ} (hlam : lam ≠ 1) (hχ : χ ≠ 1) :
    (1 - χ) / (1 - lam) * c - z / (1 - lam) * f = 0 ↔ c + z / (χ - 1) * f = 0 := by
  rw [tr_perfect_insurance hlam hχ]
  constructor <;> intro h <;> linarith

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 8, pp. 17–18: a **joint discretionary equilibrium**: the Phillips curve and the
aggregate Euler equation (with rate `i` and transfers `f`) hold and, at each date and state,
`(π, c, f)` minimises the loss over the Phillips-curve line, `c` and `f` being free because the
rate is (taking expectations as given). -/
def JointDiscretionEq (β κ A B σ lam χ z : ℝ) (u i c infl f : ℕ → Ω → ℝ) : Prop :=
  NKPC 𝔼 β κ c u infl ∧
  (∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • (i t - 𝔼.E t (infl (t + 1))) +
    (lam * z / (1 - lam * χ)) • (f t - 𝔼.E t (f (t + 1)))) ∧
  ∀ t ω, ∀ infl' c' f' : ℝ, infl' = κ * c' + (β * 𝔼.E t (infl (t + 1)) ω + u t ω) →
    fiscalLoss A B lam χ z (infl t ω) (c t ω) (f t ω) ≤ fiscalLoss A B lam χ z infl' c' f'

/-- Bilbiie, Ch 8, p. 18 (**the separation principle**, necessary and sufficient): a joint
discretionary equilibrium is exactly the Phillips curve, the Euler equation, perfect insurance
`γ_t = 0` and the RANK targeting rule `κπ_t + A c_t = 0` at every date. -/
theorem sep_iff_foc {β κ A B σ lam χ z : ℝ} (hA : 0 < A) (hB : 0 < B) (hz : z ≠ 0)
    (hl1 : 1 - lam ≠ 0) {u i c infl f : ℕ → Ω → ℝ} :
    JointDiscretionEq 𝔼 β κ A B σ lam χ z u i c infl f ↔
      NKPC 𝔼 β κ c u infl ∧
      (∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • (i t - 𝔼.E t (infl (t + 1))) +
        (lam * z / (1 - lam * χ)) • (f t - 𝔼.E t (f (t + 1)))) ∧
      (∀ t, ((1 - χ) / (1 - lam)) • c t - (z / (1 - lam)) • f t = 0) ∧
      ∀ t, κ • infl t + A • c t = 0 := by
  have hpt : ∀ (hn : NKPC 𝔼 β κ c u infl) t ω,
      infl t ω = κ * c t ω + (β * 𝔼.E t (infl (t + 1)) ω + u t ω) := fun hn t ω => by
    have := congrFun (hn t) ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  constructor
  · rintro ⟨hn, he, hmin⟩
    have h := fun t ω => (sep_period_iff hA hB hz hl1).mp ⟨hpt hn t ω, hmin t ω⟩
    refine ⟨hn, he, fun t => funext fun ω => ?_, fun t => funext fun ω => ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact (h t ω).2.1
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact (h t ω).2.2
  · rintro ⟨hn, he, hγ, hf⟩
    refine ⟨hn, he, fun t ω => ((sep_period_iff hA hB hz hl1).mpr ⟨hpt hn t ω, ?_, ?_⟩).2⟩
    · have := congrFun (hγ t) ω
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
    · have := congrFun (hf t) ω
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this

/-- Bilbiie, Ch 8, p. 18: with `κ = θ A`, Galí's discretionary coefficients at the RANK weight
`A` are `Ψ_π = 1/(θκ + 1 - βp)` and `Ψ_x = -θ/(θκ + 1 - βp)`. -/
theorem sep_psi_eq {β κ A θ p : ℝ} (hA : 0 < A) (hκ : κ = θ * A) (hβp : β * p < 1)
    (hθκ : 0 ≤ θ * κ) :
    psiPi β κ A p = 1 / (θ * κ + 1 - β * p) ∧ psiX β κ A p = -(θ / (θ * κ + 1 - β * p)) := by
  have hD : 0 < θ * κ + 1 - β * p := by linarith
  unfold psiPi psiX
  rw [hκ] at hD ⊢
  constructor
  · field_simp; ring
  · field_simp; ring

/-- Bilbiie, Ch 8, p. 18 (**the equilibrium is the RANK one**, existence and uniqueness): with
`A > 0`, `κ = θA`, `θκ ≥ 0`, `0 ≤ β < 1`, a bounded AR(1) cost-push shock (`p < 1`) and bounded
`(c, π)`, the Phillips curve and `κπ + A c = 0` hold iff `c = -θ/(θκ + 1 - βp) u` and
`π = u/(θκ + 1 - βp)`. -/
theorem sep_solution {β κ A θ p : ℝ} (hA : 0 < A) (hκ : κ = θ * A) (hθκ : 0 ≤ θ * κ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hp1 : p < 1) {u c infl : ℕ → Ω → ℝ} (hu : 𝔼.IsAR1 p u)
    (hub : BoundedProc u) (hcb : BoundedProc c) (hpb : BoundedProc infl) :
    (NKPC 𝔼 β κ c u infl ∧ ∀ t, κ • infl t + A • c t = 0) ↔
      c = (fun t => (-(θ / (θ * κ + 1 - β * p))) • u t) ∧
        infl = (fun t => (1 / (θ * κ + 1 - β * p)) • u t) := by
  have hβp : β * p < 1 := by nlinarith
  obtain ⟨e1, e2⟩ := sep_psi_eq hA hκ hβp hθκ
  have hT : (∀ t, κ • infl t + A • c t = 0) ↔ TargetingRule κ A c infl := by
    refine forall_congr' fun t => ?_
    rw [funext_iff, funext_iff]
    refine forall_congr' fun ω => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    constructor
    · intro h; field_simp; linarith
    · intro h; field_simp at h; linarith
  rw [hT, ← discretionEq_iff 𝔼 hA, discretionEq_iff_msv 𝔼 hA hβ0 hβ1 hp1 hu hub hcb hpb, e1, e2]
  exact and_comm

/-- Bilbiie, Ch 8, p. 18: with perfect insurance (`γ = 0`, so `z f = (1-χ) c`), optimal
transfers are `f = (χ-1)/z · θ/(θκ + 1 - βp) u` when `c = -θ/(θκ + 1 - βp) u` (`z ≠ 0`). -/
theorem sep_transfers {θ κ β p χ z c f u : ℝ} (hz : z ≠ 0) (hγ : z * f = (1 - χ) * c)
    (hc : c = -(θ / (θ * κ + 1 - β * p)) * u) :
    f = (χ - 1) / z * (θ / (θ * κ + 1 - β * p)) * u := by
  have hf : f = (1 - χ) * c / z := by field_simp; linarith
  rw [hf, hc]
  field_simp
  ring

/-- Bilbiie, Ch 8, p. 18 ("when `χ > 1` … it is optimal to introduce a positive transfer"): for
`χ > 1`, `z, θ > 0`, `θκ + 1 - βp > 0`, a positive cost-push shock calls for `f > 0`. -/
theorem sep_transfer_sign {θ κ β p χ z u : ℝ} (hχ : 1 < χ) (hz : 0 < z) (hθ : 0 < θ)
    (hD : 0 < θ * κ + 1 - β * p) (hu : 0 < u) :
    0 < (χ - 1) / z * (θ / (θ * κ + 1 - β * p)) * u := by
  have : 0 < χ - 1 := by linarith
  positivity

/-- Bilbiie, Ch 8, p. 18 (**the instrument rule is the RANK one**): under perfect insurance
`z f_t = (1-χ) c_t` at every date, the aggregate Euler equation holds iff
`i_t = E_t π_{t+1} + σ⁻¹(E_t c_{t+1} - c_t)`, which also equals
`E_t π_{t+1} + σ⁻¹ z/(χ-1)(f_t - E_t f_{t+1})` (`σ ≠ 0`, `λ ≠ 1`, `λχ ≠ 1`, `χ ≠ 1`). -/
theorem sep_rate {σ lam χ z : ℝ} (hσ : σ ≠ 0) (hlam : lam ≠ 1) (hlc : 1 - lam * χ ≠ 0)
    (hχ : χ ≠ 1) {i c infl f : ℕ → Ω → ℝ} (hγ : ∀ t, z • f t = (1 - χ) • c t) :
    ((∀ t, c t = 𝔼.E t (c (t + 1)) - eulerCoef σ lam χ • (i t - 𝔼.E t (infl (t + 1))) +
        (lam * z / (1 - lam * χ)) • (f t - 𝔼.E t (f (t + 1)))) ↔
      ∀ t, i t = 𝔼.E t (infl (t + 1)) + σ⁻¹ • (𝔼.E t (c (t + 1)) - c t)) ∧
    ∀ t, σ⁻¹ • (𝔼.E t (c (t + 1)) - c t) = (σ⁻¹ * (z / (χ - 1))) • (f t - 𝔼.E t (f (t + 1))) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  have h2 : χ - 1 ≠ 0 := sub_ne_zero.mpr hχ
  have hfE : ∀ t, z • 𝔼.E t (f (t + 1)) = (1 - χ) • 𝔼.E t (c (t + 1)) := by
    intro t; rw [← map_smul, hγ (t + 1), map_smul]
  have hinv : (1 - lam * χ) * (1 - lam * χ)⁻¹ = 1 := mul_inv_cancel₀ hlc
  have hs : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ
  have h2inv : (χ - 1) * (χ - 1)⁻¹ = 1 := mul_inv_cancel₀ h2
  refine ⟨forall_congr' fun t => ?_, fun t => ?_⟩
  · rw [funext_iff, funext_iff]
    refine forall_congr' fun ω => ?_
    have a := congrFun (hγ t) ω
    have b := congrFun (hfE t) ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eulerCoef] at a b ⊢
    set C := c t ω
    set EC := 𝔼.E t (c (t + 1)) ω
    set EP := 𝔼.E t (infl (t + 1)) ω
    set F := f t ω
    set EF := 𝔼.E t (f (t + 1)) ω
    set I := i t ω
    constructor
    · intro e
      have h3 : (1 - lam) * (σ * (I - EP) - (EC - C)) = 0 := by
        linear_combination (1 - lam * χ) * e + lam * a - lam * b -
          (σ * (1 - lam) * (I - EP) - lam * z * (F - EF)) * hinv
      have h4 : σ * (I - EP) - (EC - C) = 0 := (mul_eq_zero.mp h3).resolve_left h1
      have h5 : I = EP + σ⁻¹ * (σ * (I - EP)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hσ, one_mul]; ring
      rw [h5]
      linear_combination σ⁻¹ * h4
    · intro e
      linear_combination σ * (1 - lam) / (1 - lam * χ) * e +
        (1 - lam) / (1 - lam * χ) * (EC - C) * hs - lam / (1 - lam * χ) * a +
        lam / (1 - lam * χ) * b - (C - EC) * hinv
  · funext ω
    have a := congrFun (hγ t) ω
    have b := congrFun (hfE t) ω
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at a b ⊢
    linear_combination (-(σ⁻¹ * (𝔼.E t (c (t + 1)) ω - c t ω))) * h2inv -
      σ⁻¹ * (χ - 1)⁻¹ * a + σ⁻¹ * (χ - 1)⁻¹ * b

/-- Bilbiie, Ch 8, p. 18: with `c = c_u u`, `π = π_u u` and `u` AR(1) of persistence `p`, the
instrument `i_t = E_t π_{t+1} + σ⁻¹(E_t c_{t+1} - c_t)` equals `(p π_u + σ⁻¹(p - 1)c_u) u_t`;
with the coefficients of `sep_solution` this is `(p + σ⁻¹θ(1-p))/(θκ + 1 - βp) u_t`. -/
theorem sep_rate_ar1 {σ θ κ β p : ℝ} {u : ℕ → Ω → ℝ} (hu : 𝔼.IsAR1 p u) (t : ℕ) :
    𝔼.E t ((fun t => (1 / (θ * κ + 1 - β * p)) • u t) (t + 1)) +
        σ⁻¹ • (𝔼.E t ((fun t => (-(θ / (θ * κ + 1 - β * p))) • u t) (t + 1)) -
          (-(θ / (θ * κ + 1 - β * p))) • u t) =
      ((p + σ⁻¹ * θ * (1 - p)) / (θ * κ + 1 - β * p)) • u t := by
  simp only [map_smul, hu.2 t, smul_smul, ← sub_smul, ← add_smul]
  congr 1
  ring

end Bilbiie.OptimalPolicy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

set_option linter.style.longLine false
#print axioms Bilbiie.OptimalPolicy.rm_profits
#print axioms Bilbiie.OptimalPolicy.rm_profits_printed_false
#print axioms Bilbiie.OptimalPolicy.rm_xi1
#print axioms Bilbiie.OptimalPolicy.rm_xi2
#print axioms Bilbiie.OptimalPolicy.rm_xi4_sign
#print axioms Bilbiie.OptimalPolicy.rm_xi4_sign_counterexample
#print axioms Bilbiie.OptimalPolicy.rm_xi4_bracket_false
#print axioms Bilbiie.OptimalPolicy.RamseySS
#print axioms Bilbiie.OptimalPolicy.RamseySS.mk
#print axioms Bilbiie.OptimalPolicy.RamseySS.cH
#print axioms Bilbiie.OptimalPolicy.RamseySS.cS
#print axioms Bilbiie.OptimalPolicy.RamseySS.nH
#print axioms Bilbiie.OptimalPolicy.RamseySS.nS
#print axioms Bilbiie.OptimalPolicy.RamseySS.infl
#print axioms Bilbiie.OptimalPolicy.ssWelfare
#print axioms Bilbiie.OptimalPolicy.ResourceSS
#print axioms Bilbiie.OptimalPolicy.RamseyConstraintsSS
#print axioms Bilbiie.OptimalPolicy.rm_ss_zero_inflation
#print axioms Bilbiie.OptimalPolicy.rm_ss_example
#print axioms Bilbiie.OptimalPolicy.liqGamma
#print axioms Bilbiie.OptimalPolicy.lq_gamma_eq
#print axioms Bilbiie.OptimalPolicy.lq_gamma_ge_one_iff
#print axioms Bilbiie.OptimalPolicy.lq_gamma_eq_one_iff
#print axioms Bilbiie.OptimalPolicy.lq_friedman_rule
#print axioms Bilbiie.OptimalPolicy.liqCoef
#print axioms Bilbiie.OptimalPolicy.lq_linear_coef_eq_zero_iff
#print axioms Bilbiie.OptimalPolicy.lq_linear_coef_neg
#print axioms Bilbiie.OptimalPolicy.lq_linear_coef_strictAnti
#print axioms Bilbiie.OptimalPolicy.lq_consumption_inequality
#print axioms Bilbiie.OptimalPolicy.lq_htm_budget
#print axioms Bilbiie.OptimalPolicy.lq_units_inconsistent
#print axioms Bilbiie.OptimalPolicy.ineqLoss
#print axioms Bilbiie.OptimalPolicy.ineqWeight
#print axioms Bilbiie.OptimalPolicy.ineqShift
#print axioms Bilbiie.OptimalPolicy.dlq_loss_decomp
#print axioms Bilbiie.OptimalPolicy.dlq_period_iff
#print axioms Bilbiie.OptimalPolicy.toCochrane
#print axioms Bilbiie.OptimalPolicy.IneqDiscretionEq
#print axioms Bilbiie.OptimalPolicy.IneqFOC
#print axioms Bilbiie.OptimalPolicy.dlq_isAR1_lin
#print axioms Bilbiie.OptimalPolicy.dlq_bounded_lin
#print axioms Bilbiie.OptimalPolicy.dlq_iff_foc
#print axioms Bilbiie.OptimalPolicy.dlq_iff_gali
#print axioms Bilbiie.OptimalPolicy.dlq_iff_msv
#print axioms Bilbiie.OptimalPolicy.dlq_msv_isEq
#print axioms Bilbiie.OptimalPolicy.dlq_unique_of_foc
#print axioms Bilbiie.OptimalPolicy.alphaY
#print axioms Bilbiie.OptimalPolicy.alphaGamma
#print axioms Bilbiie.OptimalPolicy.thankLoss
#print axioms Bilbiie.OptimalPolicy.thankWeight
#print axioms Bilbiie.OptimalPolicy.eq_8_2
#print axioms Bilbiie.OptimalPolicy.thank_weight_eq
#print axioms Bilbiie.OptimalPolicy.thank_loss_subst
#print axioms Bilbiie.OptimalPolicy.thank_weight_ge
#print axioms Bilbiie.OptimalPolicy.thank_weight_gt_iff
#print axioms Bilbiie.OptimalPolicy.thank_weight_symm
#print axioms Bilbiie.OptimalPolicy.thank_zero_minimises
#print axioms Bilbiie.OptimalPolicy.thank_weight_pos
#print axioms Bilbiie.OptimalPolicy.thank_targeting_rule
#print axioms Bilbiie.OptimalPolicy.thank_disc_solution
#print axioms Bilbiie.OptimalPolicy.thank_divine_coincidence
#print axioms Bilbiie.OptimalPolicy.thank_psi_mono
#print axioms Bilbiie.OptimalPolicy.thank_more_inflation_less_output
#print axioms Bilbiie.OptimalPolicy.thank_commitment_plt
#print axioms Bilbiie.OptimalPolicy.thank_risk_implementation
#print axioms Bilbiie.OptimalPolicy.thank_rate_ar1
#print axioms Bilbiie.OptimalPolicy.tr_tax_split
#print axioms Bilbiie.OptimalPolicy.tr_cH
#print axioms Bilbiie.OptimalPolicy.tr_cH_printed_false
#print axioms Bilbiie.OptimalPolicy.tr_cS
#print axioms Bilbiie.OptimalPolicy.tr_gamma
#print axioms Bilbiie.OptimalPolicy.tr_gamma_printed_false
#print axioms Bilbiie.OptimalPolicy.tr_gamma_mono
#print axioms Bilbiie.OptimalPolicy.tr_agg_euler
#print axioms Bilbiie.OptimalPolicy.tr_ad_equivalence
#print axioms Bilbiie.OptimalPolicy.tr_flex
#print axioms Bilbiie.OptimalPolicy.tr_perfect_insurance
#print axioms Bilbiie.OptimalPolicy.tr_pi_star_star
#print axioms Bilbiie.OptimalPolicy.tr_recession_deflation
#print axioms Bilbiie.OptimalPolicy.transferLoss
#print axioms Bilbiie.OptimalPolicy.tr_loss_rewrite
#print axioms Bilbiie.OptimalPolicy.tr_alpha_consistent
#print axioms Bilbiie.OptimalPolicy.kappaT
#print axioms Bilbiie.OptimalPolicy.phiEx
#print axioms Bilbiie.OptimalPolicy.ex_phi_pos
#print axioms Bilbiie.OptimalPolicy.ex_two_shock
#print axioms Bilbiie.OptimalPolicy.exCf
#print axioms Bilbiie.OptimalPolicy.exCu
#print axioms Bilbiie.OptimalPolicy.exPf
#print axioms Bilbiie.OptimalPolicy.exPu
#print axioms Bilbiie.OptimalPolicy.ex_coeffs
#print axioms Bilbiie.OptimalPolicy.ex_solution
#print axioms Bilbiie.OptimalPolicy.exGf
#print axioms Bilbiie.OptimalPolicy.exGu
#print axioms Bilbiie.OptimalPolicy.ex_gamma
#print axioms Bilbiie.OptimalPolicy.ex_gamma_printed_false
#print axioms Bilbiie.OptimalPolicy.ex_signs
#print axioms Bilbiie.OptimalPolicy.fiscalLoss
#print axioms Bilbiie.OptimalPolicy.er_gamma_line
#print axioms Bilbiie.OptimalPolicy.er_period_iff
#print axioms Bilbiie.OptimalPolicy.FiscalDiscretionEq
#print axioms Bilbiie.OptimalPolicy.er_iff_foc
#print axioms Bilbiie.OptimalPolicy.psiEr
#print axioms Bilbiie.OptimalPolicy.erCi
#print axioms Bilbiie.OptimalPolicy.erCu
#print axioms Bilbiie.OptimalPolicy.er_block_iff
#print axioms Bilbiie.OptimalPolicy.er_fiscal_reaction
#print axioms Bilbiie.OptimalPolicy.er_tax_on_htm
#print axioms Bilbiie.OptimalPolicy.er_psi_neg_example
#print axioms Bilbiie.OptimalPolicy.sep_period_iff
#print axioms Bilbiie.OptimalPolicy.sep_transfer_rule
#print axioms Bilbiie.OptimalPolicy.JointDiscretionEq
#print axioms Bilbiie.OptimalPolicy.sep_iff_foc
#print axioms Bilbiie.OptimalPolicy.sep_psi_eq
#print axioms Bilbiie.OptimalPolicy.sep_solution
#print axioms Bilbiie.OptimalPolicy.sep_transfers
#print axioms Bilbiie.OptimalPolicy.sep_transfer_sign
#print axioms Bilbiie.OptimalPolicy.sep_rate
#print axioms Bilbiie.OptimalPolicy.sep_rate_ar1
#print axioms Bilbiie.OptimalPolicy.gs_tax_split
#print axioms Bilbiie.OptimalPolicy.gs_tax_printed_false
#print axioms Bilbiie.OptimalPolicy.gs_flex
#print axioms Bilbiie.OptimalPolicy.gs_cH_ch3
#print axioms Bilbiie.OptimalPolicy.gs_cH_printed_false
#print axioms Bilbiie.OptimalPolicy.gs_gamma
#print axioms Bilbiie.OptimalPolicy.gs_c_star_star
#print axioms Bilbiie.OptimalPolicy.gs_agg_euler
#print axioms Bilbiie.OptimalPolicy.gs_ad_equivalence
#print axioms Bilbiie.OptimalPolicy.gs_no_equivalence
#print axioms Bilbiie.OptimalPolicy.gs_exog_solution
#print axioms Bilbiie.OptimalPolicy.gs_exog_pi
#print axioms Bilbiie.OptimalPolicy.gs_exog_pi_printed_false
#print axioms Bilbiie.OptimalPolicy.gs_exog_signs
#print axioms Bilbiie.OptimalPolicy.gsG
#print axioms Bilbiie.OptimalPolicy.gsC
#print axioms Bilbiie.OptimalPolicy.gs_endog_foc
#print axioms Bilbiie.OptimalPolicy.gs_endog_consistent
#print axioms Bilbiie.OptimalPolicy.gs_uniform_separation
#print axioms Bilbiie.OptimalPolicy.gs_g_sign
#print axioms Bilbiie.OptimalPolicy.gs_countercyclical
#print axioms Bilbiie.OptimalPolicy.gs_printed_chi_lt_one_false
#print axioms Bilbiie.OptimalPolicy.gs_regressive_procyclical
