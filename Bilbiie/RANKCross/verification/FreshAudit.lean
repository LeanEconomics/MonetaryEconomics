import KeynesianStickyPrices.Expectations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import KeynesianStickyPrices.ForwardSolution
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The RANK consumption function

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 2, "RANK: Why Go Beyond", pp. 2–5.

Rational expectations are represented as in the Cochrane `KeynesianStickyPrices` project (and the
Galí projects it restates): an `ExpectationSystem Ω` is a family of linear, monotone,
constant-preserving operators `E_t` on random variables `Ω → ℝ` satisfying the law of iterated
expectations. Every result therefore holds under perfect foresight and under uncertainty. The
persistence guess `E_t c_{t+1} = p c_t` is not imposed as an assumption: it is *derived* for
AR(1) forcing processes with persistence `p` (`ExpectationSystem.IsAR1`).

## Main results

* `cf_real_rate_control` (p. 2): the rule `i_t = E_t π_{t+1} + r_t` sets the real rate.
* `cf_sdf_loglin` (p. 4): with isoelastic marginal utility `U_c(C) = C^{-1/σ}` the log SDF is
  exactly `q_{t,t+i} = -σ⁻¹ (c_{t+i} - c_t)`; `cf_euler_gross` (p. 4) the Euler equation.
* `cf_euler_sdf_form`, `cf_euler_iff_sdf` (p. 5): the two log-linear Euler equations.
* `cf_budget_telescope`, `cf_ibc_le`, `cf_ibc_eq` (pp. 3–4): the intertemporal budget
  constraint from the flow budget constraint, the no-arbitrage pricing of the portfolio, and the
  limit condition on discounted terminal wealth, under uncertainty.
* `cf_consumption_function` (p. 5): the log-linear Euler equation and the log-linear
  intertemporal budget constraint imply the consumption function
  `c_t = -σβ ∑ βⁱ E_t r_{t+i} + (1-β) ∑ βⁱ E_t y_{t+i}`.
* `cf_consumption_recursive`, `cf_recursive_unique` (p. 5): its recursive form, and the
  consumption function is the unique bounded solution of the recursive form.
* `cf_mpc_transitory` (p. 5): the MPC out of a purely transitory income change is `1 - β`.
* `cf_pe_curve`, `cf_pe_curve_ar1` (p. 5): the planned-expenditure curve
  `c_t = (1-β)/(1-βp) y_t - σβ/(1-βp) r_t`, derived for AR(1) income and rates, which also
  verifies the guess `E_t c_{t+1} = p c_t`.

## Departures

* The book prints `δβ` for the interest-rate coefficient (p. 5, twice); it is `σβ`.
* The derivation of the log-linear intertemporal budget constraint is "in the Appendix", which is
  not available: the constraint `∑ βⁱ E_t c_{t+i} = ∑ βⁱ E_t y_{t+i}` is taken as stated.
* The IBC is stated at date 0 in present-value form `∑ₜ E_0[D_t c_t]`, with `D_t = Q_{0,t}`
  the cumulated discount factor, i.e. the sum of expectations rather than the expectation of
  the sum.
-/

namespace Bilbiie.RANKCross

open Cochrane.KeynesianStickyPrices Filter Topology

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-! ### The real rate, the SDF and the Euler equation -/

/-- Bilbiie, Ch 2, p. 2: a Taylor rule `i_t = E_t π_{t+1} + r_t` that neutralises expected
inflation controls the real rate: `i_t - E_t π_{t+1} = r_t`. -/
theorem cf_real_rate_control {i π r : ℕ → Ω → ℝ} (h : ∀ t, i t = 𝔼.E t (π (t + 1)) + r t) :
    ∀ t, i t - 𝔼.E t (π (t + 1)) = r t := fun t => by rw [h t]; abel

/-- Bilbiie, Ch 2, p. 4: with isoelastic marginal utility `U_c(C) = C^{-1/σ}` the log of the
marginal-utility ratio is exactly `-σ⁻¹ (ln C_{t+i} - ln C_t)`. -/
theorem cf_sdf_loglin {C₀ C₁ : ℝ} (h₀ : 0 < C₀) (h₁ : 0 < C₁) (σ : ℝ) :
    Real.log (C₁ ^ (-σ⁻¹) / C₀ ^ (-σ⁻¹)) = -σ⁻¹ * (Real.log C₁ - Real.log C₀) := by
  rw [Real.log_div (Real.rpow_pos_of_pos h₁ _).ne' (Real.rpow_pos_of_pos h₀ _).ne',
    Real.log_rpow h₁, Real.log_rpow h₀]
  ring

/-- Bilbiie, Ch 2, p. 4: in log deviations `c = ln C - ln C̄` from a steady state `C̄ > 0`,
`q_{t,t+i} = ln (U_c(C_{t+i})/U_c(C_t)) = -σ⁻¹ (c_{t+i} - c_t)`. -/
theorem cf_sdf_loglin_dev {C₀ C₁ Cbar : ℝ} (h₀ : 0 < C₀) (h₁ : 0 < C₁) (σ : ℝ) :
    Real.log (C₁ ^ (-σ⁻¹) / C₀ ^ (-σ⁻¹)) =
      -σ⁻¹ * ((Real.log C₁ - Real.log Cbar) - (Real.log C₀ - Real.log Cbar)) := by
  rw [cf_sdf_loglin h₀ h₁]
  ring

/-- Bilbiie, Ch 2, p. 4: the optimality condition `Q_{t,t+1} = β U_c(C_{t+1})/U_c(C_t)` and the
riskless-bond price `1/R_t = E_t Q_{t,t+1}` give the Euler equation
`1/R_t = β E_t [U_c(C_{t+1})/U_c(C_t)]`. -/
theorem cf_euler_gross {β : ℝ} {Q m Rinv : Ω → ℝ} (t : ℕ) (hQ : Q = β • m)
    (hR : Rinv = 𝔼.E t Q) : Rinv = β • 𝔼.E t m := by
  rw [hR, hQ, map_smul]

/-- Bilbiie, Ch 2, p. 5: the log-linear SDF `q_{t,t+1} = -σ⁻¹ (c_{t+1} - c_t)` gives the Euler
equation in the form `c_t = E_t c_{t+1} + σ E_t q_{t,t+1}`, for adapted consumption. -/
theorem cf_euler_sdf_form {σ : ℝ} (hσ : σ ≠ 0) {c q : ℕ → Ω → ℝ} (hc : 𝔼.Adapted c)
    (hq : ∀ t, q t = (-σ⁻¹) • (c (t + 1) - c t)) (t : ℕ) :
    c t = 𝔼.E t (c (t + 1)) + σ • 𝔼.E t (q t) := by
  rw [hq t, map_smul, map_sub, hc t, smul_smul]
  have : σ * -σ⁻¹ = -1 := by field_simp
  rw [this]
  module

/-- Bilbiie, Ch 2, p. 5: the two log-linear Euler equations `c_t = E_t c_{t+1} - σ r_t` and
`c_t = E_t c_{t+1} + σ E_t q_{t,t+1}` agree exactly when `E_t q_{t,t+1} = -r_t`, the log-linear
form of `1/R_t = E_t Q_{t,t+1}`. -/
theorem cf_euler_iff_sdf {σ : ℝ} (hσ : σ ≠ 0) {c q r : ℕ → Ω → ℝ} (hc : 𝔼.Adapted c)
    (hq : ∀ t, q t = (-σ⁻¹) • (c (t + 1) - c t)) (t : ℕ) :
    c t = 𝔼.E t (c (t + 1)) - σ • r t ↔ 𝔼.E t (q t) = -r t := by
  have h := cf_euler_sdf_form 𝔼 hσ hc hq t
  constructor
  · intro he
    have hs : σ • 𝔼.E t (q t) = σ • (-r t) := by
      rw [smul_neg]
      have := h.symm.trans he
      exact add_left_cancel (this.trans (sub_eq_add_neg _ _))
    exact smul_right_injective _ hσ hs
  · intro he
    rw [he, smul_neg, ← sub_eq_add_neg] at h
    exact h

/-! ### The intertemporal budget constraint -/

/-- Bilbiie, Ch 2, pp. 3–4: the flow budget constraint priced by the stochastic discount factor.
With `D_t = Q_{0,t}` the cumulated discount factor, `b_t` beginning-of-period real wealth, the
portfolio priced by no-arbitrage satisfies `E_t[D_{t+1} b_{t+1}] = D_t (b_t + y_t - c_t)`;
telescoping gives `E_0[D_N b_N] = D_0 b_0 + ∑_{t<N} E_0[D_t (y_t - c_t)]`. -/
theorem cf_budget_telescope {D b y c : ℕ → Ω → ℝ}
    (hflow : ∀ t, 𝔼.E t (D (t + 1) * b (t + 1)) = D t * (b t + y t - c t))
    (h0 : 𝔼.E 0 (D 0 * b 0) = D 0 * b 0) (N : ℕ) :
    𝔼.E 0 (D N * b N) = D 0 * b 0 + ∑ t ∈ Finset.range N, 𝔼.E 0 (D t * (y t - c t)) := by
  induction N with
  | zero => simpa using h0
  | succ N ih =>
    rw [Finset.sum_range_succ, ← 𝔼.tower (Nat.zero_le N), hflow N,
      show D N * (b N + y N - c N) = D N * b N + D N * (y N - c N) by ring, map_add, ih]
    abel

/-- Bilbiie, Ch 2, pp. 3–4: the intertemporal budget constraint (IBC) with the weak flow budget
constraint `E_t[D_{t+1} b_{t+1}] ≤ D_t (b_t + y_t - c_t)`: if discounted terminal wealth has a
nonnegative limit, then `∑ E_0[D_t c_t] ≤ D_0 b_0 + ∑ E_0[D_t y_t]`. -/
theorem cf_ibc_le {D b y c : ℕ → Ω → ℝ}
    (hflow : ∀ t, 𝔼.E t (D (t + 1) * b (t + 1)) ≤ D t * (b t + y t - c t))
    (h0 : 𝔼.E 0 (D 0 * b 0) = D 0 * b 0) (ω : Ω)
    (hc : Summable fun t => 𝔼.E 0 (D t * c t) ω) (hy : Summable fun t => 𝔼.E 0 (D t * y t) ω)
    {L : ℝ} (hL : 0 ≤ L) (hlim : Tendsto (fun N => 𝔼.E 0 (D N * b N) ω) atTop (𝓝 L)) :
    ∑' t, 𝔼.E 0 (D t * c t) ω ≤ D 0 ω * b 0 ω + ∑' t, 𝔼.E 0 (D t * y t) ω := by
  have hpart : ∀ N, 𝔼.E 0 (D N * b N) ω ≤ D 0 ω * b 0 ω +
      ∑ t ∈ Finset.range N, (𝔼.E 0 (D t * y t) ω - 𝔼.E 0 (D t * c t) ω) := by
    intro N
    induction N with
    | zero => simp [h0]
    | succ N ih =>
      have h1 := 𝔼.mono 0 (hflow N) ω
      rw [𝔼.tower (Nat.zero_le N)] at h1
      have h2 : 𝔼.E 0 (D N * (b N + y N - c N)) ω =
          𝔼.E 0 (D N * b N) ω + 𝔼.E 0 (D N * y N) ω - 𝔼.E 0 (D N * c N) ω := by
        rw [show D N * (b N + y N - c N) = D N * b N + D N * y N - D N * c N by ring,
          map_sub, map_add]
        rfl
      rw [Finset.sum_range_succ]
      linarith
  have hT : Tendsto (fun N => D 0 ω * b 0 ω +
      ∑ t ∈ Finset.range N, (𝔼.E 0 (D t * y t) ω - 𝔼.E 0 (D t * c t) ω)) atTop
      (𝓝 (D 0 ω * b 0 ω + (∑' t, 𝔼.E 0 (D t * y t) ω - ∑' t, 𝔼.E 0 (D t * c t) ω))) :=
    tendsto_const_nhds.add ((hy.hasSum.sub hc.hasSum).tendsto_sum_nat)
  have := le_of_tendsto_of_tendsto' hlim hT hpart
  linarith

/-- Bilbiie, Ch 2, pp. 3–4: with the flow budget constraint holding with equality and the
transversality condition `E_0[D_N b_N] → 0`, the IBC holds with equality:
`∑ E_0[D_t c_t] = D_0 b_0 + ∑ E_0[D_t y_t]` (the book's display is the case `b_0 = 0`). -/
theorem cf_ibc_eq {D b y c : ℕ → Ω → ℝ}
    (hflow : ∀ t, 𝔼.E t (D (t + 1) * b (t + 1)) = D t * (b t + y t - c t))
    (h0 : 𝔼.E 0 (D 0 * b 0) = D 0 * b 0) (ω : Ω)
    (hc : Summable fun t => 𝔼.E 0 (D t * c t) ω) (hy : Summable fun t => 𝔼.E 0 (D t * y t) ω)
    (hlim : Tendsto (fun N => 𝔼.E 0 (D N * b N) ω) atTop (𝓝 0)) :
    ∑' t, 𝔼.E 0 (D t * c t) ω = D 0 ω * b 0 ω + ∑' t, 𝔼.E 0 (D t * y t) ω := by
  have hpart : ∀ N, 𝔼.E 0 (D N * b N) ω = D 0 ω * b 0 ω +
      ∑ t ∈ Finset.range N, (𝔼.E 0 (D t * y t) ω - 𝔼.E 0 (D t * c t) ω) := by
    intro N
    rw [cf_budget_telescope 𝔼 hflow h0 N, Pi.add_apply, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_sub, map_sub]
    rfl
  have hT : Tendsto (fun N => D 0 ω * b 0 ω +
      ∑ t ∈ Finset.range N, (𝔼.E 0 (D t * y t) ω - 𝔼.E 0 (D t * c t) ω)) atTop
      (𝓝 (D 0 ω * b 0 ω + (∑' t, 𝔼.E 0 (D t * y t) ω - ∑' t, 𝔼.E 0 (D t * c t) ω))) :=
    tendsto_const_nhds.add ((hy.hasSum.sub hc.hasSum).tendsto_sum_nat)
  have hT' : Tendsto (fun N => 𝔼.E 0 (D N * b N) ω) atTop
      (𝓝 (D 0 ω * b 0 ω + (∑' t, 𝔼.E 0 (D t * y t) ω - ∑' t, 𝔼.E 0 (D t * c t) ω))) := by
    simpa only [← hpart] using hT
  have := tendsto_nhds_unique hlim hT'
  linarith

/-! ### The consumption function -/

/-- Bilbiie, Ch 2, p. 5: the RANK consumption function
`c_t = (1-β) ∑ βⁱ E_t y_{t+i} - σβ ∑ βⁱ E_t r_{t+i}`. -/
noncomputable def cf_cons (β σ : ℝ) (y r : ℕ → Ω → ℝ) (t : ℕ) : Ω → ℝ :=
  (1 - β) • 𝔼.forwardSeries β y t - (σ * β) • 𝔼.forwardSeries β r t

/-- Bilbiie, Ch 2, p. 5: consumption obeying the Euler equation `c_t = E_t c_{t+1} - σ r_t` is
adapted when the real rate is. -/
theorem cf_adapted_of_euler {σ : ℝ} {c r : ℕ → Ω → ℝ} (hr : 𝔼.Adapted r)
    (heuler : ∀ t, c t = 𝔼.E t (c (t + 1)) - σ • r t) : 𝔼.Adapted c := by
  intro t
  conv_lhs => rw [heuler t]
  rw [map_sub, 𝔼.E_E_self, map_smul, hr t, ← heuler t]

/-- Bilbiie, Ch 2, p. 5 (consumption function; derivation "in the Appendix", not available):
substituting the log-linear Euler equation `c_t = E_t c_{t+1} - σ r_t` into the log-linear
intertemporal budget constraint `∑ βⁱ E_t c_{t+i} = ∑ βⁱ E_t y_{t+i}` gives
`c_t = -σβ ∑ βⁱ E_t r_{t+i} + (1-β) ∑ βⁱ E_t y_{t+i}` (bounded processes, `0 ≤ β < 1`). -/
theorem cf_consumption_function {β σ M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {c y r : ℕ → Ω → ℝ}
    (hcb : ∀ t ω, |c t ω| ≤ M) (hrb : ∀ t ω, |r t ω| ≤ M) (hr : 𝔼.Adapted r)
    (heuler : ∀ t, c t = 𝔼.E t (c (t + 1)) - σ • r t)
    (hibc : ∀ t, 𝔼.forwardSeries β c t = 𝔼.forwardSeries β y t) (t : ℕ) :
    c t = cf_cons 𝔼 β σ y r t := by
  have hca := cf_adapted_of_euler 𝔼 hr heuler
  set R := 𝔼.forwardSeries β r with hR
  have hRsol := 𝔼.forwardSeries_solves hβ0 hβ1 hrb hr
  have h1 : (1 - β) ≠ 0 := by linarith
  set W : ℕ → Ω → ℝ := fun s => (1 - β)⁻¹ • (c s + (σ * β) • R s) with hW
  have hWsol : ∀ s, W s = β • 𝔼.E s (W (s + 1)) + c s := by
    intro s
    funext ω
    have he := congrFun (heuler s) ω
    have hRs := congrFun (hRsol s) ω
    simp only [hW, map_smul, map_add, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul] at he hRs ⊢
    field_simp
    rw [← hR] at hRs
    linear_combination β * he + σ * β * hRs
  have hSsol := 𝔼.forwardSeries_solves hβ0 hβ1 hcb hca
  obtain ⟨K, hK⟩ := 𝔼.forwardSeries_bounded hβ0 hβ1 hrb
  have hWb : BoundedProc W := by
    refine ⟨|(1 - β)⁻¹| * (M + |σ * β| * K), fun s ω => ?_⟩
    have hRK : |R s ω| ≤ K := hK s ω
    have hcs := hcb s ω
    have e : W s ω = (1 - β)⁻¹ * (c s ω + σ * β * R s ω) := rfl
    rw [e, abs_mul]
    gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (σ * β)]
    gcongr
  have hWS := 𝔼.forward_unique (by rwa [abs_of_nonneg hβ0]) hWsol hSsol hWb
    (𝔼.forwardSeries_bounded hβ0 hβ1 hcb)
  have key := congrFun hWS t
  rw [hibc t] at key
  funext ω
  have k := congrFun key ω
  simp only [hW, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at k
  simp only [cf_cons, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp at k
  rw [← hR]
  linarith

/-- Bilbiie, Ch 2, p. 5: the recursive form of the consumption function,
`c_t = (1-β) y_t - σβ r_t + β E_t c_{t+1}`, for bounded adapted income and rates. -/
theorem cf_consumption_recursive {β σ M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {y r : ℕ → Ω → ℝ}
    (hyb : ∀ t ω, |y t ω| ≤ M) (hrb : ∀ t ω, |r t ω| ≤ M) (hy : 𝔼.Adapted y)
    (hr : 𝔼.Adapted r) (t : ℕ) :
    cf_cons 𝔼 β σ y r t =
      (1 - β) • y t - (σ * β) • r t + β • 𝔼.E t (cf_cons 𝔼 β σ y r (t + 1)) := by
  have hY := 𝔼.forwardSeries_solves hβ0 hβ1 hyb hy t
  have hR := 𝔼.forwardSeries_solves hβ0 hβ1 hrb hr t
  simp only [cf_cons, map_sub, map_smul]
  rw [hY, hR]
  module

/-- Bilbiie, Ch 2, p. 5: the consumption function is bounded. -/
theorem cf_cons_bounded {β σ M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {y r : ℕ → Ω → ℝ}
    (hyb : ∀ t ω, |y t ω| ≤ M) (hrb : ∀ t ω, |r t ω| ≤ M) :
    BoundedProc (cf_cons 𝔼 β σ y r) := by
  obtain ⟨K₁, hK₁⟩ := 𝔼.forwardSeries_bounded hβ0 hβ1 hyb
  obtain ⟨K₂, hK₂⟩ := 𝔼.forwardSeries_bounded hβ0 hβ1 hrb
  refine ⟨|1 - β| * K₁ + |σ * β| * K₂, fun t ω => ?_⟩
  simp only [cf_cons, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr
  · exact hK₁ t ω
  · exact hK₂ t ω

/-- Bilbiie, Ch 2, p. 5: the recursive form determines consumption: every bounded process
satisfying `c_t = (1-β) y_t - σβ r_t + β E_t c_{t+1}` is the consumption function. -/
theorem cf_recursive_unique {β σ M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {c y r : ℕ → Ω → ℝ}
    (hyb : ∀ t ω, |y t ω| ≤ M) (hrb : ∀ t ω, |r t ω| ≤ M) (hy : 𝔼.Adapted y)
    (hr : 𝔼.Adapted r) (hc : ∀ t, c t = (1 - β) • y t - (σ * β) • r t + β • 𝔼.E t (c (t + 1)))
    (hcb : BoundedProc c) : c = cf_cons 𝔼 β σ y r := by
  have ha : |β| < 1 := by rwa [abs_of_nonneg hβ0]
  refine 𝔼.forward_unique ha (u := fun t => (1 - β) • y t - (σ * β) • r t) (fun t => ?_)
    (fun t => ?_) hcb (cf_cons_bounded 𝔼 hβ0 hβ1 hyb hrb)
  · rw [hc t]; abel
  · rw [cf_consumption_recursive 𝔼 hβ0 hβ1 hyb hrb hy hr t]; abel

/-- Bilbiie, Ch 2, p. 5: the marginal propensity to consume out of a purely transitory income
change is `1 - β`: raising income by `Δ` at date `s` only raises `c_s` by `(1-β) Δ`. -/
theorem cf_mpc_transitory {β σ M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {y r : ℕ → Ω → ℝ}
    (hyb : ∀ t ω, |y t ω| ≤ M) (s : ℕ) (Δ : ℝ) :
    cf_cons 𝔼 β σ (fun t => y t + fun _ => if t = s then Δ else 0) r s -
      cf_cons 𝔼 β σ y r s = fun _ => (1 - β) * Δ := by
  funext ω
  have hs1 := 𝔼.forwardSeries_summable hβ0 hβ1 hyb s ω
  have hs2 : Summable fun k : ℕ => β ^ k * (if k = 0 then Δ else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun k hk => by
      simp only [Finset.mem_singleton] at hk; simp [hk])
  have hterm : ∀ k : ℕ, β ^ k * 𝔼.E s ((fun t => y t + fun _ => if t = s then Δ else 0) (s + k)) ω
      = β ^ k * 𝔼.E s (y (s + k)) ω + β ^ k * (if k = 0 then Δ else 0) := by
    intro k
    simp only [map_add, 𝔼.const, Pi.add_apply, show (s + k = s) ↔ k = 0 by omega]
    ring
  have hsum : ∑' k : ℕ, β ^ k * (if k = 0 then Δ else 0) = Δ := by
    rw [tsum_eq_single 0 (fun k hk => by simp [hk])]
    simp
  simp only [cf_cons, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ExpectationSystem.forwardSeries]
  rw [tsum_congr hterm, hs1.tsum_add hs2, hsum]
  ring

/-! ### The planned-expenditure curve -/

/-- Bilbiie, Ch 2, p. 5: substituting the guess `E_t c_{t+1} = p c_t` into the recursive
consumption function gives the PE curve `c_t = (1-β)/(1-βp) y_t - σβ/(1-βp) r_t`. -/
theorem cf_pe_curve {β σ p c c' y r : ℝ} (hβp : 1 - β * p ≠ 0)
    (hrec : c = (1 - β) * y - σ * β * r + β * c') (hguess : c' = p * c) :
    c = (1 - β) / (1 - β * p) * y - σ * β / (1 - β * p) * r := by
  rw [hguess] at hrec
  field_simp
  linear_combination hrec

/-- Bilbiie, Ch 2, p. 5: with income and the real rate AR(1) with persistence `p ≤ 1` (bounded),
the consumption function is the PE curve `c_t = (1-β)/(1-βp) y_t - σβ/(1-βp) r_t`, and it
satisfies the persistence guess `E_t c_{t+1} = p c_t`. -/
theorem cf_pe_curve_ar1 {β σ p M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hp : p ≤ 1)
    {y r : ℕ → Ω → ℝ} (hyb : ∀ t ω, |y t ω| ≤ M) (hrb : ∀ t ω, |r t ω| ≤ M)
    (hy : 𝔼.IsAR1 p y) (hr : 𝔼.IsAR1 p r) :
    (∀ t, cf_cons 𝔼 β σ y r t =
      ((1 - β) / (1 - β * p)) • y t - (σ * β / (1 - β * p)) • r t) ∧
    ∀ t, 𝔼.E t (cf_cons 𝔼 β σ y r (t + 1)) = p • cf_cons 𝔼 β σ y r t := by
  have hβp : 0 < 1 - β * p := by nlinarith
  set z : ℕ → Ω → ℝ := fun t => ((1 - β) / (1 - β * p)) • y t - (σ * β / (1 - β * p)) • r t
    with hz
  have hzE : ∀ t, 𝔼.E t (z (t + 1)) = p • z t := by
    intro t
    simp only [hz, map_sub, map_smul, hy.2 t, hr.2 t]
    module
  have hzrec : ∀ t, z t = (1 - β) • y t - (σ * β) • r t + β • 𝔼.E t (z (t + 1)) := by
    intro t
    rw [hzE t]
    funext ω
    simp only [hz, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hzb : BoundedProc z := by
    refine ⟨|(1 - β) / (1 - β * p)| * M + |σ * β / (1 - β * p)| * M, fun t ω => ?_⟩
    simp only [hz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
    · exact hyb t ω
    · exact hrb t ω
  have heq := cf_recursive_unique 𝔼 hβ0 hβ1 hyb hrb hy.1 hr.1 hzrec hzb
  refine ⟨fun t => by rw [← heq], fun t => by rw [← heq]; exact hzE t⟩

end Bilbiie.RANKCross

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The New Keynesian cross and fiscal multipliers

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 2, pp. 6–10: the planned-expenditure (PE)
curve `c_t = ω y_t - Ω_D r_t` with persistence `p`, the equilibrium-resource condition
`c_t = y_t`, the slope `ω = (1-β)/(1-βp)`, the shift `Ω_D = σβ/(1-βp)`, the total multiplier
`Ω = Ω_D/(1-ω)` and the indirect effect `Ω_I = Ω - Ω_D`; the i.i.d. case ("all shift, no
slope"), and the unit fiscal multiplier under a fixed real rate.

## Main results

* `kc_pe_slope`, `kc_pe_shift`, `kc_equilibrium` (pp. 6–7): `ω` is the slope, `Ω_D` the shift,
  and the equilibrium consumption response to `-r` is `Ω`.
* `kc_one_sub_omega`, `kc_Omega_eq` (p. 7): `1 - ω = β(1-p)/(1-βp)` and `Ω = σ/(1-p)`.
* `kc_hasSum_rounds`, `kc_hasSum_indirect` (pp. 6–7): the rounds `ωⁿ Ω_D` sum to `Ω`, those
  after the first to `Ω_I`.
* `kc_OmegaI_eq`, `kc_omega_eq_share` (p. 7): `Ω_I = ω Ω`, so `ω = Ω_I/Ω`, the indirect
  effect's share in the total effect; `kc_printed_share_false`, `kc_printed_share_counterexample`
  show the printed `ω ≡ Ω_I/Ω_D` fails (`Ω_I/Ω_D = ω/(1-ω)`, `kc_OmegaI_div_OmegaD`).
* `kc_omega_mem` (p. 6): `0 < ω < 1`.
* `kc_iid`, `kc_iid_tendsto` (pp. 7–9): for `p = 0`, `ω = 1-β`, `Ω_D = σβ = βΩ`, `Ω = σ`, and
  `ω → 0` as `β → 1`.
* `kc_fiscal_equilibrium_iff`, `kc_fiscal_multiplier`, `kc_fiscal_multiplier_one`
  (pp. 9–10): with balanced-budget spending the equilibrium consumption set does not depend on
  `g`, and `M = dy/dg = 1`.
* `kc_fiscal_multiplier_sticky` (p. 10): with a static Phillips curve and a Taylor rule
  `i_t = φ π_t`, `M = (1-p)/(1-p+σκ(φ-p)) < 1` (the book states this without a model; the
  specification is ours).

## Departures

* p. 7 prints `ω ≡ Ω_I/Ω_D`; the text's words ("the indirect effect's share in the total
  equilibrium effect") and the algebra give `ω = Ω_I/Ω`.
-/

namespace Bilbiie.RANKCross

open Cochrane.KeynesianStickyPrices Filter Topology

/-- Bilbiie, Ch 2, p. 6: the slope of the PE curve (the MPC), `ω = (1-β)/(1-βp)`. -/
noncomputable def kc_omega (β p : ℝ) : ℝ := (1 - β) / (1 - β * p)

/-- Bilbiie, Ch 2, p. 6: the shift of the PE curve (the direct effect), `Ω_D = σβ/(1-βp)`. -/
noncomputable def kc_OmegaD (σ β p : ℝ) : ℝ := σ * β / (1 - β * p)

/-- Bilbiie, Ch 2, p. 7: the total multiplier `Ω = Ω_D/(1-ω)`. -/
noncomputable def kc_Omega (σ β p : ℝ) : ℝ := kc_OmegaD σ β p / (1 - kc_omega β p)

/-- Bilbiie, Ch 2, p. 7: the indirect effect `Ω_I = Ω - Ω_D`. -/
noncomputable def kc_OmegaI (σ β p : ℝ) : ℝ := kc_Omega σ β p - kc_OmegaD σ β p

/-- Bilbiie, Ch 2, p. 5: the PE curve `c = ω y - Ω_D r`. -/
noncomputable def kc_pe (σ β p y r : ℝ) : ℝ := kc_omega β p * y - kc_OmegaD σ β p * r

/-- Bilbiie, Ch 2, p. 5: the PE curve `c = (1-β)/(1-βp) y - σβ/(1-βp) r` is `ω y - Ω_D r`. -/
theorem kc_pe_eq (σ β p y r : ℝ) :
    kc_pe σ β p y r = (1 - β) / (1 - β * p) * y - σ * β / (1 - β * p) * r := rfl

/-- Bilbiie, Ch 2, p. 6: `ω` is the slope of the PE curve: raising income by `h` raises planned
consumption by `ω h`. -/
theorem kc_pe_slope (σ β p y r h : ℝ) :
    kc_pe σ β p (y + h) r - kc_pe σ β p y r = kc_omega β p * h := by
  unfold kc_pe; ring

/-- Bilbiie, Ch 2, p. 6: `Ω_D = dc_t/d(-r_t)` at given income is the shift of the PE curve:
cutting the rate by `h` at `y = ȳ` raises planned consumption by `Ω_D h`. -/
theorem kc_pe_shift (σ β p ybar r h : ℝ) :
    kc_pe σ β p ybar (r - h) - kc_pe σ β p ybar r = kc_OmegaD σ β p * h := by
  unfold kc_pe; ring

/-- Bilbiie, Ch 2, p. 7: `1 - ω = β(1-p)/(1-βp)`. -/
theorem kc_one_sub_omega {β p : ℝ} (hβp : 1 - β * p ≠ 0) :
    1 - kc_omega β p = β * (1 - p) / (1 - β * p) := by
  unfold kc_omega; field_simp; ring

/-- Bilbiie, Ch 2, p. 7: the total multiplier is `Ω = σ/(1-p)` (for `β ≠ 0`, `p ≠ 1`). -/
theorem kc_Omega_eq {σ β p : ℝ} (hβ : β ≠ 0) (hp : p ≠ 1) (hβp : 1 - β * p ≠ 0) :
    kc_Omega σ β p = σ / (1 - p) := by
  have hp' : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  rw [kc_Omega, kc_one_sub_omega hβp, kc_OmegaD]
  field_simp

/-- Bilbiie, Ch 2, p. 7: in the NK cross the equilibrium-resource condition `c = y` and the PE
curve give `c = Ω (-r)`: `Ω` is the total equilibrium effect of a rate cut. -/
theorem kc_equilibrium {σ β p c y r : ℝ} (hω : kc_omega β p ≠ 1) (hpe : c = kc_pe σ β p y r)
    (herc : c = y) : c = kc_Omega σ β p * (-r) := by
  have h1 : 1 - kc_omega β p ≠ 0 := sub_ne_zero.mpr (Ne.symm hω)
  rw [kc_pe, ← herc] at hpe
  rw [kc_Omega]
  field_simp
  linear_combination hpe

/-- Bilbiie, Ch 2, p. 6: for `0 < β < 1` and `p < 1`, the MPC satisfies `0 < ω < 1`. -/
theorem kc_omega_mem {β p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hp : p < 1) :
    0 < kc_omega β p ∧ kc_omega β p < 1 := by
  have hβp : 0 < 1 - β * p := by nlinarith
  unfold kc_omega
  refine ⟨div_pos (by linarith) hβp, (div_lt_one hβp).mpr (by nlinarith)⟩

/-- Bilbiie, Ch 2, pp. 6–7: the Keynesian multiplier as a geometric series: the successive
rounds of spending `Ω_D, ω Ω_D, ω² Ω_D, …` sum to `Ω = Ω_D/(1-ω)`. -/
theorem kc_hasSum_rounds {σ β p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hp : p < 1) :
    HasSum (fun n : ℕ => kc_omega β p ^ n * kc_OmegaD σ β p) (kc_Omega σ β p) := by
  obtain ⟨h0, h1⟩ := kc_omega_mem hβ0 hβ1 hp
  have := (hasSum_geometric_of_lt_one h0.le h1).mul_right (kc_OmegaD σ β p)
  rw [kc_Omega, div_eq_inv_mul]
  exact this

/-- Bilbiie, Ch 2, p. 7: `Ω_I = ω Ω`. -/
theorem kc_OmegaI_eq {σ β p : ℝ} (hω : kc_omega β p ≠ 1) :
    kc_OmegaI σ β p = kc_omega β p * kc_Omega σ β p := by
  have h1 : 1 - kc_omega β p ≠ 0 := sub_ne_zero.mpr (Ne.symm hω)
  unfold kc_OmegaI kc_Omega
  field_simp
  ring

/-- Bilbiie, Ch 2, pp. 6–7: the indirect effect is the sum of the rounds after the first,
`∑_{n ≥ 1} ωⁿ Ω_D = Ω_I`. -/
theorem kc_hasSum_indirect {σ β p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hp : p < 1) :
    HasSum (fun n : ℕ => kc_omega β p ^ (n + 1) * kc_OmegaD σ β p) (kc_OmegaI σ β p) := by
  have h1 := (kc_omega_mem hβ0 hβ1 hp).2.ne
  have := (kc_hasSum_rounds (σ := σ) hβ0 hβ1 hp).mul_left (kc_omega β p)
  rw [← kc_OmegaI_eq h1] at this
  convert this using 1
  funext n
  ring

/-- Bilbiie, Ch 2, p. 7 (corrected): `ω = Ω_I/Ω`, the indirect effect's share in the total
equilibrium effect (for `Ω ≠ 0`). -/
theorem kc_omega_eq_share {σ β p : ℝ} (hω : kc_omega β p ≠ 1) (hΩ : kc_Omega σ β p ≠ 0) :
    kc_omega β p = kc_OmegaI σ β p / kc_Omega σ β p := by
  rw [kc_OmegaI_eq hω]
  field_simp

/-- Bilbiie, Ch 2, p. 7: the printed ratio is `Ω_I/Ω_D = ω/(1-ω)`. -/
theorem kc_OmegaI_div_OmegaD {σ β p : ℝ} (hω : kc_omega β p ≠ 1) (hD : kc_OmegaD σ β p ≠ 0) :
    kc_OmegaI σ β p / kc_OmegaD σ β p = kc_omega β p / (1 - kc_omega β p) := by
  have h1 : 1 - kc_omega β p ≠ 0 := sub_ne_zero.mpr (Ne.symm hω)
  unfold kc_OmegaI kc_Omega
  field_simp
  ring

/-- Bilbiie, Ch 2, p. 7 (printed error): `ω ≡ Ω_I/Ω_D` is false for every `0 < β < 1`, `p < 1`,
`σ ≠ 0`. -/
theorem kc_printed_share_false {σ β p : ℝ} (hσ : σ ≠ 0) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hp : p < 1) : kc_omega β p ≠ kc_OmegaI σ β p / kc_OmegaD σ β p := by
  obtain ⟨h0, h1⟩ := kc_omega_mem hβ0 hβ1 hp
  have hβp : 0 < 1 - β * p := by nlinarith
  have hD : kc_OmegaD σ β p ≠ 0 := by
    unfold kc_OmegaD; exact div_ne_zero (mul_ne_zero hσ hβ0.ne') hβp.ne'
  rw [kc_OmegaI_div_OmegaD h1.ne hD]
  intro h
  have h2 : 0 < 1 - kc_omega β p := by linarith
  rw [eq_div_iff h2.ne'] at h
  nlinarith

/-- Bilbiie, Ch 2, p. 7 (printed error, a concrete instance): at `β = 1/2`, `p = 0`, `σ = 1`,
`ω = 1/2` but `Ω_I/Ω_D = 1`. -/
theorem kc_printed_share_counterexample :
    kc_omega (1 / 2) 0 = 1 / 2 ∧ kc_OmegaI 1 (1 / 2) 0 / kc_OmegaD 1 (1 / 2) 0 = 1 := by
  unfold kc_OmegaI kc_Omega kc_OmegaD kc_omega
  norm_num

/-- Bilbiie, Ch 2, pp. 7–9 (the i.i.d. case `p = 0`): `ω = 1-β`, `Ω_D = σβ`, `Ω = σ`,
`Ω_I = (1-β)σ`, and `Ω_D = β Ω`: "all shift, no slope". -/
theorem kc_iid {σ β : ℝ} (hβ : β ≠ 0) :
    kc_omega β 0 = 1 - β ∧ kc_OmegaD σ β 0 = σ * β ∧ kc_Omega σ β 0 = σ ∧
      kc_OmegaI σ β 0 = (1 - β) * σ ∧ kc_OmegaD σ β 0 = β * kc_Omega σ β 0 := by
  have hΩ : kc_Omega σ β 0 = σ := by
    rw [kc_Omega_eq hβ (by norm_num) (by norm_num)]; ring
  have hD : kc_OmegaD σ β 0 = σ * β := by unfold kc_OmegaD; simp
  refine ⟨by unfold kc_omega; simp, hD, hΩ, ?_, by rw [hD, hΩ]; ring⟩
  rw [kc_OmegaI, hΩ, hD]; ring

/-- Bilbiie, Ch 2, p. 7: in the i.i.d. case the aggregate MPC `ω = 1-β` is close to zero for
`β` close to one: `ω → 0` as `β → 1`. -/
theorem kc_iid_tendsto : Tendsto (fun β => kc_omega β 0) (𝓝 1) (𝓝 0) := by
  have h : (fun β => kc_omega β 0) = fun β => 1 - β := by
    funext β; unfold kc_omega; simp
  rw [h]
  have : Tendsto (fun β : ℝ => 1 - β) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
  simpa using this

/-! ### Fiscal multipliers -/

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 2, pp. 9–10: with spending financed by taxes `t_t = g_t`, the PE curve on
disposable income `c_t = (1-β)(y_t - t_t) - σβ r_t + β E_t c_{t+1}` and goods-market clearing
`y_t = c_t + g_t` hold if and only if `c_t = E_t c_{t+1} - σ r_t`, which does not involve `g`:
the PE curve does not move with government spending. -/
theorem kc_fiscal_equilibrium_iff {β σ : ℝ} (hβ : β ≠ 0) {c g r : ℕ → Ω → ℝ} :
    (∀ t, c t = (1 - β) • ((c t + g t) - g t) - (σ * β) • r t + β • 𝔼.E t (c (t + 1))) ↔
      ∀ t, c t = 𝔼.E t (c (t + 1)) - σ • r t := by
  refine forall_congr' fun t => ?_
  constructor
  · intro h
    funext ω
    have h' := congrFun h ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h' ⊢
    have : β * (c t ω - ((𝔼.E t) (c (t + 1)) ω - σ * r t ω)) = 0 := by linear_combination h'
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hβ
    · linarith
  · intro h
    funext ω
    have h' := congrFun h ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h' ⊢
    linear_combination β * h'

/-- Bilbiie, Ch 2, p. 10: the fiscal multiplier with fixed prices is one: under the persistence
guess `E_t c_{t+1} = p c_t` (`p ≠ 1`), the PE curve on disposable income and `y = c + g` give
`c = -σ r/(1-p)` whatever `g`, and `y = g - σ r/(1-p)`. -/
theorem kc_fiscal_multiplier {β σ p c y g r : ℝ} (hβ : β ≠ 0) (hp : p ≠ 1)
    (hpe : c = (1 - β) * (y - g) - σ * β * r + β * (p * c)) (hy : y = c + g) :
    c = -(σ / (1 - p)) * r ∧ y = g - σ / (1 - p) * r := by
  have hp' : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have hc : c = -(σ / (1 - p)) * r := by
    rw [hy] at hpe
    have : β * ((1 - p) * c + σ * r) = 0 := by linear_combination hpe
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hβ
    · field_simp; linarith
  exact ⟨hc, by rw [hy, hc]; ring⟩

/-- Bilbiie, Ch 2, p. 10: `M = dy_t/dg_t = 1` with fixed prices (given real rate): output in
the NK cross with persistence `p ≠ 1` is `g ↦ g - σ r/(1-p)`, whose derivative is one. -/
theorem kc_fiscal_multiplier_one {σ p r : ℝ} (g : ℝ) :
    HasDerivAt (fun g => g - σ / (1 - p) * r) 1 g := by
  simpa using (hasDerivAt_id g).sub_const (σ / (1 - p) * r)

/-- Bilbiie, Ch 2, p. 10 (stated in the book without a model; specification ours): with the
static Phillips curve `π = κ y`, the Taylor rule `i = φ π`, persistence `p` (so
`E_t π_{t+1} = p π_t`, `E_t c_{t+1} = p c_t`), the Euler equation `c = E c' - σ(i - E π')` and
`y = c + g`, output is `y = M g` with `M = (1-p)/(1-p+σκ(φ-p))`, and `0 < M < 1` when
`σκ > 0`, `φ > p`, `p < 1`. -/
theorem kc_fiscal_multiplier_sticky {σ κ φ p c y g : ℝ} (hσκ : 0 < σ * κ) (hφ : p < φ)
    (hp : p < 1) (heu : c = p * c - σ * (φ * (κ * y) - p * (κ * y))) (hy : y = c + g) :
    y = (1 - p) / (1 - p + σ * κ * (φ - p)) * g ∧
      0 < (1 - p) / (1 - p + σ * κ * (φ - p)) ∧ (1 - p) / (1 - p + σ * κ * (φ - p)) < 1 := by
  have hpos : 0 < σ * κ * (φ - p) := mul_pos hσκ (by linarith)
  have hden : 0 < 1 - p + σ * κ * (φ - p) := by linarith
  refine ⟨?_, div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩
  field_simp
  rw [hy] at heu ⊢
  linear_combination heu

end Bilbiie.RANKCross

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The forward guidance puzzle

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 2, "The Forward Guidance Puzzle", pp. 10–12.
With the static Phillips curve `π_t = κ c_t` and an exogenous nominal rate (a peg), the Euler-IS
equation becomes `c_t = v₀ E_t c_{t+1} - σ i_t` with `v₀ = 1 + κσ ≥ 1`. Iterating `T` periods,
`c_t = v₀ᵀ E_t c_{t+T} - σ ∑_{j<T} v₀ʲ E_t i_{t+j}`, so a rate cut announced for date `t+T`
raises `c_t` by `σ v₀ᵀ` per unit: more, the further away the cut, whenever `κσ > 0`.
Expectations are the `ExpectationSystem` of the Cochrane `KeynesianStickyPrices` project.

## Main results

* `fg_one_le_v0` (p. 11): `v₀ = 1 + κσ ≥ 1`.
* `fg_euler_is` (p. 11): the static Phillips curve turns the Euler equation into
  `c_t = v₀ E_t c_{t+1} - σ i_t`; `fg_adapted`: its solutions are adapted.
* `fg_iterate` (p. 11): the `T`-step forward iteration.
* `fg_response` (p. 11): the effect of a cut `ε` in `i_{t+T}` on `c_t` is `σ v₀ᵀ ε`.
* `fg_effect_strictMono_iff` (p. 11): that effect is strictly increasing in the horizon `T` iff
  `κσ > 0` (the book: "when `v₀ > 1`"); `fg_effect_const` (p. 12): constant when `κ = 0`.
* `fg_unit_rule_euler`, `fg_unit_rule_response`, `fg_peg_ne_unit_rule` (p. 11, correction):
  under a Taylor rule with a unit coefficient on expected inflation the coefficient on
  `E_t c_{t+1}` is one, not `v₀`, and the response to an announced cut is `σ ε` at every
  horizon; it differs from the peg's `σ v₀ᵀ ε` whenever `κσ > 0` and `T ≥ 1`.
* `fg_peg_scalarEq_iff`, `fg_peg_not_determinate` (p. 11, context): the peg's Euler-IS equation
  is a scalar forward equation with coefficient `v₀ ≥ 1`, so by the Cochrane project's
  `scalar_determinate_iff` it does not have a unique bounded solution for every bounded forcing:
  the iteration needs the terminal expectation `E_t c_{t+T}`.

## Departures

* p. 11 calls the peg "a Taylor rule with a unit coefficient on expected inflation"; such a rule
  fixes the real rate and gives coefficient one on `E_t c_{t+1}` (`fg_unit_rule_euler`).
* p. 11 writes "the elasticity of intertemporal substitution δ"; it is `σ`.
-/

namespace Bilbiie.RANKCross

open Cochrane.KeynesianStickyPrices

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 2, p. 11: the elasticity of consumption to expected future consumption under a
peg, `v₀ = 1 + κσ`. -/
def fg_v0 (κ σ : ℝ) : ℝ := 1 + κ * σ

/-- Bilbiie, Ch 2, p. 11: `v₀ ≥ 1` since `κ, σ ≥ 0`. -/
theorem fg_one_le_v0 {κ σ : ℝ} (hκ : 0 ≤ κ) (hσ : 0 ≤ σ) : 1 ≤ fg_v0 κ σ := by
  unfold fg_v0; nlinarith [mul_nonneg hκ hσ]

/-- Bilbiie, Ch 2, p. 11: substituting the static Phillips curve `π_t = κ c_t` into the
Euler-IS equation `c_t = E_t c_{t+1} - σ(i_t - E_t π_{t+1})` gives
`c_t = v₀ E_t c_{t+1} - σ i_t`. -/
theorem fg_euler_is {κ σ : ℝ} {c π i : ℕ → Ω → ℝ} (hpc : ∀ t, π t = κ • c t)
    (heu : ∀ t, c t = 𝔼.E t (c (t + 1)) - σ • (i t - 𝔼.E t (π (t + 1)))) (t : ℕ) :
    c t = fg_v0 κ σ • 𝔼.E t (c (t + 1)) - σ • i t := by
  rw [heu t, hpc (t + 1), map_smul, fg_v0]
  module

/-- Bilbiie, Ch 2, p. 11: solutions of `c_t = v₀ E_t c_{t+1} - σ i_t` with an adapted rate are
adapted. -/
theorem fg_adapted {v σ : ℝ} {c i : ℕ → Ω → ℝ} (hi : 𝔼.Adapted i)
    (hc : ∀ t, c t = v • 𝔼.E t (c (t + 1)) - σ • i t) : 𝔼.Adapted c := by
  intro t
  conv_lhs => rw [hc t]
  rw [map_sub, map_smul, 𝔼.E_E_self, map_smul, hi t, ← hc t]

/-- Bilbiie, Ch 2, p. 11: iterating the Euler-IS equation forward `T` periods,
`c_t = v₀ᵀ E_t c_{t+T} - σ ∑_{j<T} v₀ʲ E_t i_{t+j}`. -/
theorem fg_iterate {v σ : ℝ} {c i : ℕ → Ω → ℝ} (hi : 𝔼.Adapted i)
    (hc : ∀ t, c t = v • 𝔼.E t (c (t + 1)) - σ • i t) (t T : ℕ) :
    c t = v ^ T • 𝔼.E t (c (t + T)) -
      σ • ∑ j ∈ Finset.range T, v ^ j • 𝔼.E t (i (t + j)) := by
  induction T with
  | zero =>
    rw [pow_zero, one_smul, add_zero, fg_adapted 𝔼 hi hc t]
    simp
  | succ T ih =>
    have h1 : 𝔼.E t (c (t + T)) =
        v • 𝔼.E t (c (t + T + 1)) - σ • 𝔼.E t (i (t + T)) := by
      conv_lhs => rw [hc (t + T)]
      rw [map_sub, map_smul, map_smul, 𝔼.tower (Nat.le_add_right t T)]
    rw [ih, h1, Finset.sum_range_succ, show t + (T + 1) = t + T + 1 by omega, pow_succ]
    module

/-- Bilbiie, Ch 2, p. 11: the effect of forward guidance. If two rate paths differ only by a cut
of `ε` at date `t+T` (within the horizon `N > T`) and the expected consumption at `t+N` is the
same, then the cut raises `c_t` by `σ v₀ᵀ ε`. -/
theorem fg_response {v σ ε : ℝ} {c c' i i' : ℕ → Ω → ℝ} (hi : 𝔼.Adapted i)
    (hi' : 𝔼.Adapted i') (hc : ∀ t, c t = v • 𝔼.E t (c (t + 1)) - σ • i t)
    (hc' : ∀ t, c' t = v • 𝔼.E t (c' (t + 1)) - σ • i' t) {t T N : ℕ} (hTN : T < N)
    (hcut : ∀ j < N, i' (t + j) = i (t + j) - fun _ => if j = T then ε else 0)
    (hterm : 𝔼.E t (c' (t + N)) = 𝔼.E t (c (t + N))) :
    c' t - c t = fun _ => σ * v ^ T * ε := by
  rw [fg_iterate 𝔼 hi' hc' t N, fg_iterate 𝔼 hi hc t N, hterm]
  have hsum : ∑ j ∈ Finset.range N, v ^ j • 𝔼.E t (i' (t + j)) =
      ∑ j ∈ Finset.range N, v ^ j • 𝔼.E t (i (t + j)) -
        ∑ j ∈ Finset.range N, v ^ j • (fun _ : Ω => if j = T then ε else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hcut j (Finset.mem_range.mp hj), map_sub, 𝔼.const, smul_sub]
  have hone : ∑ j ∈ Finset.range N, v ^ j • (fun _ : Ω => if j = T then ε else 0) =
      fun _ => v ^ T * ε := by
    rw [Finset.sum_eq_single T (fun j _ hj => by funext ω; simp [hj])
      (fun h => absurd (Finset.mem_range.mpr hTN) h)]
    funext ω
    simp
  rw [hsum, hone]
  funext ω
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Bilbiie, Ch 2, p. 11: for `σ > 0`, `ε > 0` and `κ ≥ 0`, the effect `σ v₀ᵀ ε` of a cut
announced for date `t+T` is strictly increasing in the horizon `T` if and only if `κσ > 0`
(i.e. `v₀ > 1`): the forward guidance puzzle. -/
theorem fg_effect_strictMono_iff {κ σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hκ : 0 ≤ κ) :
    StrictMono (fun T : ℕ => σ * fg_v0 κ σ ^ T * ε) ↔ 0 < κ * σ := by
  constructor
  · intro h
    by_contra hc
    have h0 : κ * σ = 0 := le_antisymm (not_lt.mp hc) (mul_nonneg hκ hσ.le)
    have := h (Nat.lt_succ_self 0)
    simp [fg_v0, h0] at this
  · intro h
    have hv : 1 < fg_v0 κ σ := by unfold fg_v0; linarith
    intro m n hmn
    have := pow_lt_pow_right₀ hv hmn
    have hσε : 0 < σ * ε := mul_pos hσ hε
    simp only
    nlinarith

/-- Bilbiie, Ch 2, p. 12: with fixed prices (`κ = 0`), `v₀ = 1` and forward guidance has the
same effect `σ ε` whatever the horizon. -/
theorem fg_effect_const (σ ε : ℝ) (T : ℕ) : σ * fg_v0 0 σ ^ T * ε = σ * ε := by
  simp [fg_v0]

/-- Bilbiie, Ch 2, p. 11 (correction): under a Taylor rule with a unit coefficient on expected
inflation, `i_t = E_t π_{t+1} + ν_t`, the real rate is `ν_t` and the Euler-IS equation is
`c_t = E_t c_{t+1} - σ ν_t`: the coefficient on `E_t c_{t+1}` is `1 = v₀|_{κ=0}`, not `v₀`,
whatever the Phillips curve. -/
theorem fg_unit_rule_euler {σ : ℝ} {c π i ν : ℕ → Ω → ℝ}
    (heu : ∀ t, c t = 𝔼.E t (c (t + 1)) - σ • (i t - 𝔼.E t (π (t + 1))))
    (hrule : ∀ t, i t = 𝔼.E t (π (t + 1)) + ν t) (t : ℕ) :
    c t = fg_v0 0 σ • 𝔼.E t (c (t + 1)) - σ • ν t := by
  rw [heu t, hrule t, fg_v0, zero_mul, add_zero, one_smul]
  congr 2
  abel

/-- Bilbiie, Ch 2, p. 11 (correction): under the unit-coefficient rule, a cut `ε` in the rule's
intercept at date `t+T` raises `c_t` by `σ ε`, whatever the horizon `T`. -/
theorem fg_unit_rule_response {σ ε : ℝ} {c c' ν ν' : ℕ → Ω → ℝ} (hν : 𝔼.Adapted ν)
    (hν' : 𝔼.Adapted ν') (hc : ∀ t, c t = fg_v0 0 σ • 𝔼.E t (c (t + 1)) - σ • ν t)
    (hc' : ∀ t, c' t = fg_v0 0 σ • 𝔼.E t (c' (t + 1)) - σ • ν' t) {t T N : ℕ} (hTN : T < N)
    (hcut : ∀ j < N, ν' (t + j) = ν (t + j) - fun _ => if j = T then ε else 0)
    (hterm : 𝔼.E t (c' (t + N)) = 𝔼.E t (c (t + N))) :
    c' t - c t = fun _ => σ * ε := by
  rw [fg_response 𝔼 hν hν' hc hc' hTN hcut hterm, fg_effect_const]

/-- Bilbiie, Ch 2, p. 11 (correction): the peg's forward-guidance effect `σ v₀ᵀ ε` differs from
the unit-coefficient rule's `σ ε` whenever `κσ > 0`, `σ ≠ 0`, `ε ≠ 0` and `T ≥ 1`, so the two
policies are not the same experiment. -/
theorem fg_peg_ne_unit_rule {κ σ ε : ℝ} (hκσ : 0 < κ * σ) (hσ : σ ≠ 0) (hε : ε ≠ 0) {T : ℕ}
    (hT : 1 ≤ T) : σ * fg_v0 κ σ ^ T * ε ≠ σ * ε := by
  have hv : 1 < fg_v0 κ σ := by unfold fg_v0; linarith
  have hpow : 1 < fg_v0 κ σ ^ T := one_lt_pow₀ hv (by omega)
  intro h
  have : σ * ε * (fg_v0 κ σ ^ T - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h0 | h0
  · exact mul_ne_zero hσ hε h0
  · linarith

/-- Bilbiie, Ch 2, p. 11 (context): the peg's Euler-IS equation `c_t = v₀ E_t c_{t+1} - σ i_t`
is the scalar forward equation `1 · c_t = v₀ E_t c_{t+1} + f_t` with `f_t = -σ i_t` of the
Cochrane project. -/
theorem fg_peg_scalarEq_iff {v σ : ℝ} {c i : ℕ → Ω → ℝ} :
    ForwardSolution.ScalarEq 𝔼 1 v (fun t => -(σ • i t)) c ↔
      ∀ t, c t = v • 𝔼.E t (c (t + 1)) - σ • i t := by
  simp only [ForwardSolution.ScalarEq, one_smul, ← sub_eq_add_neg]

/-- Bilbiie, Ch 2, p. 11 (context): since `v₀ ≥ 1`, the peg's Euler-IS equation does not have a
unique bounded solution for every bounded adapted forcing (Cochrane project,
`scalar_determinate_iff`); the forward iteration therefore keeps the terminal term
`v₀ᵀ E_t c_{t+T}`. -/
theorem fg_peg_not_determinate [Nonempty Ω] {κ σ : ℝ} (hκ : 0 ≤ κ) (hσ : 0 ≤ σ) :
    ¬ ∀ f : ℕ → Ω → ℝ, BoundedProc f → 𝔼.Adapted f →
      ∃! z, BoundedProc z ∧ ForwardSolution.ScalarEq 𝔼 1 (fg_v0 κ σ) f z := by
  rw [ForwardSolution.scalar_determinate_iff 𝔼 (Or.inl one_ne_zero), abs_one, not_lt]
  exact (fg_one_le_v0 hκ hσ).trans (le_abs_self _)

end Bilbiie.RANKCross

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Supply shocks and the output gap

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 2, "Supply Shocks", pp. 12–13. Output is
`Y_t = A_t L_t`; with logarithmic utility the flexible-price labour supply is a constant `L̄`
(footnote 6), so natural output is `Y*_t = A_t L̄`; with fixed prices and a money rule
`Y_t = M/P`, output does not respond to TFP, hours `L_t = Y_t/A_t` are countercyclical, and the
output gap `Y_t - Y*_t` moves inversely with TFP.

## Main results

* `ss_flex_labour`, `ss_flex_labour_indep`, `ss_flex_labour_exists` (p. 12, footnote 6): with
  `U = ln C - χ N^{1+φ}/(1+φ)`, the flexible-price real wage `A/μ` and `C = A N`, the
  labour-supply condition gives `χ N^{1+φ} = 1/μ`: hours are the same for every TFP level.
* `ss_fixed_price_eqm` (p. 13): under fixed prices and the money rule, `Y = M/P` and
  `L = (M/P)/A`.
* `ss_hours_strictAntiOn` (p. 13): hours rise when TFP falls (countercyclical hours).
* `ss_gap_strictAnti`, `ss_gap_rises_of_negative_shock` (p. 13): the output gap
  `M/P - A L̄` is strictly decreasing in TFP: a negative supply shock opens a positive gap.
* `ss_log_gap`, `ss_log_gap_hasDerivAt` (p. 13): in logs the gap is `ln(M/P) - ln L̄ - ln A`,
  with elasticity `-1` to TFP.
-/

namespace Bilbiie.RANKCross

/-- Bilbiie, Ch 2, p. 12, footnote 6: with log utility in consumption, the flexible-price real
wage `w = A/μ`, `C = A N` and the labour-supply condition `χ N^φ = w/C`, hours satisfy
`χ N^{1+φ} = 1/μ`, independent of TFP `A`. -/
theorem ss_flex_labour {χ μ A N φ w C : ℝ} (hμ : 0 < μ) (hA : 0 < A) (hN : 0 < N)
    (hw : w = A / μ) (hC : C = A * N) (hmrs : χ * N ^ φ = w / C) :
    χ * N ^ (φ + 1) = 1 / μ := by
  rw [Real.rpow_add_one hN.ne', ← mul_assoc, hmrs, hw, hC]
  field_simp

/-- Bilbiie, Ch 2, p. 12, footnote 6: flexible-price hours are the same at any two TFP levels
(`φ > -1`, `χ > 0`): "income and substitution effects cancel out". -/
theorem ss_flex_labour_indep {χ μ φ A₁ A₂ N₁ N₂ : ℝ} (hχ : 0 < χ) (hμ : 0 < μ) (hφ : -1 < φ)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (h₁ : χ * N₁ ^ φ = (A₁ / μ) / (A₁ * N₁)) (h₂ : χ * N₂ ^ φ = (A₂ / μ) / (A₂ * N₂)) :
    N₁ = N₂ := by
  have e₁ := ss_flex_labour hμ hA₁ hN₁ rfl rfl h₁
  have e₂ := ss_flex_labour hμ hA₂ hN₂ rfl rfl h₂
  have hpow : N₁ ^ (φ + 1) = N₂ ^ (φ + 1) := by
    have := e₁.trans e₂.symm
    exact mul_left_cancel₀ hχ.ne' this
  have hz : φ + 1 ≠ 0 := by linarith
  have := congrArg (fun x : ℝ => x ^ (φ + 1)⁻¹) hpow
  rwa [Real.rpow_rpow_inv hN₁.le hz, Real.rpow_rpow_inv hN₂.le hz] at this

/-- Bilbiie, Ch 2, p. 12, footnote 6: the fixed flexible-price labour supply
`L̄ = (1/(χμ))^{1/(1+φ)}` satisfies the labour-supply condition at every TFP level `A > 0`, so
natural output is `Y* = A L̄`. -/
theorem ss_flex_labour_exists {χ μ φ : ℝ} (hχ : 0 < χ) (hμ : 0 < μ) (hφ : -1 < φ) {A : ℝ}
    (hA : 0 < A) :
    χ * ((1 / (χ * μ)) ^ (φ + 1)⁻¹) ^ φ =
      (A / μ) / (A * (1 / (χ * μ)) ^ (φ + 1)⁻¹) := by
  set L := (1 / (χ * μ)) ^ (φ + 1)⁻¹ with hL
  have hpos : 0 < 1 / (χ * μ) := by positivity
  have hLpos : 0 < L := Real.rpow_pos_of_pos hpos _
  have hz : φ + 1 ≠ 0 := by linarith
  have hLp : L ^ (φ + 1) = 1 / (χ * μ) := Real.rpow_inv_rpow hpos.le hz
  rw [Real.rpow_add_one hLpos.ne'] at hLp
  field_simp
  field_simp at hLp
  linear_combination hLp

/-- Bilbiie, Ch 2, p. 13: with fixed prices and the money rule `Y = M/P`, output is `M/P`
whatever TFP, and hours are `L = (M/P)/A`. -/
theorem ss_fixed_price_eqm {A L Y M P : ℝ} (hA : A ≠ 0) (hY : Y = A * L) (hM : Y = M / P) :
    Y = M / P ∧ L = M / P / A := by
  refine ⟨hM, ?_⟩
  rw [← hM, hY]
  field_simp

/-- Bilbiie, Ch 2, p. 13: hours `L = (M/P)/A` are strictly decreasing in TFP: a negative supply
shock makes households work more (countercyclical hours). -/
theorem ss_hours_strictAntiOn {M P : ℝ} (hMP : 0 < M / P) :
    StrictAntiOn (fun A : ℝ => M / P / A) (Set.Ioi 0) := by
  intro a ha b _ hab
  exact div_lt_div_of_pos_left hMP ha hab

/-- Bilbiie, Ch 2, p. 13: the output gap `Y - Y* = M/P - A L̄` is strictly decreasing in TFP
when `L̄ > 0`. -/
theorem ss_gap_strictAnti {M P Lbar : ℝ} (hL : 0 < Lbar) :
    StrictAnti (fun A : ℝ => M / P - A * Lbar) := by
  intro a b hab
  simp only
  nlinarith

/-- Bilbiie, Ch 2, p. 13: a negative supply shock (`A' < A`) leaves output at `M/P`, lowers
natural output and raises the output gap. -/
theorem ss_gap_rises_of_negative_shock {M P Lbar A A' : ℝ} (hL : 0 < Lbar) (hA : A' < A) :
    A' * Lbar < A * Lbar ∧ M / P - A * Lbar < M / P - A' * Lbar :=
  ⟨by nlinarith, ss_gap_strictAnti hL hA⟩

/-- Bilbiie, Ch 2, p. 13: in logs the output gap is `ln Y - ln Y* = ln(M/P) - ln L̄ - ln A`. -/
theorem ss_log_gap {M P Lbar A : ℝ} (hL : 0 < Lbar) (hA : 0 < A) :
    Real.log (M / P) - Real.log (A * Lbar) = Real.log (M / P) - Real.log Lbar - Real.log A := by
  rw [Real.log_mul hA.ne' hL.ne']
  ring

/-- Bilbiie, Ch 2, p. 13: the log output gap has elasticity `-1` with respect to TFP: as a
function of `a = ln A` it is `ln(M/P) - ln L̄ - a`. -/
theorem ss_log_gap_hasDerivAt (M P Lbar a : ℝ) :
    HasDerivAt (fun a => Real.log (M / P) - Real.log Lbar - a) (-1) a := by
  simpa using (hasDerivAt_id a).const_sub (Real.log (M / P) - Real.log Lbar)

end Bilbiie.RANKCross

set_option linter.style.longLine false
#print axioms Bilbiie.RANKCross.cf_real_rate_control
#print axioms Bilbiie.RANKCross.cf_sdf_loglin
#print axioms Bilbiie.RANKCross.cf_sdf_loglin_dev
#print axioms Bilbiie.RANKCross.cf_euler_gross
#print axioms Bilbiie.RANKCross.cf_euler_sdf_form
#print axioms Bilbiie.RANKCross.cf_euler_iff_sdf
#print axioms Bilbiie.RANKCross.cf_budget_telescope
#print axioms Bilbiie.RANKCross.cf_ibc_le
#print axioms Bilbiie.RANKCross.cf_ibc_eq
#print axioms Bilbiie.RANKCross.cf_cons
#print axioms Bilbiie.RANKCross.cf_adapted_of_euler
#print axioms Bilbiie.RANKCross.cf_consumption_function
#print axioms Bilbiie.RANKCross.cf_consumption_recursive
#print axioms Bilbiie.RANKCross.cf_cons_bounded
#print axioms Bilbiie.RANKCross.cf_recursive_unique
#print axioms Bilbiie.RANKCross.cf_mpc_transitory
#print axioms Bilbiie.RANKCross.cf_pe_curve
#print axioms Bilbiie.RANKCross.cf_pe_curve_ar1
#print axioms Bilbiie.RANKCross.kc_omega
#print axioms Bilbiie.RANKCross.kc_OmegaD
#print axioms Bilbiie.RANKCross.kc_Omega
#print axioms Bilbiie.RANKCross.kc_OmegaI
#print axioms Bilbiie.RANKCross.kc_pe
#print axioms Bilbiie.RANKCross.kc_pe_eq
#print axioms Bilbiie.RANKCross.kc_pe_slope
#print axioms Bilbiie.RANKCross.kc_pe_shift
#print axioms Bilbiie.RANKCross.kc_one_sub_omega
#print axioms Bilbiie.RANKCross.kc_Omega_eq
#print axioms Bilbiie.RANKCross.kc_equilibrium
#print axioms Bilbiie.RANKCross.kc_omega_mem
#print axioms Bilbiie.RANKCross.kc_hasSum_rounds
#print axioms Bilbiie.RANKCross.kc_OmegaI_eq
#print axioms Bilbiie.RANKCross.kc_hasSum_indirect
#print axioms Bilbiie.RANKCross.kc_omega_eq_share
#print axioms Bilbiie.RANKCross.kc_OmegaI_div_OmegaD
#print axioms Bilbiie.RANKCross.kc_printed_share_false
#print axioms Bilbiie.RANKCross.kc_printed_share_counterexample
#print axioms Bilbiie.RANKCross.kc_iid
#print axioms Bilbiie.RANKCross.kc_iid_tendsto
#print axioms Bilbiie.RANKCross.kc_fiscal_equilibrium_iff
#print axioms Bilbiie.RANKCross.kc_fiscal_multiplier
#print axioms Bilbiie.RANKCross.kc_fiscal_multiplier_one
#print axioms Bilbiie.RANKCross.kc_fiscal_multiplier_sticky
#print axioms Bilbiie.RANKCross.fg_v0
#print axioms Bilbiie.RANKCross.fg_one_le_v0
#print axioms Bilbiie.RANKCross.fg_euler_is
#print axioms Bilbiie.RANKCross.fg_adapted
#print axioms Bilbiie.RANKCross.fg_iterate
#print axioms Bilbiie.RANKCross.fg_response
#print axioms Bilbiie.RANKCross.fg_effect_strictMono_iff
#print axioms Bilbiie.RANKCross.fg_effect_const
#print axioms Bilbiie.RANKCross.fg_unit_rule_euler
#print axioms Bilbiie.RANKCross.fg_unit_rule_response
#print axioms Bilbiie.RANKCross.fg_peg_ne_unit_rule
#print axioms Bilbiie.RANKCross.fg_peg_scalarEq_iff
#print axioms Bilbiie.RANKCross.fg_peg_not_determinate
#print axioms Bilbiie.RANKCross.ss_flex_labour
#print axioms Bilbiie.RANKCross.ss_flex_labour_indep
#print axioms Bilbiie.RANKCross.ss_flex_labour_exists
#print axioms Bilbiie.RANKCross.ss_fixed_price_eqm
#print axioms Bilbiie.RANKCross.ss_hours_strictAntiOn
#print axioms Bilbiie.RANKCross.ss_gap_strictAnti
#print axioms Bilbiie.RANKCross.ss_gap_rises_of_negative_shock
#print axioms Bilbiie.RANKCross.ss_log_gap
#print axioms Bilbiie.RANKCross.ss_log_gap_hasDerivAt
