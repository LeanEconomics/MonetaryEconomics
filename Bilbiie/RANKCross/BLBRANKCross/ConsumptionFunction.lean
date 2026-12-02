/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import KeynesianStickyPrices.Expectations
import Mathlib.Analysis.SpecialFunctions.Pow.Real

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
