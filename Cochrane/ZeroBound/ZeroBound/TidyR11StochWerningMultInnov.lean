/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR10StochWerningCondMult
import ZeroBound.TidyR9StochWerningInnovations

/-!
# Conditional multipliers: "the same innovations" as equal loadings, and the NK case after `T`

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.5, pp. 480–482
(the no-jump multiplier "is small, and clustered around the frictionless value −1", p. 481;
the standard new-Keynesian multiplier, p. 481), under uncertainty, with the expectational model
(20.5)–(20.6) of p. 474 and the innovation description of §20.2.2, pp. 474–476.

TidyR10StochWerningCondMult showed that the conditional no-jump multiplier is the deterministic
`multNJ_t` almost surely iff the two equilibria have equal accumulated inflation innovations
`ε_s = π_s − Eπ_s` (`TidyR10StochWerningCondMult.swcm_condMult_iff`), and that the
new-Keynesian conditional multiplier is `multNK_t` at dates `s ≤ T`
(`TidyR10StochWerningCondMult.swcm_nk_condExp_mult`). Here:

* **`swmi_innov_ae_eq_iff`** (the same innovations in `(c, H)` terms): if
  `π_s = f + e^{−λs}(c + ∫_0^s H dW)` and `π⁰_s = f⁰ + e^{−λs}(c⁰ + ∫_0^s H⁰ dW)` almost surely
  (`f, f⁰, c, c⁰` constants, `H, H⁰` in the extended integrand class on `[0, s]` of a Brownian
  filtration), then `ε_s = ε⁰_s` a.s. **iff** `H = H⁰` `dt × dP`-a.e. on `(0, s] × Ω` (Itô
  isometry); `swmi_innov_zero_iff`: `ε_s = 0` a.s. iff `H = 0` a.e. on `(0, s] × Ω`.
* **`swmi_nj_condMult_iff_integrand`**: the conditional no-jump multiplier at `(s, t)` equals
  `multNJ_t` almost surely iff the innovation loadings agree on `(0, s]`;
  **`swmi_nj_condMult_bounds_integrand`**: then it lies in `(−1, 0)` during the trap;
  **`swmi_nj_rep`**: on the completed Brownian filtration every pair of no-jump equilibria with
  `π_t ∈ L²` has representations with `c = −wPi(0)_0` pinned by `π_0 = 0` (the constant is the
  same function of `g` as in the deterministic model; `swmi_nj_const_ne`: it differs between `g`
  and `0`, which moves only the means) and loadings `H(g)`, `H(0)` for which the equivalence
  holds at every `0 ≤ s ≤ t`. Non-vacuity: `bmPath_swmi_nj_loadings_differ` (in the
  counterexample of `TidyR10StochWerningCondMult.bmPath_swcm_cex` the loadings differ on
  `(0, 1]`).
* **The new-Keynesian selection at every `s`**: `swmi_nk_condExp_mult`,
  `E_s x_t(g) − E_s x_t(0) = g·multNK_t + (λ^f/κ)e^{−λ^b(t−s)}(ε_s(g) − ε_s(0))` for all
  `0 ≤ s ≤ t`; `swmi_nk_innov_zero` (`ε_s = 0` for `s ≤ T`, recovering
  `TidyR10StochWerningCondMult.swcm_nk_condExp_mult`); `swmi_nk_condMult_iff` (`= multNK_t` a.s.
  iff `ε_s(g) = ε_s(0)`); `swmi_nk_condMult_iff_integrand` (iff `H(g) = H(0)` on `(0, s]`);
  `swmi_nk_integrand_trap` (`π_T = 0` forces `H = 0` on `(0, T]`, so for `s > T` the condition is
  on `(T, s]` only). The counterexample (innovations after `T` responding to `g`) is in
  TidyR11StochWerningMultNKCex.
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningMultInnov

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR7StochWerningTrap
open Cochrane.ZeroBound.TidyR7StochWerningExist Cochrane.ZeroBound.TidyR7StochWerningSelect
open Cochrane.ZeroBound.TidyR8StochWerningLimits Cochrane.ZeroBound.Multipliers
open Cochrane.ZeroBound.TidyR10StochWerningCondMult
open Cochrane.ZeroBound.TidyR9StochWerningInnovations
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR10DoobAugment Cochrane.ZeroBound.TidyR13MRepIntegral
  Cochrane.ZeroBound.TidyR13MRepTheorem
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-! ## The same innovations in `(c, H)` terms -/

/-- Cochrane (2023), §20.2.5, p. 481 (tool): for a function with integrable square,
`∫ g² = 0` iff `g = 0` almost everywhere. -/
theorem swmi_integral_sq_eq_zero_iff {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ} (hf : Integrable (fun x => f x ^ 2) μ) :
    ∫ x, f x ^ 2 ∂μ = 0 ↔ f =ᵐ[μ] 0 := by
  rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x)) hf]
  constructor
  · intro h
    filter_upwards [h] with x hx
    simpa using hx
  · intro h
    filter_upwards [h] with x hx
    simp [hx]

/-- Cochrane (2023), §20.2.2, pp. 474–476 (tool): **the accumulated innovation of a represented
process.** If `π_s = f + e^{−λs}(c + ∫_0^s H dW)` almost surely, then `Eπ_s = f + e^{−λs}c` and
`π_s − Eπ_s = e^{−λs}∫_0^s H dW` almost surely. -/
theorem swmi_innov_eq (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam f c s : ℝ} {π : Ω → ℝ} {H : ℝ → Ω → ℝ}
    (hH : MRepIntegrand P 𝓕 H 0 s)
    (hrep : π =ᵐ[P] fun ω => f + Real.exp (-(lam * s)) * (c + mrepInt P 𝓕 W H 0 s ω)) :
    ∫ ω, π ω ∂P = f + Real.exp (-(lam * s)) * c ∧
      (fun ω => π ω - ∫ ω', π ω' ∂P) =ᵐ[P]
        fun ω => Real.exp (-(lam * s)) * mrepInt P 𝓕 W H 0 s ω := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hI := (memLp_mrepInt hB hW h𝓕 le_rfl hH).integrable one_le_two
  have hmean : ∫ ω, π ω ∂P = f + Real.exp (-(lam * s)) * c := by
    have i1 : Integrable (fun ω => c + mrepInt P 𝓕 W H 0 s ω) P := (integrable_const c).add hI
    have i2 : Integrable (fun ω => Real.exp (-(lam * s)) * (c + mrepInt P 𝓕 W H 0 s ω)) P :=
      i1.const_mul _
    rw [integral_congr_ae hrep, integral_add (integrable_const f) i2, integral_const_mul,
      integral_add (integrable_const c) hI, mrepInt_integral_eq_zero hB hW h𝓕 le_rfl hH]
    simp
  refine ⟨hmean, ?_⟩
  filter_upwards [hrep] with ω hω
  rw [hω, hmean]
  ring

/-- **Cochrane (2023), §20.2.2, pp. 474–476 and §20.2.5, p. 481: "the same innovations" are
equal loadings.** On a Brownian filtration `𝓕`, if `π_s = f + e^{−λs}(c + ∫_0^s H dW)` and
`π⁰_s = f⁰ + e^{−λs}(c⁰ + ∫_0^s H⁰ dW)` almost surely, with `H, H⁰` in the extended
integrand class on `[0, s]` and `f, f⁰, c, c⁰` constants, then the accumulated innovations agree,
`π_s − Eπ_s = π⁰_s − Eπ⁰_s` a.s., **iff** `H = H⁰` `dt × dP`-almost everywhere on
`(0, s] × Ω`. By the Itô isometry
`E[(∫_0^s H dW − ∫_0^s H⁰ dW)²] = E∫_0^s (H − H⁰)²`. -/
theorem swmi_innov_ae_eq_iff (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam f f0 c c0 s : ℝ} {π π0 : Ω → ℝ}
    {H H0 : ℝ → Ω → ℝ} (hH : MRepIntegrand P 𝓕 H 0 s) (hH0 : MRepIntegrand P 𝓕 H0 0 s)
    (hrep : π =ᵐ[P] fun ω => f + Real.exp (-(lam * s)) * (c + mrepInt P 𝓕 W H 0 s ω))
    (hrep0 : π0 =ᵐ[P] fun ω => f0 + Real.exp (-(lam * s)) * (c0 + mrepInt P 𝓕 W H0 0 s ω)) :
    (∀ᵐ ω ∂P, π ω - ∫ ω', π ω' ∂P = π0 ω - ∫ ω', π0 ω' ∂P) ↔
      Function.uncurry H =ᵐ[mrepMeasure P 0 s] Function.uncurry H0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have e1 := (swmi_innov_eq hB hW h𝓕 hH hrep).2
  have e0 := (swmi_innov_eq hB hW h𝓕 hH0 hrep0).2
  have hI := memLp_mrepInt hB hW h𝓕 le_rfl hH
  have hI0 := memLp_mrepInt hB hW h𝓕 le_rfl hH0
  have hiso := mrepInt_isometry_sub hB hW h𝓕 le_rfl hH hH0
  have hsqP : Integrable (fun ω => (mrepInt P 𝓕 W H 0 s ω - mrepInt P 𝓕 W H0 0 s ω) ^ 2) P :=
    (hI.sub hI0).integrable_sq
  have hsqμ : Integrable (fun x => (Function.uncurry H x - Function.uncurry H0 x) ^ 2)
      (mrepMeasure P 0 s) := (hH.memLp.sub hH0.memLp).integrable_sq
  have hE : 0 < Real.exp (-(lam * s)) := Real.exp_pos _
  -- the innovations agree iff the two integrals agree
  have step1 : (∀ᵐ ω ∂P, π ω - ∫ ω', π ω' ∂P = π0 ω - ∫ ω', π0 ω' ∂P) ↔
      (fun ω => mrepInt P 𝓕 W H 0 s ω - mrepInt P 𝓕 W H0 0 s ω) =ᵐ[P] 0 := by
    constructor
    · intro h
      filter_upwards [h, e1, e0] with ω h1 h2 h3
      rw [h2, h3] at h1
      have := mul_left_cancel₀ hE.ne' h1
      simp [this]
    · intro h
      filter_upwards [h, e1, e0] with ω h1 h2 h3
      rw [h2, h3]
      have : mrepInt P 𝓕 W H 0 s ω = mrepInt P 𝓕 W H0 0 s ω := by
        simpa [sub_eq_zero] using h1
      rw [this]
  have step2 : (fun ω => mrepInt P 𝓕 W H 0 s ω - mrepInt P 𝓕 W H0 0 s ω) =ᵐ[P] 0 ↔
      (fun x => Function.uncurry H x - Function.uncurry H0 x) =ᵐ[mrepMeasure P 0 s] 0 := by
    rw [← swmi_integral_sq_eq_zero_iff hsqP, ← swmi_integral_sq_eq_zero_iff hsqμ, hiso]
  have step3 : (fun x => Function.uncurry H x - Function.uncurry H0 x) =ᵐ[mrepMeasure P 0 s] 0
      ↔ Function.uncurry H =ᵐ[mrepMeasure P 0 s] Function.uncurry H0 := by
    constructor
    · intro h
      filter_upwards [h] with x hx
      simpa [sub_eq_zero] using hx
    · intro h
      filter_upwards [h] with x hx
      simp [hx]
  exact step1.trans (step2.trans step3)

/-- Cochrane (2023), §20.2.2, pp. 474–476: **no innovation up to `s` is a zero loading on
`[0, s]`.** Under the representation of `swmi_innov_ae_eq_iff`, `π_s − Eπ_s = 0` almost surely
iff `H = 0` `dt × dP`-a.e. on `(0, s] × Ω`. -/
theorem swmi_innov_zero_iff (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam f c s : ℝ} {π : Ω → ℝ} {H : ℝ → Ω → ℝ}
    (hH : MRepIntegrand P 𝓕 H 0 s)
    (hrep : π =ᵐ[P] fun ω => f + Real.exp (-(lam * s)) * (c + mrepInt P 𝓕 W H 0 s ω)) :
    (∀ᵐ ω ∂P, π ω - ∫ ω', π ω' ∂P = 0) ↔
      Function.uncurry H =ᵐ[mrepMeasure P 0 s] 0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hz, hz0⟩ := mrep_zero hB hW h𝓕 (t := s) le_rfl
  have hrep0 : (fun _ : Ω => (0 : ℝ)) =ᵐ[P] fun ω => 0 + Real.exp (-(lam * s)) *
      (0 + mrepInt P 𝓕 W (fun _ _ => 0) 0 s ω) := by
    filter_upwards [hz0] with ω hω
    simp [hω]
  have h := swmi_innov_ae_eq_iff hB hW h𝓕 hH hz hrep hrep0
  simp only [integral_zero, sub_zero] at h
  exact h

/-! ## The no-jump conditional multiplier in `(c, H)` terms -/

/-- **Cochrane (2023), §20.2.5, p. 481, under uncertainty: the conditional no-jump multiplier is
the deterministic one iff the innovation loadings agree.** Let `(x, π)` (disturbance `g ≠ 0`)
and `(x⁰, π⁰)` (disturbance `0`) be regular `L¹`-bounded equilibria of the experiment for a
filtration `𝓖`, both with `π_0 = 0` a.s., and suppose that at the date `s ≥ 0` they are
represented on a Brownian filtration `𝓕` as `π_s = f + e^{−λs}(c + ∫_0^s H dW)`,
`π⁰_s = f⁰ + e^{−λs}(c⁰ + ∫_0^s H⁰ dW)` a.s. Then for `t ≥ s`,
`(E_s x_t − E_s x⁰_t)/g = multNJ_t` almost surely **iff** `H = H⁰` `dt × dP`-a.e. on
`(0, s] × Ω`. Combines `TidyR10StochWerningCondMult.swcm_condMult_iff` with
`swmi_innov_ae_eq_iff`. -/
theorem swmi_nj_condMult_iff_integrand (hB : IsPreBrownianReal W P)
    (hW : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration P W 𝓕) {σ ρ κ : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) {𝓖 : Filtration ℝ mΩ} {T u g : ℝ} (hT : 0 ≤ T) {x π x0 π0 : ℝ → Ω → ℝ}
    (hx : Regular 𝓖 x) (hxb : BddL1 P x) (hπ : Regular 𝓖 π) (hπb : BddL1 P π)
    (h : IsStochEqm σ ρ κ P 𝓖 (fun _ => 0) (trapStep u T) (trapStep g T) (fun _ _ => 0) x π)
    (hπ0 : π 0 =ᵐ[P] fun _ => 0) (hx0 : Regular 𝓖 x0) (hxb0 : BddL1 P x0)
    (hπ' : Regular 𝓖 π0) (hπb0 : BddL1 P π0)
    (h0 : IsStochEqm σ ρ κ P 𝓖 (fun _ => 0) (trapStep u T) (trapStep 0 T) (fun _ _ => 0) x0 π0)
    (hπ00 : π0 0 =ᵐ[P] fun _ => 0) (hg : g ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {lam f f0 c c0 : ℝ} {H H0 : ℝ → Ω → ℝ} (hH : MRepIntegrand P 𝓕 H 0 s)
    (hH0 : MRepIntegrand P 𝓕 H0 0 s)
    (hrep : π s =ᵐ[P] fun ω => f + Real.exp (-(lam * s)) * (c + mrepInt P 𝓕 W H 0 s ω))
    (hrep0 : π0 s =ᵐ[P] fun ω => f0 + Real.exp (-(lam * s)) * (c0 + mrepInt P 𝓕 W H0 0 s ω)) :
    (∀ᵐ ω ∂P, (P[x t | 𝓖 s] ω - P[x0 t | 𝓖 s] ω) / g = multNJ σ κ ρ T t) ↔
      Function.uncurry H =ᵐ[mrepMeasure P 0 s] Function.uncurry H0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  exact (swcm_condMult_iff hσ hκ hT hx hxb hπ hπb h hπ0 hx0 hxb0 hπ' hπb0 h0 hπ00 hg hs
    hst).trans (swmi_innov_ae_eq_iff hB hW h𝓕 hH hH0 hrep hrep0)

/-- **Cochrane (2023), §20.2.5, p. 481, under uncertainty: the conditional no-jump multiplier is
small when the loadings agree.** Under the hypotheses of `swmi_nj_condMult_iff_integrand`, with
`T > 0`, `t ≤ T` and `H = H⁰` `dt × dP`-a.e. on `(0, s] × Ω`, the conditional multiplier
`(E_s x_t − E_s x⁰_t)/g` lies in `(−1, 0)` almost surely. -/
theorem swmi_nj_condMult_bounds_integrand (hB : IsPreBrownianReal W P)
    (hW : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration P W 𝓕) {σ ρ κ : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) {𝓖 : Filtration ℝ mΩ} {T u g : ℝ} (hT : 0 < T) {x π x0 π0 : ℝ → Ω → ℝ}
    (hx : Regular 𝓖 x) (hxb : BddL1 P x) (hπ : Regular 𝓖 π) (hπb : BddL1 P π)
    (h : IsStochEqm σ ρ κ P 𝓖 (fun _ => 0) (trapStep u T) (trapStep g T) (fun _ _ => 0) x π)
    (hπ0 : π 0 =ᵐ[P] fun _ => 0) (hx0 : Regular 𝓖 x0) (hxb0 : BddL1 P x0)
    (hπ' : Regular 𝓖 π0) (hπb0 : BddL1 P π0)
    (h0 : IsStochEqm σ ρ κ P 𝓖 (fun _ => 0) (trapStep u T) (trapStep 0 T) (fun _ _ => 0) x0 π0)
    (hπ00 : π0 0 =ᵐ[P] fun _ => 0) (hg : g ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (htT : t ≤ T) {lam f f0 c c0 : ℝ} {H H0 : ℝ → Ω → ℝ} (hH : MRepIntegrand P 𝓕 H 0 s)
    (hH0 : MRepIntegrand P 𝓕 H0 0 s)
    (hrep : π s =ᵐ[P] fun ω => f + Real.exp (-(lam * s)) * (c + mrepInt P 𝓕 W H 0 s ω))
    (hrep0 : π0 s =ᵐ[P] fun ω => f0 + Real.exp (-(lam * s)) * (c0 + mrepInt P 𝓕 W H0 0 s ω))
    (hHH : Function.uncurry H =ᵐ[mrepMeasure P 0 s] Function.uncurry H0) :
    ∀ᵐ ω ∂P, -1 < (P[x t | 𝓖 s] ω - P[x0 t | 𝓖 s] ω) / g ∧
      (P[x t | 𝓖 s] ω - P[x0 t | 𝓖 s] ω) / g < 0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  exact swcm_condMult_bounds hσ hκ hT hx hxb hπ hπb h hπ0 hx0 hxb0 hπ' hπb0 h0 hπ00 hg hs hst htT
    ((swmi_innov_ae_eq_iff hB hW h𝓕 hH hH0 hrep hrep0).2 hHH)

/-- **Cochrane (2023), §20.2.2, p. 476 and §20.2.5, p. 481, under uncertainty: the no-jump
equilibria in `(c, H)` form and the conditional multiplier.** Let `W` be pre-Brownian with
measurable values and every path continuous, `𝓕 = bmFiltrationReal W`, `𝓖 = augment P 𝓕`,
`σ, κ > 0`, `T ≥ 0`, `g ≠ 0`. For regular `L¹`-bounded equilibria `(x, π)` (disturbance `g`)
and `(x⁰, π⁰)` (disturbance `0`) for `𝓖` with `π_0 = π⁰_0 = 0` a.s. and `π_t, π⁰_t ∈ L²`, there
are loadings `H`, `H⁰` in the extended class on every `[0, T']` with
`π_t = wPi(g)(0)_t + e^{−λ^b t}(−wPi(g)(0)_0 + ∫_0^t H dW)` and
`π⁰_t = wPi(0)(0)_t + e^{−λ^b t}(−wPi(0)(0)_0 + ∫_0^t H⁰ dW)` a.s. for `t ≥ 0` (the constant is
pinned by `π_0 = 0`; the pair is unique by
`TidyR9StochWerningInnovations.swinnov_eqm_rep_unique`), and for every `0 ≤ s ≤ t`:
`(E_s x_t − E_s x⁰_t)/g = multNJ_t` a.s. iff `H = H⁰` a.e. on `(0, s] × Ω`. -/
theorem swmi_nj_rep (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    {T u g : ℝ} (hT : 0 ≤ T) {x π x0 π0 : ℝ → Ω → ℝ}
    (hx : Regular (augment P (bmFiltrationReal W hW)) x) (hxb : BddL1 P x)
    (hπ : Regular (augment P (bmFiltrationReal W hW)) π) (hπb : BddL1 P π)
    (h : IsStochEqm σ ρ κ P (augment P (bmFiltrationReal W hW)) (fun _ => 0) (trapStep u T)
      (trapStep g T) (fun _ _ => 0) x π)
    (hπ0 : π 0 =ᵐ[P] fun _ => 0) (hπ2 : ∀ t, 0 ≤ t → MemLp (π t) 2 P)
    (hx0 : Regular (augment P (bmFiltrationReal W hW)) x0) (hxb0 : BddL1 P x0)
    (hπ' : Regular (augment P (bmFiltrationReal W hW)) π0) (hπb0 : BddL1 P π0)
    (h0 : IsStochEqm σ ρ κ P (augment P (bmFiltrationReal W hW)) (fun _ => 0) (trapStep u T)
      (trapStep 0 T) (fun _ _ => 0) x0 π0)
    (hπ00 : π0 0 =ᵐ[P] fun _ => 0) (hπ02 : ∀ t, 0 ≤ t → MemLp (π0 t) 2 P) (hg : g ≠ 0) :
    ∃ H H0 : ℝ → Ω → ℝ, (∀ T', MRepIntegrand P (bmFiltrationReal W hW) H 0 T') ∧
      (∀ T', MRepIntegrand P (bmFiltrationReal W hW) H0 0 T') ∧
      (∀ t, 0 ≤ t → π t =ᵐ[P] fun ω => wPi σ κ ρ T u g 0 t + Real.exp (-(lamb ρ κ σ * t)) *
        (-wPi σ κ ρ T u g 0 0 + mrepInt P (bmFiltrationReal W hW) W H 0 t ω)) ∧
      (∀ t, 0 ≤ t → π0 t =ᵐ[P] fun ω => wPi σ κ ρ T u 0 0 t + Real.exp (-(lamb ρ κ σ * t)) *
        (-wPi σ κ ρ T u 0 0 0 + mrepInt P (bmFiltrationReal W hW) W H0 0 t ω)) ∧
      ∀ s t, 0 ≤ s → s ≤ t →
        ((∀ᵐ ω ∂P, (P[x t | augment P (bmFiltrationReal W hW) s] ω -
          P[x0 t | augment P (bmFiltrationReal W hW) s] ω) / g = multNJ σ κ ρ T t) ↔
        Function.uncurry H =ᵐ[mrepMeasure P 0 s] Function.uncurry H0) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have h𝓕 := bmFiltrationReal_isBM hB hW
  obtain ⟨H, hH, hrep, -⟩ := swinnov_eqm_rep hB hW hcont hσ hκ hx hxb hπ hπb h hπ2
  obtain ⟨H0, hH0, hrep0, -⟩ := swinnov_eqm_rep hB hW hcont hσ hκ hx0 hxb0 hπ' hπb0 h0 hπ02
  have e1 : ∫ ω, π 0 ω ∂P = 0 := by rw [integral_congr_ae hπ0]; simp
  have e0 : ∫ ω, π0 0 ω ∂P = 0 := by rw [integral_congr_ae hπ00]; simp
  simp only [e1, e0, zero_sub] at hrep hrep0
  refine ⟨H, H0, hH, hH0, hrep, hrep0, fun s t hs hst => ?_⟩
  exact swmi_nj_condMult_iff_integrand hB hW h𝓕 hσ hκ hT hx hxb hπ hπb h hπ0 hx0 hxb0 hπ'
    hπb0 h0 hπ00 hg hs hst (hH s) (hH0 s) (hrep s hs) (hrep0 s hs)

/-- Cochrane (2023), §20.2.2, p. 476 and §20.2.5, p. 481: **the pinned constants differ.** In
the representation of `swmi_nj_rep` the constants `c(g) = −wPi(g)(0)_0` and
`c(0) = −wPi(0)(0)_0` are not equal: `c(g) − c(0) = −κ g k(T) ≠ 0` for `T > 0`, `g ≠ 0`. The
constant only shifts the means (the deterministic multiplier); the conditional comparison of
`swmi_nj_condMult_iff_integrand` involves the loadings alone. -/
theorem swmi_nj_const_ne {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) {T u g : ℝ} (hT : 0 < T)
    (hg : g ≠ 0) :
    -wPi σ κ ρ T u g 0 0 - -wPi σ κ ρ T u 0 0 0 =
        -(κ * g * kk (lamf ρ κ σ) (lamb ρ κ σ) T) ∧
      -wPi σ κ ρ T u g 0 0 ≠ -wPi σ κ ρ T u 0 0 0 := by
  have e : -wPi σ κ ρ T u g 0 0 - -wPi σ κ ρ T u 0 0 0 =
      -(κ * g * kk (lamf ρ κ σ) (lamb ρ κ σ) T) := by
    simp only [wPi, hT.le, ↓reduceIte, trapPi, sub_zero]
    ring
  refine ⟨e, fun h => ?_⟩
  have hk := Cochrane.ZeroBound.ZLBSelection.kk_pos (lamf_pos (ρ := ρ) hκ hσ)
    (lamb_pos (ρ := ρ) hκ hσ) hT
  have : κ * g * kk (lamf ρ κ σ) (lamb ρ κ σ) T = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hκ.ne' h2
    · exact hg h2
  · exact hk.ne' h1

/-! ## The new-Keynesian conditional multiplier at every date -/

/-- **Cochrane (2023), §20.2.5, p. 481, under uncertainty: the exact conditional multiplier of
the new-Keynesian selection at every date.** For regular `L¹`-bounded equilibria `(x, π)`
(disturbance `g`) and `(x⁰, π⁰)` (disturbance `0`), both with `π_T = 0` a.s., `T ≥ 0`, and every
`0 ≤ s ≤ t` (in particular `s > T`):
`E_s x_t − E_s x⁰_t = g·multNK_t + (λ^f/κ)e^{−λ^b(t−s)}((π_s − Eπ_s) − (π⁰_s − Eπ⁰_s))` a.s.
The selection `π_T = 0` removes innovations before `T` (`swmi_nk_innov_zero`), not after.
Extends `TidyR10StochWerningCondMult.swcm_nk_condExp_mult` to `s > T`. -/
theorem swmi_nk_condExp_mult [IsProbabilityMeasure P] {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    {𝓖 : Filtration ℝ mΩ} {T u g : ℝ} (hT : 0 ≤ T) {x π x0 π0 : ℝ → Ω → ℝ}
    (hx : Regular 𝓖 x) (hxb : BddL1 P x) (hπ : Regular 𝓖 π) (hπb : BddL1 P π)
    (h : IsStochEqm σ ρ κ P 𝓖 (fun _ => 0) (trapStep u T) (trapStep g T) (fun _ _ => 0) x π)
    (hπT : π T =ᵐ[P] fun _ => 0) (hx0 : Regular 𝓖 x0) (hxb0 : BddL1 P x0)
    (hπ' : Regular 𝓖 π0) (hπb0 : BddL1 P π0)
    (h0 : IsStochEqm σ ρ κ P 𝓖 (fun _ => 0) (trapStep u T) (trapStep 0 T) (fun _ _ => 0) x0 π0)
    (hπ0T : π0 T =ᵐ[P] fun _ => 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (fun ω => P[x t | 𝓖 s] ω - P[x0 t | 𝓖 s] ω) =ᵐ[P] fun ω => g * multNK σ κ ρ T t +
      lamf ρ κ σ / κ * (Real.exp (-(lamb ρ κ σ * (t - s))) *
        ((π s ω - ∫ ω', π s ω' ∂P) - (π0 s ω - ∫ ω', π0 s ω' ∂P))) := by
  have e1 := (nk_multiplier_stoch hσ hκ hT hx hxb hπ hπb h hπT).2 t (hs.trans hst)
  have e0 := (nk_multiplier_stoch hσ hκ hT hx0 hxb0 hπ' hπb0 h0 hπ0T).2 t (hs.trans hst)
  filter_upwards [swcm_condExp_x_innov hσ hκ hx hxb hπ hπb h hs hst,
    swcm_condExp_x_innov hσ hκ hx0 hxb0 hπ' hπb0 h0 hs hst] with ω h1 h2
  rw [h1, h2, e1, e0]
  ring

/-- Cochrane (2023), §20.2.5, p. 481, under uncertainty: **the new-Keynesian selection leaves no
innovation before `T`.** In every regular `L¹`-bounded equilibrium of the experiment with
`π_T = 0` a.s., `π_s − Eπ_s = 0` a.s. for every `0 ≤ s ≤ T` (so `swmi_nk_condExp_mult` recovers
`TidyR10StochWerningCondMult.swcm_nk_condExp_mult`). -/
theorem swmi_nk_innov_zero [IsProbabilityMeasure P] {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    {𝓖 : Filtration ℝ mΩ} {T u g : ℝ} {x π : ℝ → Ω → ℝ}
    (hx : Regular 𝓖 x) (hxb : BddL1 P x) (hπ : Regular 𝓖 π) (hπb : BddL1 P π)
    (h : IsStochEqm σ ρ κ P 𝓖 (fun _ => 0) (trapStep u T) (trapStep g T) (fun _ _ => 0) x π)
    (hπT : π T =ᵐ[P] fun _ => 0) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    ∀ᵐ ω ∂P, π s ω - ∫ ω', π s ω' ∂P = 0 := by
  have hc : P[π T | 𝓖 s] =ᵐ[P] fun _ => (0 : ℝ) := by
    have := condExp_congr_ae (m := 𝓖 s) hπT
    rw [condExp_const (𝓖.le s)] at this
    exact this
  have hm : ∫ ω, π T ω ∂P = 0 := by rw [integral_congr_ae hπT]; simp
  filter_upwards [swcm_condExp_pi_innov hσ hκ hx hxb hπ hπb h hs hsT, hc] with ω h1 h2
  rw [h2, hm, zero_add] at h1
  have hE : 0 < Real.exp (-(lamb ρ κ σ * (T - s))) := Real.exp_pos _
  rcases mul_eq_zero.1 h1.symm with h3 | h3
  · exact absurd h3 hE.ne'
  · exact h3

/-- **Cochrane (2023), §20.2.5, p. 481, under uncertainty: where the new-Keynesian conditional
multiplier fails.** Under the hypotheses of `swmi_nk_condExp_mult` and `g ≠ 0`,
`(E_s x_t − E_s x⁰_t)/g = multNK_t` almost surely iff the accumulated inflation innovations at
`s` agree, `π_s − Eπ_s = π⁰_s − Eπ⁰_s` a.s. For `s ≤ T` both vanish (`swmi_nk_innov_zero`); for
`s > T` they are free. -/
theorem swmi_nk_condMult_iff [IsProbabilityMeasure P] {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    {𝓖 : Filtration ℝ mΩ} {T u g : ℝ} (hT : 0 ≤ T) {x π x0 π0 : ℝ → Ω → ℝ}
    (hx : Regular 𝓖 x) (hxb : BddL1 P x) (hπ : Regular 𝓖 π) (hπb : BddL1 P π)
    (h : IsStochEqm σ ρ κ P 𝓖 (fun _ => 0) (trapStep u T) (trapStep g T) (fun _ _ => 0) x π)
    (hπT : π T =ᵐ[P] fun _ => 0) (hx0 : Regular 𝓖 x0) (hxb0 : BddL1 P x0)
    (hπ' : Regular 𝓖 π0) (hπb0 : BddL1 P π0)
    (h0 : IsStochEqm σ ρ κ P 𝓖 (fun _ => 0) (trapStep u T) (trapStep 0 T) (fun _ _ => 0) x0 π0)
    (hπ0T : π0 T =ᵐ[P] fun _ => 0) (hg : g ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∀ᵐ ω ∂P, (P[x t | 𝓖 s] ω - P[x0 t | 𝓖 s] ω) / g = multNK σ κ ρ T t) ↔
      ∀ᵐ ω ∂P, π s ω - ∫ ω', π s ω' ∂P = π0 s ω - ∫ ω', π0 s ω' ∂P := by
  have hc := swmi_nk_condExp_mult hσ hκ hT hx hxb hπ hπb h hπT hx0 hxb0 hπ' hπb0 h0 hπ0T hs hst
  have hk : 0 < lamf ρ κ σ / κ := div_pos (lamf_pos hκ hσ) hκ
  constructor
  · intro H
    filter_upwards [hc, H] with ω h1 h2
    rw [h1, div_eq_iff hg] at h2
    have h3 : lamf ρ κ σ / κ * (Real.exp (-(lamb ρ κ σ * (t - s))) *
        ((π s ω - ∫ ω', π s ω' ∂P) - (π0 s ω - ∫ ω', π0 s ω' ∂P))) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 hk.ne'
    · rcases mul_eq_zero.1 h4 with h5 | h5
      · exact absurd h5 (Real.exp_pos _).ne'
      · linarith
  · intro H
    filter_upwards [hc, H] with ω h1 h2
    rw [h1, h2, sub_self, mul_zero, mul_zero, add_zero, mul_div_cancel_left₀ _ hg]

/-- **Cochrane (2023), §20.2.5, p. 481, under uncertainty: the new-Keynesian conditional
multiplier in `(c, H)` terms.** Under the hypotheses of `swmi_nk_condExp_mult`, `g ≠ 0`, and
representations `π_s = f + e^{−λs}(c + ∫_0^s H dW)`, `π⁰_s = f⁰ + e^{−λs}(c⁰ + ∫_0^s H⁰ dW)` a.s.
on a Brownian filtration `𝓕`: `(E_s x_t − E_s x⁰_t)/g = multNK_t` almost surely iff `H = H⁰`
`dt × dP`-a.e. on `(0, s] × Ω` (by `swmi_nk_integrand_trap` both vanish on `(0, T]`, so for
`s > T` this is a condition on `(T, s]`). -/
theorem swmi_nk_condMult_iff_integrand (hB : IsPreBrownianReal W P)
    (hW : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration P W 𝓕) {σ ρ κ : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) {𝓖 : Filtration ℝ mΩ} {T u g : ℝ} (hT : 0 ≤ T) {x π x0 π0 : ℝ → Ω → ℝ}
    (hx : Regular 𝓖 x) (hxb : BddL1 P x) (hπ : Regular 𝓖 π) (hπb : BddL1 P π)
    (h : IsStochEqm σ ρ κ P 𝓖 (fun _ => 0) (trapStep u T) (trapStep g T) (fun _ _ => 0) x π)
    (hπT : π T =ᵐ[P] fun _ => 0) (hx0 : Regular 𝓖 x0) (hxb0 : BddL1 P x0)
    (hπ' : Regular 𝓖 π0) (hπb0 : BddL1 P π0)
    (h0 : IsStochEqm σ ρ κ P 𝓖 (fun _ => 0) (trapStep u T) (trapStep 0 T) (fun _ _ => 0) x0 π0)
    (hπ0T : π0 T =ᵐ[P] fun _ => 0) (hg : g ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {lam f f0 c c0 : ℝ} {H H0 : ℝ → Ω → ℝ} (hH : MRepIntegrand P 𝓕 H 0 s)
    (hH0 : MRepIntegrand P 𝓕 H0 0 s)
    (hrep : π s =ᵐ[P] fun ω => f + Real.exp (-(lam * s)) * (c + mrepInt P 𝓕 W H 0 s ω))
    (hrep0 : π0 s =ᵐ[P] fun ω => f0 + Real.exp (-(lam * s)) * (c0 + mrepInt P 𝓕 W H0 0 s ω)) :
    (∀ᵐ ω ∂P, (P[x t | 𝓖 s] ω - P[x0 t | 𝓖 s] ω) / g = multNK σ κ ρ T t) ↔
      Function.uncurry H =ᵐ[mrepMeasure P 0 s] Function.uncurry H0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  exact (swmi_nk_condMult_iff hσ hκ hT hx hxb hπ hπb h hπT hx0 hxb0 hπ' hπb0 h0 hπ0T hg hs
    hst).trans (swmi_innov_ae_eq_iff hB hW h𝓕 hH hH0 hrep hrep0)

/-- Cochrane (2023), §20.2.5, p. 481, under uncertainty: **the new-Keynesian selection forces a
zero loading during the trap.** In every regular `L¹`-bounded equilibrium with `π_T = 0` a.s.
(`T ≥ 0`) represented at `T` as `π_T = f + e^{−λT}(c + ∫_0^T H dW)` a.s. on a Brownian
filtration, `H = 0` `dt × dP`-a.e. on `(0, T] × Ω`. -/
theorem swmi_nk_integrand_trap (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) {𝓖 : Filtration ℝ mΩ}
    {T u g : ℝ} (hT : 0 ≤ T) {x π : ℝ → Ω → ℝ}
    (hx : Regular 𝓖 x) (hxb : BddL1 P x) (hπ : Regular 𝓖 π) (hπb : BddL1 P π)
    (h : IsStochEqm σ ρ κ P 𝓖 (fun _ => 0) (trapStep u T) (trapStep g T) (fun _ _ => 0) x π)
    (hπT : π T =ᵐ[P] fun _ => 0) {lam f c : ℝ} {H : ℝ → Ω → ℝ} (hH : MRepIntegrand P 𝓕 H 0 T)
    (hrep : π T =ᵐ[P] fun ω => f + Real.exp (-(lam * T)) * (c + mrepInt P 𝓕 W H 0 T ω)) :
    Function.uncurry H =ᵐ[mrepMeasure P 0 T] 0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  exact (swmi_innov_zero_iff hB hW h𝓕 hH hrep).1
    (swmi_nk_innov_zero hσ hκ hx hxb hπ hπb h hπT hT le_rfl)

/-! ## Non-vacuity -/

open Cochrane.ZeroBound.TidyR7BrownianExist Cochrane.ZeroBound.TidyR7BrownianSchauder

/-- **Cochrane (2023), §20.2.5, p. 481 (non-vacuity): in the counterexample the loadings
differ.** On bmPath at the book's calibration (`ρ = 0.05`, `σ = κ = 1`, `T = 5`, `u_r = −2%`),
the no-jump equilibria of `TidyR10StochWerningCondMult.bmPath_swcm_cex` (`g = 1` with unit
OU innovation loading, `g = 0` with none) have representations
`π_t = f(t) + e^{−λ^b t}(c + ∫_0^t H dW)` on the natural filtration with loadings `H`, `H⁰` that
are NOT equal `dt × dP`-a.e. on `(0, 1] × Ω`: by `swmi_nj_condMult_iff_integrand` this is why the
conditional multiplier at `s = 1`, `t = 2` is not `multNJ_2` almost surely. -/
theorem bmPath_swmi_nj_loadings_differ :
    ∃ H H0 : ℝ → (ℕ → ℝ) → ℝ,
      (∀ T', MRepIntegrand gaussSeq (bmFiltrationReal bmPath measurable_bmPath) H 0 T') ∧
      (∀ T', MRepIntegrand gaussSeq (bmFiltrationReal bmPath measurable_bmPath) H0 0 T') ∧
      (∀ t, 0 ≤ t → eqPi 1 1 (1 / 20) 5 (-2 / 100) 1 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 1) 1
        bmPath t =ᵐ[gaussSeq] fun ω => wPi 1 1 (1 / 20) 5 (-2 / 100) 1 0 t +
          Real.exp (-(lamb (1 / 20) 1 1 * t)) * (-wPi 1 1 (1 / 20) 5 (-2 / 100) 1 0 0 +
            mrepInt gaussSeq (bmFiltrationReal bmPath measurable_bmPath) bmPath H 0 t ω)) ∧
      (∀ t, 0 ≤ t → eqPi 1 1 (1 / 20) 5 (-2 / 100) 0 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 0) 0
        bmPath t =ᵐ[gaussSeq] fun ω => wPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 t +
          Real.exp (-(lamb (1 / 20) 1 1 * t)) * (-wPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 0 +
            mrepInt gaussSeq (bmFiltrationReal bmPath measurable_bmPath) bmPath H0 0 t ω)) ∧
      ¬ (Function.uncurry H =ᵐ[mrepMeasure gaussSeq 0 1] Function.uncurry H0) := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  obtain ⟨rxA, bxA, rπA, bπA, hA, hA0⟩ := bmPath_swcm_nj 1 1
  obtain ⟨rxB, bxB, rπB, bπB, hB', hB0⟩ := bmPath_swcm_nj 0 0
  have h2A := bddL2_eqPi isPreBrownianReal_bmPath measurable_bmPath continuous_bmPath bmPath_zero
    one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 1 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 1) 1
  have h2B := bddL2_eqPi isPreBrownianReal_bmPath measurable_bmPath continuous_bmPath bmPath_zero
    one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 0) 0
  obtain ⟨H, hH, hrep, -⟩ := swinnov_eqm_rep_natural hB measurable_bmPath continuous_bmPath
    one_pos one_pos rxA bxA rπA bπA hA (fun t ht => ((Classical.choose_spec h2A) t ht).1)
  obtain ⟨H0, hH0, hrep0, -⟩ := swinnov_eqm_rep_natural hB measurable_bmPath continuous_bmPath
    one_pos one_pos rxB bxB rπB bπB hB' (fun t ht => ((Classical.choose_spec h2B) t ht).1)
  have eA : ∀ ω, eqPi 1 1 (1 / 20) 5 (-2 / 100) 1 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 1) 1
      bmPath 0 ω = 0 := hA0
  have eB : ∀ ω, eqPi 1 1 (1 / 20) 5 (-2 / 100) 0 (piTnjg 1 1 (1 / 20) 5 (-2 / 100) 0) 0
      bmPath 0 ω = 0 := hB0
  simp only [eA, eB, integral_zero, zero_sub] at hrep hrep0
  refine ⟨H, H0, hH, hH0, hrep, hrep0, fun hHH => ?_⟩
  have hiff := swmi_nj_condMult_iff_integrand hB measurable_bmPath h𝓕 one_pos one_pos
    (by norm_num : (0 : ℝ) ≤ 5) rxA bxA rπA bπA hA (ae_of_all _ hA0) rxB bxB rπB bπB hB'
    (ae_of_all _ hB0) one_ne_zero (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)
    (hH 1) (hH0 1) (hrep 1 zero_le_one) (hrep0 1 zero_le_one)
  have hm := hiff.2 hHH
  have hb := multNJ_bounds (σ := (1 : ℝ)) (κ := 1) (ρ := 1 / 20) one_pos one_pos
    (by norm_num : (0 : ℝ) < 5) (t := 2) (by norm_num) (by norm_num)
  obtain ⟨⟨p1, -⟩, -⟩ := bmPath_swcm_cex
  refine p1.ne' (measure_mono_null (fun ω hω => ?_) (ae_iff.1 hm))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro he
  rw [div_one] at he
  linarith [hb.2]

end Cochrane.ZeroBound.TidyR11StochWerningMultInnov
