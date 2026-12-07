/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import StickyPriceFiscal.TidyR9TwoShockEq
import StickyPriceFiscal.TidyR10TwoBMCross

/-!
# Identification of the two inflation loadings `β_s`, `β_i` (5.111)

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 5, §§5.7.3–5.7.5,
pp. 169–172, (5.111): `dπ*_t − E_t dπ*_t = −β_s dε_{s,t} − β_i dε_{i,t}`, and after the
elimination of p. 172, `dδ_{π,t} = −β_s dε_{s,t} − β_i dε_{i,t}`.

With the book's two separate shocks, `dε_s = σ_s dW¹` and `dε_i = σ_i dW²` on two independent
Brownian motions (`TidyR10TwoBMExist.TwoBMFiltration`), the pair `(β_s, β_i)` is a genuine
two-dimensional object: both loadings are identified separately. With ONE motion driving both
shocks only the combination `β_sσ_s + β_iσ_i` is identified.

## Main results

* **`L²` isometry and orthogonality**: `integral_lin_incr_sq`
  (`E[(aΔW¹ + bΔW²)²] = (a² + b²)Δt`, the cross term vanishing by independence),
  `integral_lin_incr_mul_incr₁`, `integral_lin_incr_mul_incr₂` (`E[(aΔW¹ + bΔW²)ΔW¹] = aΔt`,
  `E[(aΔW¹ + bΔW²)ΔW²] = bΔt`: each loading is the covariance of the innovation with its shock).
* **Separate identification**: `loadings_unique` (if `aΔW¹ + bΔW² = a'ΔW¹ + b'ΔW²` a.s. over one
  interval of positive length then `a = a'` and `b = b'`) and the book form
  **`betas_identified`**: for `σ_s, σ_i ≠ 0`, two inflation innovations
  `−β_sσ_sΔW¹ − β_iσ_iΔW²` that agree a.s. have the same `β_s` AND the same `β_i`.
* **One motion: only the combination** — `one_motion_combination_identified`
  (`β_sσ_s + β_iσ_i` is identified) and the counterexample **`one_motion_not_identified`**
  (for `σ_s, σ_i ≠ 0` every pair `(β_s, β_i)` has a different pair, `(β_s + σ_i, β_i − σ_s)`,
  with the same innovation on every path); `one_motion_equilibrium_not_identified`: the
  single-W equilibrium of §5.7.1 is consistent with two different pairs.
* **Pathwise identification by brackets**: `crossSum_two_affine`, **`tendsto_crossSum_two`**
  (if `X = a₁W¹ + a₂W² + F` and `Y = b₁W¹ + b₂W² + G` with `F, G` of class `C¹`, then a.s.
  `Σ ΔXΔY → (a₁b₁ + a₂b₂)(t − s)` along the dyadic partitions: `dW¹dW² = 0`),
  `loadings_unique_of_paths` (the `dW¹`, `dW²` loadings of a path decomposition are unique) and,
  for the two-shock equilibrium, **`bracket_pi2_W`** (`[π, W¹] = −β_sσ_s t`, `[π, W²] = −β_iσ_i t`:
  each loading read off the inflation path).
* Non-vacuity on `twoGauss`: `twoGauss_betas_identified`, `twoGauss_bracket_pi2`; on `bmPath`:
  `bmPath_one_motion_not_identified`.
-/

namespace Cochrane.StickyPriceFiscal.TidyR9TwoShockInnovation

open Real MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.StickyPriceFiscal.TidyR7StieltjesSums Cochrane.StickyPriceFiscal.TidyR7BrownianTools
open Cochrane.StickyPriceFiscal.TidyR7BrownianQV Cochrane.StickyPriceFiscal.TidyR7ItoSums
open Cochrane.StickyPriceFiscal.TidyR7ItoBridge Cochrane.StickyPriceFiscal.TidyR7BrownianExist
open Cochrane.StickyPriceFiscal.TidyR7StieltjesCalculus
open Cochrane.StickyPriceFiscal.TidyR7StochCTPath Cochrane.StickyPriceFiscal.TidyR7StochCTBrownian
open Cochrane.StickyPriceFiscal.TidyR10TwoBMExist Cochrane.StickyPriceFiscal.TidyR10TwoBMCross
open Cochrane.StickyPriceFiscal.TidyR9TwoShockEq Cochrane.StickyPriceFiscal.CTSimple
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W W₁ W₂ : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-! ### `L²` isometry and orthogonality of the two shocks -/

/-- Cochrane (2023), (5.111), p. 169: the product of the two increments is integrable. -/
theorem integrable_cvTerm (hB₁ : IsPreBrownianReal W₁ P) (hB₂ : IsPreBrownianReal W₂ P)
    (hW₁ : ∀ t, Measurable (W₁ t)) (hW₂ : ∀ t, Measurable (W₂ t))
    (h : TwoBMFiltration P W₁ W₂ 𝓕) (u v : ℝ) : Integrable (cvTerm W₁ W₂ u v) P := by
  have : IsProbabilityMeasure P := hB₁.isGaussianProcess.isProbabilityMeasure
  exact (memLp_cvTerm hB₁ hB₂ hW₁ hW₂ h u v).integrable one_le_two

/-- **Cochrane (2023), (5.111), p. 169 (`L²` isometry with orthogonal shocks)**: for
`0 ≤ s ≤ t`, `E[(aΔW¹ + bΔW²)²] = (a² + b²)(t − s)`: the cross term `2abE[ΔW¹ΔW²]` vanishes
because the two increments are independent and centred. -/
theorem integral_lin_incr_sq (hB₁ : IsPreBrownianReal W₁ P) (hB₂ : IsPreBrownianReal W₂ P)
    (hW₁ : ∀ t, Measurable (W₁ t)) (hW₂ : ∀ t, Measurable (W₂ t))
    (h : TwoBMFiltration P W₁ W₂ 𝓕) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (a b : ℝ) :
    ∫ ω, (a * incr W₁ s t ω + b * incr W₂ s t ω) ^ 2 ∂P = (a ^ 2 + b ^ 2) * (t - s) := by
  have e : (fun ω => (a * incr W₁ s t ω + b * incr W₂ s t ω) ^ 2) = fun ω =>
      (a ^ 2 * incr W₁ s t ω ^ 2 + b ^ 2 * incr W₂ s t ω ^ 2)
        + (2 * a * b) * cvTerm W₁ W₂ s t ω := by
    funext ω
    simp only [cvTerm]
    ring
  have i1 : Integrable (fun ω => a ^ 2 * incr W₁ s t ω ^ 2) P :=
    (integrable_incr_sq hB₁ s t).const_mul _
  have i2 : Integrable (fun ω => b ^ 2 * incr W₂ s t ω ^ 2) P :=
    (integrable_incr_sq hB₂ s t).const_mul _
  have i12 : Integrable (fun ω => a ^ 2 * incr W₁ s t ω ^ 2 + b ^ 2 * incr W₂ s t ω ^ 2) P :=
    i1.add i2
  have i3 : Integrable (fun ω => (2 * a * b) * cvTerm W₁ W₂ s t ω) P :=
    (integrable_cvTerm hB₁ hB₂ hW₁ hW₂ h s t).const_mul _
  rw [e, integral_add i12 i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_incr_sq hB₁ hs hst,
    integral_incr_sq hB₂ hs hst, integral_cvTerm hB₁ hW₁ hW₂ h]
  ring

/-- **Cochrane (2023), (5.111), p. 169 (the surplus loading is a covariance)**: for
`0 ≤ s ≤ t`, `E[(aΔW¹ + bΔW²)ΔW¹] = a(t − s)`. -/
theorem integral_lin_incr_mul_incr₁ (hB₁ : IsPreBrownianReal W₁ P)
    (hB₂ : IsPreBrownianReal W₂ P) (hW₁ : ∀ t, Measurable (W₁ t))
    (hW₂ : ∀ t, Measurable (W₂ t)) (h : TwoBMFiltration P W₁ W₂ 𝓕) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (a b : ℝ) :
    ∫ ω, (a * incr W₁ s t ω + b * incr W₂ s t ω) * incr W₁ s t ω ∂P = a * (t - s) := by
  have e : (fun ω => (a * incr W₁ s t ω + b * incr W₂ s t ω) * incr W₁ s t ω) = fun ω =>
      a * incr W₁ s t ω ^ 2 + b * cvTerm W₁ W₂ s t ω := by
    funext ω
    simp only [cvTerm]
    ring
  rw [e, integral_add ((integrable_incr_sq hB₁ s t).const_mul _)
      ((integrable_cvTerm hB₁ hB₂ hW₁ hW₂ h s t).const_mul _), integral_const_mul,
    integral_const_mul, integral_incr_sq hB₁ hs hst, integral_cvTerm hB₁ hW₁ hW₂ h]
  ring

/-- **Cochrane (2023), (5.111), p. 169 (the monetary loading is a covariance)**: for
`0 ≤ s ≤ t`, `E[(aΔW¹ + bΔW²)ΔW²] = b(t − s)`. -/
theorem integral_lin_incr_mul_incr₂ (hB₁ : IsPreBrownianReal W₁ P)
    (hB₂ : IsPreBrownianReal W₂ P) (hW₁ : ∀ t, Measurable (W₁ t))
    (hW₂ : ∀ t, Measurable (W₂ t)) (h : TwoBMFiltration P W₁ W₂ 𝓕) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (a b : ℝ) :
    ∫ ω, (a * incr W₁ s t ω + b * incr W₂ s t ω) * incr W₂ s t ω ∂P = b * (t - s) := by
  have e : (fun ω => (a * incr W₁ s t ω + b * incr W₂ s t ω) * incr W₂ s t ω) = fun ω =>
      a * cvTerm W₁ W₂ s t ω + b * incr W₂ s t ω ^ 2 := by
    funext ω
    simp only [cvTerm]
    ring
  rw [e, integral_add ((integrable_cvTerm hB₁ hB₂ hW₁ hW₂ h s t).const_mul _)
      ((integrable_incr_sq hB₂ s t).const_mul _), integral_const_mul,
    integral_const_mul, integral_incr_sq hB₂ hs hst, integral_cvTerm hB₁ hW₁ hW₂ h]
  ring

/-! ### Separate identification -/

/-- **Cochrane (2023), (5.111), p. 169: the two loadings are separately identified.** For
`0 ≤ s < t`, if `aΔW¹ + bΔW² = a'ΔW¹ + b'ΔW²` almost surely, then `a = a'` and `b = b'`
(from `integral_lin_incr_sq`: the difference has second moment
`((a − a')² + (b − b')²)(t − s)`). -/
theorem loadings_unique (hB₁ : IsPreBrownianReal W₁ P) (hB₂ : IsPreBrownianReal W₂ P)
    (hW₁ : ∀ t, Measurable (W₁ t)) (hW₂ : ∀ t, Measurable (W₂ t))
    (h : TwoBMFiltration P W₁ W₂ 𝓕) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) {a b a' b' : ℝ}
    (heq : (fun ω => a * incr W₁ s t ω + b * incr W₂ s t ω)
      =ᵐ[P] fun ω => a' * incr W₁ s t ω + b' * incr W₂ s t ω) : a = a' ∧ b = b' := by
  have hI := integral_lin_incr_sq hB₁ hB₂ hW₁ hW₂ h hs hst.le (a - a') (b - b')
  have hz : (fun ω => ((a - a') * incr W₁ s t ω + (b - b') * incr W₂ s t ω) ^ 2) =ᵐ[P] 0 := by
    filter_upwards [heq] with ω hω
    simp only [Pi.zero_apply]
    have : (a - a') * incr W₁ s t ω + (b - b') * incr W₂ s t ω = 0 := by linarith
    rw [this]
    ring
  rw [integral_congr_ae hz] at hI
  simp only [Pi.zero_apply, integral_zero] at hI
  have hpos : 0 < t - s := by linarith
  have h0 : (a - a') ^ 2 + (b - b') ^ 2 = 0 := by
    rcases mul_eq_zero.1 hI.symm with h1 | h1
    · exact h1
    · linarith
  have h1 : (a - a') ^ 2 = 0 := by nlinarith [sq_nonneg (a - a'), sq_nonneg (b - b')]
  have h2 : (b - b') ^ 2 = 0 := by nlinarith [sq_nonneg (a - a'), sq_nonneg (b - b')]
  exact ⟨by linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h1],
    by linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h2]⟩

/-- **Cochrane (2023), (5.111), pp. 169–172, with the book's separate shocks: `β_s` and `β_i`
are separately identified.** Let `dε_s = σ_s dW¹`, `dε_i = σ_i dW²` with `σ_s, σ_i ≠ 0`. If the
inflation innovations `−β_sσ_sΔW¹ − β_iσ_iΔW²` and `−β'_sσ_sΔW¹ − β'_iσ_iΔW²` over some
`[s, t]`, `0 ≤ s < t`, agree almost surely, then `β_s = β'_s` and `β_i = β'_i`. -/
theorem betas_identified (hB₁ : IsPreBrownianReal W₁ P) (hB₂ : IsPreBrownianReal W₂ P)
    (hW₁ : ∀ t, Measurable (W₁ t)) (hW₂ : ∀ t, Measurable (W₂ t))
    (h : TwoBMFiltration P W₁ W₂ 𝓕) {σs σi : ℝ} (hσs : σs ≠ 0) (hσi : σi ≠ 0) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) {βs βi βs' βi' : ℝ}
    (heq : (fun ω => -(βs * σs) * incr W₁ s t ω - βi * σi * incr W₂ s t ω)
      =ᵐ[P] fun ω => -(βs' * σs) * incr W₁ s t ω - βi' * σi * incr W₂ s t ω) :
    βs = βs' ∧ βi = βi' := by
  have heq' : (fun ω => -(βs * σs) * incr W₁ s t ω + -(βi * σi) * incr W₂ s t ω)
      =ᵐ[P] fun ω => -(βs' * σs) * incr W₁ s t ω + -(βi' * σi) * incr W₂ s t ω := by
    filter_upwards [heq] with ω hω
    linarith
  obtain ⟨h1, h2⟩ := loadings_unique hB₁ hB₂ hW₁ hW₂ h hs hst heq'
  refine ⟨mul_right_cancel₀ hσs (by linarith), mul_right_cancel₀ hσi (by linarith)⟩

/-! ### One motion: only the combination is identified -/

/-- Cochrane (2023), (5.111), p. 169, with one motion: a single loading is identified. For
`0 ≤ s < t`, `cΔW = c'ΔW` a.s. implies `c = c'` (`E[(ΔW)²] = t − s > 0`). -/
theorem single_loading_unique (hB : IsPreBrownianReal W P) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    {c c' : ℝ} (heq : (fun ω => c * incr W s t ω) =ᵐ[P] fun ω => c' * incr W s t ω) :
    c = c' := by
  have hI := integral_incr_sq (P := P) hB hs hst.le
  have hz : (fun ω => (c - c') ^ 2 * incr W s t ω ^ 2) =ᵐ[P] 0 := by
    filter_upwards [heq] with ω hω
    simp only [Pi.zero_apply]
    have : (c - c') * incr W s t ω = 0 := by linarith
    calc (c - c') ^ 2 * incr W s t ω ^ 2 = ((c - c') * incr W s t ω) ^ 2 := by ring
      _ = 0 := by rw [this]; ring
  have h0 := integral_congr_ae hz
  rw [integral_const_mul, hI] at h0
  simp only [Pi.zero_apply, integral_zero] at h0
  have hpos : 0 < t - s := by linarith
  have : (c - c') ^ 2 = 0 := by
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact h1
    · linarith
  linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this]

/-- **Cochrane (2023), (5.111), p. 169, with ONE motion driving both shocks
(`dε_s = σ_s dW`, `dε_i = σ_i dW`): only `β_sσ_s + β_iσ_i` is identified.** If the two
innovations agree a.s. over `[s, t]`, `0 ≤ s < t`, then `β_sσ_s + β_iσ_i = β'_sσ_s + β'_iσ_i`. -/
theorem one_motion_combination_identified (hB : IsPreBrownianReal W P) {σs σi : ℝ} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) {βs βi βs' βi' : ℝ}
    (heq : (fun ω => -(βs * σs) * incr W s t ω - βi * σi * incr W s t ω)
      =ᵐ[P] fun ω => -(βs' * σs) * incr W s t ω - βi' * σi * incr W s t ω) :
    βs * σs + βi * σi = βs' * σs + βi' * σi := by
  have heq' : (fun ω => (-(βs * σs + βi * σi)) * incr W s t ω)
      =ᵐ[P] fun ω => (-(βs' * σs + βi' * σi)) * incr W s t ω := by
    filter_upwards [heq] with ω hω
    linarith
  linarith [single_loading_unique hB hs hst heq']

/-- **Cochrane (2023), (5.111), p. 169: with ONE motion `β_s` and `β_i` are NOT separately
identified (counterexample).** For `σ_s, σ_i ≠ 0` and every pair `(β_s, β_i)`, the different
pair `(β_s + σ_i, β_i − σ_s)` gives the same inflation innovation
`−β_sσ_sΔW − β_iσ_iΔW` on every path of every process `W`. So the two-shock setup is what the
book's two separate loadings need. -/
theorem one_motion_not_identified {σs σi : ℝ} (hσs : σs ≠ 0) (βs βi : ℝ) :
    (βs + σi, βi - σs) ≠ (βs, βi) ∧ ∀ (W : ℝ≥0 → Ω → ℝ) (s t : ℝ) (ω : Ω),
      -((βs + σi) * σs) * incr W s t ω - (βi - σs) * σi * incr W s t ω
        = -(βs * σs) * incr W s t ω - βi * σi * incr W s t ω := by
  refine ⟨fun he => hσs ?_, fun _ _ _ _ => by ring⟩
  have := congrArg Prod.snd he
  simp only at this
  linarith

/-- **Cochrane (2023), §5.7.1 and (5.111), pp. 164–172 (the single-W equilibrium cannot tell the
two loadings apart)**: in the equilibrium of `TidyR7StochCTBrownian` with both shocks on one
motion `W` (`r ≠ 0`, `κ, σ > 0`, `σ_s ≠ 0`), the inflation innovation is
`−β_sσ_sΔW − β_iσ_iΔW` on every path BOTH for `(β_s, β_i) = (betaS, betaI)` and for the
different pair `(betaS + σ_i, betaI − σ_s)`. -/
theorem one_motion_equilibrium_not_identified {r σ κ ρ σi σs : ℝ} (hr : r ≠ 0) (hκ : 0 < κ)
    (hσ : 0 < σ) (hσs : σs ≠ 0) (hcont : ∀ ω, Continuous fun t => W t ω) (t T : ℝ) (ω : Ω) :
    (piProc r σ κ ρ σi σs W T ω - piProc r σ κ ρ σi σs W t ω
      - (∫ u in t..T, (ρ * piProc r σ κ ρ σi σs W u ω - κ * xProc r σ κ ρ σi σs W u ω))
      = -(betaS r σ κ ρ * σs) * incr W t T ω - betaI * σi * incr W t T ω) ∧
    (piProc r σ κ ρ σi σs W T ω - piProc r σ κ ρ σi σs W t ω
      - (∫ u in t..T, (ρ * piProc r σ κ ρ σi σs W u ω - κ * xProc r σ κ ρ σi σs W u ω))
      = -((betaS r σ κ ρ + σi) * σs) * incr W t T ω - (betaI - σs) * σi * incr W t T ω) ∧
    (betaS r σ κ ρ + σi, betaI - σs) ≠ (betaS r σ κ ρ, betaI) := by
  have h1 : piProc r σ κ ρ σi σs W T ω - piProc r σ κ ρ σi σs W t ω
      - (∫ u in t..T, (ρ * piProc r σ κ ρ σi σs W u ω - κ * xProc r σ κ ρ σi σs W u ω))
      = -(betaS r σ κ ρ * σs) * incr W t T ω - betaI * σi * incr W t T ω := by
    have := (pi2Proc_same (W := W) (r := r) (σ := σ) (κ := κ) (ρ := ρ) (σi := σi) (σs := σs))
    have hx := (x2Proc_same (W := W) (r := r) (σ := σ) (κ := κ) (ρ := ρ) (σi := σi) (σs := σs))
    have e := inflation_innovation_5_111 (W₁ := W) (W₂ := W) (σi := σi) (σs := σs) (ρ := ρ) hr hκ
      hσ hcont hcont t T ω
    rw [this, hx] at e
    exact e
  obtain ⟨hne, hall⟩ := one_motion_not_identified (Ω := Ω) (σi := σi) hσs (betaS r σ κ ρ) betaI
  exact ⟨h1, h1.trans (hall W t T ω).symm, hne⟩

/-! ### Pathwise identification by quadratic covariation -/

/-- Cochrane (2023), (5.111), p. 169, and A1 §1.6: the cross sum of two paths that load on two
motions, expanded into its nine bilinear pieces. -/
theorem crossSum_two_affine {s t : ℝ} (p : Partition s t) (a₁ a₂ b₁ b₂ : ℝ)
    (w₁ w₂ F G : ℝ → ℝ) :
    crossSum p (fun u => a₁ * w₁ u + a₂ * w₂ u + F u) (fun u => b₁ * w₁ u + b₂ * w₂ u + G u)
      = a₁ * b₁ * crossSum p w₁ w₁ + a₂ * b₂ * crossSum p w₂ w₂
        + (a₁ * b₂ + a₂ * b₁) * crossSum p w₁ w₂ + a₁ * crossSum p w₁ G
        + a₂ * crossSum p w₂ G + b₁ * crossSum p F w₁ + b₂ * crossSum p F w₂
        + crossSum p F G := by
  simp only [crossSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Cochrane (2023), A1 §1.6: the cross variation sum of `TidyR10TwoBMCross` is the cross sum of
the two paths read on `ℝ`. -/
theorem cvSum_eq_crossSum {s t : ℝ} (p : Partition s t) (ω : Ω) :
    cvSum W₁ W₂ p ω = crossSum p (fun u => bmReal W₁ u ω) (fun u => bmReal W₂ u ω) := by
  simp only [cvSum, cvTerm, crossSum, incr]

/-- **Cochrane (2023), (5.111), pp. 169–172, and A1 §1.6 (brackets with two independent
shocks).** If on every path `X = a₁W¹ + a₂W² + F` and `Y = b₁W¹ + b₂W² + G` with `F, G` of
class `C¹` (continuous derivatives), then for `0 ≤ s < t`, a.s. along the dyadic partitions of
`[s, t]`, `Σ ΔX_iΔY_i → (a₁b₁ + a₂b₂)(t − s)`: `(dW¹)² = (dW²)² = dt` and `dW¹dW² = 0`.
The two-motion form of `TidyR8StochKernel.tendsto_crossSum_affine`. -/
theorem tendsto_crossSum_two (hB₁ : IsPreBrownianReal W₁ P) (hB₂ : IsPreBrownianReal W₂ P)
    (hW₁ : ∀ t, Measurable (W₁ t)) (hW₂ : ∀ t, Measurable (W₂ t))
    (h : TwoBMFiltration P W₁ W₂ 𝓕) (hcont₁ : ∀ ω, Continuous fun t => W₁ t ω)
    (hcont₂ : ∀ ω, Continuous fun t => W₂ t ω) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (a₁ a₂ b₁ b₂ : ℝ) {F G F' G' : Ω → ℝ → ℝ} (hF : ∀ ω x, HasDerivAt (F ω) (F' ω x) x)
    (hF' : ∀ ω, Continuous (F' ω)) (hG : ∀ ω x, HasDerivAt (G ω) (G' ω x) x)
    (hG' : ∀ ω, Continuous (G' ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun k => crossSum (dyadic hst k)
      (fun u => a₁ * bmReal W₁ u ω + a₂ * bmReal W₂ u ω + F ω u)
      (fun u => b₁ * bmReal W₁ u ω + b₂ * bmReal W₂ u ω + G ω u))
      atTop (𝓝 ((a₁ * b₁ + a₂ * b₂) * (t - s))) := by
  filter_upwards [ae_tendsto_qvSum_dyadic hB₁ hW₁ hs hst, ae_tendsto_qvSum_dyadic hB₂ hW₂ hs hst,
    ae_tendsto_cvSum_dyadic hB₁ hB₂ hW₁ hW₂ h hs hst] with ω q1 q2 q12
  have hw₁ := continuous_bmReal (hcont₁ ω)
  have hw₂ := continuous_bmReal (hcont₂ ω)
  have hFc : Continuous (F ω) := continuous_iff_continuousAt.2 fun x => (hF ω x).continuousAt
  have hm := tendsto_mesh_dyadic hst
  have hGbv := bv_of_hasDerivAt (hG ω) (hG' ω) hst.le
  have hFbv := bv_of_hasDerivAt (hF ω) (hF' ω) hst.le
  have t1 := tendsto_crossSum_zero_of_continuousOn hw₁.continuousOn hGbv _ hm
  have t2 := tendsto_crossSum_zero_of_continuousOn hw₂.continuousOn hGbv _ hm
  have t3 := tendsto_crossSum_zero_of_continuousOn hw₁.continuousOn hFbv _ hm
  have t4 := tendsto_crossSum_zero_of_continuousOn hw₂.continuousOn hFbv _ hm
  have t5 := tendsto_crossSum_zero_of_continuousOn hFc.continuousOn hGbv _ hm
  simp_rw [qvSum_eq_crossSum] at q1 q2
  simp_rw [cvSum_eq_crossSum] at q12
  have hlim := (((((((q1.const_mul (a₁ * b₁)).add (q2.const_mul (a₂ * b₂))).add
    (q12.const_mul (a₁ * b₂ + a₂ * b₁))).add (t1.const_mul a₁)).add (t2.const_mul a₂)).add
    ((t3.const_mul b₁).congr fun k => by rw [crossSum_comm])).add
    ((t4.const_mul b₂).congr fun k => by rw [crossSum_comm])).add t5
  have e : a₁ * b₁ * (t - s) + a₂ * b₂ * (t - s) + (a₁ * b₂ + a₂ * b₁) * 0 + a₁ * 0 + a₂ * 0
      + b₁ * 0 + b₂ * 0 + 0 = (a₁ * b₁ + a₂ * b₂) * (t - s) := by ring
  rw [e] at hlim
  refine hlim.congr fun k => ?_
  rw [crossSum_two_affine]

/-- **Cochrane (2023), (5.111), p. 169 (the loadings of a path decomposition are unique).** If
almost every path has, on `[0, 1]`, two decompositions `a₁W¹ + a₂W² + F = a'₁W¹ + a'₂W² + F'`
with `F, F'` of class `C¹`, then `a₁ = a'₁` and `a₂ = a'₂`: the bracket with `W¹` (resp. `W²`)
reads off the first (resp. second) loading on almost every path. -/
theorem loadings_unique_of_paths (hB₁ : IsPreBrownianReal W₁ P) (hB₂ : IsPreBrownianReal W₂ P)
    (hW₁ : ∀ t, Measurable (W₁ t)) (hW₂ : ∀ t, Measurable (W₂ t))
    (h : TwoBMFiltration P W₁ W₂ 𝓕) (hcont₁ : ∀ ω, Continuous fun t => W₁ t ω)
    (hcont₂ : ∀ ω, Continuous fun t => W₂ t ω) {a₁ a₂ a₁' a₂' : ℝ} {F F' D D' : Ω → ℝ → ℝ}
    (hF : ∀ ω x, HasDerivAt (F ω) (D ω x) x) (hD : ∀ ω, Continuous (D ω))
    (hF' : ∀ ω x, HasDerivAt (F' ω) (D' ω x) x) (hD' : ∀ ω, Continuous (D' ω))
    (heq : ∀ᵐ ω ∂P, ∀ u ∈ Set.Icc (0 : ℝ) 1, a₁ * bmReal W₁ u ω + a₂ * bmReal W₂ u ω + F ω u
      = a₁' * bmReal W₁ u ω + a₂' * bmReal W₂ u ω + F' ω u) : a₁ = a₁' ∧ a₂ = a₂' := by
  have : IsProbabilityMeasure P := hB₁.isGaussianProcess.isProbabilityMeasure
  have h01 : (0 : ℝ) < 1 := one_pos
  have k1 := tendsto_crossSum_two hB₁ hB₂ hW₁ hW₂ h hcont₁ hcont₂ le_rfl h01 a₁ a₂ 1 0
    hF hD (G := fun _ _ => 0) (G' := fun _ _ => 0) (fun _ _ => hasDerivAt_const _ _)
    (fun _ => continuous_const)
  have k1' := tendsto_crossSum_two hB₁ hB₂ hW₁ hW₂ h hcont₁ hcont₂ le_rfl h01 a₁' a₂' 1 0
    hF' hD' (G := fun _ _ => 0) (G' := fun _ _ => 0) (fun _ _ => hasDerivAt_const _ _)
    (fun _ => continuous_const)
  have k2 := tendsto_crossSum_two hB₁ hB₂ hW₁ hW₂ h hcont₁ hcont₂ le_rfl h01 a₁ a₂ 0 1
    hF hD (G := fun _ _ => 0) (G' := fun _ _ => 0) (fun _ _ => hasDerivAt_const _ _)
    (fun _ => continuous_const)
  have k2' := tendsto_crossSum_two hB₁ hB₂ hW₁ hW₂ h hcont₁ hcont₂ le_rfl h01 a₁' a₂' 0 1
    hF' hD' (G := fun _ _ => 0) (G' := fun _ _ => 0) (fun _ _ => hasDerivAt_const _ _)
    (fun _ => continuous_const)
  obtain ⟨ω, he, l1, l1', l2, l2'⟩ := (heq.and (k1.and (k1'.and (k2.and k2')))).exists
  have hc : ∀ (g : ℝ → ℝ) k, crossSum (dyadic h01 k)
      (fun u => a₁ * bmReal W₁ u ω + a₂ * bmReal W₂ u ω + F ω u) g
      = crossSum (dyadic h01 k) (fun u => a₁' * bmReal W₁ u ω + a₂' * bmReal W₂ u ω + F' ω u) g :=
    fun g k => Finset.sum_congr rfl fun i hi => by
      have hi' := Finset.mem_range.1 hi
      simp only []
      rw [he _ (t_mem _ hi'.le), he _ (t_mem _ hi')]
  simp only [hc] at l1 l2
  have u1 := tendsto_nhds_unique l1 l1'
  have u2 := tendsto_nhds_unique l2 l2'
  constructor
  · linarith
  · linarith

/-- Cochrane (2023), §5.7.1, p. 166: the inflation path of the two-shock equilibrium as
`A W¹ + σ_i W² + F` with `F = −A(W¹ − Y¹)` of class `C¹`, `A = fiscalLoad` (on every path). -/
theorem pi2Proc_decomp {r σ κ ρ σi σs : ℝ} (u : ℝ) (ω : Ω) :
    pi2Proc W₁ W₂ r σ κ ρ σi σs u ω = fiscalLoad r σ κ ρ σs * bmReal W₁ u ω
      + σi * bmReal W₂ u ω + -(fiscalLoad r σ κ ρ σs) * (bmReal W₁ u ω
        - ouNoise (lam2 ρ κ σ) (fun v => bmReal W₁ v ω) u) := by
  simp only [pi2Proc, piProc, piPath, fiscalLoad]
  ring

/-- **Cochrane (2023), (5.111), pp. 169–172, in the two-shock equilibrium: each loading is the
bracket of inflation with its own shock.** For `r ≠ 0`, `0 ≤ s < t`, a.s. along the dyadic
partitions `Σ ΔπΔW¹ → −β_sσ_s(t − s)` and `Σ ΔπΔW² → −β_iσ_i(t − s)`, with
`β_s = betaS`, `β_i = betaI`. -/
theorem bracket_pi2_W (hB₁ : IsPreBrownianReal W₁ P) (hB₂ : IsPreBrownianReal W₂ P)
    (hW₁ : ∀ t, Measurable (W₁ t)) (hW₂ : ∀ t, Measurable (W₂ t))
    (h : TwoBMFiltration P W₁ W₂ 𝓕) (hcont₁ : ∀ ω, Continuous fun t => W₁ t ω)
    (hcont₂ : ∀ ω, Continuous fun t => W₂ t ω) {r σ κ ρ σi σs : ℝ} (hr : r ≠ 0) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) :
    ∀ᵐ ω ∂P, Tendsto (fun k => crossSum (dyadic hst k)
        (fun u => pi2Proc W₁ W₂ r σ κ ρ σi σs u ω) (fun u => bmReal W₁ u ω))
        atTop (𝓝 (-(betaS r σ κ ρ * σs) * (t - s))) ∧
      Tendsto (fun k => crossSum (dyadic hst k)
        (fun u => pi2Proc W₁ W₂ r σ κ ρ σi σs u ω) (fun u => bmReal W₂ u ω))
        atTop (𝓝 (-(betaI * σi) * (t - s))) := by
  set A := fiscalLoad r σ κ ρ σs
  set F : Ω → ℝ → ℝ := fun ω u => -A * (bmReal W₁ u ω
    - ouNoise (lam2 ρ κ σ) (fun v => bmReal W₁ v ω) u)
  set F' : Ω → ℝ → ℝ := fun ω u => -A * (lam2 ρ κ σ
    * ouNoise (lam2 ρ κ σ) (fun v => bmReal W₁ v ω) u)
  have hF : ∀ ω x, HasDerivAt (F ω) (F' ω x) x := fun ω x =>
    (hasDerivAt_sub_ouNoise (lam2 ρ κ σ) (continuous_bmReal (hcont₁ ω)) x).const_mul (-A)
  have hF' : ∀ ω, Continuous (F' ω) := fun ω =>
    ((continuous_ouNoise (lam2 ρ κ σ) (continuous_bmReal (hcont₁ ω))).const_mul _).const_mul _
  have k1 := tendsto_crossSum_two hB₁ hB₂ hW₁ hW₂ h hcont₁ hcont₂ hs hst A σi 1 0 hF hF'
    (G := fun _ _ => 0) (G' := fun _ _ => 0) (fun _ _ => hasDerivAt_const _ _)
    (fun _ => continuous_const)
  have k2 := tendsto_crossSum_two hB₁ hB₂ hW₁ hW₂ h hcont₁ hcont₂ hs hst A σi 0 1 hF hF'
    (G := fun _ _ => 0) (G' := fun _ _ => 0) (fun _ _ => hasDerivAt_const _ _)
    (fun _ => continuous_const)
  filter_upwards [k1, k2] with ω l1 l2
  have hπ : (fun u => pi2Proc W₁ W₂ r σ κ ρ σi σs u ω)
      = fun u => A * bmReal W₁ u ω + σi * bmReal W₂ u ω + F ω u :=
    funext fun u => pi2Proc_decomp u ω
  have hw1 : (fun u => bmReal W₁ u ω) = fun u => 1 * bmReal W₁ u ω + 0 * bmReal W₂ u ω
      + (fun (_ : Ω) (_ : ℝ) => (0 : ℝ)) ω u := funext fun u => by ring
  have hw2 : (fun u => bmReal W₂ u ω) = fun u => 0 * bmReal W₁ u ω + 1 * bmReal W₂ u ω
      + (fun (_ : Ω) (_ : ℝ) => (0 : ℝ)) ω u := funext fun u => by ring
  have hA : A = -(betaS r σ κ ρ * σs) := fiscalLoad_eq_betaS hr
  refine ⟨?_, ?_⟩
  · rw [hπ, hw1]
    convert l1 using 2
    rw [hA]
    ring
  · rw [hπ, hw2]
    convert l2 using 2
    simp only [betaI]
    ring

/-! ### Non-vacuity -/

/-- **Cochrane (2023), (5.111), pp. 169–172 (non-vacuity on `twoGauss`)**: on the constructed
pair `bmPath₁`, `bmPath₂`, for `σ_s, σ_i ≠ 0`, the inflation innovation over `[0, 1]`
determines both loadings. -/
theorem twoGauss_betas_identified {σs σi : ℝ} (hσs : σs ≠ 0) (hσi : σi ≠ 0) {βs βi βs' βi' : ℝ}
    (heq : (fun ω => -(βs * σs) * incr bmPath₁ 0 1 ω - βi * σi * incr bmPath₂ 0 1 ω)
      =ᵐ[twoGauss] fun ω => -(βs' * σs) * incr bmPath₁ 0 1 ω - βi' * σi * incr bmPath₂ 0 1 ω) :
    βs = βs' ∧ βi = βi' :=
  betas_identified isBrownianReal_bmPath₁.toIsPreBrownianReal
    isBrownianReal_bmPath₂.toIsPreBrownianReal measurable_bmPath₁ measurable_bmPath₂
    twoBMFiltration_bmPath_isTwoBM hσs hσi le_rfl one_pos heq

/-- **Cochrane (2023), (5.111), pp. 169–172 (non-vacuity of `bracket_pi2_W` on `twoGauss`)**: in
the two-shock equilibrium on `bmPath₁`, `bmPath₂` (`r ≠ 0`), a.s. the dyadic brackets of
inflation over `[0, 1]` with `W¹` and `W²` converge to `−β_sσ_s` and `−β_iσ_i`. -/
theorem twoGauss_bracket_pi2 {r σ κ ρ σi σs : ℝ} (hr : r ≠ 0) :
    ∀ᵐ ω ∂twoGauss, Tendsto (fun k => crossSum (dyadic one_pos k)
        (fun u => pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs u ω) (fun u => bmReal bmPath₁ u ω))
        atTop (𝓝 (-(betaS r σ κ ρ * σs) * (1 - 0))) ∧
      Tendsto (fun k => crossSum (dyadic one_pos k)
        (fun u => pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs u ω) (fun u => bmReal bmPath₂ u ω))
        atTop (𝓝 (-(betaI * σi) * (1 - 0))) :=
  bracket_pi2_W isBrownianReal_bmPath₁.toIsPreBrownianReal
    isBrownianReal_bmPath₂.toIsPreBrownianReal measurable_bmPath₁ measurable_bmPath₂
    twoBMFiltration_bmPath_isTwoBM (fun ω => continuous_bmPath ω.1)
    (fun ω => continuous_bmPath ω.2) hr le_rfl one_pos

/-- **Cochrane (2023), (5.111), p. 169 (non-vacuity of the one-motion counterexample on
`bmPath`)**: in the single-W equilibrium on the constructed motion (`r ≠ 0`, `κ, σ > 0`,
`σ_s ≠ 0`), two different pairs `(β_s, β_i)` give the same inflation innovation on every
path. -/
theorem bmPath_one_motion_not_identified {r σ κ ρ σi σs : ℝ} (hr : r ≠ 0) (hκ : 0 < κ)
    (hσ : 0 < σ) (hσs : σs ≠ 0) (t T : ℝ) (ω : ℕ → ℝ) :
    (piProc r σ κ ρ σi σs bmPath T ω - piProc r σ κ ρ σi σs bmPath t ω
      - (∫ u in t..T, (ρ * piProc r σ κ ρ σi σs bmPath u ω
        - κ * xProc r σ κ ρ σi σs bmPath u ω))
      = -(betaS r σ κ ρ * σs) * incr bmPath t T ω - betaI * σi * incr bmPath t T ω) ∧
    (piProc r σ κ ρ σi σs bmPath T ω - piProc r σ κ ρ σi σs bmPath t ω
      - (∫ u in t..T, (ρ * piProc r σ κ ρ σi σs bmPath u ω
        - κ * xProc r σ κ ρ σi σs bmPath u ω))
      = -((betaS r σ κ ρ + σi) * σs) * incr bmPath t T ω
        - (betaI - σs) * σi * incr bmPath t T ω) ∧
    (betaS r σ κ ρ + σi, betaI - σs) ≠ (betaS r σ κ ρ, betaI) :=
  one_motion_equilibrium_not_identified hr hκ hσ hσs continuous_bmPath t T ω

end Cochrane.StickyPriceFiscal.TidyR9TwoShockInnovation
