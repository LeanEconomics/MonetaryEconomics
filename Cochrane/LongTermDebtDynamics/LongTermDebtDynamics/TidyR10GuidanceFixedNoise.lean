/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LongTermDebtDynamics.TidyR10GuidanceGBM
import LongTermDebtDynamics.TidyR9GuidancePositiveBM

/-!
# Does a positive noise of fixed size force a random rate?

Cochrane (2023), *The Fiscal Theory of the Price Level*, Online Appendix A1, §1.2.1,
pp. 559–561 (the forward-guidance formula of p. 561), under uncertainty.

TidyR9GuidancePositiveBM stated in text that "a positive noise of fixed size on an unbounded
horizon forces a random rate". With a known constant rate `r` the deflated discount factor
`Z_t = e^{rt}Λ_t` is a martingale; write its noise as `Z_t = Z_0 + ∫_0^t G dW` (the diffusion of
`Λ` is `H = e^{−rt}G`). The precise answers proved here:

* **As stated, the claim is false** (`gbm_fixed_noise`): the geometric Brownian motion
  `Λ_t = e^{−rt}exp(σW_t − σ²t/2)` is positive at every date and state, has the known rate `r`
  (`gbm_known_rate`), and its noise has fixed relative size `σ` and mean-square size
  `E[G_u²] = σ²e^{σ²u} ≥ σ²` on the unbounded horizon `[0, ∞)`.
* **The true statement needs a bounded discount factor** (`not_bounded_of_fixed_noise`): with a
  known rate, if `E[G_u²] ≥ c > 0` for all `u ≥ 0`, then `e^{rt}Λ_t` is not bounded:
  `∫_0^t E[G_u²] du = E[(Z_t − Z_0)²] ≤ 4K²` when `|Z| ≤ K` (`integral_noise_sq_le`). So a
  noise of fixed size in a band (`Λ_t = D(t)(c + N_t)` with `N` bounded, which is what positivity
  of `1 + κN` asks for) is possible with a known rate only up to the horizon `4K²/c`; the GBM
  escapes because `e^{rt}Λ_t` is unbounded (it is positive but not bounded above).
* **The text's case** (`sinSDF_not_known_rate`, `sinSDF_not_sdfPieceMS`):
  `Λ_t = D(t)(c + sin W_t)`, `c > 1`, `D > 0` deterministic (positive, bounded, noise of fixed
  size) has random bond prices `E_sΛ_u/Λ_s` for every `0 < s < u`, so on no interval `[s, u]`
  is it a discount factor with a deterministic rate, whatever its diffusion.
-/

namespace Cochrane.LongTermDebtDynamics.TidyR10GuidanceFixedNoise

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.LongTermDebtDynamics.TidyR7BrownianExist
  Cochrane.LongTermDebtDynamics.TidyR7BrownianSchauder
  Cochrane.LongTermDebtDynamics.TidyR7BrownianTools
  Cochrane.LongTermDebtDynamics.TidyR7BrownianQV Cochrane.LongTermDebtDynamics.TidyR7ItoIntegral
  Cochrane.LongTermDebtDynamics.TidyR7ItoUnbounded Cochrane.LongTermDebtDynamics.TidyR7ItoBondStep
  Cochrane.LongTermDebtDynamics.TidyR8MonetarismItoDom
  Cochrane.LongTermDebtDynamics.TidyR10DoobFubini Cochrane.LongTermDebtDynamics.TidyR10DoobMSVersion
  Cochrane.LongTermDebtDynamics.TidyR12SDEGBM
  Cochrane.LongTermDebtDynamics.TidyR7GuidanceSDF
  Cochrane.LongTermDebtDynamics.TidyR7GuidanceItoBM
  Cochrane.LongTermDebtDynamics.TidyR9GuidancePositiveBM
  Cochrane.LongTermDebtDynamics.TidyR10GuidanceSDFMS
  Cochrane.LongTermDebtDynamics.TidyR10GuidanceGBM
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-! ## A known rate: the deflated discount factor is a stochastic integral -/

/-- **Cochrane (2023), Online Appendix §A1.2.1, pp. 559–561: a deflated discount factor that is
a stochastic integral has the bond prices of the known rate `r`.** If `G` is mean-square
continuous on every `[0, t]` and `Z_t = Z_0 + ∫_0^t G dW` a.s. for every `t ≥ 0` (`Z_0`
integrable and known at `0`), then `Λ_t = e^{−rt}Z_t` has `E_s Λ_u = e^{−r(u−s)} Λ_s` a.s. for
`0 ≤ s ≤ u` (`TidyR10DoobMSVersion.martingale_itoInt_ms`). -/
theorem known_rate_condExp (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {Z G : ℝ → Ω → ℝ} (hG : ∀ t, MSIntegrand P 𝓕 G 0 t)
    (hZ : ∀ t, 0 ≤ t → Z t =ᵐ[P] fun ω => Z 0 ω + itoInt P 𝓕 W G 0 t ω)
    (hZ0 : StronglyMeasurable[𝓕 0] (Z 0)) (hZ0i : Integrable (Z 0) P) (r : ℝ) {s u : ℝ}
    (hs : 0 ≤ s) (hsu : s ≤ u) :
    P[fun ω => Real.exp (-r * u) * Z u ω | 𝓕 s] =ᵐ[P]
      fun ω => Real.exp (-r * (u - s)) * (Real.exp (-r * s) * Z s ω) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hM := martingale_itoInt_ms hB hW h𝓕 le_rfl hG
  have hIu : Integrable (itoInt P 𝓕 W G 0 u) P :=
    (memLp_itoInt_ms hB hW h𝓕 le_rfl (hG u)).integrable one_le_two
  have h1 := condExp_congr_ae (m := 𝓕 s) (hZ u (hs.trans hsu))
  have h2 := condExp_add (m := 𝓕 s) hZ0i hIu
  have h3 : P[Z 0 | 𝓕 s] = Z 0 := condExp_of_stronglyMeasurable (𝓕.le s)
    (hZ0.mono (𝓕.mono hs)) hZ0i
  have h4 := hM.condExp_ae_eq hsu
  have h5 := condExp_smul (μ := P) (Real.exp (-r * u)) (Z u) (𝓕 s)
  have e : (fun ω => Real.exp (-r * u) * Z u ω) = Real.exp (-r * u) • Z u := by
    funext ω; simp [smul_eq_mul]
  rw [e]
  filter_upwards [h1, h2, h4, h5, hZ s hs] with ω e1 e2 e4 e5 e6
  rw [e5, Pi.smul_apply, e1, show (fun ω => Z 0 ω + itoInt P 𝓕 W G 0 u ω)
    = Z 0 + itoInt P 𝓕 W G 0 u from rfl, e2, Pi.add_apply, h3, e4, e6, smul_eq_mul,
    ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **Cochrane (2023), Online Appendix §A1.2.1, pp. 559–561: the size of the noise of a
known-rate discount factor equals the variance of the deflated discount factor**:
`E[(Z_t − Z_0)²] = ∫_0^t E[G_u²] du` (the Itô isometry in Fubini form,
`TidyR10DoobFubini.integral_itoInt_sq_ms`), `t ≥ 0`. -/
theorem integral_noise_sq_eq (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {Z G : ℝ → Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hG : MSIntegrand P 𝓕 G 0 t) (hZ : Z t =ᵐ[P] fun ω => Z 0 ω + itoInt P 𝓕 W G 0 t ω) :
    ∫ ω, (Z t ω - Z 0 ω) ^ 2 ∂P = ∫ u in (0 : ℝ)..t, ∫ ω, G u ω ^ 2 ∂P := by
  rw [← integral_itoInt_sq_ms hB hW h𝓕 le_rfl ht hG]
  refine integral_congr_ae ?_
  filter_upwards [hZ] with ω h
  rw [h]
  ring

/-- **Cochrane (2023), Online Appendix §A1.2.1, pp. 559–561: a bounded deflated discount factor
has a bounded total noise**: if `|Z_0|, |Z_t| ≤ K` a.s., then `∫_0^t E[G_u²] du ≤ 4K²`
(`integral_noise_sq_eq`), `t ≥ 0`. -/
theorem integral_noise_sq_le (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {Z G : ℝ → Ω → ℝ} {t K : ℝ} (ht : 0 ≤ t)
    (hG : MSIntegrand P 𝓕 G 0 t) (hZ : Z t =ᵐ[P] fun ω => Z 0 ω + itoInt P 𝓕 W G 0 t ω)
    (hK0 : ∀ᵐ ω ∂P, |Z 0 ω| ≤ K) (hKt : ∀ᵐ ω ∂P, |Z t ω| ≤ K) :
    ∫ u in (0 : ℝ)..t, ∫ ω, G u ω ^ 2 ∂P ≤ 4 * K ^ 2 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  rw [← integral_noise_sq_eq hB hW h𝓕 ht hG hZ]
  have h := integral_mono_of_nonneg (μ := P) (f := fun ω => (Z t ω - Z 0 ω) ^ 2)
    (g := fun _ => 4 * K ^ 2) (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _) (by
      filter_upwards [hK0, hKt] with ω h0 h1
      have h2 : |Z t ω - Z 0 ω| ≤ 2 * K := (abs_sub _ _).trans (by linarith)
      have h3 : 0 ≤ |Z t ω - Z 0 ω| := abs_nonneg _
      change (Z t ω - Z 0 ω) ^ 2 ≤ 4 * K ^ 2
      nlinarith [sq_abs (Z t ω - Z 0 ω)])
  simpa using h

/-- **Cochrane (2023), Online Appendix §A1.2.1, pp. 559–561: the correct form of "a noise of
fixed size on an unbounded horizon forces a random rate".** With a known rate (the deflated
discount factor `Z_t = e^{rt}Λ_t` satisfies `Z_t = Z_0 + ∫_0^t G dW` for every `t ≥ 0`, `G`
mean-square continuous on every `[0, t]`), a noise of fixed mean-square size,
`E[G_u²] ≥ c > 0` for all `u ≥ 0`, forces `Z` to be unbounded: there is no `K` with
`|Z_t| ≤ K` a.s. for all `t ≥ 0`. (For `r ≥ 0` a fixed size of the diffusion of `Λ` itself,
`H = e^{−rt}G`, implies the hypothesis.) -/
theorem not_bounded_of_fixed_noise (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {Z G : ℝ → Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hG : ∀ t, MSIntegrand P 𝓕 G 0 t)
    (hZ : ∀ t, 0 ≤ t → Z t =ᵐ[P] fun ω => Z 0 ω + itoInt P 𝓕 W G 0 t ω)
    (hfix : ∀ u, 0 ≤ u → c ≤ ∫ ω, G u ω ^ 2 ∂P) :
    ¬ ∃ K, ∀ t, 0 ≤ t → ∀ᵐ ω ∂P, |Z t ω| ≤ K := by
  rintro ⟨K, hK⟩
  set t : ℝ := (4 * K ^ 2 + 1) / c with ht
  have ht0 : 0 ≤ t := by positivity
  have h1 := integral_noise_sq_le hB hW h𝓕 ht0 (hG t) (hZ t ht0) (hK 0 le_rfl) (hK t ht0)
  have hcont := continuousOn_integral_sq_ms (hG t)
  have hii : IntervalIntegrable (fun u => ∫ ω, G u ω ^ 2 ∂P) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0]
    exact hcont.integrableOn_Icc
  have h2 := intervalIntegral.integral_mono_on ht0 intervalIntegrable_const hii
    (fun u hu => hfix u hu.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ht, div_mul_cancel₀ _ hc.ne'] at h2
  linarith

/-! ## The geometric Brownian motion: positive noise of fixed size with a known rate -/

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the exponential martingale
`M_t = exp(σW_t − σ²t/2)` on the constructed motion (`TidyR12SDEGBM.gbm` from `1` at `0`
with `κ = −σ²/2`). -/
noncomputable abbrev expMart (σ : ℝ) : ℝ → (ℕ → ℝ) → ℝ :=
  gbm bmPath (fun _ => 1) 0 (-(σ ^ 2 / 2)) σ

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the geometric discount factor with a
constant known rate is `e^{−rt}M_t` (`TidyR10GuidanceGBM.gbmSDF` with `i = r`). -/
theorem gbmSDF_eq_expMart (σ r T t : ℝ) (ω : ℕ → ℝ) :
    gbmSDF σ r r T t ω = Real.exp (-r * t) * expMart σ t ω := by
  have h0 : bmReal bmPath 0 ω = 0 := bmW_zero ω
  have hR : rateInt r r T t = r * t := by
    rw [rateInt]
    rcases le_total t T with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  simp only [expMart, gbm, incr]
  rw [gbmSDF, hR, h0, one_mul, ← Real.exp_add]
  congr 1
  ring

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the noise of the deflated GBM discount
factor is `G = σM`, a mean-square continuous integrand on every `[0, t]`. -/
theorem msIntegrand_expMart (σ t : ℝ) :
    MSIntegrand gaussSeq bmF (fun u ω => σ * expMart σ u ω) 0 t := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  exact MSIntegrand.const_mul (gbm_ms isPreBrownianReal_bmPath measurable_bmPath
    (bmFiltrationReal_isBM isPreBrownianReal_bmPath measurable_bmPath) le_rfl (memLp_const 1)
    stronglyMeasurable_const t) σ

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: the deflated GBM discount factor is a
stochastic integral**: `M_t = M_0 + ∫_0^t σM dW` a.s. for `t ≥ 0`
(`TidyR12SDEGBM.expMart_eq`), `M_0 = 1`. -/
theorem expMart_rep (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    expMart σ t =ᵐ[gaussSeq] fun ω => expMart σ 0 ω
      + itoInt gaussSeq bmF bmPath (fun u ω => σ * expMart σ u ω) 0 t ω := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  filter_upwards [expMart_eq (σ := σ) isPreBrownianReal_bmPath measurable_bmPath
    (bmFiltrationReal_isBM isPreBrownianReal_bmPath measurable_bmPath) le_rfl (memLp_const 1)
    stronglyMeasurable_const ht] with ω h
  linarith

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: the GBM discount factor has the known
rate `r`**: `E_s[e^{−ru}M_u] = e^{−r(u−s)}e^{−rs}M_s` for `0 ≤ s ≤ u` (`known_rate_condExp`). -/
theorem gbm_known_rate (σ r : ℝ) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    gaussSeq[fun ω => Real.exp (-r * u) * expMart σ u ω | bmF s] =ᵐ[gaussSeq]
      fun ω => Real.exp (-r * (u - s)) * (Real.exp (-r * s) * expMart σ s ω) := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  have h0 : expMart σ 0 = fun _ => 1 := gbm_self
  exact known_rate_condExp isPreBrownianReal_bmPath measurable_bmPath
    (bmFiltrationReal_isBM isPreBrownianReal_bmPath measurable_bmPath)
    (msIntegrand_expMart σ) (fun t ht => expMart_rep σ ht)
    (by rw [h0]; exact stronglyMeasurable_const) (by rw [h0]; exact integrable_const 1) r hs hsu

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: the noise of the GBM has a fixed
(indeed growing) size**: `E[(σM_u)²] = σ²e^{σ²u} ≥ σ²` for `u ≥ 0`
(`TidyR12SDEGBM.integral_gbm_sq`). -/
theorem integral_noise_expMart (σ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    σ ^ 2 ≤ ∫ ω, (σ * expMart σ u ω) ^ 2 ∂gaussSeq := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  have h := integral_gbm_sq (κ := -(σ ^ 2 / 2)) (σ := σ) isPreBrownianReal_bmPath
    measurable_bmPath (bmFiltrationReal_isBM isPreBrownianReal_bmPath measurable_bmPath) le_rfl
    (ξ := fun _ => 1) stronglyMeasurable_const hu
  have e : ∫ ω, (σ * expMart σ u ω) ^ 2 ∂gaussSeq = σ ^ 2 * ∫ ω, expMart σ u ω ^ 2 ∂gaussSeq := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  rw [e, h]
  simp only [one_pow, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h1 : 1 ≤ Real.exp ((2 * -(σ ^ 2 / 2) + 2 * σ ^ 2) * (u - 0)) :=
    Real.one_le_exp (by nlinarith [sq_nonneg σ])
  nlinarith [sq_nonneg σ]

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: the text's claim is false as stated —
a positive noise of fixed size on an unbounded horizon with a known rate.** On the constructed
Brownian motion, for every `σ ≠ 0` and `r`: `Λ_t = e^{−rt}M_t` is positive at every date and
state; its bond prices are those of the known rate `r` at every `0 ≤ s ≤ u`; its deflated noise
`σM` has mean-square size at least `σ² > 0` at every `u ≥ 0` (relative size `σ`); and,
as `not_bounded_of_fixed_noise` requires, `e^{rt}Λ_t = M_t` is not bounded. -/
theorem gbm_fixed_noise {σ : ℝ} (hσ : σ ≠ 0) (r : ℝ) :
    (∀ t ω, 0 < Real.exp (-r * t) * expMart σ t ω)
      ∧ (∀ s u, 0 ≤ s → s ≤ u →
          gaussSeq[fun ω => Real.exp (-r * u) * expMart σ u ω | bmF s] =ᵐ[gaussSeq]
            fun ω => Real.exp (-r * (u - s)) * (Real.exp (-r * s) * expMart σ s ω))
      ∧ (0 < σ ^ 2 ∧ ∀ u, 0 ≤ u → σ ^ 2 ≤ ∫ ω, (σ * expMart σ u ω) ^ 2 ∂gaussSeq)
      ∧ ¬ ∃ K, ∀ t, 0 ≤ t → ∀ᵐ ω ∂gaussSeq, |expMart σ t ω| ≤ K := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  refine ⟨fun t ω => mul_pos (Real.exp_pos _) (gbm_pos (fun _ => one_pos) t ω),
    fun s u hs hsu => gbm_known_rate σ r hs hsu, ⟨hσ2, fun u hu => integral_noise_expMart σ hu⟩,
    ?_⟩
  exact not_bounded_of_fixed_noise isPreBrownianReal_bmPath measurable_bmPath
    (bmFiltrationReal_isBM isPreBrownianReal_bmPath measurable_bmPath) hσ2
    (msIntegrand_expMart σ) (fun t ht => expMart_rep σ ht) (fun u hu => integral_noise_expMart σ hu)

/-! ## The text's case: `D(t)(c + sin W_t)` -/

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: a positive bounded discount factor with a
noise of fixed size, `Λ_t = D(t)(c + sin W_t)` (the time-homogeneous `2 + sin W` for `c = 2`,
`D = e^{−rt}`). -/
noncomputable def sinSDF (D : ℝ → ℝ) (c t : ℝ) (ω : ℕ → ℝ) : ℝ := D t * (c + Real.sin (bmW t ω))

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: `D(t)(c + sin W_t)` is positive when
`D > 0`, `c > 1`, and bounded by `D(t)(c + 1)`. -/
theorem sinSDF_pos_le {D : ℝ → ℝ} {c : ℝ} (hD : ∀ t, 0 < D t) (hc : 1 < c) (t : ℝ)
    (ω : ℕ → ℝ) : 0 < sinSDF D c t ω ∧ sinSDF D c t ω ≤ D t * (c + 1) := by
  have h1 := Real.neg_one_le_sin (bmW t ω)
  have h2 := Real.sin_le_one (bmW t ω)
  exact ⟨mul_pos (hD t) (by linarith), mul_le_mul_of_nonneg_left (by linarith) (hD t).le⟩

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: `E_s[sin W_u] = e^{−(u−s)/2} sin W_s`**
for `0 ≤ s ≤ u` (`e^{t/2} sin W_t` is a martingale:
`TidyR9GuidancePositiveBM.posSDF_piece` with `κ = 1`, `r = 0`). -/
theorem condExp_sin_bmW {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    gaussSeq[fun ω => Real.sin (bmW u ω) | bmF s] =ᵐ[gaussSeq]
      fun ω => Real.exp (-((u - s) / 2)) * Real.sin (bmW s ω) := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  have hpiece := posSDF_piece 1 (r := 0) (T := u) (a := s) le_rfl hs hsu (ι := fun _ => 0)
    measurable_const (fun _ => le_rfl)
  have h := condExp_sdf_const hB measurable_bmPath h𝓕 hs hpiece (u := u) ⟨hsu, le_rfl⟩
  set X := posSDF 1 0 u (fun _ => 0) u with hX
  have hXi : Integrable X gaussSeq := hpiece.integ_at u ⟨hsu, le_rfl⟩
  have e : (fun ω => Real.sin (bmW u ω)) = Real.exp (-(u / 2)) • (X - fun _ => 1) := by
    funext ω
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hX]
    rw [posSDF_of_le 1 0 (fun _ => 0) le_rfl]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, add_sub_cancel_left]
    rw [← mul_assoc, ← Real.exp_add, show -(u / 2) + u / 2 = 0 by ring, Real.exp_zero,
      one_mul]
  rw [e]
  have h1 := condExp_smul (μ := gaussSeq) (Real.exp (-(u / 2))) (X - fun _ => 1) (bmF s)
  have h2 := condExp_sub (m := bmF s) hXi (integrable_const (1 : ℝ))
  rw [condExp_const (bmF.le s)] at h2
  filter_upwards [h1, h2, h] with ω e1 e2 e3
  rw [e1, Pi.smul_apply, e2, Pi.sub_apply, e3, posSDF_of_le 1 0 _ hsu, smul_eq_mul]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, add_sub_cancel_left]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: bond prices of `D(t)(c + sin W_t)`**:
`E_s Λ_u = D(u)(c + e^{−(u−s)/2} sin W_s)` a.s., `0 ≤ s ≤ u`. -/
theorem condExp_sinSDF (D : ℝ → ℝ) (c : ℝ) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    gaussSeq[sinSDF D c u | bmF s] =ᵐ[gaussSeq]
      fun ω => D u * (c + Real.exp (-((u - s) / 2)) * Real.sin (bmW s ω)) := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  have hsin : Integrable (fun ω => Real.sin (bmW u ω)) gaussSeq :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_sin.measurable.comp (measurable_bmPath _)).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have e : sinSDF D c u = (fun _ => D u * c) + D u • fun ω => Real.sin (bmW u ω) := by
    funext ω
    simp only [sinSDF, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  have h1 := condExp_add (m := bmF s) (integrable_const (D u * c)) (hsin.smul (D u))
  have h2 := condExp_smul (μ := gaussSeq) (D u) (fun ω => Real.sin (bmW u ω)) (bmF s)
  rw [condExp_const (bmF.le s)] at h1
  filter_upwards [h1, h2, condExp_sin_bmW hs hsu] with ω e1 e2 e3
  rw [e1, Pi.add_apply, e2, Pi.smul_apply, e3, smul_eq_mul]
  ring

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: a positive bounded noise of fixed size
forces random bond prices.** For `Λ_t = D(t)(c + sin W_t)` with `D > 0` deterministic, `c > 1`,
and `0 < s < u`, there is no deterministic `q` with `E_s Λ_u = q Λ_s` a.s.: the bond price
`E_sΛ_u/Λ_s = (D(u)/D(s))(c + e^{−(u−s)/2} sin W_s)/(c + sin W_s)` depends on `W_s`
(`TidyR9GuidancePositiveBM.sin_bmW_not_ae_const`). -/
theorem sinSDF_not_known_rate {D : ℝ → ℝ} {c : ℝ} (hD : ∀ t, 0 < D t) (hc : 1 < c) {s u : ℝ}
    (hs : 0 < s) (hsu : s < u) (q : ℝ) :
    ¬ (gaussSeq[sinSDF D c u | bmF s] =ᵐ[gaussSeq] fun ω => q * sinSDF D c s ω) := by
  intro h
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  set a := Real.exp (-((u - s) / 2)) with ha
  have ha1 : a < 1 := by rw [ha, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hDu := hD u
  have hDs := hD s
  have key : ∀ᵐ ω ∂gaussSeq, D u * (c + a * Real.sin (bmW s ω))
      = q * (D s * (c + Real.sin (bmW s ω))) := by
    filter_upwards [h, condExp_sinSDF D c hs.le hsu.le] with ω e1 e2
    rw [← e2, e1, sinSDF]
  by_cases hk : D u * a - q * D s = 0
  · obtain ⟨ω, hω⟩ := key.exists
    have : D u * (a - 1) * c = 0 := by
      linear_combination (c + Real.sin (bmW s ω)) * hk - hω
    have hne : D u * (a - 1) * c ≠ 0 :=
      mul_ne_zero (mul_ne_zero hDu.ne' (by linarith)) (by linarith)
    exact hne this
  · refine sin_bmW_not_ae_const hs (c * (q * D s - D u) / (D u * a - q * D s)) ?_
    filter_upwards [key] with ω hω
    rw [eq_div_iff hk]
    linear_combination hω

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: the text's case forces a random
rate.** `Λ_t = D(t)(c + sin W_t)` (`D > 0` deterministic, `c > 1`) is, on no interval `[s, u]`
with `0 < s < u`, a discount-factor piece with a deterministic rate `c₀`
(`TidyR10GuidanceSDFMS.SDFPieceMS`), whatever its (even unbounded) diffusion `H`: it would have
`E_s Λ_u = e^{−c₀(u−s)} Λ_s` (`TidyR10GuidanceSDFMS.condExp_sdfMS_const`), contradicting
`sinSDF_not_known_rate`. -/
theorem sinSDF_not_sdfPieceMS {D : ℝ → ℝ} {c : ℝ} (hD : ∀ t, 0 < D t) (hc : 1 < c) {s u : ℝ}
    (hs : 0 < s) (hsu : s < u) (H : ℝ → (ℕ → ℝ) → ℝ) (c₀ : ℝ) :
    ¬ SDFPieceMS gaussSeq bmF bmPath (sinSDF D c) H (fun _ => c₀) s u := by
  intro hP
  exact sinSDF_not_known_rate hD hc hs hsu (Real.exp (-c₀ * (u - s)))
    (condExp_sdfMS_const isPreBrownianReal_bmPath measurable_bmPath
      (bmFiltrationReal_isBM isPreBrownianReal_bmPath measurable_bmPath) hs.le hP
      ⟨hsu.le, le_rfl⟩)

end Cochrane.LongTermDebtDynamics.TidyR10GuidanceFixedNoise
