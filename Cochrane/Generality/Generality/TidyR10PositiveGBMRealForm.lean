/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Generality.TidyR10PositiveGBM
import Generality.TidyR8ConditionalFubini
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A1.4 in real terms with a positive diffusive discount factor and a KNOWN constant rate

Cochrane (2023), *The Fiscal Theory of the Price Level*, Online Appendix A1.4, pp. 564–565
(`B_t/P_t = E_t∫_t^∞ (Λ_τ/Λ_t)s_τ dτ`, (1.26) `i_t dt = −E_t[d(Λ_t/P_t)]/(Λ_t/P_t)`), and
Chapter 3, §3.6, (3.29)–(3.32), pp. 70–74. The positive diffusive instance of
`TidyR9PositiveRealForm.realForm_positive` (`Λ = e^{−ru}(2 + sin B)`) needed the RANDOM rate
`i = r + sin B/(2(2 + sin B))` forced by (1.26). Here the discount factor is the geometric
Brownian motion of `TidyR10PositiveGBM`, which has a known constant rate.

## The economy (on `bmPath`; `ι > 0`, any `σ`, any `b`)

* `P = 1`, nominal discount factor `n = Λ = e^{−ιu}exp(σB_u − σ²u/2)` (`TidyR10PositiveGBM.gbmΛ`;
  positive, diffusion `σΛ`), so (1.26) gives the constant rate `i = ι`
  (`TidyR10PositiveGBM.gbmΛ_condExp`);
* debt `B = b` constant and surplus `s = ιb` (the flow `B i dt = P s dt + dB`).

## Main results

* `gbmΛ_div`: `Λ_u/Λ_s = exp(κ(u − s) + σ(B_u − B_s))`, the geometric Brownian motion restarted
  at `s` from `1`; `integral_gbmΛ_div` (`E[Λ_u/Λ_s] = e^{−ι(u − s)}`).
* **`realForm_gbm`**: the transversality condition `E_s[Λ_Tb] → 0` in `L¹` and the real form
  `B_s/P_s = b = E_s[∫_s^∞ (Λ_u/Λ_s) s_u du]` a.s., for every `s ≥ 0` (conditional Fubini,
  `TidyR8ConditionalFubini.condExp_integral_interchange_of_integral_abs`, with the version
  `E_s[(Λ_u/Λ_s)s_u] = ιb e^{−ι(u − s)}`).
* `realForm_gbm_headline`: with the constant rate and positivity.
-/

namespace Cochrane.Generality.TidyR10PositiveGBMRealForm

open MeasureTheory ProbabilityTheory Filter Topology Function
open Cochrane.Generality.TidyR7BrownianTools Cochrane.Generality.TidyR7BrownianQV
  Cochrane.Generality.TidyR7BrownianExist Cochrane.Generality.TidyR7BrownianSchauder
  Cochrane.Generality.TidyR7ItoDiscountFactorCex Cochrane.Generality.TidyR9PositiveDiscount
  Cochrane.Generality.TidyR12SDEGBM Cochrane.Generality.TidyR8ConditionalFubini
  Cochrane.Generality.TidyR10PositiveGBM
open scoped ENNReal NNReal

/-- **Cochrane (2023), A1.4, p. 564: `Λ_u/Λ_s` is the geometric Brownian motion restarted at
`s` from `1`**, `exp(κ(u − s) + σ(B_u − B_s))`, `κ = −ι − σ²/2`, for every date and state. -/
theorem gbmΛ_div (ι σ s u : ℝ) (ω : ℕ → ℝ) :
    gbmΛ ι σ u ω / gbmΛ ι σ s ω = gbm bmPath (fun _ => 1) s (-ι - σ ^ 2 / 2) σ u ω := by
  have hpos := gbmΛ_pos ι σ s ω
  rw [div_eq_iff hpos.ne']
  simp only [gbmΛ, gbm, incr, one_mul]
  rw [← Real.exp_add]
  ring_nf

/-- **Cochrane (2023), A1.4, p. 564: `E[Λ_u/Λ_s] = e^{−ι(u − s)}`** for `0 ≤ s ≤ u` (the
expectation of `E_s[Λ_u/Λ_s] = e^{−ι(u − s)}`, `TidyR12SDEGBM.condExp_gbm`). -/
theorem condExp_gbm_restart (ι σ : ℝ) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    gaussSeq[gbm bmPath (fun _ => 1) s (-ι - σ ^ 2 / 2) σ u | bmF s] =ᵐ[gaussSeq]
      fun _ => Real.exp (-ι * (u - s)) := by
  have := isProb
  have hBM := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hBM measurable_bmPath
  filter_upwards [condExp_gbm (κ := -ι - σ ^ 2 / 2) (σ := σ) hBM measurable_bmPath h𝓕 hs
    (ξ := fun _ => 1) (memLp_const 1) stronglyMeasurable_const hsu] with ω h
  rw [h, congrFun gbm_self ω]
  ring_nf

/-- Cochrane (2023), A1.4, p. 564: `E[Λ_u/Λ_s] = e^{−ι(u − s)}` for `0 ≤ s ≤ u`. -/
theorem integral_gbmΛ_div (ι σ : ℝ) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    ∫ ω, gbm bmPath (fun _ => 1) s (-ι - σ ^ 2 / 2) σ u ω ∂gaussSeq = Real.exp (-ι * (u - s)) := by
  have := isProb
  rw [← integral_condExp (bmF.le s), integral_congr_ae (condExp_gbm_restart ι σ hs hsu)]
  simp

/-- **Cochrane (2023), A1.4, pp. 564–565: the real form `B_t/P_t = E_t∫_t^∞ (Λ_τ/Λ_t)s_τ dτ` with
a POSITIVE diffusive discount factor and a KNOWN constant rate.** On the constructed Brownian
motion, for `ι > 0`, any `σ`, any debt level `b` and `0 ≤ s`: `P = 1`,
`n = Λ = e^{−ιu}exp(σB_u − σ²u/2)`, the constant rate `i = ι`, `B = b`, `s = ιb`. The
transversality condition `E_s[n_TB_T] → 0` holds in `L¹`, and
`B_s/P_s = b = E_s[∫_s^∞ (Λ_u/Λ_s)s_u du]` a.s. -/
theorem realForm_gbm {ι : ℝ} (hι : 0 < ι) (σ b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun T => ∫ ω, |gaussSeq[fun ω => gbmΛ ι σ T ω * b | bmF s] ω| ∂gaussSeq)
      atTop (𝓝 0) ∧
    (fun _ => b / 1) =ᵐ[gaussSeq] gaussSeq[fun ω => ∫ u in Set.Ioi s,
      gbmΛ ι σ u ω * 1 / (gbmΛ ι σ s ω * 1) * (ι * b) | bmF s] := by
  have := isProb
  have hBM := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hBM measurable_bmPath
  -- the transversality condition
  have hmean : ∀ T, 0 ≤ T → ∫ ω, gbmΛ ι σ T ω ∂gaussSeq = Real.exp (-ι * T) := fun T hT => by
    have h := integral_gbmΛ_div ι σ le_rfl hT
    rw [sub_zero] at h
    exact h
  have htvc : Tendsto (fun T => ∫ ω, |gaussSeq[fun ω => gbmΛ ι σ T ω * b | bmF s] ω| ∂gaussSeq)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun T => |b| * Real.exp (-ι * T)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hι)).const_mul |b|
      rw [mul_zero] at this
      refine this.congr fun T => ?_
      simp only [Function.comp_apply, id, neg_mul]
    refine squeeze_zero' (Eventually.of_forall fun T => integral_nonneg fun ω => abs_nonneg _)
      ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with T hT
    refine (integral_abs_condExp_le _).trans (le_of_eq ?_)
    have e : (fun ω => |gbmΛ ι σ T ω * b|) = fun ω => |b| * gbmΛ ι σ T ω := funext fun ω => by
      rw [abs_mul, abs_of_pos (gbmΛ_pos ι σ T ω), mul_comm]
    rw [e, integral_const_mul, hmean T hT]
  refine ⟨htvc, ?_⟩
  -- the real form, by conditional Fubini
  set κ := -ι - σ ^ 2 / 2 with hκ
  set G : ℝ → (ℕ → ℝ) → ℝ := fun u ω => gbm bmPath (fun _ => 1) s κ σ u ω with hGdef
  set X : ℝ → (ℕ → ℝ) → ℝ := fun u ω => G u ω * (ι * b) with hXdef
  set Y : ℝ → (ℕ → ℝ) → ℝ := fun u _ => ι * b * Real.exp (-ι * (u - s)) with hYdef
  have eX : (fun ω => ∫ u in Set.Ioi s, gbmΛ ι σ u ω * 1 / (gbmΛ ι σ s ω * 1) * (ι * b)) =
      fun ω => ∫ u in Set.Ioi s, X u ω := funext fun ω => by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [mul_one, hXdef, hGdef, hκ]
    rw [gbmΛ_div]
  have hBc : ∀ ω, Continuous fun u => bmReal bmPath u ω := continuous_bmReal_bmPath
  have hBm : ∀ u, Measurable (bmReal bmPath u) := fun u => measurable_bmPath _
  have hXm : Measurable (uncurry X) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun ω => ?_) (fun u => ?_)
    · have := hBc ω
      simp only [hXdef, hGdef, gbm, incr]
      fun_prop
    · have := hBm u
      have := hBm s
      simp only [hXdef, hGdef, gbm, incr]
      fun_prop
  have hXi : ∀ᵐ τ ∂(volume.restrict (Set.Ioi s)), Integrable (X τ) gaussSeq := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ hτ => ?_)
    exact ((memLp_gbm hBM measurable_bmPath h𝓕 hs (memLp_const 1) stronglyMeasurable_const
      (κ := κ) (σ := σ) (le_of_lt hτ)).integrable one_le_two).mul_const _
  have habs : ∀ τ ∈ Set.Ioi s, ∫ ω, |X τ ω| ∂gaussSeq = |ι * b| * Real.exp (-ι * (τ - s)) := by
    intro τ hτ
    have e : (fun ω => |X τ ω|) = fun ω => |ι * b| * G τ ω := funext fun ω => by
      simp only [hXdef]
      rw [abs_mul, abs_of_pos (gbm_pos (fun _ => one_pos) τ ω), mul_comm]
    rw [e, integral_const_mul]
    simp only [hGdef, hκ]
    rw [integral_gbmΛ_div ι σ hs (le_of_lt hτ)]
  have hexp : ∀ τ : ℝ, Real.exp (-ι * (τ - s)) = Real.exp (ι * s) * Real.exp (-ι * τ) :=
    fun τ => by rw [← Real.exp_add]; ring_nf
  have hIexp : IntegrableOn (fun τ : ℝ => Real.exp (-ι * τ)) (Set.Ioi s) :=
    integrableOn_exp_mul_Ioi (by linarith) s
  have hXa : Integrable (fun τ => ∫ ω, |X τ ω| ∂gaussSeq) (volume.restrict (Set.Ioi s)) := by
    refine Integrable.congr ((hIexp.const_mul (|ι * b| * Real.exp (ι * s)))) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ hτ => ?_)
    change |ι * b| * Real.exp (ι * s) * Real.exp (-ι * τ) = ∫ ω, |X τ ω| ∂gaussSeq
    rw [habs τ hτ, hexp]
    ring
  have hY : @StronglyMeasurable (ℝ × (ℕ → ℝ)) ℝ _
      (@Prod.instMeasurableSpace ℝ (ℕ → ℝ) _ (bmF s)) (uncurry Y) := by
    let _ : MeasurableSpace (ℕ → ℝ) := bmF s
    have hc : Continuous fun τ : ℝ => ι * b * Real.exp (-ι * (τ - s)) := by fun_prop
    have e : uncurry Y = fun p : ℝ × (ℕ → ℝ) => ι * b * Real.exp (-ι * (p.1 - s)) := by
      funext p
      rfl
    rw [e]
    exact (hc.measurable.comp measurable_fst).stronglyMeasurable
  have hXY : ∀ᵐ τ ∂(volume.restrict (Set.Ioi s)), Y τ =ᵐ[gaussSeq] gaussSeq[X τ | bmF s] := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ hτ => ?_)
    have e : X τ = (ι * b) • G τ := funext fun ω => by
      simp only [hXdef, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    filter_upwards [condExp_smul (μ := gaussSeq) (m := bmF s) (ι * b) (G τ),
      condExp_gbm_restart ι σ hs (le_of_lt hτ)] with ω h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul]
    simp only [hGdef, hκ]
    rw [h2]
  have hI := condExp_integral_interchange_of_integral_abs (bmF.le s) hXm.aestronglyMeasurable
    hXi hXa hY hXY
  have hval : ∫ τ in Set.Ioi s, Y τ (fun _ => 0) = b := by
    have e : (fun τ => Y τ (fun _ => 0)) =
        fun τ => (ι * b * Real.exp (ι * s)) * Real.exp (-ι * τ) := funext fun τ => by
      simp only [hYdef]
      rw [hexp]
      ring
    rw [e, integral_const_mul, integral_exp_mul_Ioi (by linarith) s, neg_div_neg_eq]
    have h1 : Real.exp (ι * s) * Real.exp (-ι * s) = 1 := by
      rw [← Real.exp_add]
      simp
    calc ι * b * Real.exp (ι * s) * (Real.exp (-ι * s) / ι)
        = b * (Real.exp (ι * s) * Real.exp (-ι * s)) * (ι / ι) := by ring
      _ = b := by rw [h1, div_self hι.ne']; ring
  rw [eX]
  filter_upwards [hI] with ω h
  rw [h, div_one]
  exact hval.symm

/-- **Cochrane (2023), A1.4, pp. 564–565, and (1.26), p. 564: headline.** On the constructed
Brownian motion, for `ι > 0`, any `σ`, `b` and `0 ≤ s`: `Λ/P = Λ > 0` (`P = 1`), the rate of
(1.26) is the KNOWN constant `ι` (`E_s[Λ_t] = e^{−ι(t − s)}Λ_s` for `s ≤ t`), the transversality
condition holds and `B_s/P_s = b = E_s[∫_s^∞ (Λ_u/Λ_s)s_u du]` with `s = ιb`. -/
theorem realForm_gbm_headline {ι : ℝ} (hι : 0 < ι) (σ b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∀ u ω, 0 < gbmΛ ι σ u ω) ∧
    (∀ t, s ≤ t → gaussSeq[gbmΛ ι σ t | bmF s] =ᵐ[gaussSeq]
      fun ω => Real.exp (-ι * (t - s)) * gbmΛ ι σ s ω) ∧
    Tendsto (fun T => ∫ ω, |gaussSeq[fun ω => gbmΛ ι σ T ω * b | bmF s] ω| ∂gaussSeq)
      atTop (𝓝 0) ∧
    (fun _ => b / 1) =ᵐ[gaussSeq] gaussSeq[fun ω => ∫ u in Set.Ioi s,
      gbmΛ ι σ u ω * 1 / (gbmΛ ι σ s ω * 1) * (ι * b) | bmF s] :=
  ⟨gbmΛ_pos ι σ, fun _ hst => gbmΛ_condExp ι σ hs hst, (realForm_gbm hι σ b hs).1,
    (realForm_gbm hι σ b hs).2⟩

end Cochrane.Generality.TidyR10PositiveGBMRealForm
