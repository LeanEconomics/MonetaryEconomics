/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LongTermDebtDynamics.TidyR10GuidanceGBM

/-!
# Random future rates with a positive discount factor: the covariance correction

Cochrane (2023), *The Fiscal Theory of the Price Level*, Online Appendix A1, §1.2.1, p. 561.
`TidyR7GuidanceItoCex.bm_covariance` shows that with news about the rate after `T` and
inflation risk correlated with the news, the price-level jump is not the average of the book's
formula over the news states: it differs by a covariance. There the discount factor
`e^{−rt}(1 + κW_t)` is negative with positive probability for `κ ≠ 0`. Here the counterexample is
redone with a POSITIVE discount factor, the geometric Brownian motion of TidyR10GuidanceGBM:

`newsGBM σ r T ι`: `Λ_t = exp(−rt − σ²t/2 + σW_t)` for `t ≤ T`, `Λ_T e^{−ι(t−T)}` after,

with news `ι = fwdRate σ i₁ i₂ T` (`i₁` on the event `A = {e^{rT}Λ_T > 1}`, `i₂` off it), so that
`Λ_T` is random and correlated with the news. Write `M = e^{rT}Λ_T = e^{σW_T − σ²T/2}`
(`fwdWeight`, mean one), `p = P(A)` (`fwdProb`), `q = E[M; A]` (`fwdMass`) and
`J(x) = cfgJump r x ϖ T`.

## Main results

* `guidanceSDF_news`, `integrable_debt_news`: the hypotheses of
  `TidyR10GuidanceDateTMS.random_jump_ms` hold (pre-`T` diffusion `σΛ` unbounded).
* `news_debtValue`, `news_jump`: `P_0/P_0' − 1 = J(i₂) + (J(i₁) − J(i₂)) q` for every pair of
  positive price levels satisfying the valuation equations; `news_valuation`: such price
  levels exist (`0 ≤ q ≤ 1`).
* `fwdMass_sub_fwdProb_pos`: `q − p = E[(M − 1); A] > 0` for `σ ≠ 0`, `T > 0`.
* **`news_covariance`**: `P_0/P_0' − 1 − E[J(ι)] = (J(i₁) − J(i₂))(q − p) ≠ 0`, the covariance
  `Cov(M, J(ι))` (`news_cov_identity`); **`news_headline`**: with `Λ, Λ' > 0` at every date and
  state, `J(E ι) < E[J(ι)] ≠ P_0/P_0' − 1`.
-/

namespace Cochrane.LongTermDebtDynamics.TidyR10GuidanceGBMNews

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.LongTermDebtDynamics.TidyR7BrownianExist
  Cochrane.LongTermDebtDynamics.TidyR7BrownianSchauder
  Cochrane.LongTermDebtDynamics.TidyR7BrownianTools
  Cochrane.LongTermDebtDynamics.TidyR7BrownianQV Cochrane.LongTermDebtDynamics.TidyR7ItoIntegral
  Cochrane.LongTermDebtDynamics.TidyR7ItoBridge Cochrane.LongTermDebtDynamics.TidyR12SDEGBM
  Cochrane.LongTermDebtDynamics.TidyR7GuidanceSDF
  Cochrane.LongTermDebtDynamics.TidyR7GuidanceItoValuation
  Cochrane.LongTermDebtDynamics.TidyR7GuidanceItoBM
  Cochrane.LongTermDebtDynamics.TidyR7GuidanceItoCex
  Cochrane.LongTermDebtDynamics.TidyR10GuidanceSDFMS
  Cochrane.LongTermDebtDynamics.TidyR10GuidanceDateTMS
  Cochrane.LongTermDebtDynamics.TidyR10GuidanceGBM
  Cochrane.LongTermDebtDynamics.ForwardGuidance
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- Cochrane (2023), Online Appendix §A1.2.1, pp. 559–561: an `SDFPieceMS` on `[s, t]` depends
only on the values of `Λ` on `[s, t]`: a process agreeing with it there is one too. -/
theorem SDFPieceMS.congr [SFinite P] {Λ Λ' H : ℝ → Ω → ℝ} {c : Ω → ℝ} {s t : ℝ}
    (hΛ : SDFPieceMS P 𝓕 W Λ H c s t) (hst : s ≤ t) (h : ∀ u ∈ Set.Icc s t, Λ' u = Λ u) :
    SDFPieceMS P 𝓕 W Λ' H c s t where
  adapted := by rw [h s ⟨le_rfl, hst⟩]; exact hΛ.adapted
  rate := hΛ.rate
  rate_finite := hΛ.rate_finite
  integ := by
    refine hΛ.integ.congr ?_
    have hfst := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioc s t))
      (ν := P)).ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hfst] with p hp
    rw [h p.1 ⟨hp.1.le, hp.2⟩]
  integ_at u hu := by rw [h u hu]; exact hΛ.integ_at u hu
  diff := hΛ.diff
  eq u hu := by
    filter_upwards [hΛ.eq u hu] with ω hω
    have hI : ∫ v in s..u, Λ' v ω = ∫ v in s..u, Λ v ω := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hu.1] at hv
      rw [h v ⟨hv.1, hv.2.trans hu.2⟩]
    rw [hI, h u hu, h s ⟨le_rfl, hst⟩]
    exact hω

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: a positive discount factor with news at
`T`**: `Λ_t = exp(−rt − σ²t/2 + σW_t)` for `t ≤ T` (`gbmSDF σ r 0 T`), `Λ_t = Λ_T e^{−ι(t−T)}`
after. -/
noncomputable def newsGBM (σ r T : ℝ) (ι : (ℕ → ℝ) → ℝ) (t : ℝ) (ω : ℕ → ℝ) : ℝ :=
  if t ≤ T then gbmSDF σ r 0 T t ω else gbmSDF σ r 0 T T ω * Real.exp (-ι ω * (t - T))

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the forward weight
`M = e^{σW_T − σ²T/2}` (`= e^{rT}Λ_T`, `fwdWeight_eq`). -/
noncomputable def fwdWeight (σ T : ℝ) (ω : ℕ → ℝ) : ℝ := Real.exp (σ * bmW T ω - σ ^ 2 / 2 * T)

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the news event `A = {M > 1}`,
`σ²T/2 < σW_T`. -/
def fwdSet (σ T : ℝ) : Set (ℕ → ℝ) := {ω | σ ^ 2 * T / 2 < σ * bmW T ω}

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: news at `T` correlated with the
discount factor.** The rate from `T` on is `i₁` on `A = {M > 1}` and `i₂` off it. -/
noncomputable def fwdRate (σ i₁ i₂ T : ℝ) (ω : ℕ → ℝ) : ℝ :=
  if σ ^ 2 * T / 2 < σ * bmW T ω then i₁ else i₂

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: `p = P(A)`. -/
noncomputable def fwdProb (σ T : ℝ) : ℝ := gaussSeq.real (fwdSet σ T)

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: `q = E[M; A]`, the probability of `A`
under the `T`-forward measure. -/
noncomputable def fwdMass (σ T : ℝ) : ℝ := ∫ ω in fwdSet σ T, fwdWeight σ T ω ∂gaussSeq

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: before `T`, `Λ` is the geometric
discount factor. -/
theorem newsGBM_of_le (σ r : ℝ) {T t : ℝ} (ι : (ℕ → ℝ) → ℝ) (ht : t ≤ T) (ω : ℕ → ℝ) :
    newsGBM σ r T ι t ω = gbmSDF σ r 0 T t ω := by
  simp only [newsGBM, ht, ↓reduceIte]

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: on `[T, ∞)`, `Λ_t = Λ_T e^{−ι(t−T)}`. -/
theorem newsGBM_of_ge (σ r : ℝ) {T t : ℝ} (ι : (ℕ → ℝ) → ℝ) (ht : T ≤ t) (ω : ℕ → ℝ) :
    newsGBM σ r T ι t ω = gbmSDF σ r 0 T T ω * Real.exp (-ι ω * (t - T)) := by
  rcases ht.lt_or_eq with h | h
  · simp only [newsGBM, not_le.2 h, ↓reduceIte]
  · subst h
    simp [newsGBM]

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: the discount factor is positive** at
every date and in every state, for every `σ`. -/
theorem newsGBM_pos (σ r T : ℝ) (ι : (ℕ → ℝ) → ℝ) (t : ℝ) (ω : ℕ → ℝ) :
    0 < newsGBM σ r T ι t ω := by
  unfold newsGBM
  split_ifs
  · exact gbmSDF_pos _ _ _ _ _ _
  · exact mul_pos (gbmSDF_pos _ _ _ _ _ _) (Real.exp_pos _)

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: `Λ_0 = 1` (`T ≥ 0`). -/
theorem newsGBM_zero (σ r : ℝ) {T : ℝ} (hT : 0 ≤ T) (ι : (ℕ → ℝ) → ℝ) (ω : ℕ → ℝ) :
    newsGBM σ r T ι 0 ω = 1 := by
  rw [newsGBM_of_le σ r ι hT, gbmSDF_zero σ r 0 hT]

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the forward weight is `e^{rT}Λ_T`. -/
theorem fwdWeight_eq (σ r T : ℝ) (ι : (ℕ → ℝ) → ℝ) (ω : ℕ → ℝ) :
    Real.exp (r * T) * newsGBM σ r T ι T ω = fwdWeight σ T ω := by
  rw [newsGBM_of_le σ r ι le_rfl, gbmSDF, rateInt_of_le r 0 le_rfl, fwdWeight, ← Real.exp_add]
  congr 1
  ring

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: `M` is the geometric discount factor with
zero rates at `T`. -/
theorem fwdWeight_eq_gbmSDF (σ T : ℝ) : fwdWeight σ T = gbmSDF σ 0 0 T T := by
  funext ω
  rw [fwdWeight, gbmSDF, rateInt_of_le 0 0 le_rfl]
  congr 1
  ring

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: `M > 0`. -/
theorem fwdWeight_pos (σ T : ℝ) (ω : ℕ → ℝ) : 0 < fwdWeight σ T ω := Real.exp_pos _

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: `M` is integrable (`T ≥ 0`). -/
theorem integrable_fwdWeight (σ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fwdWeight σ T) gaussSeq := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  rw [fwdWeight_eq_gbmSDF]
  exact (memLp_gbmSDF σ 0 0 T hT).integrable one_le_two

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: **`E[M] = 1`** (`T ≥ 0`). -/
theorem integral_fwdWeight (σ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ ω, fwdWeight σ T ω ∂gaussSeq = 1 := by
  rw [fwdWeight_eq_gbmSDF, integral_gbmSDF σ 0 0 T hT, rateInt_of_le 0 0 le_rfl]
  simp

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the news event is known at `T`. -/
theorem measurableSet_fwdSet_T (σ T : ℝ) : MeasurableSet[bmF T] (fwdSet σ T) :=
  ((bmFiltrationReal_isBM isPreBrownianReal_bmPath measurable_bmPath).adapted T).measurable
    (measurableSet_lt measurable_const (measurable_id.const_mul σ))

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the news event is measurable. -/
theorem measurableSet_fwdSet (σ T : ℝ) : MeasurableSet (fwdSet σ T) :=
  bmF.le T _ (measurableSet_fwdSet_T σ T)

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the news rate is known at `T`. -/
theorem stronglyMeasurable_fwdRate (σ i₁ i₂ T : ℝ) :
    StronglyMeasurable[bmF T] (fwdRate σ i₁ i₂ T) :=
  StronglyMeasurable.ite (measurableSet_fwdSet_T σ T) stronglyMeasurable_const
    stronglyMeasurable_const

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the news rate takes two values. -/
theorem fwdRate_finite (σ i₁ i₂ T : ℝ) : ∃ S : Finset ℝ, ∀ ω, fwdRate σ i₁ i₂ T ω ∈ S :=
  ⟨{i₁, i₂}, fun ω => by unfold fwdRate; split_ifs <;> simp⟩

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the news rate is nonnegative when
`i₁, i₂ ≥ 0`. -/
theorem fwdRate_nonneg {σ i₁ i₂ T : ℝ} (hi₁ : 0 ≤ i₁) (hi₂ : 0 ≤ i₂) (ω : ℕ → ℝ) :
    0 ≤ fwdRate σ i₁ i₂ T ω := by
  unfold fwdRate; split_ifs <;> assumption

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the discount factor is jointly
measurable. -/
theorem measurable_newsGBM (σ r T : ℝ) {ι : (ℕ → ℝ) → ℝ} (hι : Measurable ι) :
    Measurable fun p : ℝ × (ℕ → ℝ) => newsGBM σ r T ι p.1 p.2 := by
  have hG := measurable_gbmSDF σ r 0 T
  have hGT : Measurable fun p : ℝ × (ℕ → ℝ) => gbmSDF σ r 0 T T p.2 :=
    hG.comp (measurable_const.prodMk measurable_snd)
  have hιs : Measurable fun p : ℝ × (ℕ → ℝ) => ι p.2 := hι.comp measurable_snd
  unfold newsGBM
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) hG ?_
  exact hGT.mul (by fun_prop)

/-- **Cochrane (2023), Online Appendix §A1.2.1, pp. 559–561: before the news date the positive
discount factor solves `dΛ = −rΛ dt + σΛ dW`** (an `SDFPieceMS` on `[0, T]` with an unbounded
diffusion; `TidyR10GuidanceGBM.gbm_piece`). -/
theorem news_pre (σ : ℝ) {r T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T) (ι : (ℕ → ℝ) → ℝ) :
    SDFPieceMS gaussSeq bmF bmPath (newsGBM σ r T ι)
      (fun u ω => σ * gbm bmPath (gbmSDF σ r 0 T 0) 0 (-r - σ ^ 2 / 2) σ u ω) (fun _ => r) 0 T
    := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  refine SDFPieceMS.congr (gbm_piece σ hr le_rfl hT le_rfl (t := T) (c := r) fun v hv => ?_) hT
    fun u hu => funext fun ω => newsGBM_of_le σ r ι hu.2 ω
  rw [rateInt_of_le r 0 hv.2, rateInt_of_le r 0 hT]
  ring

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: after the news date the discount factor
solves `dΛ = −ιΛ dt`** (no diffusion; `ι` known at `T`, finitely many values, `ι ≥ 0`), on every
`[T, t]`. -/
theorem news_post (σ : ℝ) {r T : ℝ} (hT : 0 ≤ T) {ι : (ℕ → ℝ) → ℝ}
    (hιT : StronglyMeasurable[bmF T] ι) (hfin : ∃ S : Finset ℝ, ∀ ω, ι ω ∈ S)
    (hι : ∀ ω, 0 ≤ ι ω) (t : ℝ) :
    SDFPieceMS gaussSeq bmF bmPath (newsGBM σ r T ι) (fun _ _ => 0) ι T t := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  have hιm : Measurable ι := (hιT.mono (bmF.le T)).measurable
  have hΛT : Integrable (gbmSDF σ r 0 T T) gaussSeq :=
    (memLp_gbmSDF σ r 0 T hT).integrable one_le_two
  have hb : ∀ u, T ≤ u → ∀ ω, ‖newsGBM σ r T ι u ω‖ ≤ gbmSDF σ r 0 T T ω := by
    intro u hu ω
    rw [Real.norm_eq_abs, abs_of_pos (newsGBM_pos _ _ _ _ _ _), newsGBM_of_ge σ r ι hu]
    exact mul_le_of_le_one_right (gbmSDF_pos _ _ _ _ _ _).le
      (Real.exp_le_one_iff.2 (by nlinarith [hι ω, sub_nonneg.2 hu]))
  have hm := measurable_newsGBM σ r T hιm
  refine SDFPiece.toMS (C := 0)
    { adapted := ?_
      rate := hιT
      rate_finite := hfin
      integ := ?_
      integ_at := fun u hu => hΛT.mono'
        (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ (hb u hu.1))
      diff := itoIntegrand_deterministic (h := fun _ => 0) continuousOn_const
        (fun _ _ => by simp)
      eq := fun u hu => ?_ }
  · rw [show newsGBM σ r T ι T = gbmSDF σ r 0 T T from
      funext fun ω => newsGBM_of_le σ r ι le_rfl ω]
    exact stronglyMeasurable_gbmSDF σ r 0 T T
  · have h1 : Integrable (fun p : ℝ × (ℕ → ℝ) => (1 : ℝ) * gbmSDF σ r 0 T T p.2)
        ((volume.restrict (Set.Ioc T t)).prod gaussSeq) :=
      Integrable.mul_prod
        (integrableOn_const (C := (1 : ℝ)) (s := Set.Ioc T t) (μ := volume) (by simp)) hΛT
    refine h1.mono' hm.aestronglyMeasurable ?_
    have hfst := (Measure.quasiMeasurePreserving_fst
      (μ := volume.restrict (Set.Ioc T t)) (ν := gaussSeq)).ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hfst] with p hp
    rw [one_mul]
    exact hb p.1 hp.1.le p.2
  · have hz := itoInt_const (W := bmPath) (P := gaussSeq) (𝓕 := bmF) hB measurable_bmPath h𝓕
      hT hu.1 (c := fun _ => (0 : ℝ)) stronglyMeasurable_const (C := 0) (fun _ => by simp)
    filter_upwards [hz] with ω e2
    rw [e2, zero_mul, add_zero]
    have hcongr : ∫ v in T..u, newsGBM σ r T ι v ω =
        ∫ v in T..u, gbmSDF σ r 0 T T ω * Real.exp (-ι ω * (v - T)) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hu.1] at hv
      exact newsGBM_of_ge σ r ι hv.1 ω
    have hE : ι ω * ∫ v in T..u, Real.exp (-ι ω * (v - T)) = 1 - Real.exp (-ι ω * (u - T)) := by
      rw [← intervalIntegral.integral_const_mul]
      have hd : ∀ x ∈ Set.uIcc T u, HasDerivAt (fun w => -Real.exp (-ι ω * (w - T)))
          (ι ω * Real.exp (-ι ω * (x - T))) x := fun x _ => by
        have h := ((((hasDerivAt_id x).sub_const T).const_mul (-ι ω)).exp).neg
        refine h.congr_deriv ?_
        simp only [id]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
        apply Continuous.intervalIntegrable; fun_prop)]
      simp only [sub_self, mul_zero, Real.exp_zero]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, newsGBM_of_ge σ r ι hu.1 ω,
      newsGBM_of_le σ r ι le_rfl ω]
    linear_combination (gbmSDF σ r 0 T T ω) * hE

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: the positive economy with news satisfies
the announcement structure** `TidyR10GuidanceDateTMS.GuidanceSDFAtMS` from date `0` (rate `r`
on `[0, T]` with diffusion `σΛ`, `ι` known at `T` after). -/
theorem guidanceSDF_news (σ : ℝ) {r T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T) {ι : (ℕ → ℝ) → ℝ}
    (hιT : StronglyMeasurable[bmF T] ι) (hfin : ∃ S : Finset ℝ, ∀ ω, ι ω ∈ S)
    (hι : ∀ ω, 0 ≤ ι ω) :
    GuidanceSDFAtMS gaussSeq bmF bmPath (newsGBM σ r T ι)
      (fun u ω => σ * gbm bmPath (gbmSDF σ r 0 T 0) 0 (-r - σ ^ 2 / 2) σ u ω)
      (fun _ _ => 0) r ι 0 T where
  pre := by simpa only [zero_add] using news_pre σ hr hT ι
  post t _ := by simpa only [zero_add] using news_post σ hT hιT hfin hι t

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the debt payoffs are jointly integrable,
`(j, ω) ↦ ϖe^{−ϖj}Λ_j(ω)` on `(0, ∞) × Ω` (`|Λ_j| ≤ gbmSDF_j + gbmSDF_T`; `r ≥ 0`, `T ≥ 0`,
`ϖ > 0`, `ι ≥ 0` measurable). -/
theorem integrable_debt_news (σ : ℝ) {r T ϖ : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T) (hϖ : 0 < ϖ)
    {ι : (ℕ → ℝ) → ℝ} (hιm : Measurable ι) (hι : ∀ ω, 0 ≤ ι ω) :
    Integrable (fun p : ℝ × (ℕ → ℝ) => ϖ * Real.exp (-ϖ * p.1) * newsGBM σ r T ι p.1 p.2)
      ((volume.restrict (Set.Ioi 0)).prod gaussSeq) := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  have hw : IntegrableOn (fun j : ℝ => ϖ * Real.exp (-ϖ * j)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul ϖ
  have h1 := integrable_prod_gbmSDF σ hr le_rfl hT le_rfl measurableSet_Ioi
    (fun _ hj => Set.mem_Ici.2 (le_of_lt hj)) (w := fun j => ϖ * Real.exp (-ϖ * j))
    (fun _ => by positivity) (by fun_prop) hw
  simp only [zero_add] at h1
  have h2 := hw.mul_prod ((memLp_gbmSDF σ r 0 T hT).integrable one_le_two)
  refine (h1.add h2).mono' ((by fun_prop : Measurable fun p : ℝ × (ℕ → ℝ) =>
    ϖ * Real.exp (-ϖ * p.1)).mul (measurable_newsGBM σ r T hιm)).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  have hw0 : 0 < ϖ * Real.exp (-ϖ * p.1) := by positivity
  have g1 := gbmSDF_pos σ r 0 T p.1 p.2
  have g2 := gbmSDF_pos σ r 0 T T p.2
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos hw0 (newsGBM_pos _ _ _ _ _ _))]
  change ϖ * Real.exp (-ϖ * p.1) * newsGBM σ r T ι p.1 p.2
    ≤ ϖ * Real.exp (-ϖ * p.1) * gbmSDF σ r 0 T p.1 p.2
      + ϖ * Real.exp (-ϖ * p.1) * gbmSDF σ r 0 T T p.2
  rcases le_or_gt p.1 T with h | h
  · rw [newsGBM_of_le σ r ι h]
    nlinarith
  · rw [newsGBM_of_ge σ r ι h.le]
    have e : Real.exp (-ι p.2 * (p.1 - T)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [hι p.2])
    have : gbmSDF σ r 0 T T p.2 * Real.exp (-ι p.2 * (p.1 - T)) ≤ gbmSDF σ r 0 T T p.2 :=
      mul_le_of_le_one_right g2.le e
    nlinarith

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: expectations of functions of the news
under the forward weight**: `E[M g(ι)] = g(i₂) + (g(i₁) − g(i₂)) q` (`T ≥ 0`). -/
theorem integral_fwd (σ i₁ i₂ : ℝ) {T : ℝ} (hT : 0 ≤ T) (g : ℝ → ℝ) :
    ∫ ω, fwdWeight σ T ω * g (fwdRate σ i₁ i₂ T ω) ∂gaussSeq
      = g i₂ + (g i₁ - g i₂) * fwdMass σ T := by
  have hS := measurableSet_fwdSet σ T
  have hM := integrable_fwdWeight σ hT
  have hpt : ∀ ω, fwdWeight σ T ω * g (fwdRate σ i₁ i₂ T ω) = g i₂ * fwdWeight σ T ω
      + (g i₁ - g i₂) * (fwdSet σ T).indicator (fwdWeight σ T) ω := by
    intro ω
    by_cases h : ω ∈ fwdSet σ T
    · have h' : σ ^ 2 * T / 2 < σ * bmW T ω := h
      simp only [fwdRate, h', ↓reduceIte, Set.indicator_of_mem h]
      ring
    · have h' : ¬ σ ^ 2 * T / 2 < σ * bmW T ω := h
      simp only [fwdRate, h', ↓reduceIte, Set.indicator_of_notMem h]
      ring
  simp_rw [hpt]
  rw [integral_add (hM.const_mul _) ((hM.indicator hS).const_mul _), integral_const_mul,
    integral_const_mul, integral_indicator hS, integral_fwdWeight σ hT, fwdMass]
  ring

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: physical expectations of functions of
the news, `E[g(ι)] = g(i₂) + (g(i₁) − g(i₂)) p`. -/
theorem integral_fwdRate (σ i₁ i₂ T : ℝ) (g : ℝ → ℝ) :
    ∫ ω, g (fwdRate σ i₁ i₂ T ω) ∂gaussSeq = g i₂ + (g i₁ - g i₂) * fwdProb σ T := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  have hS := measurableSet_fwdSet σ T
  have hpt : ∀ ω, g (fwdRate σ i₁ i₂ T ω)
      = g i₂ + (g i₁ - g i₂) * (fwdSet σ T).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases h : ω ∈ fwdSet σ T
    · have h' : σ ^ 2 * T / 2 < σ * bmW T ω := h
      simp only [fwdRate, h', ↓reduceIte, Set.indicator_of_mem h]
      ring
    · have h' : ¬ σ ^ 2 * T / 2 < σ * bmW T ω := h
      simp only [fwdRate, h', ↓reduceIte, Set.indicator_of_notMem h]
      ring
  simp_rw [hpt]
  rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hS).const_mul _),
    integral_const_mul, integral_indicator hS, setIntegral_const, integral_const]
  simp [fwdProb]

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: `A = {M > 1}` has positive probability
(`σ ≠ 0`, `T > 0`). -/
theorem fwdSet_ne_zero {σ T : ℝ} (hσ : σ ≠ 0) (hT : 0 < T) : gaussSeq (fwdSet σ T) ≠ 0 := by
  have hopen : IsOpen {x : ℝ | σ ^ 2 * T / 2 < σ * x} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hmem : σ * T ∈ {x : ℝ | σ ^ 2 * T / 2 < σ * x} := by
    change σ ^ 2 * T / 2 < σ * (σ * T)
    have : 0 < σ ^ 2 * T := mul_pos (pow_pos (abs_pos.2 hσ) 2 |>.trans_eq (sq_abs σ)) hT
    nlinarith
  exact gaussSeq_preimage_pos hT hopen.measurableSet (hopen.measure_pos volume ⟨_, hmem⟩).ne'

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: the complement of `A` has positive
probability (`T > 0`). -/
theorem fwdSet_compl_ne_zero (σ : ℝ) {T : ℝ} (hT : 0 < T) : gaussSeq (fwdSet σ T)ᶜ ≠ 0 := by
  rcases eq_or_ne σ 0 with hσ | hσ
  · subst hσ
    have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
    have e : (fwdSet 0 T)ᶜ = Set.univ := by
      ext ω
      simp [fwdSet]
    rw [e, measure_univ]
    exact one_ne_zero
  have hopen : IsOpen {x : ℝ | σ * x < σ ^ 2 * T / 2} :=
    isOpen_lt (continuous_const.mul continuous_id) continuous_const
  have hmem : (0 : ℝ) ∈ {x : ℝ | σ * x < σ ^ 2 * T / 2} := by
    change σ * 0 < σ ^ 2 * T / 2
    have : 0 < σ ^ 2 * T := mul_pos (pow_pos (abs_pos.2 hσ) 2 |>.trans_eq (sq_abs σ)) hT
    linarith
  have h := gaussSeq_preimage_pos hT hopen.measurableSet
    (hopen.measure_pos volume ⟨_, hmem⟩).ne'
  refine fun h0 => h (measure_mono_null (fun ω hω => ?_) h0)
  change σ * bmW T ω < σ ^ 2 * T / 2 at hω
  change ¬ σ ^ 2 * T / 2 < σ * bmW T ω
  linarith

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: `0 < p < 1` (`σ ≠ 0`, `T > 0`). -/
theorem fwdProb_mem {σ T : ℝ} (hσ : σ ≠ 0) (hT : 0 < T) : 0 < fwdProb σ T ∧ fwdProb σ T < 1 := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  refine ⟨?_, ?_⟩
  · rw [fwdProb, measureReal_def]
    exact ENNReal.toReal_pos (fwdSet_ne_zero hσ hT) (measure_ne_top _ _)
  · have hadd := measure_add_measure_compl (μ := gaussSeq) (measurableSet_fwdSet σ T)
    rw [measure_univ] at hadd
    have hlt : gaussSeq (fwdSet σ T) < 1 := by
      rw [← hadd]
      exact ENNReal.lt_add_right (measure_ne_top _ _) (fwdSet_compl_ne_zero σ hT)
    rw [fwdProb, measureReal_def]
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
    simpa using this

/-- Cochrane (2023), Online Appendix §A1.2.1, p. 561: `0 ≤ q ≤ 1` (`T ≥ 0`). -/
theorem fwdMass_mem (σ : ℝ) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ fwdMass σ T ∧ fwdMass σ T ≤ 1 := by
  refine ⟨setIntegral_nonneg (measurableSet_fwdSet σ T) fun ω _ => (fwdWeight_pos σ T ω).le, ?_⟩
  rw [fwdMass, ← integral_fwdWeight σ hT]
  exact setIntegral_le_integral (integrable_fwdWeight σ hT)
    (ae_of_all _ fun ω => (fwdWeight_pos σ T ω).le)

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: the forward measure tilts towards the
news event.** `q − p = E[(M − 1); A] > 0` for `σ ≠ 0`, `T > 0`: on `A`, `M > 1`. -/
theorem fwdMass_sub_fwdProb_pos {σ T : ℝ} (hσ : σ ≠ 0) (hT : 0 < T) :
    0 < fwdMass σ T - fwdProb σ T := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  have hS := measurableSet_fwdSet σ T
  have hM := integrable_fwdWeight σ hT.le
  have e : fwdMass σ T - fwdProb σ T = ∫ ω in fwdSet σ T, (fwdWeight σ T ω - 1) ∂gaussSeq := by
    rw [integral_sub hM.integrableOn (integrable_const 1).integrableOn, setIntegral_const,
      fwdMass, fwdProb, smul_eq_mul, mul_one]
  have hpos : ∀ ω ∈ fwdSet σ T, 0 < fwdWeight σ T ω - 1 := by
    intro ω hω
    change σ ^ 2 * T / 2 < σ * bmW T ω at hω
    rw [fwdWeight, sub_pos]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  rw [e, setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem hS] with ω hω; exact (hpos ω hω).le)
    (show IntegrableOn (fun ω => fwdWeight σ T ω - 1) (fwdSet σ T) gaussSeq from
      (hM.sub (integrable_const 1)).integrableOn)]
  have hs : Function.support (fun ω => fwdWeight σ T ω - 1) ∩ fwdSet σ T = fwdSet σ T :=
    Set.inter_eq_right.2 fun ω hω => (hpos ω hω).ne'
  rw [hs]
  exact pos_iff_ne_zero.2 (fwdSet_ne_zero hσ hT)

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: the value of the debt with news at `T`
and a positive discount factor.** With `ι = fwdRate σ i₁ i₂ T` (`r, i₁, i₂ ≥ 0`, `ϖ > 0`,
`T ≥ 0`), a.s. `debtValue = V(i₂) + (V(i₁) − V(i₂)) q`, `V(x) = cfgValue r x ϖ T`. -/
theorem news_debtValue (σ : ℝ) {r i₁ i₂ ϖ T : ℝ} (hr : 0 ≤ r) (hi₁ : 0 ≤ i₁) (hi₂ : 0 ≤ i₂)
    (hϖ : 0 < ϖ) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂gaussSeq, debtValue gaussSeq bmF (newsGBM σ r T (fwdRate σ i₁ i₂ T)) ϖ ω
      = cfgValue r i₂ ϖ T + (cfgValue r i₁ ϖ T - cfgValue r i₂ ϖ T) * fwdMass σ T := by
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  have hι0 := fwdRate_nonneg (σ := σ) (T := T) hi₁ hi₂
  have hG := guidanceSDF_news σ hr hT (stronglyMeasurable_fwdRate σ i₁ i₂ T)
    (fwdRate_finite σ i₁ i₂ T) hι0
  have hI := integrable_debt_news σ hr hT hϖ
    ((stronglyMeasurable_fwdRate σ i₁ i₂ T).mono (bmF.le T)).measurable hι0
  have hV := condExp_debtValueAt_randomMS hB measurable_bmPath h𝓕 le_rfl hT hG (ϖ := ϖ)
    (by linarith)
    (fun ω => by linarith [hι0 ω]) (by simpa only [zero_add] using hI)
  simp only [zero_add] at hV
  filter_upwards [hV] with ω hω
  rw [debtValue, hω, condExp_bmF_zero, newsGBM_zero σ r hT, div_one]
  simp_rw [fwdWeight_eq]
  exact integral_fwd σ i₁ i₂ hT (fun x => cfgValue r x ϖ T)

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561, with news at `T` and a positive
discount factor: the price-level jump.** Against the no-guidance economy `gbmSDF σ' r r T`
(any `σ'`), with constant surpluses `s̄ > 0`, `B_0 = 1`, `r > 0`, `i₁, i₂ ≥ 0`, `ϖ > 0`,
`T ≥ 0`, any positive price levels satisfying the valuation equations have, a.s.,
`P_0/P_0' − 1 = J(i₂) + (J(i₁) − J(i₂)) q` (`TidyR10GuidanceDateTMS.random_jump_ms`). -/
theorem news_jump (σ σ' : ℝ) {r i₁ i₂ ϖ T sbar : ℝ} (hr : 0 < r) (hi₁ : 0 ≤ i₁)
    (hi₂ : 0 ≤ i₂) (hϖ : 0 < ϖ) (hT : 0 ≤ T) (hs : 0 < sbar) {P0 P0' : (ℕ → ℝ) → ℝ}
    (hP0 : ∀ ω, 0 < P0 ω) (hP0' : ∀ ω, 0 < P0' ω)
    (hval : ∀ᵐ ω ∂gaussSeq, 1 / P0 ω * debtValue gaussSeq bmF
      (newsGBM σ r T (fwdRate σ i₁ i₂ T)) ϖ ω = pvSurplus gaussSeq bmF r (fun _ _ => sbar) ω)
    (hval' : ∀ᵐ ω ∂gaussSeq, 1 / P0' ω * debtValue gaussSeq bmF
      (gbmSDF σ' r r T) ϖ ω = pvSurplus gaussSeq bmF r (fun _ _ => sbar) ω) :
    ∀ᵐ ω ∂gaussSeq, P0 ω / P0' ω - 1 = cfgJump r i₂ ϖ T
      + (cfgJump r i₁ ϖ T - cfgJump r i₂ ϖ T) * fwdMass σ T := by
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  have hι0 := fwdRate_nonneg (σ := σ) (T := T) hi₁ hi₂
  have hG := guidanceSDF_news σ hr.le hT (stronglyMeasurable_fwdRate σ i₁ i₂ T)
    (fwdRate_finite σ i₁ i₂ T) hι0
  have hI := integrable_debt_news σ hr.le hT hϖ
    ((stronglyMeasurable_fwdRate σ i₁ i₂ T).mono (bmF.le T)).measurable hι0
  have hG' := guidanceSDFAt_gbm σ' hr.le hr.le le_rfl hT (zero_add T)
  have hI' := integrable_debtAt_gbm σ' hr.le hr.le hT le_rfl hϖ (T := T)
  simp only [zero_add] at hI'
  have hj := random_jump_ms hB measurable_bmPath h𝓕 hT hϖ (by linarith)
    (fun ω => by linarith [hι0 ω]) (B0 := fun _ => 1) hG hI hG' hI' hP0 hP0' hval hval'
  filter_upwards [hj] with ω hω
  rw [hω (newsGBM_pos _ _ _ _ _ _).ne' (gbmSDF_pos _ _ _ _ _ _).ne'
    (by rw [pvSurplus_const hr]; positivity), condExp_bmF_zero, newsGBM_zero σ r hT, div_one]
  simp_rw [fwdWeight_eq]
  exact integral_fwd σ i₁ i₂ hT (fun x => cfgJump r x ϖ T)

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561, with news at `T` and a positive
discount factor: the valuation equations have a solution.** The constant price levels
`P_0 = (V(i₂) + (V(i₁) − V(i₂)) q) r/s̄` and `P_0' = V(r) r/s̄` are positive and satisfy the
valuation equations a.s. (`0 ≤ q ≤ 1`, `fwdMass_mem`). -/
theorem news_valuation (σ σ' : ℝ) {r i₁ i₂ ϖ T sbar : ℝ} (hr : 0 < r) (hi₁ : 0 ≤ i₁)
    (hi₂ : 0 ≤ i₂) (hϖ : 0 < ϖ) (hT : 0 ≤ T) (hs : 0 < sbar) :
    0 < (cfgValue r i₂ ϖ T + (cfgValue r i₁ ϖ T - cfgValue r i₂ ϖ T) * fwdMass σ T) * r / sbar
      ∧ (∀ᵐ ω ∂gaussSeq, 1 / ((cfgValue r i₂ ϖ T + (cfgValue r i₁ ϖ T - cfgValue r i₂ ϖ T)
          * fwdMass σ T) * r / sbar)
          * debtValue gaussSeq bmF (newsGBM σ r T (fwdRate σ i₁ i₂ T)) ϖ ω
          = pvSurplus gaussSeq bmF r (fun _ _ => sbar) ω)
      ∧ 0 < cfgValue r r ϖ T * r / sbar
      ∧ (∀ᵐ ω ∂gaussSeq, 1 / (cfgValue r r ϖ T * r / sbar)
          * debtValue gaussSeq bmF (gbmSDF σ' r r T) ϖ ω
          = pvSurplus gaussSeq bmF r (fun _ _ => sbar) ω) := by
  have hV1 := cfgValue_pos (r := r) (i := i₁) (ϖ := ϖ) (T := T) hϖ (by linarith) (by linarith) hT
  have hV2 := cfgValue_pos (r := r) (i := i₂) (ϖ := ϖ) (T := T) hϖ (by linarith) (by linarith) hT
  obtain ⟨hq0, hq1⟩ := fwdMass_mem σ hT
  set q := fwdMass σ T with hq
  have hVq : 0 < cfgValue r i₂ ϖ T + (cfgValue r i₁ ϖ T - cfgValue r i₂ ϖ T) * q := by
    have : cfgValue r i₂ ϖ T + (cfgValue r i₁ ϖ T - cfgValue r i₂ ϖ T) * q
        = (1 - q) * cfgValue r i₂ ϖ T + q * cfgValue r i₁ ϖ T := by ring
    rw [this]
    rcases hq0.lt_or_eq with h | h
    · nlinarith
    · rw [← h]; simpa using hV2
  have hP : 0 < (cfgValue r i₂ ϖ T + (cfgValue r i₁ ϖ T - cfgValue r i₂ ϖ T) * q) * r / sbar :=
    by positivity
  obtain ⟨-, -, hval', -⟩ := gbm_guidance_jump σ σ' (i := r) hr hr.le hϖ hT hs
  have hV3 : 0 < cfgValue r r ϖ T := cfgValue_pos hϖ (by linarith) (by linarith) hT
  have hP' : 0 < cfgValue r r ϖ T * r / sbar := by positivity
  refine ⟨hP, ?_, hP', hval'⟩
  filter_upwards [news_debtValue σ hr.le hi₁ hi₂ hϖ hT] with ω hω
  rw [hω, pvSurplus_const hr, ← hq]
  field_simp

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: the covariance with a positive
discount factor.** `E[M J(ι)] − E[M] E[J(ι)] = (J(i₁) − J(i₂))(q − p)`: the covariance of the
forward weight `M = e^{rT}Λ_T/Λ_0` with the book's jump (`T ≥ 0`). -/
theorem news_cov_identity (σ r ϖ i₁ i₂ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ ω, fwdWeight σ T ω * cfgJump r (fwdRate σ i₁ i₂ T ω) ϖ T ∂gaussSeq
      - (∫ ω, fwdWeight σ T ω ∂gaussSeq) * ∫ ω, cfgJump r (fwdRate σ i₁ i₂ T ω) ϖ T ∂gaussSeq
      = (cfgJump r i₁ ϖ T - cfgJump r i₂ ϖ T) * (fwdMass σ T - fwdProb σ T) := by
  rw [integral_fwd σ i₁ i₂ hT (fun x => cfgJump r x ϖ T), integral_fwdWeight σ hT,
    integral_fwdRate σ i₁ i₂ T (fun x => cfgJump r x ϖ T)]
  ring

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: the covariance correction with a
positive discount factor.** For `σ ≠ 0`, `T > 0`, `i₁ ≠ i₂` (`r > 0`, `i₁, i₂ ≥ 0`, `ϖ > 0`,
`s̄ > 0`), every pair of positive price levels satisfying the valuation equations has
`P_0/P_0' − 1 − E[J(ι)] = (J(i₁) − J(i₂))(q − p) ≠ 0`: averaging the book's formula over the
news states under the physical measure is wrong by the covariance `news_cov_identity`. The
counterpart of `TidyR7GuidanceItoCex.bm_covariance` with `Λ > 0`. -/
theorem news_covariance {σ : ℝ} (hσ : σ ≠ 0) (σ' : ℝ) {r i₁ i₂ ϖ T sbar : ℝ} (hr : 0 < r)
    (hi₁ : 0 ≤ i₁) (hi₂ : 0 ≤ i₂) (hne : i₁ ≠ i₂) (hϖ : 0 < ϖ) (hT : 0 < T) (hs : 0 < sbar)
    {P0 P0' : (ℕ → ℝ) → ℝ} (hP0 : ∀ ω, 0 < P0 ω) (hP0' : ∀ ω, 0 < P0' ω)
    (hval : ∀ᵐ ω ∂gaussSeq, 1 / P0 ω * debtValue gaussSeq bmF
      (newsGBM σ r T (fwdRate σ i₁ i₂ T)) ϖ ω = pvSurplus gaussSeq bmF r (fun _ _ => sbar) ω)
    (hval' : ∀ᵐ ω ∂gaussSeq, 1 / P0' ω * debtValue gaussSeq bmF
      (gbmSDF σ' r r T) ϖ ω = pvSurplus gaussSeq bmF r (fun _ _ => sbar) ω) :
    ∀ᵐ ω ∂gaussSeq, P0 ω / P0' ω - 1 - ∫ ω, cfgJump r (fwdRate σ i₁ i₂ T ω) ϖ T ∂gaussSeq
        = (cfgJump r i₁ ϖ T - cfgJump r i₂ ϖ T) * (fwdMass σ T - fwdProb σ T)
      ∧ (cfgJump r i₁ ϖ T - cfgJump r i₂ ϖ T) * (fwdMass σ T - fwdProb σ T) ≠ 0 := by
  filter_upwards [news_jump σ σ' hr hi₁ hi₂ hϖ hT.le hs hP0 hP0' hval hval'] with ω hω
  rw [hω, integral_fwdRate σ i₁ i₂ T (fun x => cfgJump r x ϖ T)]
  refine ⟨by ring, ?_⟩
  have hJ : cfgJump r i₁ ϖ T - cfgJump r i₂ ϖ T ≠ 0 := fun h =>
    hne (cfgJump_injective (r := r) (ϖ := ϖ) T (by linarith) (by linarith) (by linarith)
      (sub_eq_zero.1 h))
  exact mul_ne_zero hJ (fwdMass_sub_fwdProb_pos hσ hT).ne'

/-- **Cochrane (2023), Online Appendix §A1.2.1, p. 561: the book's formula fails under random
future rates, with a positive discount factor — headline.** On the constructed Brownian motion,
for `T > 0`, `r > 0`, `ϖ > 0`, `s̄ > 0`, news rates `i₁ ≠ i₂` (both `≥ 0`) and every noise size
`σ ≠ 0`: the discount factors `Λ = newsGBM σ r T (fwdRate σ i₁ i₂ T)` (guidance with news) and
`Λ' = gbmSDF 0 r r T` (none) are positive at every date and state, the constant price levels
of `news_valuation` satisfy the stochastic valuation equations, and
`J(E ι) < E[J(ι)]` (Jensen) while `P_0/P_0' − 1 − E[J(ι)] = (J(i₁) − J(i₂))(q − p) ≠ 0`
(covariance): neither the book's formula at the expected rate nor its average over the news
states gives the jump. -/
theorem news_headline {σ : ℝ} (hσ : σ ≠ 0) {r i₁ i₂ ϖ T sbar : ℝ} (hr : 0 < r) (hi₁ : 0 ≤ i₁)
    (hi₂ : 0 ≤ i₂) (hne : i₁ ≠ i₂) (hϖ : 0 < ϖ) (hT : 0 < T) (hs : 0 < sbar) :
    (∀ t ω, 0 < newsGBM σ r T (fwdRate σ i₁ i₂ T) t ω ∧ 0 < gbmSDF 0 r r T t ω)
      ∧ ∃ P0 P0' : ℝ, 0 < P0 ∧ 0 < P0'
      ∧ (∀ᵐ ω ∂gaussSeq, 1 / P0 * debtValue gaussSeq bmF (newsGBM σ r T (fwdRate σ i₁ i₂ T)) ϖ ω
          = pvSurplus gaussSeq bmF r (fun _ _ => sbar) ω)
      ∧ (∀ᵐ ω ∂gaussSeq, 1 / P0' * debtValue gaussSeq bmF (gbmSDF 0 r r T) ϖ ω
          = pvSurplus gaussSeq bmF r (fun _ _ => sbar) ω)
      ∧ cfgJump r (∫ ω, fwdRate σ i₁ i₂ T ω ∂gaussSeq) ϖ T
          < ∫ ω, cfgJump r (fwdRate σ i₁ i₂ T ω) ϖ T ∂gaussSeq
      ∧ P0 / P0' - 1 - ∫ ω, cfgJump r (fwdRate σ i₁ i₂ T ω) ϖ T ∂gaussSeq
          = (cfgJump r i₁ ϖ T - cfgJump r i₂ ϖ T) * (fwdMass σ T - fwdProb σ T)
      ∧ (cfgJump r i₁ ϖ T - cfgJump r i₂ ϖ T) * (fwdMass σ T - fwdProb σ T) ≠ 0 := by
  have : IsProbabilityMeasure gaussSeq := isProbabilityMeasure_gaussSeq
  obtain ⟨hP, hval, hP', hval'⟩ := news_valuation σ 0 hr hi₁ hi₂ hϖ hT.le hs
  obtain ⟨hp0, hp1⟩ := fwdProb_mem hσ hT
  refine ⟨fun t ω => ⟨newsGBM_pos _ _ _ _ t ω, gbmSDF_pos _ _ _ _ t ω⟩, _, _, hP, hP', hval,
    hval', ?_, ?_⟩
  · have hE := integral_fwdRate σ i₁ i₂ T id
    simp only [id] at hE
    rw [integral_fwdRate σ i₁ i₂ T (fun x => cfgJump r x ϖ T), hE]
    have h := cfgJump_strictConvex (r := r) (ϖ := ϖ) T (by linarith) (by linarith)
      (by linarith) hne hp0 hp1
    have e1 : i₂ + (i₁ - i₂) * fwdProb σ T
        = fwdProb σ T * i₁ + (1 - fwdProb σ T) * i₂ := by ring
    rw [e1]
    linarith
  · have hc := news_covariance hσ 0 hr hi₁ hi₂ hne hϖ hT hs (P0 := fun _ => _)
      (P0' := fun _ => _) (fun _ => hP) (fun _ => hP') hval hval'
    obtain ⟨ω, hω⟩ := hc.exists
    exact hω

end Cochrane.LongTermDebtDynamics.TidyR10GuidanceGBMNews
