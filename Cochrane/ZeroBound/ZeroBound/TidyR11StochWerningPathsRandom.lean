/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR11StochWerningPathsConverge
import ZeroBound.TidyR9StochWerningMRepVersion

/-!
# Random innovation loadings close to a deterministic one

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, p. 474 ("do not
explode as time increases"), under uncertainty, with RANDOM (adapted) innovation loadings.

Every equilibrium is `π = wPi(0) + e^{−λt}(c + ∫_0^t H dW)` with an adapted `H`
(`TidyR9StochWerningInnovations.swinnov_eqm_rep`). For random `H` the innovations are not
Gaussian and the exact criterion of TidyR11StochWerningPathsCriterion does not apply directly.
This module proves that it still decides boundedness when `H` is a deterministic loading plus a
random perturbation of finite weighted energy: `H = e^{λu}b(u) + G` with
`Σ_n e^{−2λn}E∫_n^{n+1} G² < ∞` (`swprEnergy`). The random part contributes
`e^{−λt}∫_0^t G dW → 0` almost surely (`swpr_zeta_vanish`): at the integers by Chebyshev and
Borel–Cantelli for the AR(1) of TidyR11StochWerningPathsAR (no independence needed), and between
the integers by Doob's `L²` inequality (`TidyR10DoobContinuous.doob_sq_pathSup`, `swpr_doob`).

* **`swpr_dichotomy`**: for every continuous `M` with `M_t = c + ∫_0^t (e^{λu}b(u) + G_u)dW_u`
  a.s., the dichotomy of TidyR11StochWerningPathsCriterion holds for `ζ = e^{−λt}M` with the
  criterion of `b` alone;
* **`swpr_loading_dichotomy`**: in equilibrium form, with the equilibrium of
  `TidyR9StochWerningInnovations.swinnov_eqm_of_integrand`.

What is NOT covered: general adapted `H` with `∫_n^{n+1} H² ≥ c` a.s. Such paths are in fact
a.s. unbounded above and below (Dambis–Dubins–Schwarz time change of `∫ e^{λu}H dW` plus the law
of the iterated logarithm), but neither tool is available.
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningPathsRandom

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR7StochWerningTrap
open Cochrane.ZeroBound.TidyR8StochWerningMartingale
open Cochrane.ZeroBound.TidyR9StochWerningInnovations
  Cochrane.ZeroBound.TidyR9StochWerningMRepVersion
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR10DoobAugment Cochrane.ZeroBound.TidyR13MRepIntegral
  Cochrane.ZeroBound.TidyR7CondDominated Cochrane.ZeroBound.TidyR10DoobContinuous
open Cochrane.ZeroBound.TidyR10StochWerningUnboundedAR
  Cochrane.ZeroBound.TidyR10StochWerningUnboundedLoading
  Cochrane.ZeroBound.TidyR10StochWerningUnboundedVanish
  Cochrane.ZeroBound.TidyR10StochWerningLocLoading
open Cochrane.ZeroBound.TidyR11StochWerningPathsAR Cochrane.ZeroBound.TidyR11StochWerningPathsTail
  Cochrane.ZeroBound.TidyR11StochWerningPathsCriterion
  Cochrane.ZeroBound.TidyR11StochWerningPathsConverge
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-- Cochrane (2023), §20.2.2, p. 474: the weighted energy of a random loading over the `n`-th
unit interval, `e^{−2λn}E∫_n^{n+1} G²`. -/
noncomputable def swprEnergy (P : Measure Ω) (lam : ℝ) (G : ℝ → Ω → ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(lam * n)) ^ 2 * ∫ x, Function.uncurry G x ^ 2 ∂mrepMeasure P n ((n : ℝ) + 1)

/-! ## Tools -/

/-- Cochrane (2023), §20.2.2, p. 474 (tool): Markov's inequality for a nonnegative integrable
`f`, `P(f ≥ K) ≤ E[f]/K`. -/
theorem swpr_markov [IsFiniteMeasure P] {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω)
    (hf : Integrable f P) {K : ℝ} (hK : 0 < K) :
    P {ω | K ≤ f ω} ≤ ENNReal.ofReal ((∫ ω, f ω ∂P) / K) := by
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ hf0) hf K
  have hreal : P.real {ω | K ≤ f ω} ≤ (∫ ω, f ω ∂P) / K := by
    rw [le_div_iff₀ hK]; linarith
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Cochrane (2023), §20.2.2, p. 474 (tool): increments of a version of `∫_0^t G dW` are the
integrals over the interval, for a random `G` in the extended class. -/
theorem swpr_incr (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {G : ℝ → Ω → ℝ} (hG : ∀ T', MRepIntegrand P 𝓕 G 0 T')
    {N : ℝ → Ω → ℝ} (hN : ∀ t, 0 ≤ t → N t =ᵐ[P] mrepInt P 𝓕 W G 0 t) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : (fun ω => N b ω - N a ω) =ᵐ[P] mrepInt P 𝓕 W G a b := by
  filter_upwards [hN a ha, hN b (ha.trans hab), mrepInt_add_mrepInt hB hW h𝓕 le_rfl ha hab (hG b)]
    with ω h1 h2 h3
  rw [h1, h2, h3]
  ring

/-- **Cochrane (2023), §20.2.2, p. 474 (tool): Doob's inequality over a unit interval for a random
loading.** For a continuous version `N` of `∫_0^t G dW`,
`E[(sup_{u ∈ [n,n+1]}|N_u − N_n|)²] ≤ 4E∫_n^{n+1} G²`. -/
theorem swpr_doob (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {G : ℝ → Ω → ℝ} (hG : ∀ T', MRepIntegrand P 𝓕 G 0 T')
    {N : ℝ → Ω → ℝ} (hN : ∀ t, 0 ≤ t → N t =ᵐ[P] mrepInt P 𝓕 W G 0 t)
    (hNc : ∀ ω, Continuous fun t => N t ω) (n : ℕ) :
    Integrable (fun ω => pathSup (n : ℝ) ((n : ℝ) + 1) (fun u ω => N u ω - N n ω) ω ^ 2) P ∧
      ∫ ω, pathSup (n : ℝ) ((n : ℝ) + 1) (fun u ω => N u ω - N n ω) ω ^ 2 ∂P ≤
        4 * ∫ x, Function.uncurry G x ^ 2 ∂mrepMeasure P n ((n : ℝ) + 1) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hs0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsT : (n : ℝ) < n + 1 := by linarith
  have hGu : ∀ u, (n : ℝ) ≤ u → MRepIntegrand P 𝓕 G n u := fun u _ => mrep_mono (hG u) hs0 le_rfl
  set Y : ℝ → Ω → ℝ := fun u => mrepInt P 𝓕 W G n u with hY
  have hYm : ∀ u ∈ Set.Icc (n : ℝ) (n + 1), StronglyMeasurable[𝓕 u] (Y u) := fun u hu =>
    stronglyMeasurable_mrepInt hB hW h𝓕 hs0 (hGu u hu.1)
  have hY2 : ∀ u ∈ Set.Icc (n : ℝ) (n + 1), MemLp (Y u) 2 P := fun u hu =>
    memLp_mrepInt hB hW h𝓕 hs0 (hGu u hu.1)
  have horth : ∀ u ∈ Set.Icc (n : ℝ) (n + 1), ∀ Z : Ω → ℝ, StronglyMeasurable[𝓕 u] Z →
      MemLp Z 2 P → ∫ ω, Z ω * (Y ((n : ℝ) + 1) ω - Y u ω) ∂P = 0 := by
    intro u hu Z hZ hZ2
    have hadd := mrepInt_add_mrepInt hB hW h𝓕 hs0 hu.1 hu.2 (hGu _ hsT.le)
    have hz := mrepInt_integral_mul_eq_zero hB hW h𝓕 (hs0.trans hu.1)
      (mrep_mono (hG ((n : ℝ) + 1)) (hs0.trans hu.1) le_rfl) hZ hZ2
    rw [← hz]
    refine integral_congr_ae ?_
    filter_upwards [hadd] with ω hω
    simp only [hY, hω]
    ring
  have hMY : ∀ u ∈ Set.Icc (n : ℝ) (n + 1), (fun ω => N u ω - N n ω) =ᵐ[P] Y u := fun u hu =>
    swpr_incr hB hW h𝓕 hG hN hs0 hu.1
  have hMr : ∀ᵐ ω ∂P, ∀ x ∈ Set.Icc (n : ℝ) (n + 1),
      ContinuousWithinAt (fun u => N u ω - N n ω) (Set.Icc x ((n : ℝ) + 1)) x :=
    ae_of_all _ fun ω x _ => ((hNc ω).sub continuous_const).continuousWithinAt
  obtain ⟨hi, hle⟩ := doob_sq_pathSup hsT hYm hY2 horth (M := fun u ω => N u ω - N n ω) hMY hMr
  refine ⟨hi, hle.trans (le_of_eq ?_)⟩
  congr 1
  have hsq : (fun ω => (N ((n : ℝ) + 1) ω - N n ω) ^ 2) =ᵐ[P]
      fun ω => mrepInt P 𝓕 W G n ((n : ℝ) + 1) ω ^ 2 :=
    (hMY _ ⟨hsT.le, le_rfl⟩).mono fun ω hω => by
      change (N ((n : ℝ) + 1) ω - N n ω) ^ 2 = _
      rw [show N ((n : ℝ) + 1) ω - N n ω = mrepInt P 𝓕 W G n ((n : ℝ) + 1) ω from hω]
  rw [integral_congr_ae hsq, mrep_isometry hB hW h𝓕 hs0 (hGu _ hsT.le)]

/-- Cochrane (2023), §20.2.2, p. 474 (tool): a continuous path tending to zero is bounded on
`[0, ∞)`. -/
theorem swpr_bdd_of_tendsto {f : ℝ → ℝ} (hf : Continuous f) (h0 : Tendsto f atTop (𝓝 0)) :
    BddOnIci f := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h0.eventually (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 N) hf.continuousOn
  refine ⟨max C 1, fun t ht => ?_⟩
  rcases le_or_gt t N with h | h
  · have : |f t| ≤ C := by simpa [Real.norm_eq_abs] using hC t ⟨ht, h⟩
    exact this.trans (le_max_left _ _)
  · have := hN t h.le
    rw [Real.dist_0_eq_abs] at this
    exact this.le.trans (le_max_right _ _)

/-! ## The random part dies out -/

/-- **Cochrane (2023), §20.2.2, p. 474: a random loading of finite weighted energy contributes a
vanishing innovation.** If `G` is in the extended class on every `[0, T']`,
`Σ_n e^{−2λn}E∫_n^{n+1} G² < ∞`, `λ > 0`, and `N` is a continuous version of `∫_0^t G dW`, then
`e^{−λt}N_t → 0` almost surely. -/
theorem swpr_zeta_vanish (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 < lam) {G : ℝ → Ω → ℝ}
    (hG : ∀ T', MRepIntegrand P 𝓕 G 0 T') (hE : Summable (swprEnergy P lam G))
    {N : ℝ → Ω → ℝ} (hN : ∀ t, 0 ≤ t → N t =ᵐ[P] mrepInt P 𝓕 W G 0 t)
    (hNc : ∀ ω, Continuous fun t => N t ω) :
    ∀ᵐ ω ∂P, Tendsto (fun t => innovZeta lam N t ω) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hE0 : ∀ n, 0 ≤ swprEnergy P lam G n := fun n =>
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  set δ : ℕ → Ω → ℝ := fun n ω =>
    Real.exp (-(lam * ((n : ℝ) + 1))) * mrepInt P 𝓕 W G n ((n : ℝ) + 1) ω with hδ
  have hGn : ∀ n : ℕ, MRepIntegrand P 𝓕 G n ((n : ℝ) + 1) := fun n =>
    mrep_mono (hG _) (Nat.cast_nonneg n) le_rfl
  -- the AR(1) at the integers
  have hzeta : ∀ᵐ ω ∂P, ∀ n : ℕ, innovZeta lam N n ω = swubSeq (Real.exp (-lam)) δ n ω := by
    set I : ℝ → Ω → ℝ := fun t => mrepInt P 𝓕 W G 0 t with hI
    have hxI : ∀ n : ℕ, (fun ω => swubSeq (Real.exp (-lam)) δ n ω) =ᵐ[P]
        fun ω => Real.exp (-(lam * n)) * I n ω := by
      intro n
      induction n with
      | zero =>
        have hi := mrep_isometry hB hW h𝓕 le_rfl (hG 0)
        rw [mrepMeasure_of_le le_rfl, integral_zero_measure] at hi
        have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
          (memLp_mrepInt hB hW h𝓕 le_rfl (hG 0)).integrable_sq).1 hi
        filter_upwards [h0] with ω hω
        have hω' : I 0 ω = 0 := by simpa using hω
        simp [swubSeq, hω']
      | succ n ih =>
        have hadd := mrepInt_add_mrepInt hB hW h𝓕 le_rfl (Nat.cast_nonneg n)
          (by linarith : (n : ℝ) ≤ (n : ℝ) + 1) (hG ((n : ℝ) + 1))
        filter_upwards [ih, hadd] with ω h1 h2
        rw [swubSeq_succ, h1]
        simp only [hδ, hI]
        push_cast
        rw [h2]
        have hexp : Real.exp (-lam) * Real.exp (-(lam * n)) =
            Real.exp (-(lam * ((n : ℝ) + 1))) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination (mrepInt P 𝓕 W G 0 n ω) * hexp
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [hN n (Nat.cast_nonneg n), hxI n] with ω h1 h2
    rw [innovZeta, h1, h2]
  -- the innovations have summable second moments
  have hδ2 : ∀ n, ∫ ω, δ n ω ^ 2 ∂P ≤ swprEnergy P lam G n := by
    intro n
    simp only [hδ, mul_pow]
    rw [integral_const_mul, mrep_isometry hB hW h𝓕 (Nat.cast_nonneg n) (hGn n), swprEnergy]
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _)
    refine pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) 2
    nlinarith
  have hδm : ∀ n, MemLp (δ n) 2 P := fun n =>
    (memLp_mrepInt hB hW h𝓕 (Nat.cast_nonneg n) (hGn n)).const_mul _
  have htail : ∀ K : ℝ, 0 < K → ∑' n, P {ω | K < |δ n ω|} ≠ ∞ := by
    intro K hK
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n =>
      (swpcv_cheb (hδm n) hK).trans (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (hδ2 n) (sq_nonneg K))))
    exact (swpt_tsum_ofReal_ne_top_iff fun n => div_nonneg (hE0 n) (sq_nonneg K)).2
      (hE.div_const _)
  have hint : ∀ᵐ ω ∂P, Tendsto (fun n => swubSeq (Real.exp (-lam)) δ n ω) atTop (𝓝 0) :=
    swpar_ae_tendsto_zero (swpc_abs_exp_lt hlam) htail
  -- excursions between the integers
  have hexc : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Set.Icc (n : ℝ) (n + 1),
      |innovZeta lam N u ω| ≤ |innovZeta lam N n ω| + 1 / ((m : ℝ) + 1) * Real.exp lam := by
    intro m
    set K : ℝ := 1 / ((m : ℝ) + 1) with hK
    have hK0 : 0 < K := by positivity
    set e : ℕ → ℝ := fun n : ℕ => Real.exp (lam * ((n : ℝ) + 1)) with he
    set F : ℕ → Set Ω := fun n : ℕ =>
      {ω | (K * e n) ^ 2 ≤ pathSup (n : ℝ) ((n : ℝ) + 1) (fun u ω => N u ω - N n ω) ω ^ 2}
      with hF
    have hFle : ∀ n, P (F n) ≤ ENNReal.ofReal (4 * swprEnergy P lam G n / K ^ 2) := by
      intro n
      obtain ⟨hi, hle⟩ := swpr_doob hB hW h𝓕 hG hN hNc n
      refine (swpr_markov (fun _ => sq_nonneg _) hi (by positivity)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hen : Real.exp (-(lam * n)) ^ 2 * (K * e n) ^ 2 ≥ K ^ 2 := by
        have : Real.exp (-(lam * n)) * e n ≥ 1 := by
          simp only [he]
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        have h2 : Real.exp (-(lam * n)) ^ 2 * (K * e n) ^ 2 =
            (Real.exp (-(lam * n)) * e n) ^ 2 * K ^ 2 := by ring
        rw [h2, ge_iff_le]
        exact le_mul_of_one_le_left (sq_nonneg K) (one_le_pow₀ this)
      have hI0 : 0 ≤ ∫ x, Function.uncurry G x ^ 2 ∂mrepMeasure P n ((n : ℝ) + 1) :=
        integral_nonneg fun _ => sq_nonneg _
      rw [div_le_div_iff₀ (by positivity) (by positivity), swprEnergy]
      calc (∫ ω, pathSup (n : ℝ) ((n : ℝ) + 1) (fun u ω => N u ω - N n ω) ω ^ 2 ∂P) * K ^ 2
          ≤ (4 * ∫ x, Function.uncurry G x ^ 2 ∂mrepMeasure P n ((n : ℝ) + 1)) * K ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg K)
        _ ≤ (4 * ∫ x, Function.uncurry G x ^ 2 ∂mrepMeasure P n ((n : ℝ) + 1)) *
              (Real.exp (-(lam * n)) ^ 2 * (K * e n) ^ 2) :=
            mul_le_mul_of_nonneg_left hen (by positivity)
        _ = _ := by ring
    have hsum : ∑' n, P (F n) ≠ ∞ :=
      ne_top_of_le_ne_top ((swpt_tsum_ofReal_ne_top_iff fun n =>
        div_nonneg (mul_nonneg (by norm_num) (hE0 n)) (sq_nonneg K)).2
          ((hE.mul_left 4).div_const _)) (ENNReal.tsum_le_tsum hFle)
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    filter_upwards [hω] with n hn u hu
    simp only [hF, Set.mem_ofPred_eq, not_le] at hn
    have hps0 : 0 ≤ pathSup (n : ℝ) ((n : ℝ) + 1) (fun u ω => N u ω - N n ω) ω :=
      pathSup_nonneg _ _ _ _
    have hlt : pathSup (n : ℝ) ((n : ℝ) + 1) (fun u ω => N u ω - N n ω) ω < K * e n :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hn
    have hcont : ContinuousOn (fun u => N u ω - N n ω) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
      ((hNc ω).sub continuous_const).continuousOn
    have h1 : |N u ω - N n ω| ≤ K * e n :=
      (abs_le_pathSup_of_continuousOn hcont hu).trans hlt.le
    have hexpu : Real.exp (-(lam * u)) ≤ Real.exp (-(lam * n)) :=
      Real.exp_le_exp.2 (by nlinarith [hu.1])
    have hMu : |N u ω| ≤ |N n ω| + |N u ω - N n ω| := by
      have := abs_add_le (N n ω) (N u ω - N n ω)
      rwa [add_sub_cancel] at this
    have key : Real.exp (-(lam * n)) * (K * e n) = K * Real.exp lam := by
      have h2 : Real.exp (-(lam * n)) * e n = Real.exp lam := by
        simp only [he]; rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(lam * n)) * (K * e n) = K * (Real.exp (-(lam * n)) * e n) := by ring
        _ = K * Real.exp lam := by rw [h2]
    unfold innovZeta
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(lam * u)) * |N u ω| ≤ Real.exp (-(lam * n)) * |N u ω| :=
          mul_le_mul_of_nonneg_right hexpu (abs_nonneg _)
      _ ≤ Real.exp (-(lam * n)) * (|N n ω| + K * e n) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = Real.exp (-(lam * n)) * |N n ω| + K * Real.exp lam := by rw [mul_add, key]
  filter_upwards [ae_all_iff.2 hexc, hzeta, hint] with ω h1 h2 h3
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hel := Real.exp_pos lam
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / (2 * Real.exp lam) by positivity)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (h1 m)
  have h3' : Tendsto (fun n : ℕ => innovZeta lam N n ω) atTop (𝓝 0) :=
    h3.congr fun n => (h2 n).symm
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 h3' (ε / 2) (by positivity)
  refine ⟨((max N1 N2 : ℕ) : ℝ), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg _) ht
  have hnN : max N1 N2 ≤ ⌊t⌋₊ := Nat.le_floor ht
  have hu : t ∈ Set.Icc (⌊t⌋₊ : ℝ) (⌊t⌋₊ + 1) := ⟨Nat.floor_le ht0, (Nat.lt_floor_add_one t).le⟩
  have hb1 := hN1 ⌊t⌋₊ (le_of_max_le_left hnN) t hu
  have hb2 := hN2 ⌊t⌋₊ (le_of_max_le_right hnN)
  rw [Real.dist_0_eq_abs] at hb2 ⊢
  have h4 : 1 / ((m : ℝ) + 1) * (2 * Real.exp lam) < ε := by
    rwa [lt_div_iff₀ (by positivity)] at hm
  have h5 : 1 / ((m : ℝ) + 1) * Real.exp lam < ε / 2 := by nlinarith
  linarith

/-! ## The dichotomy with a random perturbation -/

/-- **Cochrane (2023), §20.2.2, p. 474 "do not explode", under uncertainty: the criterion of the
deterministic part decides, for random loadings close to it.** Let `W` be pre-Brownian with
measurable values and a.s. continuous paths, `𝓕` admissible, `λ > 0`, `b` measurable in
`L²_loc`, `G` random in the extended class on every `[0, T']` with
`Σ_n e^{−2λn}E∫_n^{n+1} G² < ∞`, `c ∈ ℝ`, and `M` any process with continuous paths and
`M_t = c + ∫_0^t (e^{λu}b(u) + G_u) dW_u` a.s. for `t ≥ 0`. Then for `ζ = e^{−λt}M`, almost
surely: unbounded above and below at the integers if `¬ SwpcBounded b`; bounded on `[0, ∞)` if
`SwpcBounded b`; `ζ_t → 0` if `SwpcVanish b`; `ζ_t ↛ 0` if `¬ SwpcVanish b`. -/
theorem swpr_dichotomy (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω) {lam : ℝ}
    (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) {G : ℝ → Ω → ℝ}
    (hG : ∀ T', MRepIntegrand P 𝓕 G 0 T') (hE : Summable (swprEnergy P lam G)) (c : ℝ)
    {M : ℝ → Ω → ℝ} (hM : ∀ t, 0 ≤ t → M t =ᵐ[P]
      fun ω => c + mrepInt P 𝓕 W (fun u ω => loadH lam b u + G u ω) 0 t ω)
    (hMc : ∀ ω, Continuous fun t => M t ω) :
    (¬ SwpcBounded b → ∀ᵐ ω ∂P, ∀ K : ℝ, (∃ᶠ n : ℕ in atTop, K < innovZeta lam M n ω) ∧
      ∃ᶠ n : ℕ in atTop, innovZeta lam M n ω < K) ∧
    (SwpcBounded b → ∀ᵐ ω ∂P, BddOnIci fun t => innovZeta lam M t ω) ∧
    (SwpcVanish b → ∀ᵐ ω ∂P, Tendsto (fun t => innovZeta lam M t ω) atTop (𝓝 0)) ∧
    (¬ SwpcVanish b → ∀ᵐ ω ∂P, ¬ Tendsto (fun t => innovZeta lam M t ω) atTop (𝓝 0)) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hHb : ∀ T', MRepIntegrand P 𝓕 (fun u (_ : Ω) => loadH lam b u) 0 T' := fun T' =>
    swloc_mrepIntegrand_det (P := P) 𝓕 (swpc_memLp_loadH hlam hbm hbL T')
  obtain ⟨Mb, -, hMbI, -, hMbc, -⟩ := swmrep_exists_continuous_augment hB hW h𝓕 hcont le_rfl hHb
  set N : ℝ → Ω → ℝ := fun t ω => M t ω - c - Mb t ω with hNdef
  have hNc : ∀ ω, Continuous fun t => N t ω := fun ω => ((hMc ω).sub continuous_const).sub
    (hMbc ω)
  have hN : ∀ t, 0 ≤ t → N t =ᵐ[P] mrepInt P 𝓕 W G 0 t := by
    intro t ht
    filter_upwards [hM t ht, hMbI t ht, mrepInt_add hB hW h𝓕 le_rfl (hHb t) (hG t)]
      with ω h1 h2 h3
    simp only [hNdef]
    rw [h1, h2]
    have h3' : mrepInt P 𝓕 W (fun u ω => loadH lam b u + G u ω) 0 t ω =
        mrepInt P 𝓕 W (fun u _ => loadH lam b u) 0 t ω + mrepInt P 𝓕 W G 0 t ω := h3
    rw [h3']
    ring
  have hr := swpr_zeta_vanish hB hW h𝓕 hlam hG hE hN hNc
  have hcexp : Tendsto (fun t => Real.exp (-(lam * t)) * c) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => Real.exp (-(lam * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop hlam))
    simpa using h1.mul_const c
  set r : ℝ → Ω → ℝ := fun t ω => Real.exp (-(lam * t)) * c + innovZeta lam N t ω with hrdef
  have hsplit : ∀ t ω, innovZeta lam M t ω = innovZeta lam Mb t ω + r t ω := fun t ω => by
    simp only [hrdef, innovZeta, hNdef]; ring
  have hr0 : ∀ᵐ ω ∂P, Tendsto (fun t => r t ω) atTop (𝓝 0) := by
    filter_upwards [hr] with ω hω
    simpa using hcexp.add hω
  have hrc : ∀ ω, Continuous fun t => r t ω := fun ω => by
    simp only [hrdef, innovZeta]
    have := hNc ω
    fun_prop
  refine ⟨fun hb => ?_, fun hb => ?_, fun hb => ?_, fun hb => ?_⟩
  · filter_upwards [swpc_zeta_unbounded hB hW h𝓕 hlam hbm hbL hMbI hb, hr0] with ω h1 h2 K
    have hev : ∀ᶠ n : ℕ in atTop, |r n ω| < 1 := by
      have := (h2.comp tendsto_natCast_atTop_atTop).eventually
        (Metric.ball_mem_nhds 0 one_pos)
      exact this.mono fun n hn => by
        simpa [Metric.mem_ball, Real.dist_0_eq_abs] using hn
    refine ⟨((h1 (K + 1)).1.and_eventually hev).mono fun n hn => ?_,
      ((h1 (K - 1)).2.and_eventually hev).mono fun n hn => ?_⟩
    · rw [hsplit]; linarith [(abs_lt.1 hn.2).1, hn.1]
    · rw [hsplit]; linarith [(abs_lt.1 hn.2).2, hn.1]
  · filter_upwards [swpc_zeta_bounded hB hW h𝓕 hlam hbm hbL hMbI hMbc hb, hr0] with ω h1 h2
    obtain ⟨K1, hK1⟩ := h1
    obtain ⟨K2, hK2⟩ := swpr_bdd_of_tendsto (hrc ω) h2
    refine ⟨K1 + K2, fun t ht => ?_⟩
    change |innovZeta lam M t ω| ≤ K1 + K2
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (hK1 t ht) (hK2 t ht))
  · filter_upwards [swpc_zeta_tendsto hB hW h𝓕 hlam hbm hbL hMbI hMbc hb, hr0] with ω h1 h2
    simp only [hsplit]
    simpa using h1.add h2
  · filter_upwards [swpc_zeta_not_tendsto hB hW h𝓕 hlam hbm hbL hMbI hb, hr0] with ω h1 h2 h3
    refine h1 ?_
    have := h3.sub h2
    simp only [sub_zero] at this
    refine this.congr fun t => ?_
    rw [hsplit]; ring

/-- **Cochrane (2023), (20.5)–(20.6), p. 474 and §20.2.2 "do not explode", under uncertainty:
equilibria with a random loading close to a deterministic one.** Let `W` be pre-Brownian with
measurable values and a.s. continuous paths, `𝓕` admissible, `σ, κ > 0`, `b` measurable in
`L²_loc`, `G` random in the extended class on every `[0, T']` with finite weighted energy, and
`H = e^{λ^b u}b(u) + G` with `E∫_0^t H² ≤ K e^{2λ^b t}`. For every `c` there is a mean-square
bounded equilibrium of the trap experiment for the completed filtration with
`π = wPi(0) + e^{−λ^b t}M`, `M_t = c + ∫_0^t H dW` a.s., and, almost surely, the inflation path is
unbounded above and below if `¬ SwpcBounded b`, bounded if `SwpcBounded b`, and
`π_t − wPi(0)_t → 0` iff `SwpcVanish b`. -/
theorem swpr_loading_dichotomy (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω) {σ ρ κ : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (T u g c : ℝ) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) {G : ℝ → Ω → ℝ}
    (hG : ∀ T', MRepIntegrand P 𝓕 G 0 T') (hE : Summable (swprEnergy P (lamb ρ κ σ) G)) {K : ℝ}
    (hK : ∀ t, 0 ≤ t → ∫ x, Function.uncurry (fun u ω => loadH (lamb ρ κ σ) b u + G u ω) x ^ 2
      ∂mrepMeasure P 0 t ≤ K * Real.exp (2 * lamb ρ κ σ * t)) :
    ∃ M : ℝ → Ω → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[P] fun ω =>
        c + mrepInt P 𝓕 W (fun u ω => loadH (lamb ρ κ σ) b u + G u ω) 0 t ω) ∧
      IsStochEqm σ ρ κ P (augment P 𝓕) (fun _ => 0) (trapStep u T) (trapStep g T)
        (fun _ _ => 0) (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M))
        (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      BddL2 P (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      (¬ SwpcBounded b → ∀ᵐ ω ∂P,
        ¬ BddAbove ((fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) ∧
          ¬ BddBelow ((fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) ''
            Set.Ici 0)) ∧
      (SwpcBounded b → ∀ᵐ ω ∂P,
        BddAbove ((fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) ∧
          BddBelow ((fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) ''
            Set.Ici 0)) ∧
      (SwpcVanish b → ∀ᵐ ω ∂P, Tendsto (fun t =>
        zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω - wPi σ κ ρ T u g 0 t) atTop (𝓝 0)) ∧
      (¬ SwpcVanish b → ∀ᵐ ω ∂P, ¬ Tendsto (fun t =>
        zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω - wPi σ κ ρ T u g 0 t)
          atTop (𝓝 0)) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hlam : 0 < lamb ρ κ σ := lamb_pos hκ hσ
  have hH : ∀ T', MRepIntegrand P 𝓕 (fun u ω => loadH (lamb ρ κ σ) b u + G u ω) 0 T' :=
    fun T' => mrep_add (swloc_mrepIntegrand_det (P := P) 𝓕 (swpc_memLp_loadH hlam hbm hbL T'))
      (hG T')
  obtain ⟨M, hMI, hMc, heq, -, -, -, hbπ⟩ :=
    swinnov_eqm_of_integrand hB hW h𝓕 hcont hσ hκ T u g c hH hK
  obtain ⟨h1, h2, h3, h4⟩ := swpr_dichotomy hB hW h𝓕 hcont hlam hbm hbL hG hE c hMI hMc
  have hdiff : ∀ t ω, zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω - wPi σ κ ρ T u g 0 t =
      innovZeta (lamb ρ κ σ) M t ω := fun t ω => by simp only [zPi, add_sub_cancel_left]
  refine ⟨M, hMI, heq, hbπ, fun hb => ?_, fun hb => ?_, fun hb => ?_, fun hb => ?_⟩
  · filter_upwards [swub_det_add_unbounded (h1 hb) one_ne_zero
      (wPath_bdd (ρ := ρ) hκ hσ T u g 0).2] with ω hω
    have hω' : ∀ K : ℝ,
        (∃ᶠ t in atTop, K < zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) ∧
          ∃ᶠ t in atTop, zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω < K := by
      simpa only [zPi, one_mul] using hω
    exact swub_sup_inf_of_frequently hω'
  · filter_upwards [h2 hb] with ω hω
    exact (swub_paths_bdd hσ hκ T u g 0 hω).1
  · filter_upwards [h3 hb] with ω hω
    simpa only [hdiff] using hω
  · filter_upwards [h4 hb] with ω hω
    simpa only [hdiff] using hω

end Cochrane.ZeroBound.TidyR11StochWerningPathsRandom
