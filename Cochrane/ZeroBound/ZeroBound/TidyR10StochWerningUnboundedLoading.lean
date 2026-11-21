/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR10StochWerningUnboundedAR
import ZeroBound.TidyR10StochWerningUnboundedGauss
import ZeroBound.TidyR9StochWerningInnovations

/-!
# Almost-sure unboundedness with time-varying innovation loadings

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, p. 474 ("do not
explode as time increases") and p. 475 (Figure 20.4), under uncertainty.

TidyR8StochWerningRecurrence proves that the equilibria with a CONSTANT innovation loading
`b ≠ 0` have `sup_t π_t = +∞` and `inf_t π_t = −∞` almost surely. Here the loading is a
deterministic function `b(u)`, only continuous, with the innovation `dπ_t = b(t)dW_t`:
`π_t = wPi_t + ζ_t`, `ζ_t = e^{−λ^b t}M_t`, `M_t = ∫_0^t e^{λ^b u}b(u)dW_u`. The condition is
that news keeps arriving: **`∫_n^{n+1} b² ≥ c > 0` for every `n`** (e.g. `|b| ≥ c₀ > 0`,
`swub_unit_lower`). No upper bound on `b` is needed for the unboundedness; the existence
results used here assume one (`TidyR8StochWerningMartingale.isStochEqm_loading`,
`TidyR9StochWerningInnovations.swinnov_loading_continuous`; unbounded loadings under a growth
condition are in TidyR10StochWerningLocLoading). The condition is sufficient, not necessary: a
loading that vanishes after a date gives bounded paths (TidyR10StochWerningUnboundedVanish), but
loadings that fade to zero slowly can still give unbounded paths; the exact criterion is in
TidyR11StochWerningPathsCriterion (`swpc_loading_bdd_iff`).

The argument: sampled at the integers, `ζ_{n+1} = e^{−λ}ζ_n + ε_n` with
`ε_n = e^{−λ(n+1)}∫_n^{n+1} e^{λu}b(u)dW_u` independent centred Gaussians
(`TidyR10StochWerningUnboundedGauss.swub_iIndepFun_innov`) with different variances;
`ζ_{n+1} ~ N(0, V_{n+1})` with `V_{n+1} ≥ e^{−2λ}c` (`swub_var_lower`), so `P(ζ_{n+1} > K)` is
bounded below uniformly (`TidyR10StochWerningUnboundedAR.swub_gauss_tail`), and the 0-1 law
(`TidyR10StochWerningUnboundedAR.swub_frequently_gt`) does the rest.

## Main results

* **`swub_zeta_frequently`**: for every process `M` with `M_n = ∫_0^n e^{λu}b(u)dW_u` a.s. at
  the integers, almost surely `e^{−λn}M_n > K` and `< K` for infinitely many `n`, every `K`;
* **`swub_zPi_sup_inf`, `swub_zX_sup_inf`**: hence `sup_{t ≥ 0} π_t = +∞`, `inf π_t = −∞`, and the
  same for `x`, almost surely;
* **`swub_loading_C1_sup_inf`**: the `C¹`-loading equilibria of
  `TidyR8StochWerningMartingale.isStochEqm_loading` (natural filtration) are unbounded;
* **`swub_loading_continuous_sup_inf`**: the continuous-loading equilibria of
  `TidyR9StochWerningInnovations.swinnov_loading_continuous` (completed filtration) are;
* non-vacuity on bmPath: `bmPath_swub_two_add_sin` (`b = 2 + sin`, `C¹`) and
  `bmPath_swub_one_add_abs_sin` (`b = 1 + |sin|`, continuous, not differentiable at `0`:
  `swub_not_differentiableAt_one_add_abs_sin`).
-/

namespace Cochrane.ZeroBound.TidyR10StochWerningUnboundedLoading

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR7StochWerningTrap
open Cochrane.ZeroBound.TidyR7StochWerningExist
open Cochrane.ZeroBound.TidyR8StochWerningMartingale
open Cochrane.ZeroBound.TidyR9StochWerningInnovations
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR7ItoIntegral Cochrane.ZeroBound.TidyR10DoobAugment
  Cochrane.ZeroBound.TidyR7WienerGaussian
open Cochrane.ZeroBound.TidyR10StochWerningUnboundedAR
  Cochrane.ZeroBound.TidyR10StochWerningUnboundedGauss
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-! ## The variance bound -/

/-- Cochrane (2023), §20.2.2, p. 474: a loading bounded away from zero, `|b(u)| ≥ c₀ ≥ 0` for
`u ≥ 0`, keeps news arriving: `∫_n^{n+1} b² ≥ c₀²` for every `n`. -/
theorem swub_unit_lower {b : ℝ → ℝ} (hb : Continuous b) {c0 : ℝ} (hc0 : 0 ≤ c0)
    (hlow : ∀ u, 0 ≤ u → c0 ≤ |b u|) (n : ℕ) :
    c0 ^ 2 ≤ ∫ u in (n : ℝ)..((n : ℝ) + 1), b u ^ 2 := by
  have h := intervalIntegral.integral_mono_on (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
    ((continuous_const (y := c0 ^ 2)).intervalIntegrable (μ := volume) _ _)
    ((by fun_prop : Continuous fun u => b u ^ 2).intervalIntegrable (μ := volume) _ _)
    fun u hu => by
      have h1 := hlow u ((Nat.cast_nonneg n).trans hu.1)
      rw [← sq_abs (b u)]
      exact pow_le_pow_left₀ hc0 h1 2
  simpa using h

/-- Cochrane (2023), §20.2.2, p. 474: **the variance of `ζ_{n+1}` is bounded below**: with
`h(u) = e^{λu}b(u)`, `λ ≥ 0` and `∫_n^{n+1} b² ≥ c`,
`e^{−2λ}c ≤ e^{−2λ(n+1)}∫_0^{n+1} h²`. -/
theorem swub_var_lower {lam : ℝ} (hlam : 0 ≤ lam) {b : ℝ → ℝ} (hb : Continuous b) {c : ℝ}
    (hbc : ∀ n : ℕ, c ≤ ∫ u in (n : ℝ)..((n : ℝ) + 1), b u ^ 2) (n : ℕ) :
    Real.exp (-lam) ^ 2 * c ≤ Real.exp (-(lam * ((n : ℝ) + 1))) ^ 2 *
      ∫ u in (0 : ℝ)..((n : ℝ) + 1), loadH lam b u ^ 2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hhc : Continuous fun u => loadH lam b u ^ 2 := by unfold loadH; fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := (n : ℝ))
    (c := (n : ℝ) + 1) (hhc.intervalIntegrable (μ := volume) _ _)
    (hhc.intervalIntegrable (μ := volume) _ _)
  have h0 : 0 ≤ ∫ u in (0 : ℝ)..(n : ℝ), loadH lam b u ^ 2 :=
    intervalIntegral.integral_nonneg hn fun u _ => sq_nonneg _
  have h1 : Real.exp (lam * n) ^ 2 * ∫ u in (n : ℝ)..((n : ℝ) + 1), b u ^ 2 ≤
      ∫ u in (n : ℝ)..((n : ℝ) + 1), loadH lam b u ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun u => Real.exp (lam * n) ^ 2 * b u ^ 2).intervalIntegrable
        _ _) (hhc.intervalIntegrable _ _) fun u hu => ?_
    simp only [loadH, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.1 hlam)) 2
  have he : Real.exp (-(lam * ((n : ℝ) + 1))) ^ 2 * Real.exp (lam * n) ^ 2 =
      Real.exp (-lam) ^ 2 := by
    rw [← mul_pow, ← Real.exp_add]
    congr 2
    ring
  have hc1 := hbc n
  have hpos : 0 ≤ Real.exp (-(lam * ((n : ℝ) + 1))) ^ 2 := sq_nonneg _
  have hpos' : 0 ≤ Real.exp (lam * n) ^ 2 := sq_nonneg _
  calc Real.exp (-lam) ^ 2 * c
      = Real.exp (-(lam * ((n : ℝ) + 1))) ^ 2 * (Real.exp (lam * n) ^ 2 * c) := by
        rw [← he]; ring
    _ ≤ Real.exp (-(lam * ((n : ℝ) + 1))) ^ 2 *
        (Real.exp (lam * n) ^ 2 * ∫ u in (n : ℝ)..((n : ℝ) + 1), b u ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 hpos') hpos
    _ ≤ Real.exp (-(lam * ((n : ℝ) + 1))) ^ 2 *
        ∫ u in (0 : ℝ)..((n : ℝ) + 1), loadH lam b u ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hpos
        rw [← hsplit]
        linarith

/-! ## Recurrence of the sampled innovation -/

/-- **Cochrane (2023), §20.2.2, p. 474: with a time-varying loading that keeps delivering news,
the stable-direction innovation is almost surely unbounded above and below.** Let `W` be
pre-Brownian with measurable values, `𝓕` admissible, `λ > 0`, `b` continuous with
`∫_n^{n+1} b² ≥ c > 0` for every `n`, and `M` any process with
`M_n = ∫_0^n e^{λu}b(u)dW_u` a.s. at every integer `n`. Then almost surely, for every `K`,
`e^{−λn}M_n > K` for infinitely many `n` and `e^{−λn}M_n < K` for infinitely many `n`. -/
theorem swub_zeta_frequently (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hb : Continuous b)
    {c : ℝ} (hc : 0 < c) (hbc : ∀ n : ℕ, c ≤ ∫ u in (n : ℝ)..((n : ℝ) + 1), b u ^ 2)
    {M : ℝ → Ω → ℝ}
    (hM : ∀ n : ℕ, M n =ᵐ[P] itoInt P 𝓕 W (fun u _ => loadH lam b u) 0 n) :
    ∀ᵐ ω ∂P, ∀ K : ℝ, (∃ᶠ n : ℕ in atTop, K < innovZeta lam M n ω) ∧
      ∃ᶠ n : ℕ in atTop, innovZeta lam M n ω < K := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set h : ℝ → ℝ := loadH lam b with hh
  have hhc : Continuous h := by rw [hh]; unfold loadH; fun_prop
  set a : ℝ := Real.exp (-lam) with ha
  set e : ℕ → ℝ := fun n => Real.exp (-(lam * ((n : ℝ) + 1))) with he
  set δ : ℕ → Ω → ℝ := fun n ω => e n * swubInnov P 𝓕 W h n ω with hδ
  set I : ℝ → Ω → ℝ := fun t => itoInt P 𝓕 W (fun u _ => h u) 0 t with hI
  set x := swubSeq a δ with hx
  have ha1 : |a| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hδm : ∀ n, Measurable (δ n) := fun n => (measurable_swubInnov h n).const_mul _
  have hind : iIndepFun δ P :=
    (swub_iIndepFun_innov hB hW h𝓕 hhc).comp (fun n y => e n * y)
      (fun _ => measurable_const.mul measurable_id)
  have hxI : ∀ n : ℕ, x n =ᵐ[P] fun ω => Real.exp (-(lam * n)) * I n ω := by
    intro n
    induction n with
    | zero =>
      refine ae_of_all _ fun ω => ?_
      simp [hx, swubSeq, hI, itoInt_of_le]
    | succ n ih =>
      obtain ⟨C, hC⟩ := swub_itoIntegrand_det (P := P) (𝓕 := 𝓕) hhc 0 ((n : ℝ) + 1)
      have hadd := itoInt_add_itoInt hB hW h𝓕 le_rfl (Nat.cast_nonneg n)
        (by linarith : (n : ℝ) ≤ (n : ℝ) + 1) hC
      filter_upwards [ih, hadd] with ω h1 h2
      rw [hx, swubSeq_succ, ← hx, h1]
      simp only [hI, hδ, he, swubInnov]
      push_cast
      rw [h2]
      have hexp : a * Real.exp (-(lam * n)) = Real.exp (-(lam * ((n : ℝ) + 1))) := by
        rw [ha, ← Real.exp_add]; congr 1; ring
      linear_combination (I n ω) * hexp
  have hζ : ∀ᵐ ω ∂P, ∀ n : ℕ, innovZeta lam M n ω = x n ω := by
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [hM n, hxI n] with ω h1 h2
    rw [innovZeta, h1, h2]
  have hlaw : ∀ n : ℕ, P.map (I ((n : ℝ) + 1)) =
      gaussianReal 0 (∫ u in (0 : ℝ)..((n : ℝ) + 1), h u ^ 2).toNNReal := fun n =>
    swub_map_itoInt hB hW h𝓕 hhc le_rfl (by positivity)
  have hImeas : ∀ t, AEMeasurable (I t) P := fun t =>
    (stronglyMeasurable_itoInt.mono (𝓕.le t)).measurable.aemeasurable
  have hv0 : 0 < a ^ 2 * c := by positivity
  have hvar : ∀ n : ℕ, a ^ 2 * c ≤ e n ^ 2 *
      ((∫ u in (0 : ℝ)..((n : ℝ) + 1), h u ^ 2).toNNReal : ℝ) := by
    intro n
    rw [Real.coe_toNNReal _ (intervalIntegral.integral_nonneg (by positivity)
      fun u _ => sq_nonneg _)]
    exact swub_var_lower hlam.le hb hbc n
  have hxsucc : ∀ n : ℕ, x (n + 1) =ᵐ[P] fun ω => e n * I ((n : ℝ) + 1) ω := by
    intro n
    filter_upwards [hxI (n + 1)] with ω h1
    rw [h1]
    simp only [he]
    push_cast
    rfl
  have hgt := swub_frequently_gt ha1 hδm hind fun K => ⟨swubTail K (a ^ 2 * c),
    swub_gauss_tail_ne_zero K _, fun n => by
      rw [measure_congr ((hxsucc n).mono fun ω hω => by
        change (K < x (n + 1) ω) = (K < e n * I ((n : ℝ) + 1) ω); rw [hω])]
      exact swub_gauss_tail (hImeas _) (hlaw n) hv0 (hvar n) K⟩
  have hlt := swub_frequently_lt ha1 hδm hind fun K => ⟨swubTail (-K) (a ^ 2 * c),
    swub_gauss_tail_ne_zero (-K) _, fun n => by
      have hset : {ω | x (n + 1) ω < K} =ᵐ[P] {ω | -K < -e n * I ((n : ℝ) + 1) ω} :=
        (hxsucc n).mono fun ω hω => by
          change (x (n + 1) ω < K) = (-K < -e n * I ((n : ℝ) + 1) ω)
          rw [hω]
          apply propext
          constructor <;> intro h' <;> linarith
      rw [measure_congr hset]
      exact swub_gauss_tail (hImeas _) (hlaw n) hv0 (by rw [neg_sq]; exact hvar n) (-K)⟩
  filter_upwards [hζ, hgt, hlt] with ω h1 h2 h3 K
  simp only [h1]
  exact ⟨h2 K, h3 K⟩

/-! ## The equilibria -/

/-- Cochrane (2023), §20.2.2, p. 474 (tool): a bounded deterministic path plus a non-zero
multiple of a process that is unbounded above and below at the integers is unbounded above and
below at arbitrarily late dates. -/
theorem swub_det_add_unbounded {ζ : ℝ → Ω → ℝ}
    (hζ : ∀ᵐ ω ∂P, ∀ K : ℝ, (∃ᶠ n : ℕ in atTop, K < ζ n ω) ∧ ∃ᶠ n : ℕ in atTop, ζ n ω < K)
    {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℝ} (hf : BddOnIci f) :
    ∀ᵐ ω ∂P, ∀ K : ℝ, (∃ᶠ t in atTop, K < f t + c * ζ t ω) ∧
      ∃ᶠ t in atTop, f t + c * ζ t ω < K := by
  obtain ⟨K0, hK0⟩ := hf
  filter_upwards [hζ] with ω hω
  have hup : ∀ L : ℝ, ∃ᶠ n : ℕ in atTop, L < c * ζ n ω := by
    intro L
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · refine ((hω (L / c)).2).mono fun n hn => ?_
      have := mul_lt_mul_of_neg_left hn hneg
      rwa [mul_div_cancel₀ _ hc] at this
    · refine ((hω (L / c)).1).mono fun n hn => ?_
      have := mul_lt_mul_of_pos_left hn hpos
      rwa [mul_div_cancel₀ _ hc] at this
  have hdown : ∀ L : ℝ, ∃ᶠ n : ℕ in atTop, c * ζ n ω < L := by
    intro L
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · refine ((hω (L / c)).1).mono fun n hn => ?_
      have := mul_lt_mul_of_neg_left hn hneg
      rwa [mul_div_cancel₀ _ hc] at this
    · refine ((hω (L / c)).2).mono fun n hn => ?_
      have := mul_lt_mul_of_pos_left hn hpos
      rwa [mul_div_cancel₀ _ hc] at this
  intro K
  refine ⟨tendsto_natCast_atTop_atTop.frequently ((hup (K + K0)).mono fun n hn => ?_),
    tendsto_natCast_atTop_atTop.frequently ((hdown (K - K0)).mono fun n hn => ?_)⟩
  · have := (abs_le.1 (hK0 n (Nat.cast_nonneg n))).1
    linarith
  · have := (abs_le.1 (hK0 n (Nat.cast_nonneg n))).2
    linarith

/-- Cochrane (2023), §20.2.2, p. 474 (tool): a path that exceeds every level, and falls below
every level, at arbitrarily late dates is unbounded above and below on `[0, ∞)`. -/
theorem swub_sup_inf_of_frequently {y : ℝ → ℝ}
    (hy : ∀ K : ℝ, (∃ᶠ t in atTop, K < y t) ∧ ∃ᶠ t in atTop, y t < K) :
    ¬ BddAbove (y '' Set.Ici 0) ∧ ¬ BddBelow (y '' Set.Ici 0) := by
  refine ⟨fun ⟨K, hK⟩ => ?_, fun ⟨K, hK⟩ => ?_⟩
  · obtain ⟨t, ht, ht0⟩ := ((hy K).1.and_eventually (eventually_ge_atTop 0)).exists
    exact absurd (hK ⟨t, ht0, rfl⟩) (not_le.2 ht)
  · obtain ⟨t, ht, ht0⟩ := ((hy K).2.and_eventually (eventually_ge_atTop 0)).exists
    exact absurd (hK ⟨t, ht0, rfl⟩) (not_le.2 ht)

/-- **Cochrane (2023), §20.2.2, pp. 474–475, under uncertainty: the inflation path of an
equilibrium with a time-varying loading that keeps delivering news is almost surely unbounded
on `[0, ∞)`.** For `σ, κ > 0`, `b` continuous with `∫_n^{n+1} b² ≥ c > 0` for every `n`, and any
`M` with `M_n = ∫_0^n e^{λ^b u}b(u)dW_u` a.s. at the integers, almost surely
`sup_{t ≥ 0} π_t = +∞` and `inf_{t ≥ 0} π_t = −∞` for `π = wPi(π_T) + e^{−λ^b t}M`; indeed `π`
exceeds and falls below every level at arbitrarily late dates. Generalises
`TidyR8StochWerningRecurrence.eqPi_sup_inf` (constant loadings). -/
theorem swub_zPi_sup_inf (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (T u g πT : ℝ)
    {b : ℝ → ℝ} (hb : Continuous b) {c : ℝ} (hc : 0 < c)
    (hbc : ∀ n : ℕ, c ≤ ∫ u in (n : ℝ)..((n : ℝ) + 1), b u ^ 2) {M : ℝ → Ω → ℝ}
    (hM : ∀ n : ℕ, M n =ᵐ[P] itoInt P 𝓕 W (fun u _ => loadH (lamb ρ κ σ) b u) 0 n) :
    ∀ᵐ ω ∂P, (∀ K : ℝ, (∃ᶠ t in atTop, K < zPi σ κ ρ T u g πT (innovZeta (lamb ρ κ σ) M) t ω) ∧
        ∃ᶠ t in atTop, zPi σ κ ρ T u g πT (innovZeta (lamb ρ κ σ) M) t ω < K) ∧
      ¬ BddAbove ((fun t => zPi σ κ ρ T u g πT (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) ∧
      ¬ BddBelow ((fun t => zPi σ κ ρ T u g πT (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) := by
  filter_upwards [swub_det_add_unbounded (swub_zeta_frequently hB hW h𝓕 (lamb_pos hκ hσ) hb hc
    hbc hM) one_ne_zero (wPath_bdd (ρ := ρ) hκ hσ T u g πT).2] with ω hω
  have hω' : ∀ K : ℝ,
      (∃ᶠ t in atTop, K < zPi σ κ ρ T u g πT (innovZeta (lamb ρ κ σ) M) t ω) ∧
        ∃ᶠ t in atTop, zPi σ κ ρ T u g πT (innovZeta (lamb ρ κ σ) M) t ω < K := by
    simpa only [zPi, one_mul] using hω
  exact ⟨hω', swub_sup_inf_of_frequently hω'⟩

/-- **Cochrane (2023), (20.10), p. 475, under uncertainty: the output path of the same
equilibria is almost surely unbounded on `[0, ∞)`**, above and below
(`x = wX(π_T) + (λ^f/κ)e^{−λ^b t}M`). -/
theorem swub_zX_sup_inf (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (T u g πT : ℝ)
    {b : ℝ → ℝ} (hb : Continuous b) {c : ℝ} (hc : 0 < c)
    (hbc : ∀ n : ℕ, c ≤ ∫ u in (n : ℝ)..((n : ℝ) + 1), b u ^ 2) {M : ℝ → Ω → ℝ}
    (hM : ∀ n : ℕ, M n =ᵐ[P] itoInt P 𝓕 W (fun u _ => loadH (lamb ρ κ σ) b u) 0 n) :
    ∀ᵐ ω ∂P, (∀ K : ℝ, (∃ᶠ t in atTop, K < zX σ κ ρ T u g πT (innovZeta (lamb ρ κ σ) M) t ω) ∧
        ∃ᶠ t in atTop, zX σ κ ρ T u g πT (innovZeta (lamb ρ κ σ) M) t ω < K) ∧
      ¬ BddAbove ((fun t => zX σ κ ρ T u g πT (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) ∧
      ¬ BddBelow ((fun t => zX σ κ ρ T u g πT (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) := by
  have hcf : lamf ρ κ σ / κ ≠ 0 := div_ne_zero (lamf_pos hκ hσ).ne' hκ.ne'
  filter_upwards [swub_det_add_unbounded (swub_zeta_frequently hB hW h𝓕 (lamb_pos hκ hσ) hb hc
    hbc hM) hcf (wPath_bdd (ρ := ρ) hκ hσ T u g πT).1] with ω hω
  have hω' : ∀ K : ℝ,
      (∃ᶠ t in atTop, K < zX σ κ ρ T u g πT (innovZeta (lamb ρ κ σ) M) t ω) ∧
        ∃ᶠ t in atTop, zX σ κ ρ T u g πT (innovZeta (lamb ρ κ σ) M) t ω < K := by
    simpa only [zX] using hω
  exact ⟨hω', swub_sup_inf_of_frequently hω'⟩

/-- Cochrane (2023), §20.2.2, p. 475 (tool): the by-parts martingale `wienerM` of a `C¹`
loading is, at each integer date, a.s. the Itô integral `∫_0^n e^{λu}b(u)dW_u`. -/
theorem swub_wienerM_ae_eq (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (lam : ℝ) {b b' : ℝ → ℝ}
    (hb : ∀ x, HasDerivAt b (b' x) x) (hb'c : Continuous b') (n : ℕ) :
    wienerM lam b b' W n =ᵐ[P]
      itoInt P (bmFiltrationReal W hW) W (fun u _ => loadH lam b u) 0 n := by
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun x => (hb x).continuousAt
  rcases (Nat.cast_nonneg (α := ℝ) n).eq_or_lt with h0 | hpos
  · rw [← h0, itoInt_of_le le_rfl]
    exact ae_of_all _ fun ω => by simp [wienerM, wienerBP]
  · exact (itoInt_ae_eq_wienerBP hB hW (bmFiltrationReal_isBM hB hW) hcont
      (hasDerivAt_loadH (lam := lam) hb) (continuous_loadH' hbc hb'c) le_rfl hpos).symm

/-- **Cochrane (2023), (20.5)–(20.6), p. 474 and §20.2.2 "do not explode", under uncertainty:
the `C¹`-loading equilibria are almost surely unbounded.** For a `C¹` loading `b` with
`c₀ ≤ |b(u)| ≤ B` on `[0, ∞)`, `c₀ > 0`, the regular, mean-square bounded equilibrium
`π = wPi(π_T) + ζ^b`, `x = wX(π_T) + (λ^f/κ)ζ^b` of
`TidyR8StochWerningMartingale.isStochEqm_loading` (natural filtration) has, almost surely,
`sup_{t ≥ 0} π_t = +∞`, `inf π_t = −∞`, and the same for `x`. -/
theorem swub_loading_C1_sup_inf (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (T u g πT : ℝ) {b b' : ℝ → ℝ} (hb : ∀ x, HasDerivAt b (b' x) x) (hb'c : Continuous b')
    {c0 B : ℝ} (hc0 : 0 < c0) (hlow : ∀ u, 0 ≤ u → c0 ≤ |b u|) (hbB : ∀ u, 0 ≤ u → |b u| ≤ B) :
    IsStochEqm σ ρ κ P (bmFiltrationReal W hW) (fun _ => 0) (trapStep u T) (trapStep g T)
        (fun _ _ => 0) (zX σ κ ρ T u g πT (zetaB (lamb ρ κ σ) b b' W))
        (zPi σ κ ρ T u g πT (zetaB (lamb ρ κ σ) b b' W)) ∧
      BddL2 P (zPi σ κ ρ T u g πT (zetaB (lamb ρ κ σ) b b' W)) ∧
      BddL2 P (zX σ κ ρ T u g πT (zetaB (lamb ρ κ σ) b b' W)) ∧
      ∀ᵐ ω ∂P,
        (¬ BddAbove ((fun t => zPi σ κ ρ T u g πT (zetaB (lamb ρ κ σ) b b' W) t ω) '' Set.Ici 0) ∧
          ¬ BddBelow ((fun t => zPi σ κ ρ T u g πT (zetaB (lamb ρ κ σ) b b' W) t ω) ''
            Set.Ici 0)) ∧
        ¬ BddAbove ((fun t => zX σ κ ρ T u g πT (zetaB (lamb ρ κ σ) b b' W) t ω) '' Set.Ici 0) ∧
          ¬ BddBelow ((fun t => zX σ κ ρ T u g πT (zetaB (lamb ρ κ σ) b b' W) t ω) ''
            Set.Ici 0) := by
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun x => (hb x).continuousAt
  obtain ⟨heq, -, -, hπ2, hx2⟩ := isStochEqm_loading hB hW hcont hσ hκ T u g πT hb hb'c hbB
  have hM := swub_wienerM_ae_eq (P := P) hB hW hcont (lamb ρ κ σ) hb hb'c
  have hu := swub_unit_lower hbc hc0.le hlow
  have hpos : 0 < c0 ^ 2 := by positivity
  have hπ := swub_zPi_sup_inf hB hW (bmFiltrationReal_isBM hB hW) hσ hκ T u g πT hbc hpos hu hM
  have hx := swub_zX_sup_inf hB hW (bmFiltrationReal_isBM hB hW) hσ hκ T u g πT hbc hpos hu hM
  refine ⟨heq, hπ2, hx2, ?_⟩
  filter_upwards [hπ, hx] with ω h1 h2
  exact ⟨h1.2, h2.2⟩

/-- **Cochrane (2023), (20.5)–(20.6), p. 474 and §20.2.2 "do not explode", under uncertainty:
continuous-loading equilibria are almost surely unbounded.** For a continuous (not necessarily
`C¹`) loading `b` with `|b| ≤ B` on `[0, ∞)` and `∫_n^{n+1} b² ≥ c > 0` for every `n`, there is
`M` with every path continuous and `M_t = ∫_0^t e^{λ^b u}b(u)dW_u` a.s. such that
`π = wPi(0) + e^{−λ^b t}M`, `x = wX(0) + (λ^f/κ)e^{−λ^b t}M` is a regular mean-square bounded
equilibrium for the completed filtration (`swinnov_loading_continuous`), and almost surely
`sup_{t ≥ 0} π_t = +∞`, `inf π_t = −∞`, and the same for `x`. -/
theorem swub_loading_continuous_sup_inf (hB : IsPreBrownianReal W P)
    (hW : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration P W 𝓕)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω) {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (T u g : ℝ) {b : ℝ → ℝ} (hb : Continuous b) {B : ℝ} (hbB : ∀ u, 0 ≤ u → |b u| ≤ B)
    {c : ℝ} (hc : 0 < c) (hbc : ∀ n : ℕ, c ≤ ∫ u in (n : ℝ)..((n : ℝ) + 1), b u ^ 2) :
    ∃ M : ℝ → Ω → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[P]
        itoInt P 𝓕 W (fun u _ => loadH (lamb ρ κ σ) b u) 0 t) ∧
      (∀ ω, Continuous fun t => M t ω) ∧
      IsStochEqm σ ρ κ P (augment P 𝓕) (fun _ => 0) (trapStep u T) (trapStep g T)
        (fun _ _ => 0) (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M))
        (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      BddL2 P (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      BddL2 P (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      ∀ᵐ ω ∂P,
        (¬ BddAbove ((fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) ∧
          ¬ BddBelow ((fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) ''
            Set.Ici 0)) ∧
        ¬ BddAbove ((fun t => zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) ∧
          ¬ BddBelow ((fun t => zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) ''
            Set.Ici 0) := by
  obtain ⟨M, hMI, hMc, heq, -, -, hbx, hbπ⟩ :=
    swinnov_loading_continuous hB hW h𝓕 hcont hσ hκ T u g hb hbB
  have hM : ∀ n : ℕ, M n =ᵐ[P] itoInt P 𝓕 W (fun u _ => loadH (lamb ρ κ σ) b u) 0 n :=
    fun n => hMI n (Nat.cast_nonneg n)
  have hπ := swub_zPi_sup_inf hB hW h𝓕 hσ hκ T u g 0 hb hc hbc hM
  have hx := swub_zX_sup_inf hB hW h𝓕 hσ hκ T u g 0 hb hc hbc hM
  refine ⟨M, hMI, hMc, heq, hbπ, hbx, ?_⟩
  filter_upwards [hπ, hx] with ω h1 h2
  exact ⟨h1.2, h2.2⟩

/-! ## Non-vacuity on the constructed Brownian motion -/

open Cochrane.ZeroBound.TidyR7BrownianExist Cochrane.ZeroBound.TidyR7BrownianSchauder

/-- **Cochrane (2023), §20.2.2, p. 474 (non-vacuity): a `C¹` time-varying loading.** On bmPath
at the book's calibration (`ρ = 0.05`, `σ = κ = 1`, `T = 5`, `u_r = −2%`, `g = 0`, `π_T = 0`),
the loading `b(t) = 2 + sin t` (`1 ≤ b ≤ 3`) gives an equilibrium bounded in mean square whose
inflation path is almost surely unbounded above and below on `[0, ∞)`. -/
theorem bmPath_swub_two_add_sin :
    IsStochEqm 1 (1 / 20) 1 gaussSeq (bmFiltrationReal bmPath measurable_bmPath) (fun _ => 0)
        (trapStep (-2 / 100) 5) (trapStep 0 5) (fun _ _ => 0)
        (zX 1 1 (1 / 20) 5 (-2 / 100) 0 0 (zetaB (lamb (1 / 20) 1 1) (fun t => 2 + Real.sin t)
          Real.cos bmPath))
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (zetaB (lamb (1 / 20) 1 1) (fun t => 2 + Real.sin t)
          Real.cos bmPath)) ∧
      BddL2 gaussSeq (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (zetaB (lamb (1 / 20) 1 1)
          (fun t => 2 + Real.sin t) Real.cos bmPath)) ∧
      ∀ᵐ ω ∂gaussSeq,
        ¬ BddAbove ((fun t => zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (zetaB (lamb (1 / 20) 1 1)
          (fun t => 2 + Real.sin t) Real.cos bmPath) t ω) '' Set.Ici 0) ∧
        ¬ BddBelow ((fun t => zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (zetaB (lamb (1 / 20) 1 1)
          (fun t => 2 + Real.sin t) Real.cos bmPath) t ω) '' Set.Ici 0) := by
  have := isProbabilityMeasure_gaussSeq
  have hd : ∀ x, HasDerivAt (fun t => 2 + Real.sin t) (Real.cos x) x := fun x => by
    simpa using (Real.hasDerivAt_sin x).const_add 2
  obtain ⟨heq, hπ2, -, hae⟩ := swub_loading_C1_sup_inf (P := gaussSeq) isPreBrownianReal_bmPath
    measurable_bmPath continuous_bmPath one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0 0 hd
    Real.continuous_cos (c0 := 1) (B := 3) one_pos
    (fun u _ => by
      rw [abs_of_pos (by linarith [Real.neg_one_le_sin u])]
      linarith [Real.neg_one_le_sin u])
    (fun u _ => by
      rw [abs_of_pos (by linarith [Real.neg_one_le_sin u])]
      linarith [Real.sin_le_one u])
  exact ⟨heq, hπ2, hae.mono fun ω h => h.1⟩

/-- Cochrane (2023), §20.2.2, p. 474 (non-vacuity, tool): the loading `1 + |sin t|` is continuous
but not differentiable at `0`, so it is not `C¹`. -/
theorem swub_not_differentiableAt_one_add_abs_sin :
    ¬ DifferentiableAt ℝ (fun t => 1 + |Real.sin t|) 0 := by
  intro h
  have e : (fun t => |Real.sin t|) = fun t => (1 + |Real.sin t|) - 1 := funext fun t => by ring
  exact not_differentiableAt_abs_sin (by rw [e]; exact h.sub_const 1)

/-- **Cochrane (2023), §20.2.2, p. 474 (non-vacuity): a continuous loading that is not `C¹`.**
On bmPath at the book's calibration, the loading `b(t) = 1 + |sin t|` (`1 ≤ b ≤ 2`) gives a
mean-square bounded equilibrium for the completed filtration whose inflation path is almost
surely unbounded above and below on `[0, ∞)`. -/
theorem bmPath_swub_one_add_abs_sin :
    ∃ M : ℝ → (ℕ → ℝ) → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[gaussSeq] itoInt gaussSeq
        (bmFiltrationReal bmPath measurable_bmPath) bmPath
          (fun u _ => loadH (lamb (1 / 20) 1 1) (fun t => 1 + |Real.sin t|) u) 0 t) ∧
      IsStochEqm 1 (1 / 20) 1 gaussSeq (augment gaussSeq
          (bmFiltrationReal bmPath measurable_bmPath)) (fun _ => 0) (trapStep (-2 / 100) 5)
        (trapStep 0 5) (fun _ _ => 0)
        (zX 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M))
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      BddL2 gaussSeq (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      ∀ᵐ ω ∂gaussSeq,
        ¬ BddAbove ((fun t => zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0
          (innovZeta (lamb (1 / 20) 1 1) M) t ω) '' Set.Ici 0) ∧
        ¬ BddBelow ((fun t => zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0
          (innovZeta (lamb (1 / 20) 1 1) M) t ω) '' Set.Ici 0) := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  have hbc : Continuous fun t => 1 + |Real.sin t| := by fun_prop
  have hlow : ∀ u, 0 ≤ u → (1 : ℝ) ≤ |(1 + |Real.sin u|)| := fun u _ => by
    rw [abs_of_pos (by positivity)]
    linarith [abs_nonneg (Real.sin u)]
  obtain ⟨M, hMI, -, heq, hbπ, -, hae⟩ := swub_loading_continuous_sup_inf hB measurable_bmPath
    h𝓕 (ae_of_all _ continuous_bmPath) one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0 hbc
    (B := 2) (fun u _ => by
      rw [abs_of_pos (by positivity)]
      linarith [Real.abs_sin_le_one u]) one_pos
    (fun n => by simpa using swub_unit_lower hbc zero_le_one hlow n)
  exact ⟨M, hMI, heq, hbπ, hae.mono fun ω h => h.1⟩

end Cochrane.ZeroBound.TidyR10StochWerningUnboundedLoading
