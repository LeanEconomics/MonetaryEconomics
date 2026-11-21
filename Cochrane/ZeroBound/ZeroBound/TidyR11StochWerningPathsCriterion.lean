/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR11StochWerningPathsAR
import ZeroBound.TidyR11StochWerningPathsTail
import ZeroBound.TidyR11StochWerningPathsOttaviani
import ZeroBound.TidyR10StochWerningUnboundedLoading
import ZeroBound.TidyR10StochWerningUnboundedVanish

/-!
# The exact criterion for bounded equilibrium paths with a deterministic loading

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, p. 474 ("do not
explode as time increases"), under uncertainty.

With innovation `dπ_t = b(t)dW_t` for a deterministic loading `b`, the equilibria of the trap
experiment are `π = wPi + ζ`, `x = wX + (λ^f/κ)ζ`, `ζ_t = e^{−λ t}M_t`,
`M_t = ∫_0^t e^{λu}b(u)dW_u`, `λ = λ^b > 0`. TidyR10StochWerningUnboundedLoading proves that the
paths are a.s. unbounded when `∫_n^{n+1} b² ≥ c > 0` for every `n`, and
TidyR10StochWerningUnboundedVanish that they are bounded when `b` vanishes after a date. Here
the loading is any measurable locally square-integrable `b` and the answer is EXACT. With the
news over the unit intervals `c_n = ∫_{(n,n+1]} b²` (`swpcNews`):

* **`SwpcBounded b`**: `Σ_n exp(−K²/c_n) < ∞` for SOME `K > 0`;
* **`SwpcVanish b`**: `Σ_n exp(−K²/c_n) < ∞` for EVERY `K > 0` (terms with `c_n = 0` count `0`).

Then, almost surely:

* `swpc_zeta_unbounded`: if `¬ SwpcBounded b`, `ζ_n > K` and `ζ_n < K` infinitely often for
  every `K`, so `sup ζ = +∞`, `inf ζ = −∞`;
* `swpc_zeta_bounded`: if `SwpcBounded b`, the path of `ζ` is bounded on `[0, ∞)`;
* `swpc_zeta_tendsto`: if `SwpcVanish b`, `ζ_t → 0`;
* `swpc_zeta_not_tendsto`: if `¬ SwpcVanish b`, `ζ_t` does not tend to `0`.

The quantity `e^{−λ}` does not enter: the criterion is the same for every `λ > 0`. The sampled
`ζ_n` is the AR(1) of TidyR11StochWerningPathsAR with independent Gaussian innovations
`δ_n ~ N(0, v_n)`, `e^{−2λ}c_n ≤ v_n ≤ c_n` (`swpc_var_ge`, `swpc_var_le`); the Gaussian tail
bounds of TidyR11StochWerningPathsTail turn `Σ P(|δ_n| > K)` into `Σ exp(−K²/c_n)`; and between
the integers Ottaviani's inequality (TidyR11StochWerningPathsOttaviani) bounds the excursions by
the same tails (`swpc_excursion`).

## In equilibrium form

* **`swpc_loading_dichotomy`**: for a bounded measurable loading, the regular mean-square bounded
  equilibrium of `TidyR10StochWerningLocLoading.swloc_loading` (completed filtration) has a.s.
  bounded `π` and `x` paths if `SwpcBounded b`, a.s. `sup π = sup x = +∞`, `inf π = inf x = −∞`
  if not; `π − wPi → 0` a.s. iff `SwpcVanish b`.
* **`swpc_loading_bdd_iff`**: a.s. boundedness of the inflation path holds iff `SwpcBounded b`.

## Sufficient conditions

* `swpc_not_bounded_of_frequently`: `c_n ≥ c > 0` for infinitely many `n` (so
  `limsup c_n > 0`) gives `¬ SwpcBounded b` (this contains the earlier `∫_n^{n+1} b² ≥ c`);
* `swpc_vanish_of_summable`: `Σ c_n < ∞` (in particular `b ∈ L²(0, ∞)`, `swpc_summable_news`)
  gives `SwpcVanish b`.
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningPathsCriterion

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR7StochWerningTrap
open Cochrane.ZeroBound.TidyR8StochWerningMartingale
open Cochrane.ZeroBound.TidyR9StochWerningInnovations
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR10DoobAugment Cochrane.ZeroBound.TidyR13MRepIntegral
  Cochrane.ZeroBound.TidyR7WienerGaussian
open Cochrane.ZeroBound.TidyR10StochWerningUnboundedAR
  Cochrane.ZeroBound.TidyR10StochWerningUnboundedLoading
  Cochrane.ZeroBound.TidyR10StochWerningUnboundedVanish
  Cochrane.ZeroBound.TidyR10StochWerningLocLoading
open Cochrane.ZeroBound.TidyR11StochWerningPathsGauss Cochrane.ZeroBound.TidyR11StochWerningPathsAR
  Cochrane.ZeroBound.TidyR11StochWerningPathsTail
  Cochrane.ZeroBound.TidyR11StochWerningPathsOttaviani
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-! ## The news, the criterion, the innovations -/

/-- Cochrane (2023), §20.2.2, p. 474: the news delivered over the `n`-th unit interval,
`c_n = ∫_{(n,n+1]} b²`. -/
noncomputable def swpcNews (b : ℝ → ℝ) (n : ℕ) : ℝ := ∫ u in Set.Ioc (n : ℝ) (n + 1), b u ^ 2

/-- Cochrane (2023), §20.2.2, p. 474: **the boundedness criterion**,
`Σ_n exp(−K²/c_n) < ∞` for some `K > 0`. -/
def SwpcBounded (b : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ Summable fun n => swpTerm K (swpcNews b n)

/-- Cochrane (2023), §20.2.2, p. 474: **the convergence criterion**,
`Σ_n exp(−K²/c_n) < ∞` for every `K > 0`. -/
def SwpcVanish (b : ℝ → ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → Summable fun n => swpTerm K (swpcNews b n)

/-- Cochrane (2023), §20.2.2, p. 474: the innovation of the sampled AR(1),
`δ_n = e^{−λ(n+1)}∫_n^{n+1} e^{λu}b(u)dW_u`. -/
noncomputable def swpcInnov (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (W : ℝ≥0 → Ω → ℝ) (lam : ℝ)
    (b : ℝ → ℝ) (n : ℕ) : Ω → ℝ := fun ω =>
  Real.exp (-(lam * ((n : ℝ) + 1))) *
    mrepInt P 𝓕 W (fun u _ => loadH lam b u) (n : ℝ) ((n : ℝ) + 1) ω

/-- Cochrane (2023), §20.2.2, p. 474: its variance
`v_n = e^{−2λ(n+1)}∫_{(n,n+1]} e^{2λu}b²`. -/
noncomputable def swpcVar (lam : ℝ) (b : ℝ → ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(lam * ((n : ℝ) + 1))) ^ 2 * ∫ u in Set.Ioc (n : ℝ) (n + 1), loadH lam b u ^ 2

/-! ## Elementary facts -/

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the news is nonnegative. -/
theorem swpcNews_nonneg (b : ℝ → ℝ) (n : ℕ) : 0 ≤ swpcNews b n :=
  setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _

/-- Cochrane (2023), §20.2.2, p. 474 (tool): `b ∈ L²((0, t])` for every `t` gives
`b ∈ L²((n, n+1])`. -/
theorem swpc_memLp_unit {b : ℝ → ℝ} (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t)))
    (n : ℕ) : MemLp b 2 (volume.restrict (Set.Ioc (n : ℝ) (n + 1))) :=
  swpo_memLp_sub hbL (Nat.cast_nonneg n)

/-- Cochrane (2023), §20.2.2, p. 474 (tool): `e^{λu}b(u) ∈ L²((0, t])` for every `t`. -/
theorem swpc_memLp_loadH {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) (t : ℝ) :
    MemLp (loadH lam b) 2 (volume.restrict (Set.Ioc 0 t)) :=
  swloc_memLp_loadH hlam.le hbm (hbL t)

/-- Cochrane (2023), §20.2.2, p. 474: **the variance of the innovation is at most the news**,
`v_n ≤ c_n`. -/
theorem swpc_var_le {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) (n : ℕ) :
    swpcVar lam b n ≤ swpcNews b n := by
  unfold swpcVar swpcNews
  rw [← integral_const_mul]
  refine setIntegral_mono_on ?_ (swpc_memLp_unit hbL n).integrable_sq measurableSet_Ioc
    fun u hu => ?_
  · exact ((swpo_memLp_sub (swpc_memLp_loadH hlam hbm hbL) (Nat.cast_nonneg n)).integrable_sq
      ).const_mul _
  · simp only [loadH, mul_pow, ← mul_assoc]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    rw [← mul_pow, ← Real.exp_add]
    refine pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
    nlinarith [hu.2]

/-- Cochrane (2023), §20.2.2, p. 474: **the variance of the innovation is at least a fixed
fraction of the news**, `e^{−2λ}c_n ≤ v_n`. -/
theorem swpc_var_ge {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) (n : ℕ) :
    Real.exp (-lam) ^ 2 * swpcNews b n ≤ swpcVar lam b n := by
  unfold swpcVar swpcNews
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on ((swpc_memLp_unit hbL n).integrable_sq.const_mul _)
    (((swpo_memLp_sub (swpc_memLp_loadH hlam hbm hbL) (Nat.cast_nonneg n)).integrable_sq
      ).const_mul _) measurableSet_Ioc fun u hu => ?_
  simp only [loadH, mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← mul_pow]
  refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ 2
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [hu.1])

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the variance is nonnegative. -/
theorem swpcVar_nonneg (lam : ℝ) (b : ℝ → ℝ) (n : ℕ) : 0 ≤ swpcVar lam b n :=
  mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _)

/-- Cochrane (2023), §20.2.2, p. 474 (tool): a summable tail sequence `exp(−K²/x_n)` forces
`x_n < ε` eventually, for every `ε > 0`. -/
theorem swpc_eventually_lt {K : ℝ} {x : ℕ → ℝ} (hs : Summable fun n => swpTerm K (x n))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, x n < ε := by
  have h0 := hs.tendsto_atTop_zero
  have hpos : 0 < Real.exp (-(K ^ 2 / ε)) := Real.exp_pos _
  filter_upwards [h0.eventually (gt_mem_nhds hpos)] with n hn
  by_contra hc
  push Not at hc
  have hx : 0 < x n := hε.trans_le hc
  have : Real.exp (-(K ^ 2 / ε)) ≤ swpTerm K (x n) := by
    simp only [swpTerm, hx, ↓reduceIte]
    exact Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg K) hε hc))
  linarith

/-! ## The innovations: independence, law, symmetry -/

/-- Cochrane (2023), §20.2.2, p. 474: the innovations are measurable. -/
theorem measurable_swpcInnov (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) (n : ℕ) :
    Measurable (swpcInnov P 𝓕 W lam b n) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  exact (((stronglyMeasurable_mrepInt hB hW h𝓕 (Nat.cast_nonneg n)
    (swloc_mrepIntegrand_det (P := P) 𝓕 (swpo_memLp_sub (swpc_memLp_loadH hlam hbm hbL)
      (Nat.cast_nonneg n)))).mono (𝓕.le _)).measurable).const_mul _

/-- **Cochrane (2023), §20.2.2, p. 474: the innovations over the unit intervals are
independent** (`TidyR11StochWerningPathsGauss.swpg_iIndepFun`). -/
theorem swpc_iIndepFun (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) :
    iIndepFun (swpcInnov P 𝓕 W lam b) P := by
  have hI := swpg_iIndepFun (P := P) hB hW h𝓕 (ι := ℕ) (h := loadH lam b)
    (s := fun n => (n : ℝ)) (t := fun n => (n : ℝ) + 1) (fun n => Nat.cast_nonneg n)
    (fun n => by linarith) (fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h)
    (fun n => swpo_memLp_sub (swpc_memLp_loadH hlam hbm hbL) (Nat.cast_nonneg n))
  exact hI.comp (fun n y => Real.exp (-(lam * ((n : ℝ) + 1))) * y)
    (fun _ => measurable_const.mul measurable_id)

/-- **Cochrane (2023), §20.2.2, p. 474: the innovations are centred Gaussian**,
`δ_n ~ N(0, v_n)`. -/
theorem swpc_map (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) (n : ℕ) :
    P.map (swpcInnov P 𝓕 W lam b n) = gaussianReal 0 (swpcVar lam b n).toNNReal := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hLn := swpo_memLp_sub (swpc_memLp_loadH hlam hbm hbL) (Nat.cast_nonneg n) (b := n + 1)
  obtain ⟨v, hv⟩ := swpg_exists_map_sum (P := P) hB hW h𝓕 {()}
    (fun _ => Real.exp (-(lam * ((n : ℝ) + 1)))) (h := fun _ => loadH lam b)
    (s := fun _ => (n : ℝ)) (t := fun _ => (n : ℝ) + 1) (fun _ => Nat.cast_nonneg n)
    (fun _ => by linarith) (fun _ => hLn)
  simp only [Finset.sum_singleton] at hv
  have hv' : P.map (swpcInnov P 𝓕 W lam b n) = gaussianReal 0 v := hv
  have hH := swloc_mrepIntegrand_det (P := P) 𝓕 hLn
  have hY : AEMeasurable (swpcInnov P 𝓕 W lam b n) P :=
    (measurable_swpcInnov hB hW h𝓕 hlam hbm hbL n).aemeasurable
  have hsq : ∫ ω, swpcInnov P 𝓕 W lam b n ω ^ 2 ∂P = v := by
    rw [← integral_sq_gaussianReal v, ← hv', integral_map hY (by fun_prop)]
  have e : swpcVar lam b n = v := by
    rw [← hsq]
    simp only [swpcInnov, mul_pow]
    rw [integral_const_mul, mrep_isometry hB hW h𝓕 (Nat.cast_nonneg n) hH, swloc_integral_sq]
    rfl
  rw [hv', e, Real.toNNReal_coe]

/-- Cochrane (2023), §20.2.2, p. 474: the innovations are symmetric, `δ_n` and `−δ_n` have the
same law. -/
theorem swpc_symm (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) (n : ℕ) :
    P.map (swpcInnov P 𝓕 W lam b n) = P.map (fun ω => -swpcInnov P 𝓕 W lam b n ω) := by
  have hm := measurable_swpcInnov hB hW h𝓕 hlam hbm hbL n
  rw [show (fun ω => -swpcInnov P 𝓕 W lam b n ω) = (fun y => -y) ∘ swpcInnov P 𝓕 W lam b n
    from rfl, ← Measure.map_map measurable_neg hm, swpc_map hB hW h𝓕 hlam hbm hbL n,
    gaussianReal_map_neg, neg_zero]

/-- **Cochrane (2023), §20.2.2, p. 474: the sampled innovation is the AR(1).** If
`M_t = ∫_0^t e^{λu}b(u)dW_u` a.s. for `t ≥ 0`, then almost surely, for every `n`,
`ζ_n = e^{−λn}M_n` equals `x_n`, `x_0 = 0`, `x_{n+1} = e^{−λ}x_n + δ_n`. -/
theorem swpc_zeta_ae (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) {M : ℝ → Ω → ℝ}
    (hM : ∀ t, 0 ≤ t → M t =ᵐ[P] mrepInt P 𝓕 W (fun u _ => loadH lam b u) 0 t) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, innovZeta lam M n ω =
      swubSeq (Real.exp (-lam)) (swpcInnov P 𝓕 W lam b) n ω := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set I : ℝ → Ω → ℝ := fun t => mrepInt P 𝓕 W (fun u _ => loadH lam b u) 0 t with hI
  have hxI : ∀ n : ℕ, (fun ω => swubSeq (Real.exp (-lam)) (swpcInnov P 𝓕 W lam b) n ω) =ᵐ[P]
      fun ω => Real.exp (-(lam * n)) * I n ω := by
    intro n
    induction n with
    | zero =>
      have hH0 := swloc_mrepIntegrand_det (P := P) 𝓕 (swpc_memLp_loadH hlam hbm hbL 0)
      have hi := mrep_isometry hB hW h𝓕 le_rfl hH0
      rw [mrepMeasure_of_le le_rfl, integral_zero_measure] at hi
      have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        (memLp_mrepInt hB hW h𝓕 le_rfl hH0).integrable_sq).1 hi
      filter_upwards [h0] with ω hω
      have hω' : I 0 ω = 0 := by simpa using hω
      simp [swubSeq, hω']
    | succ n ih =>
      have hH := swloc_mrepIntegrand_det (P := P) 𝓕 (swpc_memLp_loadH hlam hbm hbL ((n : ℝ) + 1))
      have hadd := mrepInt_add_mrepInt hB hW h𝓕 le_rfl (Nat.cast_nonneg n)
        (by linarith : (n : ℝ) ≤ (n : ℝ) + 1) hH
      filter_upwards [ih, hadd] with ω h1 h2
      rw [swubSeq_succ, h1]
      simp only [swpcInnov, hI]
      push_cast
      rw [h2]
      have hexp : Real.exp (-lam) * Real.exp (-(lam * n)) = Real.exp (-(lam * ((n : ℝ) + 1))) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (mrepInt P 𝓕 W (fun u _ => loadH lam b u) 0 n ω) * hexp
  refine ae_all_iff.2 fun n => ?_
  filter_upwards [hM n (Nat.cast_nonneg n), hxI n] with ω h1 h2
  rw [innovZeta, h1, h2]

/-! ## From the criterion to the tails of the innovations -/

/-- Cochrane (2023), §20.2.2, p. 474 (tool): under `SwpcBounded b`, some level `K > 0` has
summable innovation tails, and eventually `v_n ≤ K²/2`. -/
theorem swpc_tails_of_bounded (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) (hb : SwpcBounded b) :
    ∃ K : ℝ, 0 < K ∧ (∑' n, P {ω | K < |swpcInnov P 𝓕 W lam b n ω|}) ≠ ∞ ∧
      ∀ᶠ n in atTop, swpcVar lam b n ≤ K ^ 2 / 2 := by
  obtain ⟨K0, hK0, hs⟩ := hb
  have hsv : Summable fun n => swpTerm K0 (swpcVar lam b n) :=
    Summable.of_nonneg_of_le (fun n => swpTerm_nonneg _ _)
      (fun n => swpTerm_mono K0 (swpc_var_le hlam hbm hbL n)) hs
  refine ⟨Real.sqrt 2 * K0, by positivity,
    swpt_tsum_ne_top (measurable_swpcInnov hB hW h𝓕 hlam hbm hbL)
      (swpc_map hB hW h𝓕 hlam hbm hbL) (swpcVar_nonneg lam b) hK0 hsv, ?_⟩
  filter_upwards [swpc_eventually_lt hsv (by positivity : 0 < K0 ^ 2)] with n hn
  have e : (Real.sqrt 2 * K0) ^ 2 / 2 = K0 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [e]; exact hn.le

/-- Cochrane (2023), §20.2.2, p. 474 (tool): under `SwpcVanish b`, every level `K > 0` has
summable innovation tails, and eventually `v_n ≤ K²/2`. -/
theorem swpc_tails_of_vanish (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) (hb : SwpcVanish b) {K : ℝ}
    (hK : 0 < K) :
    (∑' n, P {ω | K < |swpcInnov P 𝓕 W lam b n ω|}) ≠ ∞ ∧
      ∀ᶠ n in atTop, swpcVar lam b n ≤ K ^ 2 / 2 := by
  set K0 := K / Real.sqrt 2 with hK0def
  have hK0 : 0 < K0 := by positivity
  have hsv : Summable fun n => swpTerm K0 (swpcVar lam b n) :=
    Summable.of_nonneg_of_le (fun n => swpTerm_nonneg _ _)
      (fun n => swpTerm_mono K0 (swpc_var_le hlam hbm hbL n)) (hb K0 hK0)
  have e1 : Real.sqrt 2 * K0 = K := by
    rw [hK0def]; field_simp
  have h := swpt_tsum_ne_top (measurable_swpcInnov hB hW h𝓕 hlam hbm hbL)
    (swpc_map hB hW h𝓕 hlam hbm hbL) (swpcVar_nonneg lam b) hK0 hsv
  rw [e1] at h
  refine ⟨h, ?_⟩
  filter_upwards [swpc_eventually_lt hsv (by positivity : 0 < K0 ^ 2)] with n hn
  have e : K ^ 2 / 2 = K0 ^ 2 := by
    rw [hK0def, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [e]; exact hn.le

/-- Cochrane (2023), §20.2.2, p. 474 (tool): non-summable news terms at level `K/e^{−λ}` give
non-summable variance terms at level `K` (`v_n ≥ e^{−2λ}c_n`). -/
theorem swpc_not_summable_var {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) (K : ℝ)
    (hs : ¬ Summable fun n => swpTerm (K / Real.exp (-lam)) (swpcNews b n)) :
    ¬ Summable fun n => swpTerm K (swpcVar lam b n) := by
  intro hv
  refine hs (Summable.of_nonneg_of_le (fun n => swpTerm_nonneg _ _) (fun n => ?_) hv)
  have h1 := swpTerm_mono K (swpc_var_ge hlam hbm hbL n)
  rw [swpTerm_scale K (by positivity), Real.sqrt_sq (Real.exp_pos _).le] at h1
  exact h1

/-- Cochrane (2023), §20.2.2, p. 474 (tool): under `¬ SwpcBounded b`, the innovation tails are
non-summable at every level. -/
theorem swpc_tails_of_not_bounded (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) (hb : ¬ SwpcBounded b) (K : ℝ) :
    ∑' n, P {ω | K < |swpcInnov P 𝓕 W lam b n ω|} = ∞ := by
  set K' := max K 1 with hK'def
  have hK' : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hns : ¬ Summable fun n => swpTerm K' (swpcVar lam b n) :=
    swpc_not_summable_var hlam hbm hbL K' fun hs => hb ⟨_, by positivity, hs⟩
  have h := swpt_tsum_eq_top (measurable_swpcInnov hB hW h𝓕 hlam hbm hbL)
    (swpc_map hB hW h𝓕 hlam hbm hbL) (swpcVar_nonneg lam b) hK'.le hns
  rw [← top_le_iff, ← h]
  refine ENNReal.tsum_le_tsum fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact lt_of_le_of_lt (le_max_left _ _) hω

/-- Cochrane (2023), §20.2.2, p. 474 (tool): under `¬ SwpcVanish b`, the innovation tails are
non-summable at some level `K > 0`. -/
theorem swpc_tails_of_not_vanish (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) (hb : ¬ SwpcVanish b) :
    ∃ K : ℝ, 0 < K ∧ ∑' n, P {ω | K < |swpcInnov P 𝓕 W lam b n ω|} = ∞ := by
  simp only [SwpcVanish] at hb
  push Not at hb
  obtain ⟨K0, hK0, hns⟩ := hb
  refine ⟨K0 * Real.exp (-lam), by positivity,
    swpt_tsum_eq_top (measurable_swpcInnov hB hW h𝓕 hlam hbm hbL)
      (swpc_map hB hW h𝓕 hlam hbm hbL) (swpcVar_nonneg lam b) (by positivity) ?_⟩
  refine swpc_not_summable_var hlam hbm hbL _ ?_
  rwa [mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

/-! ## Excursions between the integers -/

/-- **Cochrane (2023), §20.2.2, p. 474: the excursions between the integers are controlled by
the innovation tails.** If `M` has continuous paths with `M_t = ∫_0^t e^{λu}b(u)dW_u` a.s.,
`K > 0`, `Σ_n P(|δ_n| > K) < ∞` and eventually `v_n ≤ K²/2`, then almost surely, for all large
`n` and all `u ∈ [n, n+1]`, `|ζ_u| ≤ |ζ_n| + 2Ke^{λ}` (Ottaviani's inequality and
Borel–Cantelli). -/
theorem swpc_excursion (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) {M : ℝ → Ω → ℝ}
    (hM : ∀ t, 0 ≤ t → M t =ᵐ[P] mrepInt P 𝓕 W (fun u _ => loadH lam b u) 0 t)
    (hMc : ∀ ω, Continuous fun t => M t ω) {K : ℝ} (hK : 0 < K)
    (htail : (∑' n, P {ω | K < |swpcInnov P 𝓕 W lam b n ω|}) ≠ ∞)
    (hvar : ∀ᶠ n in atTop, swpcVar lam b n ≤ K ^ 2 / 2) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Set.Icc (n : ℝ) (n + 1),
      |innovZeta lam M u ω| ≤ |innovZeta lam M n ω| + 2 * K * Real.exp lam := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hL := swpc_memLp_loadH hlam hbm hbL
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hvar
  set e : ℕ → ℝ := fun n : ℕ => Real.exp (lam * ((n : ℝ) + 1)) with he
  have he0 : ∀ n : ℕ, 0 < e n := fun n => Real.exp_pos _
  have hce : ∀ n : ℕ, Real.exp (-(lam * ((n : ℝ) + 1))) * e n = 1 := fun n => by
    simp only [he]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  set G : ℕ → Set Ω := fun n : ℕ => if N0 ≤ n then
      {ω | ∃ u ∈ Set.Icc (n : ℝ) (n + 1), 2 * (K * e n) < |M u ω - M n ω|} else ∅ with hG
  have hGle : ∀ n, P (G n) ≤ 2 * P {ω | K < |swpcInnov P 𝓕 W lam b n ω|} := by
    intro n
    by_cases hn : N0 ≤ n
    · simp only [hG, hn, ↓reduceIte]
      have hI0 : 0 ≤ ∫ u in Set.Ioc (n : ℝ) (n + 1), loadH lam b u ^ 2 :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _
      have hq : ∫ u in Set.Ioc (n : ℝ) (n + 1), loadH lam b u ^ 2 ≤ (K * e n) ^ 2 / 2 := by
        have h1 := hN0 n hn
        simp only [swpcVar] at h1
        calc ∫ u in Set.Ioc (n : ℝ) (n + 1), loadH lam b u ^ 2
            = (Real.exp (-(lam * ((n : ℝ) + 1))) * e n) ^ 2 *
                ∫ u in Set.Ioc (n : ℝ) (n + 1), loadH lam b u ^ 2 := by rw [hce]; ring
          _ = e n ^ 2 * (Real.exp (-(lam * ((n : ℝ) + 1))) ^ 2 *
                ∫ u in Set.Ioc (n : ℝ) (n + 1), loadH lam b u ^ 2) := by ring
          _ ≤ e n ^ 2 * (K ^ 2 / 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = (K * e n) ^ 2 / 2 := by ring
      have h := swpo_wiener hB hW h𝓕 hM hMc hL (Nat.cast_nonneg n)
        (by linarith : (n : ℝ) < n + 1) (mul_pos hK (he0 n)) hq
      refine h.trans (le_of_eq ?_)
      congr 1
      refine measure_congr ?_
      have hincr := swpo_incr hB hW h𝓕 hM hL (Nat.cast_nonneg n) (by linarith : (n : ℝ) ≤ n + 1)
      filter_upwards [hincr] with ω hω
      have hω' : M ((n : ℝ) + 1) ω - M n ω =
          mrepInt P 𝓕 W (fun u _ => loadH lam b u) n ((n : ℝ) + 1) ω := hω
      change (K * e n < |M ((n : ℝ) + 1) ω - M n ω|) = (K < |swpcInnov P 𝓕 W lam b n ω|)
      rw [hω']
      simp only [swpcInnov]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      apply propext
      set c := Real.exp (-(lam * ((n : ℝ) + 1)))
      set X := |mrepInt P 𝓕 W (fun u _ => loadH lam b u) n ((n : ℝ) + 1) ω|
      have hc0 : 0 < c := Real.exp_pos _
      constructor
      · intro h1
        have h2 := mul_lt_mul_of_pos_left h1 hc0
        have h3 : c * (K * e n) = K := by rw [mul_left_comm, hce n, mul_one]
        linarith
      · intro h1
        have h2 := mul_lt_mul_of_pos_left h1 (he0 n)
        have h3 : e n * (c * X) = X := by rw [← mul_assoc, mul_comm (e n) c, hce n, one_mul]
        linarith
    · simp only [hG, hn, ↓reduceIte, measure_empty]
      positivity
  have hsum : ∑' n, P (G n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hGle)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by norm_num) htail
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop N0] with n hn hnN u hu
  simp only [hG, hnN, ↓reduceIte, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hn
  have h1 := hn u hu
  have hexpu : Real.exp (-(lam * u)) ≤ Real.exp (-(lam * n)) :=
    Real.exp_le_exp.2 (by nlinarith [hu.1])
  have hMu : |M u ω| ≤ |M n ω| + |M u ω - M n ω| := by
    have := abs_add_le (M n ω) (M u ω - M n ω)
    rwa [add_sub_cancel] at this
  have key : Real.exp (-(lam * n)) * (2 * (K * e n)) = 2 * K * Real.exp lam := by
    have h2 : Real.exp (-(lam * n)) * e n = Real.exp lam := by
      simp only [he]; rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(lam * n)) * (2 * (K * e n)) = 2 * K * (Real.exp (-(lam * n)) * e n) := by
          ring
      _ = 2 * K * Real.exp lam := by rw [h2]
  unfold innovZeta
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(lam * u)) * |M u ω| ≤ Real.exp (-(lam * n)) * |M u ω| :=
        mul_le_mul_of_nonneg_right hexpu (abs_nonneg _)
    _ ≤ Real.exp (-(lam * n)) * (|M n ω| + 2 * (K * e n)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = Real.exp (-(lam * n)) * |M n ω| + 2 * K * Real.exp lam := by rw [mul_add, key]

/-! ## The dichotomy for the stable-direction innovation -/

/-- Cochrane (2023), §20.2.2, p. 474 (tool): `|e^{−λ}| < 1` for `λ > 0`. -/
theorem swpc_abs_exp_lt {lam : ℝ} (hlam : 0 < lam) : |Real.exp (-lam)| < 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_lt_one_iff.2 (by linarith)

/-- **Cochrane (2023), §20.2.2, p. 474 "do not explode": without the criterion the innovation is
unbounded above and below.** If `¬ SwpcBounded b` (`Σ_n exp(−K²/c_n) = ∞` for every `K > 0`)
and `M_t = ∫_0^t e^{λu}b(u)dW_u` a.s., then almost surely `ζ_n = e^{−λn}M_n` exceeds and falls
below every level for infinitely many integers `n`. -/
theorem swpc_zeta_unbounded (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) {M : ℝ → Ω → ℝ}
    (hM : ∀ t, 0 ≤ t → M t =ᵐ[P] mrepInt P 𝓕 W (fun u _ => loadH lam b u) 0 t)
    (hb : ¬ SwpcBounded b) :
    ∀ᵐ ω ∂P, ∀ K : ℝ, (∃ᶠ n : ℕ in atTop, K < innovZeta lam M n ω) ∧
      ∃ᶠ n : ℕ in atTop, innovZeta lam M n ω < K := by
  filter_upwards [swpc_zeta_ae hB hW h𝓕 hlam hbm hbL hM,
    swpar_ae_sup_inf (swpc_abs_exp_lt hlam) (measurable_swpcInnov hB hW h𝓕 hlam hbm hbL)
      (swpc_iIndepFun hB hW h𝓕 hlam hbm hbL) (swpc_symm hB hW h𝓕 hlam hbm hbL)
      (swpc_tails_of_not_bounded hB hW h𝓕 hlam hbm hbL hb)] with ω h1 h2
  simp only [h1]
  exact h2

/-- **Cochrane (2023), §20.2.2, p. 474: under the criterion the innovation path is bounded.** If
`SwpcBounded b` and `M` is a version of `∫_0^t e^{λu}b(u)dW_u` with continuous paths, then almost
surely `t ↦ ζ_t = e^{−λt}M_t` is bounded on `[0, ∞)`. -/
theorem swpc_zeta_bounded (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) {M : ℝ → Ω → ℝ}
    (hM : ∀ t, 0 ≤ t → M t =ᵐ[P] mrepInt P 𝓕 W (fun u _ => loadH lam b u) 0 t)
    (hMc : ∀ ω, Continuous fun t => M t ω) (hb : SwpcBounded b) :
    ∀ᵐ ω ∂P, BddOnIci fun t => innovZeta lam M t ω := by
  obtain ⟨K, hK, htail, hvar⟩ := swpc_tails_of_bounded hB hW h𝓕 hlam hbm hbL hb
  filter_upwards [swpc_excursion hB hW h𝓕 hlam hbm hbL hM hMc hK htail hvar,
    swpc_zeta_ae hB hW h𝓕 hlam hbm hbL hM, swpar_ae_bdd (swpc_abs_exp_lt hlam) htail]
    with ω h1 h2 h3
  obtain ⟨C, hC⟩ := h3
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  have hc : Continuous fun t => innovZeta lam M t ω := by
    unfold innovZeta; have := hMc ω; fun_prop
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) N)
    hc.continuousOn
  refine ⟨max C1 (C + 2 * K * Real.exp lam), fun t ht => ?_⟩
  rcases le_or_gt t N with htN | htN
  · have h5 : |innovZeta lam M t ω| ≤ C1 := by
      simpa [Real.norm_eq_abs] using hC1 t ⟨ht, htN⟩
    exact h5.trans (le_max_left _ _)
  · have hnN : N ≤ ⌊t⌋₊ := Nat.le_floor htN.le
    have hu : t ∈ Set.Icc (⌊t⌋₊ : ℝ) (⌊t⌋₊ + 1) := ⟨Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
    have h4 := hN ⌊t⌋₊ hnN t hu
    rw [h2 ⌊t⌋₊] at h4
    exact (h4.trans (by linarith [hC ⌊t⌋₊])).trans (le_max_right _ _)

/-- **Cochrane (2023), §20.2.2, p. 474: under the convergence criterion the innovation dies
out.** If `SwpcVanish b` and `M` is a version of `∫_0^t e^{λu}b(u)dW_u` with continuous paths,
then `ζ_t → 0` almost surely. -/
theorem swpc_zeta_tendsto (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) {M : ℝ → Ω → ℝ}
    (hM : ∀ t, 0 ≤ t → M t =ᵐ[P] mrepInt P 𝓕 W (fun u _ => loadH lam b u) 0 t)
    (hMc : ∀ ω, Continuous fun t => M t ω) (hb : SwpcVanish b) :
    ∀ᵐ ω ∂P, Tendsto (fun t => innovZeta lam M t ω) atTop (𝓝 0) := by
  have hexc : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Set.Icc (n : ℝ) (n + 1),
      |innovZeta lam M u ω| ≤ |innovZeta lam M n ω| + 2 * (1 / ((m : ℝ) + 1)) *
        Real.exp lam := fun m => by
    obtain ⟨h1, h2⟩ := swpc_tails_of_vanish hB hW h𝓕 hlam hbm hbL hb
      (K := 1 / ((m : ℝ) + 1)) (by positivity)
    exact swpc_excursion hB hW h𝓕 hlam hbm hbL hM hMc (by positivity) h1 h2
  have hzero := swpar_ae_tendsto_zero (P := P) (swpc_abs_exp_lt hlam) fun K hK =>
    (swpc_tails_of_vanish hB hW h𝓕 hlam hbm hbL hb hK).1
  filter_upwards [ae_all_iff.2 hexc, swpc_zeta_ae hB hW h𝓕 hlam hbm hbL hM, hzero]
    with ω h1 h2 h3
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hel := Real.exp_pos lam
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / (4 * Real.exp lam) by positivity)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (h1 m)
  have h3' : Tendsto (fun n : ℕ => innovZeta lam M n ω) atTop (𝓝 0) :=
    h3.congr fun n => (h2 n).symm
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 h3' (ε / 2) (by positivity)
  refine ⟨((max N1 N2 : ℕ) : ℝ), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg _) ht
  have hnN : max N1 N2 ≤ ⌊t⌋₊ := Nat.le_floor ht
  have hu : t ∈ Set.Icc (⌊t⌋₊ : ℝ) (⌊t⌋₊ + 1) := ⟨Nat.floor_le ht0, (Nat.lt_floor_add_one t).le⟩
  have hb1 := hN1 ⌊t⌋₊ (le_of_max_le_left hnN) t hu
  have hb2 := hN2 ⌊t⌋₊ (le_of_max_le_right hnN)
  rw [Real.dist_0_eq_abs] at hb2 ⊢
  have h4 : 1 / ((m : ℝ) + 1) * (4 * Real.exp lam) < ε := by
    rwa [lt_div_iff₀ (by positivity)] at hm
  have h5 : 2 * (1 / ((m : ℝ) + 1)) * Real.exp lam < ε / 2 := by nlinarith
  linarith

/-- **Cochrane (2023), §20.2.2, p. 474: without the convergence criterion the innovation does not
die out.** If `¬ SwpcVanish b` and `M_t = ∫_0^t e^{λu}b(u)dW_u` a.s., then almost surely `ζ_t`
does not tend to `0`. -/
theorem swpc_zeta_not_tendsto (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {lam : ℝ} (hlam : 0 < lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hbL : ∀ t, MemLp b 2 (volume.restrict (Set.Ioc 0 t))) {M : ℝ → Ω → ℝ}
    (hM : ∀ t, 0 ≤ t → M t =ᵐ[P] mrepInt P 𝓕 W (fun u _ => loadH lam b u) 0 t)
    (hb : ¬ SwpcVanish b) :
    ∀ᵐ ω ∂P, ¬ Tendsto (fun t => innovZeta lam M t ω) atTop (𝓝 0) := by
  obtain ⟨K, hK, htop⟩ := swpc_tails_of_not_vanish hB hW h𝓕 hlam hbm hbL hb
  filter_upwards [swpc_zeta_ae hB hW h𝓕 hlam hbm hbL hM,
    swpar_ae_not_tendsto (swpc_abs_exp_lt hlam).le (measurable_swpcInnov hB hW h𝓕 hlam hbm hbL)
      (swpc_iIndepFun hB hW h𝓕 hlam hbm hbL) hK htop] with ω h1 h2 ht
  refine h2.2 ((ht.comp tendsto_natCast_atTop_atTop).congr fun n => ?_)
  simp only [Function.comp_apply, h1]

/-! ## Sufficient conditions -/

/-- **Cochrane (2023), §20.2.2, p. 474: news that keeps recurring rules the criterion out.** If
`c_n ≥ c > 0` for infinitely many `n` (`limsup_n ∫_n^{n+1} b² > 0`), then `¬ SwpcBounded b`. -/
theorem swpc_not_bounded_of_frequently {b : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hfreq : ∃ᶠ n in atTop, c ≤ swpcNews b n) : ¬ SwpcBounded b := by
  rintro ⟨K, -, hs⟩
  obtain ⟨n, h1, h2⟩ := (hfreq.and_eventually (swpc_eventually_lt hs hc)).exists
  linarith

/-- **Cochrane (2023), §20.2.2, p. 474: summable news gives the convergence criterion.** If
`Σ_n c_n < ∞` then `SwpcVanish b` (`exp(−K²/c) ≤ c/K²`). -/
theorem swpc_vanish_of_summable {b : ℝ → ℝ} (hs : Summable (swpcNews b)) : SwpcVanish b := by
  intro K hK
  refine Summable.of_nonneg_of_le (fun n => swpTerm_nonneg _ _) (fun n => ?_)
    (hs.div_const (K ^ 2))
  unfold swpTerm
  split_ifs with hc
  · have hy : 0 < K ^ 2 / swpcNews b n := by positivity
    have h1 : K ^ 2 / swpcNews b n ≤ Real.exp (K ^ 2 / swpcNews b n) := by
      linarith [Real.add_one_le_exp (K ^ 2 / swpcNews b n)]
    rw [Real.exp_neg]
    calc (Real.exp (K ^ 2 / swpcNews b n))⁻¹ ≤ (K ^ 2 / swpcNews b n)⁻¹ := inv_anti₀ hy h1
      _ = swpcNews b n / K ^ 2 := inv_div _ _
  · exact div_nonneg (swpcNews_nonneg b n) (sq_nonneg K)

/-- **Cochrane (2023), §20.2.2, p. 474: a square-integrable loading has summable news**:
`b ∈ L²((0, ∞))` gives `Σ_n c_n = ∫_0^∞ b² < ∞`. -/
theorem swpc_summable_news {b : ℝ → ℝ} (hint : IntegrableOn (fun u => b u ^ 2) (Set.Ioi 0)) :
    Summable (swpcNews b) := by
  have hd : Pairwise (Function.onFun Disjoint fun n : ℕ => Set.Ioc (n : ℝ) (n + 1)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun u hi hj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [hi.2, hj.1]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [hi.1, hj.2]
  have hsub : (⋃ n : ℕ, Set.Ioc (n : ℝ) (n + 1)) ⊆ Set.Ioi 0 := fun u hu => by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hu
    exact lt_of_le_of_lt (Nat.cast_nonneg n) hn.1
  exact (hasSum_integral_iUnion (fun n => measurableSet_Ioc) hd (hint.mono_set hsub)).summable

/-- Cochrane (2023), §20.2.2, p. 474 (tool): `∫_0^∞ e^{2λu}b² < ∞` with `λ ≥ 0` gives
`b ∈ L²((0, ∞))`. -/
theorem swpc_integrableOn_sq {lam : ℝ} (hlam : 0 ≤ lam) {b : ℝ → ℝ} (hbm : Measurable b)
    (hint : IntegrableOn (fun u => loadH lam b u ^ 2) (Set.Ioi 0)) :
    IntegrableOn (fun u => b u ^ 2) (Set.Ioi 0) := by
  refine hint.mono' (hbm.pow_const 2).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [loadH, mul_pow]
  refine le_mul_of_one_le_left (sq_nonneg _) ?_
  exact one_le_pow₀ (Real.one_le_exp (mul_nonneg hlam (le_of_lt hu)))

/-! ## In equilibrium form -/

/-- **Cochrane (2023), (20.5)–(20.6), p. 474 and §20.2.2 "do not explode", under uncertainty:
the exact dichotomy for bounded measurable loadings.** Let `W` be pre-Brownian with measurable
values and a.s. continuous paths, `𝓕` admissible, `σ, κ > 0`, and `b` measurable with
`|b(u)| ≤ B` for `u ≥ 0`. There is `M` with every path continuous and
`M_t = ∫_0^t e^{λ^b u}b(u)dW_u` a.s. such that `π = wPi(0) + e^{−λ^b t}M`,
`x = wX(0) + (λ^f/κ)e^{−λ^b t}M` is a mean-square bounded equilibrium of the trap experiment for
the completed filtration and, almost surely:
* if `SwpcBounded b`, the paths of `π` and `x` are bounded on `[0, ∞)`;
* if not, `sup π = sup x = +∞` and `inf π = inf x = −∞` on `[0, ∞)`;
* `π_t − wPi(0)_t → 0` if `SwpcVanish b`, and not if `¬ SwpcVanish b`. -/
theorem swpc_loading_dichotomy (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω) {σ ρ κ : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (T u g : ℝ) {b : ℝ → ℝ} (hbm : Measurable b) {B : ℝ}
    (hbB : ∀ v, 0 ≤ v → |b v| ≤ B) :
    ∃ M : ℝ → Ω → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[P]
        mrepInt P 𝓕 W (fun v _ => loadH (lamb ρ κ σ) b v) 0 t) ∧
      (∀ ω, Continuous fun t => M t ω) ∧
      IsStochEqm σ ρ κ P (augment P 𝓕) (fun _ => 0) (trapStep u T) (trapStep g T)
        (fun _ _ => 0) (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M))
        (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      BddL2 P (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      BddL2 P (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      (SwpcBounded b → ∀ᵐ ω ∂P,
        (BddAbove ((fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) ∧
          BddBelow ((fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0)) ∧
        BddAbove ((fun t => zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) ∧
          BddBelow ((fun t => zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0)) ∧
      (¬ SwpcBounded b → ∀ᵐ ω ∂P,
        (¬ BddAbove ((fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) ∧
          ¬ BddBelow ((fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) ''
            Set.Ici 0)) ∧
        ¬ BddAbove ((fun t => zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) ∧
          ¬ BddBelow ((fun t => zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) ''
            Set.Ici 0)) ∧
      (SwpcVanish b → ∀ᵐ ω ∂P, Tendsto (fun t =>
        zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω - wPi σ κ ρ T u g 0 t) atTop (𝓝 0)) ∧
      (¬ SwpcVanish b → ∀ᵐ ω ∂P, ¬ Tendsto (fun t =>
        zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω - wPi σ κ ρ T u g 0 t)
          atTop (𝓝 0)) := by
  have hlam : 0 < lamb ρ κ σ := lamb_pos hκ hσ
  obtain ⟨hbL, hK, -⟩ := swloc_loading_bdd hB hW h𝓕 hcont hσ hκ T u g hbm hbB
  obtain ⟨M, hMI, hMc, heq, -, -, hbx, hbπ, -⟩ :=
    swloc_loading hB hW h𝓕 hcont hσ hκ T u g hbm hbL hK
  have hdiff : ∀ t ω, zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω - wPi σ κ ρ T u g 0 t =
      innovZeta (lamb ρ κ σ) M t ω := fun t ω => by simp only [zPi, add_sub_cancel_left]
  refine ⟨M, hMI, hMc, heq, hbπ, hbx, fun hb => ?_, fun hb => ?_, fun hb => ?_, fun hb => ?_⟩
  · filter_upwards [swpc_zeta_bounded hB hW h𝓕 hlam hbm hbL hMI hMc hb] with ω hω
    exact swub_paths_bdd hσ hκ T u g 0 hω
  · have hz := swpc_zeta_unbounded hB hW h𝓕 hlam hbm hbL hMI hb
    have hcf : lamf ρ κ σ / κ ≠ 0 := div_ne_zero (lamf_pos hκ hσ).ne' hκ.ne'
    filter_upwards [swub_det_add_unbounded hz one_ne_zero (wPath_bdd (ρ := ρ) hκ hσ T u g 0).2,
      swub_det_add_unbounded hz hcf (wPath_bdd (ρ := ρ) hκ hσ T u g 0).1] with ω h1 h2
    have h1' : ∀ K : ℝ,
        (∃ᶠ t in atTop, K < zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) ∧
          ∃ᶠ t in atTop, zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω < K := by
      simpa only [zPi, one_mul] using h1
    have h2' : ∀ K : ℝ,
        (∃ᶠ t in atTop, K < zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) ∧
          ∃ᶠ t in atTop, zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω < K := by
      simpa only [zX] using h2
    exact ⟨swub_sup_inf_of_frequently h1', swub_sup_inf_of_frequently h2'⟩
  · filter_upwards [swpc_zeta_tendsto hB hW h𝓕 hlam hbm hbL hMI hMc hb] with ω hω
    simpa only [hdiff] using hω
  · filter_upwards [swpc_zeta_not_tendsto hB hW h𝓕 hlam hbm hbL hMI hb] with ω hω
    simpa only [hdiff] using hω

/-- **Cochrane (2023), §20.2.2, p. 474 "do not explode", under uncertainty: the criteria are
exact.** For the equilibrium of `swpc_loading_dichotomy` (bounded measurable loading `b`):
the inflation path is almost surely bounded on `[0, ∞)` IFF `SwpcBounded b`
(`Σ_n exp(−K²/∫_n^{n+1} b²) < ∞` for some `K > 0`), and `π_t − wPi(0)_t → 0` almost surely
IFF `SwpcVanish b` (the same for every `K > 0`). Otherwise, almost surely, the path is
unbounded above and below, respectively does not converge.
Sharpens `TidyR10StochWerningUnboundedLoading.swub_loading_continuous_sup_inf` and
`TidyR10StochWerningUnboundedVanish.swub_loading_continuous_vanish` to an iff. -/
theorem swpc_loading_bdd_iff (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hcont : ∀ᵐ ω ∂P, Continuous fun t => W t ω) {σ ρ κ : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (T u g : ℝ) {b : ℝ → ℝ} (hbm : Measurable b) {B : ℝ}
    (hbB : ∀ v, 0 ≤ v → |b v| ≤ B) :
    ∃ M : ℝ → Ω → ℝ, (∀ t, 0 ≤ t → M t =ᵐ[P]
        mrepInt P 𝓕 W (fun v _ => loadH (lamb ρ κ σ) b v) 0 t) ∧
      IsStochEqm σ ρ κ P (augment P 𝓕) (fun _ => 0) (trapStep u T) (trapStep g T)
        (fun _ _ => 0) (zX σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M))
        (zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M)) ∧
      ((∀ᵐ ω ∂P,
        BddAbove ((fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0) ∧
          BddBelow ((fun t => zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω) '' Set.Ici 0))
        ↔ SwpcBounded b) ∧
      ((∀ᵐ ω ∂P, Tendsto (fun t =>
        zPi σ κ ρ T u g 0 (innovZeta (lamb ρ κ σ) M) t ω - wPi σ κ ρ T u g 0 t) atTop (𝓝 0))
        ↔ SwpcVanish b) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨M, hMI, -, heq, -, -, h1, h2, h3, h4⟩ :=
    swpc_loading_dichotomy hB hW h𝓕 hcont hσ hκ T u g hbm hbB
  refine ⟨M, hMI, heq, ⟨fun h => ?_, fun hb => ?_⟩, ⟨fun h => ?_, fun hb => ?_⟩⟩
  · by_contra hb
    have hf : ∀ᵐ ω ∂P, False := by
      filter_upwards [h, h2 hb] with ω ha hc
      exact hc.1.1 ha.1
    obtain ⟨_, hω⟩ := hf.exists
    exact hω
  · filter_upwards [h1 hb] with ω hω
    exact hω.1
  · by_contra hb
    have hf : ∀ᵐ ω ∂P, False := by
      filter_upwards [h, h4 hb] with ω ha hc
      exact hc ha
    obtain ⟨_, hω⟩ := hf.exists
    exact hω
  · exact h3 hb

end Cochrane.ZeroBound.TidyR11StochWerningPathsCriterion
