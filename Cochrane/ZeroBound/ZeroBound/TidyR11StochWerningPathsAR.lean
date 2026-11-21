/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR10StochWerningUnboundedAR
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# An AR(1) with independent innovations: the exact boundedness dichotomy

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, p. 474 ("do not
explode as time increases"), under uncertainty, with innovation loadings that may die out.

Sampled at the integers, the stable-direction innovation of an equilibrium is the AR(1)
`x_0 = 0`, `x_{n+1} = a x_n + δ_n` (`TidyR10StochWerningUnboundedAR.swubSeq`) with independent
innovations `δ_n`. TidyR10StochWerningUnboundedAR proves that `x` exceeds every level infinitely
often when `P(x_{n+1} > M)` is bounded below uniformly in `n`. That needs news that does not die
out. Here the innovations may vanish in the limit, and the answer is an exact dichotomy in terms
of the tails `P(|δ_n| > K)` alone (Borel–Cantelli in both directions):

* **`swpar_ae_bdd`**: if `Σ_n P(|δ_n| > K) < ∞` for SOME `K`, then almost surely the path is
  bounded (no independence needed);
* **`swpar_ae_tendsto_zero`**: if `Σ_n P(|δ_n| > K) < ∞` for EVERY `K > 0`, then `x_n → 0`
  almost surely;
* **`swpar_ae_frequently_abs`**: if the innovations are independent and `Σ_n P(|δ_n| > K) = ∞`
  for every `K`, then almost surely `|x_n| > K` infinitely often for every `K`;
* **`swpar_ae_not_tendsto`**: if they are independent and `Σ_n P(|δ_n| > K) = ∞` for some
  `K > 0`, then almost surely `x_n` does not tend to `0`;
* **`swpar_ae_sup_inf`**: if moreover every `δ_n` is symmetric, almost surely `x_n > K` and
  `x_n < K` infinitely often for every `K` (Kolmogorov's 0-1 law and the symmetry of the joint
  law, `ProbabilityTheory.iIndepFun.map_fun_eq_infinitePi_map`).

So for independent symmetric innovations, almost surely `sup x = +∞` and `inf x = −∞` or almost
surely the path is bounded, according as `Σ_n P(|δ_n| > K)` diverges for every `K` or not.
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningPathsAR

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.TidyR8StochWerningRecurrence
  Cochrane.ZeroBound.TidyR10StochWerningUnboundedAR
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ## Deterministic estimates -/

/-- Cochrane (2023), §20.2.2, p. 474 (tool): if `|δ_n| ≤ K` for `n ≥ N` and `|a| < 1` then
`|x_{N+k}| ≤ |a|^k |x_N| + K/(1 − |a|)`. -/
theorem swpar_abs_le {a : ℝ} (ha : |a| < 1) {δ : ℕ → Ω → ℝ} {ω : Ω} {N : ℕ} {K : ℝ}
    (hK : ∀ n, N ≤ n → |δ n ω| ≤ K) :
    ∀ k : ℕ, |swubSeq a δ (N + k) ω| ≤ |a| ^ k * |swubSeq a δ N ω| + K / (1 - |a|) := by
  have h1 : 0 < 1 - |a| := by linarith
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK N le_rfl)
  intro k
  induction k with
  | zero =>
    simp only [add_zero, pow_zero, one_mul, le_add_iff_nonneg_right]
    positivity
  | succ k ih =>
    rw [← add_assoc, swubSeq_succ]
    have hd := hK (N + k) (by omega)
    have e : |a| * (|a| ^ k * |swubSeq a δ N ω| + K / (1 - |a|)) + K =
        |a| ^ (k + 1) * |swubSeq a δ N ω| + K / (1 - |a|) := by
      field_simp
      ring
    calc |a * swubSeq a δ (N + k) ω + δ (N + k) ω|
        ≤ |a| * |swubSeq a δ (N + k) ω| + |δ (N + k) ω| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |a| * (|a| ^ k * |swubSeq a δ N ω| + K / (1 - |a|)) + K :=
          add_le_add (mul_le_mul_of_nonneg_left ih (abs_nonneg a)) hd
      _ = _ := e

/-- Cochrane (2023), §20.2.2, p. 474 (tool): innovations eventually bounded by `K` give a bounded
path. -/
theorem swpar_bdd_of_eventually {a : ℝ} (ha : |a| < 1) {δ : ℕ → Ω → ℝ} {ω : Ω} {K : ℝ}
    (hK : ∀ᶠ n in atTop, |δ n ω| ≤ K) : ∃ C, ∀ n, |swubSeq a δ n ω| ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hK
  refine ⟨∑ n ∈ Finset.range (N + 1), |swubSeq a δ n ω| + K / (1 - |a|), fun n => ?_⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hN N le_rfl)
  have h1 : 0 < 1 - |a| := by linarith
  have hq : 0 ≤ K / (1 - |a|) := div_nonneg hK0 h1.le
  have hsum : ∀ m ≤ N, |swubSeq a δ m ω| ≤ ∑ n ∈ Finset.range (N + 1), |swubSeq a δ n ω| :=
    fun m hm => Finset.single_le_sum (f := fun n => |swubSeq a δ n ω|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  rcases le_or_gt n N with h | h
  · linarith [hsum n h]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have := swpar_abs_le ha hN k
    have hp : |a| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg a) ha.le
    have := mul_le_of_le_one_left (abs_nonneg (swubSeq a δ N ω)) hp
    linarith [hsum N le_rfl]

/-- Cochrane (2023), §20.2.2, p. 474 (tool): innovations tending to zero give a path tending to
zero. -/
theorem swpar_tendsto_zero_of {a : ℝ} (ha : |a| < 1) {δ : ℕ → Ω → ℝ} {ω : Ω}
    (hδ : ∀ K : ℝ, 0 < K → ∀ᶠ n in atTop, |δ n ω| ≤ K) :
    Tendsto (fun n => swubSeq a δ n ω) atTop (𝓝 0) := by
  have h1 : 0 < 1 - |a| := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hδ (ε * (1 - |a|) / 2) (by positivity))
  have hpow : Tendsto (fun k : ℕ => |a| ^ k * |swubSeq a δ N ω|) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg a) ha).mul_const
      |swubSeq a δ N ω|
    rwa [zero_mul] at this
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hpow.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N + k0, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have h := swpar_abs_le ha hN k
  have e : ε * (1 - |a|) / 2 / (1 - |a|) = ε / 2 := by field_simp
  rw [e] at h
  rw [Real.dist_0_eq_abs]
  have := hk0 k (by omega)
  linarith

/-- Cochrane (2023), §20.2.2, p. 474 (tool): if `|δ_n| > 2K` infinitely often (`|a| ≤ 1`) then
`|x_n| > K` infinitely often: when `|x_n| ≤ K`, `|x_{n+1}| ≥ |δ_n| − |a||x_n| > K`. -/
theorem swpar_frequently_of_innov {a : ℝ} (ha : |a| ≤ 1) {δ : ℕ → Ω → ℝ} {ω : Ω} {K : ℝ}
    (h : ∃ᶠ n in atTop, 2 * K < |δ n ω|) : ∃ᶠ n in atTop, K < |swubSeq a δ n ω| := by
  have h2 : ∃ᶠ n in atTop, K < |swubSeq a δ n ω| ∨ K < |swubSeq a δ (n + 1) ω| := by
    refine h.mono fun n hn => ?_
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    rw [swubSeq_succ] at h2
    have h3 : |δ n ω| ≤ |a * swubSeq a δ n ω + δ n ω| + |a * swubSeq a δ n ω| := by
      have := abs_sub (a * swubSeq a δ n ω + δ n ω) (a * swubSeq a δ n ω)
      rwa [add_sub_cancel_left] at this
    rw [abs_mul] at h3
    have h5 : |a| * |swubSeq a δ n ω| ≤ K :=
      (mul_le_of_le_one_left (abs_nonneg _) ha).trans h1
    linarith
  rcases frequently_or_distrib.1 h2 with h3 | h3
  · exact h3
  · rw [frequently_shift_iff 1]
    refine h3.mono fun n hn => ?_
    rwa [add_comm 1 n]

/-! ## Borel–Cantelli: the bounded side -/

/-- **Cochrane (2023), §20.2.2, p. 474: summable innovation tails give bounded paths.** If
`|a| < 1` and `Σ_n P(|δ_n| > K) < ∞` for some `K`, then almost surely `sup_n |x_n| < ∞` (first
Borel–Cantelli lemma; no independence needed). -/
theorem swpar_ae_bdd {a : ℝ} (ha : |a| < 1) {δ : ℕ → Ω → ℝ} {K : ℝ}
    (hK : ∑' n, P {ω | K < |δ n ω|} ≠ ∞) :
    ∀ᵐ ω ∂P, ∃ C, ∀ n, |swubSeq a δ n ω| ≤ C := by
  filter_upwards [ae_eventually_notMem hK] with ω hω
  exact swpar_bdd_of_eventually ha (hω.mono fun n hn => by
    simp only [not_lt] at hn
    exact hn)

/-- **Cochrane (2023), §20.2.2, p. 474: innovation tails summable at every level give paths
tending to zero.** If `|a| < 1` and `Σ_n P(|δ_n| > K) < ∞` for every `K > 0`, then `x_n → 0`
almost surely. -/
theorem swpar_ae_tendsto_zero {a : ℝ} (ha : |a| < 1) {δ : ℕ → Ω → ℝ}
    (hK : ∀ K : ℝ, 0 < K → ∑' n, P {ω | K < |δ n ω|} ≠ ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun n => swubSeq a δ n ω) atTop (𝓝 0) := by
  have h := ae_all_iff.2 fun m : ℕ => ae_eventually_notMem (hK (1 / ((m : ℝ) + 1))
    (by positivity))
  filter_upwards [h] with ω hω
  refine swpar_tendsto_zero_of ha fun K hK0 => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hK0
  refine (hω m).mono fun n hn => ?_
  simp only [not_lt] at hn
  linarith

/-! ## Borel–Cantelli: the unbounded side -/

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the events `{K < |δ_n|}` of independent innovations
are independent. -/
theorem swpar_iIndepSet {δ : ℕ → Ω → ℝ} (hδ : ∀ n, Measurable (δ n)) (hind : iIndepFun δ P)
    (K : ℝ) : iIndepSet (fun n => {ω | K < |δ n ω|}) P := by
  have hA : MeasurableSet {y : ℝ | K < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  change iIndepSet (fun n => δ n ⁻¹' {y : ℝ | K < |y|}) P
  rw [iIndepSet_iff_meas_biInter fun n => hA.preimage (hδ n)]
  intro S
  exact (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind) S (sets := fun _ => {y | K < |y|})
    fun _ _ => hA

/-- **Cochrane (2023), §20.2.2, p. 474: non-summable innovation tails give unbounded paths.**
If `|a| ≤ 1`, the innovations are measurable and independent, and `Σ_n P(|δ_n| > K) = ∞` for
every `K`, then almost surely `|x_n| > K` for infinitely many `n`, for every `K` (second
Borel–Cantelli lemma). -/
theorem swpar_ae_frequently_abs {a : ℝ} (ha : |a| ≤ 1) {δ : ℕ → Ω → ℝ}
    (hδ : ∀ n, Measurable (δ n)) (hind : iIndepFun δ P)
    (hK : ∀ K : ℝ, ∑' n, P {ω | K < |δ n ω|} = ∞) :
    ∀ᵐ ω ∂P, ∀ K : ℝ, ∃ᶠ n in atTop, K < |swubSeq a δ n ω| := by
  have h : ∀ m : ℕ, ∀ᵐ ω ∂P, ∃ᶠ n in atTop, 2 * (m : ℝ) < |δ n ω| := by
    intro m
    have hm : ∀ n, MeasurableSet {ω | 2 * (m : ℝ) < |δ n ω|} := fun n =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hδ n))
    have h1 := measure_limsup_eq_one hm (swpar_iIndepSet hδ hind _) (hK _)
    have hP : IsProbabilityMeasure P := (swpar_iIndepSet hδ hind 0).isProbabilityMeasure
    have hlm : MeasurableSet (limsup (fun n => {ω | 2 * (m : ℝ) < |δ n ω|}) atTop) :=
      MeasurableSet.measurableSet_limsup hm
    have h2 := (prob_compl_eq_zero_iff hlm).2 h1
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h2
    simp only [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_compl_iff, mem_limsup_iff_frequently_mem, Set.mem_ofPred_eq]
    exact hω
  filter_upwards [ae_all_iff.2 h] with ω hω K
  obtain ⟨m, hm⟩ := exists_nat_ge K
  have := swpar_frequently_of_innov ha (hω m)
  exact this.mono fun n hn => lt_of_le_of_lt hm hn

/-- **Cochrane (2023), §20.2.2, p. 474: innovation tails not summable at some level rule out
convergence to zero.** If `|a| ≤ 1`, the innovations are measurable and independent and
`Σ_n P(|δ_n| > K) = ∞` for some `K > 0`, then almost surely `x_n` does not tend to `0`; indeed
`|x_n| > K/2` infinitely often. -/
theorem swpar_ae_not_tendsto {a : ℝ} (ha : |a| ≤ 1) {δ : ℕ → Ω → ℝ}
    (hδ : ∀ n, Measurable (δ n)) (hind : iIndepFun δ P) {K : ℝ} (hK0 : 0 < K)
    (hK : ∑' n, P {ω | K < |δ n ω|} = ∞) :
    ∀ᵐ ω ∂P, (∃ᶠ n in atTop, K / 2 < |swubSeq a δ n ω|) ∧
      ¬ Tendsto (fun n => swubSeq a δ n ω) atTop (𝓝 0) := by
  have hm : ∀ n, MeasurableSet {ω | K < |δ n ω|} := fun n =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hδ n))
  have h1 := measure_limsup_eq_one hm (swpar_iIndepSet hδ hind _) hK
  have hP : IsProbabilityMeasure P := (swpar_iIndepSet hδ hind 0).isProbabilityMeasure
  have hlm : MeasurableSet (limsup (fun n => {ω | K < |δ n ω|}) atTop) :=
    MeasurableSet.measurableSet_limsup hm
  have h2 := (prob_compl_eq_zero_iff hlm).2 h1
  have hae : ∀ᵐ ω ∂P, ∃ᶠ n in atTop, K < |δ n ω| := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h2
    simp only [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_compl_iff, mem_limsup_iff_frequently_mem, Set.mem_ofPred_eq]
    exact hω
  filter_upwards [hae] with ω hω
  have hf : ∃ᶠ n in atTop, K / 2 < |swubSeq a δ n ω| :=
    swpar_frequently_of_innov ha (hω.mono fun n hn => by linarith)
  refine ⟨hf, fun ht => ?_⟩
  have hev : ∀ᶠ n in atTop, |swubSeq a δ n ω| < K / 2 := by
    have := (ht.abs).eventually (gt_mem_nhds (show |(0 : ℝ)| < K / 2 by
      rw [abs_zero]; positivity))
    exact this
  exact (hf.and_eventually hev).exists.elim fun n hn => absurd hn.1 (not_lt.2 hn.2.le)

/-! ## Both signs: the 0-1 law and symmetry -/

/-- Cochrane (2023), §20.2.2, p. 474 (tool): Kolmogorov's 0-1 law for the level-crossing events
of the AR(1): `{x_n > c − 1/(m+1)` infinitely often, for every `m}` is a tail event of the
independent innovations, so it has probability `0` or `1`. -/
theorem swpar_zero_or_one {a : ℝ} (ha : |a| < 1) {δ : ℕ → Ω → ℝ}
    (hδ : ∀ n, Measurable (δ n)) (hind : iIndepFun δ P) (c : ℝ) :
    P {ω | ∀ m : ℕ, ∃ᶠ t in atTop, c - 1 / ((m : ℝ) + 1) < swubSeq a δ t ω} = 0 ∨
      P {ω | ∀ m : ℕ, ∃ᶠ t in atTop, c - 1 / ((m : ℝ) + 1) < swubSeq a δ t ω} = 1 := by
  set x : ℕ → Ω → ℝ := swubSeq a δ with hx
  set S : ℕ → MeasurableSpace Ω := fun n => MeasurableSpace.comap (δ n) inferInstance with hS
  have hSle : ∀ n, S n ≤ mΩ := fun n => (hδ n).comap_le
  have hSind : iIndep S P := (iIndepFun_iff_iIndep _ _ _).1 hind
  refine measure_zero_or_one_of_measurableSet_limsup_atTop hSle hSind ?_
  rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro N
  set y : ℕ → Ω → ℝ := fun k => swubSeq a (fun i => δ (N + i)) k with hy
  have heq : {ω | ∀ m : ℕ, ∃ᶠ t in atTop, c - 1 / ((m : ℝ) + 1) < x t ω} =
      {ω | ∀ m : ℕ, ∃ᶠ k in atTop, c - 1 / ((m : ℝ) + 1) < y k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hshift : ∀ m : ℕ, (∃ᶠ t in atTop, c - 1 / ((m : ℝ) + 1) < x t ω) ↔
        ∃ᶠ k in atTop, c - 1 / ((m : ℝ) + 1) < x (N + k) ω :=
      fun m => frequently_shift_iff N
    simp only [hshift]
    have hdiff : Tendsto (fun k => x (N + k) ω - y k ω) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha).mul_const (x N ω)
      rw [zero_mul] at h1
      refine h1.congr fun k => ?_
      simp only [hx, hy]
      rw [swubSeq_shift a δ N ω k]
      ring
    have hdiff' : Tendsto (fun k => y k ω - x (N + k) ω) atTop (𝓝 0) := by
      have := hdiff.neg
      rw [neg_zero] at this
      refine this.congr fun k => ?_
      ring
    exact ⟨fun h m => frequently_near_of_tendsto hdiff h m,
      fun h m => frequently_near_of_tendsto hdiff' h m⟩
  rw [heq]
  exact measurableSet_frequently_near (measurable_swubSeq_tail a δ N) c

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the event `{sup x = +∞}` has probability `0` or
`1`. -/
theorem swpar_sup_zero_or_one {a : ℝ} (ha : |a| < 1) {δ : ℕ → Ω → ℝ}
    (hδ : ∀ n, Measurable (δ n)) (hind : iIndepFun δ P) :
    P {ω | ∀ m : ℕ, ∃ᶠ n in atTop, (m : ℝ) < swubSeq a δ n ω} = 0 ∨
      P {ω | ∀ m : ℕ, ∃ᶠ n in atTop, (m : ℝ) < swubSeq a δ n ω} = 1 := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set E : ℕ → Set Ω := fun c =>
    {ω | ∀ m : ℕ, ∃ᶠ t in atTop, (c : ℝ) - 1 / ((m : ℝ) + 1) < swubSeq a δ t ω} with hE
  set A := {ω | ∀ m : ℕ, ∃ᶠ n in atTop, (m : ℝ) < swubSeq a δ n ω} with hA
  have hAE : ∀ c, A ⊆ E c := fun c ω hω m => by
    refine (hω c).mono fun n hn => ?_
    have : 0 < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have hEA : (⋂ c, E (c + 1)) ⊆ A := fun ω hω m => by
    have h := Set.mem_iInter.1 hω m 0
    refine h.mono fun n hn => ?_
    push_cast at hn
    linarith
  by_cases hall : ∀ c, P (E c) = 1
  · right
    have hm : ∀ c, MeasurableSet (E c) := fun c =>
      measurableSet_frequently_near (measurable_swubSeq hδ) (c : ℝ)
    have h1 : ∀ c, ∀ᵐ ω ∂P, ω ∈ E (c + 1) := fun c => by
      rw [ae_iff]
      have := (prob_compl_eq_zero_iff (hm (c + 1))).2 (hall (c + 1))
      simpa [Set.compl_def] using this
    have hAm : MeasurableSet A := by
      have e : A = ⋂ m : ℕ, ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n),
          {ω | (m : ℝ) < swubSeq a δ n ω} := by
        ext ω; simp [hA, frequently_atTop]
      rw [e]
      exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun N =>
        MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
          measurableSet_lt measurable_const (measurable_swubSeq hδ n)
    have hae : ∀ᵐ ω ∂P, ω ∈ A := by
      filter_upwards [ae_all_iff.2 h1] with ω hω using hEA (Set.mem_iInter.2 hω)
    exact (prob_compl_eq_zero_iff hAm).1 (ae_iff.1 hae)
  · left
    push Not at hall
    obtain ⟨c, hc⟩ := hall
    rcases swpar_zero_or_one ha hδ hind (c : ℝ) with h0 | h1
    · exact measure_mono_null (hAE c) h0
    · exact absurd h1 hc

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the AR(1) as a function of the innovation sequence:
`x_n(ω) = x_n(δ(ω))` for the canonical recursion on sequences. -/
theorem swpar_seq_canonical (a : ℝ) (δ : ℕ → Ω → ℝ) :
    ∀ n ω, swubSeq a δ n ω = swubSeq a (fun k (d : ℕ → ℝ) => d k) n (fun k => δ k ω) := by
  intro n
  induction n with
  | zero => intro ω; rfl
  | succ n ih => intro ω; rw [swubSeq_succ, swubSeq_succ, ih]

/-- **Cochrane (2023), §20.2.2, p. 474: independent symmetric innovations with non-summable
tails give paths unbounded above AND below.** If `|a| < 1`, the innovations `δ_n` are
measurable, independent and symmetric (`δ_n` and `−δ_n` have the same law), and
`Σ_n P(|δ_n| > K) = ∞` for every `K`, then almost surely, for every `K`, `x_n > K` for infinitely
many `n` and `x_n < K` for infinitely many `n`. The event `{sup x = +∞}` has probability `0` or
`1` (`swpar_sup_zero_or_one`), the joint laws of `δ` and `−δ` are the same product measure, so
`{sup x = +∞}` and `{inf x = −∞}` are equally likely, and their union is almost sure
(`swpar_ae_frequently_abs`). -/
theorem swpar_ae_sup_inf {a : ℝ} (ha : |a| < 1) {δ : ℕ → Ω → ℝ}
    (hδ : ∀ n, Measurable (δ n)) (hind : iIndepFun δ P)
    (hsym : ∀ n, P.map (δ n) = P.map (fun ω => -δ n ω))
    (hK : ∀ K : ℝ, ∑' n, P {ω | K < |δ n ω|} = ∞) :
    ∀ᵐ ω ∂P, ∀ K : ℝ, (∃ᶠ n in atTop, K < swubSeq a δ n ω) ∧
      ∃ᶠ n in atTop, swubSeq a δ n ω < K := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set x' : ℕ → (ℕ → ℝ) → ℝ := swubSeq a (fun k (d : ℕ → ℝ) => d k) with hx'
  have hx'm : ∀ n, Measurable (x' n) := measurable_swubSeq fun k => measurable_pi_apply k
  set S : Set (ℕ → ℝ) := {d | ∀ m : ℕ, ∃ᶠ n in atTop, (m : ℝ) < x' n d} with hSdef
  have hSm : MeasurableSet S := by
    have e : S = ⋂ m : ℕ, ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), {d | (m : ℝ) < x' n d} := by
      ext d; simp [hSdef, frequently_atTop]
    rw [e]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun N =>
      MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
        measurableSet_lt measurable_const (hx'm n)
  set D : Ω → ℕ → ℝ := fun ω k => δ k ω with hD
  set D' : Ω → ℕ → ℝ := fun ω k => -δ k ω with hD'
  have hDm : Measurable D := measurable_pi_iff.2 hδ
  have hD'm : Measurable D' := measurable_pi_iff.2 fun k => (hδ k).neg
  set A := {ω | ∀ m : ℕ, ∃ᶠ n in atTop, (m : ℝ) < swubSeq a δ n ω} with hA
  set B := {ω | ∀ m : ℕ, ∃ᶠ n in atTop, swubSeq a δ n ω < -(m : ℝ)} with hB
  have hAS : A = D ⁻¹' S := by
    ext ω
    simp only [hA, hSdef, Set.mem_preimage, Set.mem_ofPred_eq, hx', hD]
    simp only [← swpar_seq_canonical]
  have hBS : B = D' ⁻¹' S := by
    ext ω
    simp only [hB, hSdef, Set.mem_preimage, Set.mem_ofPred_eq, hx', hD']
    simp only [← swpar_seq_canonical (δ := fun k ω => -δ k ω), swubSeq_neg]
    constructor <;> intro h m <;> exact (h m).mono fun n hn => by linarith
  have hind' : iIndepFun (fun k ω => -δ k ω) P :=
    hind.comp (fun _ y => -y) (fun _ => measurable_neg)
  have hlaw : P.map D = P.map D' := by
    have h1 := hind.map_fun_eq_infinitePi_map hδ
    have h2 : P.map D' = Measure.infinitePi (fun k => P.map (fun ω => -δ k ω)) :=
      hind'.map_fun_eq_infinitePi_map fun k => (hδ k).neg
    rw [h1, h2]
    congr 1
    funext k
    exact hsym k
  have hAB : P A = P B := by
    rw [hAS, hBS, ← Measure.map_apply hDm hSm, ← Measure.map_apply hD'm hSm, hlaw]
  have hAm : MeasurableSet A := hAS ▸ hDm hSm
  have hBm : MeasurableSet B := hBS ▸ hD'm hSm
  have hunion : ∀ᵐ ω ∂P, ω ∈ A ∨ ω ∈ B := by
    filter_upwards [swpar_ae_frequently_abs ha.le hδ hind hK] with ω hω
    by_cases hAω : ω ∈ A
    · exact Or.inl hAω
    · right
      simp only [hA, Set.mem_ofPred_eq, not_forall, not_frequently, not_lt] at hAω
      obtain ⟨m0, hm0⟩ := hAω
      intro m
      refine ((hω (max (m : ℝ) (m0 : ℝ))).and_eventually hm0).mono fun n hn => ?_
      obtain ⟨h1, h2⟩ := hn
      have hle : (m : ℝ) ≤ max (m : ℝ) m0 := le_max_left _ _
      have hle' : (m0 : ℝ) ≤ max (m : ℝ) m0 := le_max_right _ _
      rcases le_or_gt 0 (swubSeq a δ n ω) with hs | hs
      · rw [abs_of_nonneg hs] at h1; linarith
      · rw [abs_of_neg hs] at h1; linarith
  have hA1 : P A = 1 := by
    rcases swpar_sup_zero_or_one ha hδ hind with h0 | h1
    · exfalso
      have hB0 : P B = 0 := hAB ▸ h0
      have h00 : P (A ∪ B) = 0 := measure_union_null h0 hB0
      have hc : P {ω | ¬ (ω ∈ A ∨ ω ∈ B)} = 0 := ae_iff.1 hunion
      have huniv : P Set.univ ≤ P (A ∪ B) + P {ω | ¬ (ω ∈ A ∨ ω ∈ B)} := by
        calc P Set.univ ≤ P (A ∪ B ∪ {ω | ¬ (ω ∈ A ∨ ω ∈ B)}) := measure_mono fun ω _ => by
              by_cases h : ω ∈ A ∨ ω ∈ B
              · exact Or.inl h
              · exact Or.inr h
          _ ≤ _ := measure_union_le _ _
      rw [measure_univ, h00, hc, add_zero] at huniv
      exact absurd huniv (by simp)
    · exact h1
  have hB1 : P B = 1 := hAB ▸ hA1
  have hAae : ∀ᵐ ω ∂P, ω ∈ A := ae_iff.2 ((prob_compl_eq_zero_iff hAm).2 hA1)
  have hBae : ∀ᵐ ω ∂P, ω ∈ B := ae_iff.2 ((prob_compl_eq_zero_iff hBm).2 hB1)
  filter_upwards [hAae, hBae] with ω h1 h2 K
  obtain ⟨m, hm⟩ := exists_nat_ge K
  obtain ⟨m', hm'⟩ := exists_nat_ge (-K)
  exact ⟨(h1 m).mono fun n hn => lt_of_le_of_lt hm hn,
    (h2 m').mono fun n hn => by linarith⟩

end Cochrane.ZeroBound.TidyR11StochWerningPathsAR
