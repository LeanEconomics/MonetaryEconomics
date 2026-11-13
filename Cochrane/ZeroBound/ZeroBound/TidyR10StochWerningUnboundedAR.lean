/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR8StochWerningRecurrence

/-!
# Recurrence of an AR(1) with independent, NOT identically distributed innovations

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, p. 474 ("do not
explode as time increases"), under uncertainty, with time-varying innovation loadings.

TidyR8StochWerningRecurrence proves that the sampled Ornstein–Uhlenbeck process (constant
loading) exceeds every level infinitely often. With a time-varying deterministic loading `b(u)`
the innovation `ζ_t = e^{−λt}∫_0^t e^{λu}b(u)dW_u` sampled at the integers is still an AR(1),
`ζ_{n+1} = e^{−λ}ζ_n + ε_n`, with independent centred Gaussian `ε_n`, but the variances of
`ε_n` now differ with `n`. This module isolates the probabilistic core, for an arbitrary
coefficient `|a| < 1` and arbitrary independent innovations `δ_n`:

* `swubSeq a δ`: the AR(1) `x_0 = 0`, `x_{n+1} = a x_n + δ_n`, path by path;
* `swubSeq_shift`: `x_{N+k} = a^k x_N + (the same recursion restarted at N)`;
* **`swub_frequently_gt`, `swub_frequently_lt`** (Kolmogorov 0-1 law): if the innovations are
  independent and `P(x_{n+1} > M) ≥ q(M) > 0` (resp. `P(x_{n+1} < M) ≥ q(M) > 0`) uniformly in
  `n`, then almost surely `x_n > M` (resp. `x_n < M`) for infinitely many `n`, for every `M`;
* **`swub_gauss_tail`**: the uniform bound for Gaussians: if `X ~ N(0, v)` and `s²v ≥ v₀ > 0`
  then `P(sX > M) ≥ q(M, v₀) > 0`, a bound depending only on `M` and `v₀`
  (`swub_gauss_tail_ne_zero`). So a lower bound on the variances suffices.
-/

namespace Cochrane.ZeroBound.TidyR10StochWerningUnboundedAR

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.TidyR8StochWerningRecurrence Cochrane.ZeroBound.TidyR7OrnsteinUhlenbeck
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Cochrane (2023), §20.2.2, p. 474: the AR(1) driven by the innovations `δ`,
`x_0 = 0`, `x_{n+1} = a x_n + δ_n` (the sampled stable-direction innovation `ζ_n`, with
`a = e^{−λ^b}`). -/
noncomputable def swubSeq (a : ℝ) (δ : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun ω => a * swubSeq a δ n ω + δ n ω

/-- Cochrane (2023), §20.2.2, p. 474: the recursion `x_{n+1} = a x_n + δ_n`. -/
theorem swubSeq_succ (a : ℝ) (δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    swubSeq a δ (n + 1) ω = a * swubSeq a δ n ω + δ n ω := rfl

/-- Cochrane (2023), §20.2.2, p. 474: restarting at `N`,
`x_{N+k} = a^k x_N + w_k` with `w` the same recursion driven by `δ_N, δ_{N+1}, …`. -/
theorem swubSeq_shift (a : ℝ) (δ : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    ∀ k : ℕ, swubSeq a δ (N + k) ω =
      a ^ k * swubSeq a δ N ω + swubSeq a (fun i => δ (N + i)) k ω := by
  intro k
  induction k with
  | zero => simp [swubSeq]
  | succ k ih =>
    rw [← add_assoc, swubSeq_succ, ih, swubSeq_succ]
    ring

/-- Cochrane (2023), §20.2.2, p. 474: `x_n` is measurable when the innovations are. -/
theorem measurable_swubSeq {a : ℝ} {δ : ℕ → Ω → ℝ} (hδ : ∀ n, Measurable (δ n)) :
    ∀ n, Measurable (swubSeq a δ n) := by
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (ih.const_mul a).add (hδ n)

/-- Cochrane (2023), §20.2.2, p. 474: the restarted recursion depends only on the innovations
from date `N` on. -/
theorem measurable_swubSeq_tail (a : ℝ) (δ : ℕ → Ω → ℝ) (N : ℕ) :
    ∀ k, Measurable[⨆ i ≥ N, MeasurableSpace.comap (δ i) inferInstance]
      (swubSeq a (fun i => δ (N + i)) k) := by
  intro k
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    refine (ih.const_mul a).add ?_
    exact (comap_measurable (δ (N + k))).mono
      (le_iSup₂ (f := fun i (_ : i ≥ N) => MeasurableSpace.comap (δ i) inferInstance) (N + k)
        (by omega)) le_rfl

/-- **Cochrane (2023), §20.2.2, p. 474: an AR(1) with independent innovations that exceeds
every level with probability bounded away from zero exceeds it infinitely often, almost
surely.** For `|a| < 1`, measurable independent `δ_n`, and, for every `M`, some `q ≠ 0` with
`q ≤ P(x_{n+1} > M)` for all `n`: almost surely `x_n > M` for infinitely many `n`, for every
`M`. The innovations need not be identically distributed. The events are tail events of the
innovations (`swubSeq_shift`, the effect of `x_N` decays like `a^k`) of positive probability,
hence of probability one (Kolmogorov's 0-1 law). -/
theorem swub_frequently_gt [IsProbabilityMeasure P] {a : ℝ} (ha : |a| < 1) {δ : ℕ → Ω → ℝ}
    (hδ : ∀ n, Measurable (δ n)) (hind : iIndepFun δ P)
    (hq : ∀ M : ℝ, ∃ q : ℝ≥0∞, q ≠ 0 ∧ ∀ n : ℕ, q ≤ P {ω | M < swubSeq a δ (n + 1) ω}) :
    ∀ᵐ ω ∂P, ∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M < swubSeq a δ n ω := by
  set x : ℕ → Ω → ℝ := swubSeq a δ with hx
  set S : ℕ → MeasurableSpace Ω := fun n => MeasurableSpace.comap (δ n) inferInstance with hS
  have hSle : ∀ n, S n ≤ mΩ := fun n => (hδ n).comap_le
  have hSind : iIndep S P := (iIndepFun_iff_iIndep _ _ _).1 hind
  set E : ℝ → Set Ω := fun c =>
    {ω | ∀ m : ℕ, ∃ᶠ t in atTop, c - 1 / ((m : ℝ) + 1) < x t ω} with hE
  have htail : ∀ c, MeasurableSet[limsup S atTop] (E c) := by
    intro c
    rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
    intro N
    set y : ℕ → Ω → ℝ := fun k => swubSeq a (fun i => δ (N + i)) k with hy
    have heq : E c = {ω | ∀ m : ℕ, ∃ᶠ k in atTop, c - 1 / ((m : ℝ) + 1) < y k ω} := by
      ext ω
      simp only [hE, Set.mem_ofPred_eq]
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
  have hpos : ∀ c, P (E c) ≠ 0 := by
    intro c
    obtain ⟨q, hq0, hqn⟩ := hq c
    have hfreq := le_measure_frequently (μ := P) (A := fun t => {ω | c < x t ω})
      (fun t => measurableSet_lt measurable_const (measurable_swubSeq hδ t))
      (fun t => hqn (t + 1))
    have hsub : {ω | ∃ᶠ t in atTop, ω ∈ {ω' | c < x t ω'}} ⊆ E c := by
      intro ω hω m
      refine hω.mono fun t ht => ?_
      have : 0 < 1 / ((m : ℝ) + 1) := by positivity
      simp only [Set.mem_ofPred_eq] at ht
      linarith
    intro h0
    exact hq0 (nonpos_iff_eq_zero.1 ((hfreq.trans (measure_mono hsub)).trans_eq h0))
  have hone : ∀ n : ℕ, ∀ᵐ ω ∂P, ω ∈ E n := by
    intro n
    rcases measure_zero_or_one_of_measurableSet_limsup_atTop hSle hSind (htail n) with h | h
    · exact absurd h (hpos n)
    · have hm : MeasurableSet (E n) :=
        (limsup_le_iSup.trans (iSup_le hSle)) _ (htail n)
      rw [ae_iff]
      have := (prob_compl_eq_zero_iff hm).2 h
      simpa [Set.compl_def] using this
  filter_upwards [ae_all_iff.2 hone] with ω hω M
  obtain ⟨n, hn⟩ := exists_nat_gt (M + 1)
  refine (hω n 0).mono fun t ht => ?_
  simp only [CharP.cast_eq_zero, zero_add, div_one] at ht
  linarith

/-- Cochrane (2023), §20.2.2, p. 474: the recursion is odd in the innovations,
`x(−δ) = −x(δ)`. -/
theorem swubSeq_neg (a : ℝ) (δ : ℕ → Ω → ℝ) :
    ∀ n ω, swubSeq a (fun k ω => -δ k ω) n ω = -swubSeq a δ n ω := by
  intro n
  induction n with
  | zero => intro ω; simp [swubSeq]
  | succ n ih => intro ω; rw [swubSeq_succ, swubSeq_succ, ih]; ring

/-- **Cochrane (2023), §20.2.2, p. 474: the same AR(1) falls below every level infinitely
often**, almost surely, when `P(x_{n+1} < M) ≥ q(M) > 0` uniformly in `n`
(`swub_frequently_gt` for `−δ`). -/
theorem swub_frequently_lt [IsProbabilityMeasure P] {a : ℝ} (ha : |a| < 1) {δ : ℕ → Ω → ℝ}
    (hδ : ∀ n, Measurable (δ n)) (hind : iIndepFun δ P)
    (hq : ∀ M : ℝ, ∃ q : ℝ≥0∞, q ≠ 0 ∧ ∀ n : ℕ, q ≤ P {ω | swubSeq a δ (n + 1) ω < M}) :
    ∀ᵐ ω ∂P, ∀ M : ℝ, ∃ᶠ n : ℕ in atTop, swubSeq a δ n ω < M := by
  have hind' : iIndepFun (fun k ω => -δ k ω) P :=
    hind.comp (fun _ y => -y) (fun _ => measurable_neg)
  have hq' : ∀ M : ℝ, ∃ q : ℝ≥0∞, q ≠ 0 ∧
      ∀ n : ℕ, q ≤ P {ω | M < swubSeq a (fun k ω => -δ k ω) (n + 1) ω} := by
    intro M
    obtain ⟨q, hq0, hqn⟩ := hq (-M)
    refine ⟨q, hq0, fun n => (hqn n).trans (measure_mono fun ω hω => ?_)⟩
    simp only [Set.mem_ofPred_eq, swubSeq_neg] at hω ⊢
    linarith
  filter_upwards [swub_frequently_gt ha (fun n => (hδ n).neg) hind' hq'] with ω hω M
  refine (hω (-M)).mono fun n hn => ?_
  have h2 : swubSeq a (fun n => -δ n) n ω = -swubSeq a δ n ω := swubSeq_neg a δ n ω
  linarith

/-! ## A uniform Gaussian tail bound -/

/-- Cochrane (2023), §20.2.2, p. 474: the uniform lower bound
`q(M, v₀) = min(P(Z > c), P(Z < −c))`, `Z ~ N(0, 1)`, `c = max(M, 0)/√v₀`. -/
noncomputable def swubTail (M v0 : ℝ) : ℝ≥0∞ :=
  min (gaussianReal 0 1 (Set.Ioi (max M 0 / Real.sqrt v0)))
    (gaussianReal 0 1 (Set.Iio (-(max M 0 / Real.sqrt v0))))

/-- Cochrane (2023), §20.2.2, p. 474: the bound is positive. -/
theorem swub_gauss_tail_ne_zero (M v0 : ℝ) : swubTail M v0 ≠ 0 := by
  have h1 := gaussianReal_open_pos 0 (one_ne_zero (α := ℝ≥0)) isOpen_Ioi
    (Set.nonempty_Ioi (a := max M 0 / Real.sqrt v0))
  have h2 := gaussianReal_open_pos 0 (one_ne_zero (α := ℝ≥0)) isOpen_Iio
    (Set.nonempty_Iio (a := -(max M 0 / Real.sqrt v0)))
  exact (lt_min h1 h2).ne'

/-- **Cochrane (2023), §20.2.2, p. 474 (tool): a uniform Gaussian tail bound.** If
`X ~ N(0, v)` and `s²v ≥ v₀ > 0`, then `P(sX > M) ≥ q(M, v₀)`, a bound that does not depend on
`s` or `v`. -/
theorem swub_gauss_tail {X : Ω → ℝ} (hX : AEMeasurable X P) {v : ℝ≥0}
    (hlaw : P.map X = gaussianReal 0 v) {s v0 : ℝ} (hv0 : 0 < v0) (hsv : v0 ≤ s ^ 2 * v)
    (M : ℝ) : swubTail M v0 ≤ P {ω | M < s * X ω} := by
  set c := max M 0 / Real.sqrt v0 with hc
  have hsq0 : 0 < Real.sqrt v0 := Real.sqrt_pos.2 hv0
  have hc0 : 0 ≤ c := div_nonneg (le_max_right M 0) hsq0.le
  have hcM : M ≤ Real.sqrt v0 * c := by
    rw [hc, mul_div_cancel₀ _ hsq0.ne']
    exact le_max_left M 0
  have hv : (gaussianReal 0 v) = (gaussianReal 0 1).map (fun z => Real.sqrt v * z) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp
  have hmeas : MeasurableSet {y : ℝ | M < s * y} :=
    measurableSet_lt measurable_const (measurable_const.mul measurable_id)
  rw [show {ω | M < s * X ω} = X ⁻¹' {y : ℝ | M < s * y} from rfl,
    ← Measure.map_apply_of_aemeasurable hX hmeas, hlaw, hv,
    Measure.map_apply (by fun_prop : Measurable fun z : ℝ => Real.sqrt v * z) hmeas]
  have hkey : Real.sqrt v0 ≤ |s| * Real.sqrt v := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg s)]
    exact Real.sqrt_le_sqrt hsv
  rcases le_or_gt 0 s with hs | hs
  · refine (min_le_left _ _).trans (measure_mono fun z hz => ?_)
    simp only [Set.mem_Ioi] at hz
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [abs_of_nonneg hs] at hkey
    have hz0 : 0 < z := hc0.trans_lt hz
    calc M ≤ Real.sqrt v0 * c := hcM
      _ < Real.sqrt v0 * z := mul_lt_mul_of_pos_left hz hsq0
      _ ≤ s * Real.sqrt v * z := mul_le_mul_of_nonneg_right hkey hz0.le
      _ = s * (Real.sqrt v * z) := by ring
  · refine (min_le_right _ _).trans (measure_mono fun z hz => ?_)
    simp only [Set.mem_Iio] at hz
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [abs_of_neg hs] at hkey
    have hz0 : 0 < -z := by linarith
    calc M ≤ Real.sqrt v0 * c := hcM
      _ < Real.sqrt v0 * (-z) := mul_lt_mul_of_pos_left (by linarith) hsq0
      _ ≤ -s * Real.sqrt v * (-z) := mul_le_mul_of_nonneg_right hkey hz0.le
      _ = s * (Real.sqrt v * z) := by ring

end Cochrane.ZeroBound.TidyR10StochWerningUnboundedAR
