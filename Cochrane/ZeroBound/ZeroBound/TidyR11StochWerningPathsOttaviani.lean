/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR11StochWerningPathsGauss

/-!
# Ottaviani's maximal inequality for Wiener integrals

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, p. 474 ("do not
explode as time increases"), under uncertainty (tools).

The stable-direction innovation `ζ_t = e^{−λt}M_t`, `M_t = ∫_0^t e^{λu}b(u)dW_u`, sampled at the
integers is an AR(1) with independent innovations; whether its PATH is bounded on `[0, ∞)` also
depends on the excursions of `M` inside each unit interval. Doob's `L²` inequality
(TidyR10DoobContinuous) bounds these by the variance only, which is too weak when the variances
die out slowly. Ottaviani's inequality bounds the excursion probability by the TAIL of the
endpoint, for sums of independent increments:

* **`swpo_discrete`**: for independent `ξ_0, …, ξ_{N−1}` with `S_k = Σ_{j<k} ξ_j`, if
  `P(|S_N − S_k| > K) ≤ 1/2` for every `k ≤ N` then `P(max_{k ≤ N}|S_k| > 2K) ≤ 2P(|S_N| > K)`
  (first-passage decomposition and independence of the past and the future increments);
* `swpo_grid`, **`swpo_cont`**: the same over the dyadic grids of `[s, T]` and, for a process
  with continuous paths, over all of `[s, T]`;
* **`swpo_wiener`**: for a continuous version `M` of `∫_0^t h dW` with deterministic measurable
  `h ∈ L²_loc` and `∫_{(s,T]} h² ≤ K²/2`:
  `P(sup_{u ∈ [s,T]}|M_u − M_s| > 2K) ≤ 2P(|M_T − M_s| > K)`; the dyadic increments are
  independent Gaussians (`TidyR11StochWerningPathsGauss.swpg_iIndepFun`) and the `1/2` comes
  from Chebyshev's inequality (`swpo_cheb`).
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningPathsOttaviani

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR13MRepIntegral Cochrane.ZeroBound.TidyR10StochWerningLocLoading
  Cochrane.ZeroBound.TidyR11StochWerningPathsGauss
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-! ## The discrete inequality -/

/-- **Cochrane (2023), §20.2.2, p. 474 (tool): Ottaviani's maximal inequality.** For measurable
`ξ_0, …, ξ_{N−1}`, independent, with partial sums `S_k = Σ_{j<k} ξ_j`: if
`P(|S_N − S_k| > K) ≤ 1/2` for every `k ≤ N`, then
`P(∃ k ≤ N, |S_k| > 2K) ≤ 2P(|S_N| > K)`. -/
theorem swpo_discrete [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n))
    {N : ℕ} (hind : iIndepFun (fun j : Fin N => ξ j) P) {K : ℝ}
    (hhalf : ∀ k ≤ N, P {ω | K < |∑ j ∈ Finset.Ico k N, ξ j ω|} ≤ 1 / 2) :
    P {ω | ∃ k ≤ N, 2 * K < |∑ j ∈ Finset.range k, ξ j ω|} ≤
      2 * P {ω | K < |∑ j ∈ Finset.range N, ξ j ω|} := by
  classical
  set S : ℕ → Ω → ℝ := fun k ω => ∑ j ∈ Finset.range k, ξ j ω with hS
  set A : ℕ → Set Ω := fun k =>
    {ω | 2 * K < |S k ω|} ∩ ⋂ j ∈ Finset.range k, {ω | |S j ω| ≤ 2 * K} with hA
  set B : ℕ → Set Ω := fun k => {ω | |∑ j ∈ Finset.Ico k N, ξ j ω| ≤ K} with hBdef
  set m : Fin N → MeasurableSpace Ω := fun j => MeasurableSpace.comap (ξ j) inferInstance
    with hm
  have hmle : ∀ j, m j ≤ mΩ := fun j => (hξ j).comap_le
  have hiind : iIndep m P := (iIndepFun_iff_iIndep _ _ _).1 hind
  have hξm : ∀ (T : Set (Fin N)) (i : ℕ) (hi : i < N), (⟨i, hi⟩ : Fin N) ∈ T →
      Measurable[⨆ j ∈ T, m j] (ξ i) := fun T i hi hT =>
    (comap_measurable (ξ i)).mono (le_iSup₂ (f := fun j (_ : j ∈ T) => m j) ⟨i, hi⟩ hT) le_rfl
  have hSm : ∀ k, Measurable (S k) := fun k =>
    Finset.measurable_sum _ fun i _ => hξ i
  have hAm : ∀ k, MeasurableSet (A k) := fun k =>
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hSm k))).inter
      (Finset.measurableSet_biInter _ fun j _ =>
        measurableSet_le (continuous_abs.measurable.comp (hSm j)) measurable_const)
  have hBm : ∀ k, MeasurableSet (B k) := fun k =>
    measurableSet_le (continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun i _ => hξ i)) measurable_const
  -- independence of `A k` (the past) and `B k` (the future increments)
  have hindAB : ∀ k ≤ N, P (A k ∩ B k) = P (A k) * P (B k) := by
    intro k hk
    set T1 : Set (Fin N) := {j | (j : ℕ) < k}
    set T2 : Set (Fin N) := {j | k ≤ (j : ℕ)}
    have hdisj : Disjoint T1 T2 := Set.disjoint_left.2 fun j h1 h2 => by
      simp only [T1, T2, Set.mem_ofPred_eq] at h1 h2; omega
    have hI := indep_iSup_of_disjoint hmle hiind hdisj
    have hSm1 : ∀ j ≤ k, Measurable[⨆ i ∈ T1, m i] (S j) := fun j hj =>
      Finset.measurable_sum _ fun i hi => hξm T1 i (by simp at hi; omega)
        (by simp only [T1, Set.mem_ofPred_eq]; simp at hi; omega)
    have hA1 : MeasurableSet[⨆ i ∈ T1, m i] (A k) :=
      (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (hSm1 k le_rfl))).inter
        (Finset.measurableSet_biInter _ fun j hj =>
          measurableSet_le (continuous_abs.measurable.comp
            (hSm1 j (by simp at hj; omega))) measurable_const)
    have hB2 : MeasurableSet[⨆ i ∈ T2, m i] (B k) :=
      measurableSet_le (continuous_abs.measurable.comp (Finset.measurable_sum _ fun i hi =>
        hξm T2 i (Finset.mem_Ico.1 hi).2 (by
          simp only [T2, Set.mem_ofPred_eq]; exact (Finset.mem_Ico.1 hi).1)))
        measurable_const
    exact (Indep_iff _ _ _).1 hI _ _ hA1 hB2
  -- `P(B k) ≥ 1/2`
  have hBhalf : ∀ k ≤ N, 1 / 2 ≤ P (B k) := by
    intro k hk
    have hc : (B k)ᶜ = {ω | K < |∑ j ∈ Finset.Ico k N, ξ j ω|} := by
      ext ω; simp [hBdef]
    have h1 := measure_add_measure_compl (μ := P) (hBm k)
    rw [measure_univ, hc] at h1
    have h2 := hhalf k hk
    have h3 : (1 : ℝ≥0∞) ≤ P (B k) + 1 / 2 :=
      calc (1 : ℝ≥0∞) = P (B k) + P {ω | K < |∑ j ∈ Finset.Ico k N, ξ j ω|} := h1.symm
        _ ≤ P (B k) + 1 / 2 := by gcongr
    have h5 : (1 : ℝ≥0∞) / 2 + 1 / 2 ≤ P (B k) + 1 / 2 :=
      calc (1 : ℝ≥0∞) / 2 + 1 / 2 = 1 := ENNReal.add_halves 1
        _ ≤ P (B k) + 1 / 2 := h3
    exact (ENNReal.add_le_add_iff_right (by norm_num : (1 : ℝ≥0∞) / 2 ≠ ∞)).1 h5
  -- the first-passage cover
  have hcover : {ω | ∃ k ≤ N, 2 * K < |S k ω|} ⊆ ⋃ k ∈ Finset.range (N + 1), A k := by
    intro ω hω
    have hex : ∃ k, k ≤ N ∧ 2 * K < |S k ω| := hω
    set k0 := Nat.find hex
    have hk0 := Nat.find_spec hex
    refine Set.mem_biUnion (Finset.mem_range.2 (by omega)) ⟨hk0.2, ?_⟩
    refine Set.mem_iInter₂.2 fun j hj => ?_
    have hjk : j < k0 := Finset.mem_range.1 hj
    have := Nat.find_min hex hjk
    simp only [Set.mem_ofPred_eq]
    push Not at this
    exact this (by omega)
  have hpd : Set.PairwiseDisjoint (↑(Finset.range (N + 1))) fun k => A k ∩ B k := by
    intro k _ k' _ hkk'
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    rcases lt_or_gt_of_ne hkk' with hlt | hlt
    · have := Set.mem_iInter₂.1 h2.1.2 k (Finset.mem_range.2 hlt)
      simp only [Set.mem_ofPred_eq] at this
      exact absurd h1.1.1 (not_lt.2 this)
    · have := Set.mem_iInter₂.1 h1.1.2 k' (Finset.mem_range.2 hlt)
      simp only [Set.mem_ofPred_eq] at this
      exact absurd h2.1.1 (not_lt.2 this)
  have hsub : (⋃ k ∈ Finset.range (N + 1), A k ∩ B k) ⊆ {ω | K < |S N ω|} := by
    intro ω hω
    obtain ⟨k, hk, hA', hB'⟩ := Set.mem_iUnion₂.1 hω
    have hkN : k ≤ N := by simp at hk; omega
    have e : S N ω = S k ω + ∑ j ∈ Finset.Ico k N, ξ j ω := by
      simp only [hS]
      rw [Finset.sum_range_add_sum_Ico _ hkN]
    have h1 : 2 * K < |S k ω| := hA'.1
    have h2 : |∑ j ∈ Finset.Ico k N, ξ j ω| ≤ K := hB'
    have h3 : |S k ω| ≤ |S N ω| + |∑ j ∈ Finset.Ico k N, ξ j ω| :=
      calc |S k ω| = |S N ω - ∑ j ∈ Finset.Ico k N, ξ j ω| := by rw [e, add_sub_cancel_right]
        _ ≤ _ := abs_sub _ _
    simp only [Set.mem_ofPred_eq]
    linarith
  calc P {ω | ∃ k ≤ N, 2 * K < |∑ j ∈ Finset.range k, ξ j ω|}
      ≤ P (⋃ k ∈ Finset.range (N + 1), A k) := measure_mono hcover
    _ ≤ ∑ k ∈ Finset.range (N + 1), P (A k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range (N + 1), 2 * P (A k ∩ B k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkN : k ≤ N := by simp at hk; omega
        rw [hindAB k hkN]
        calc P (A k) = 2 * (P (A k) * (1 / 2)) := by
              rw [mul_comm, mul_assoc, one_div,
                ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
          _ ≤ 2 * (P (A k) * P (B k)) := by gcongr; exact hBhalf k hkN
    _ = 2 * P (⋃ k ∈ Finset.range (N + 1), A k ∩ B k) := by
        rw [← Finset.mul_sum, measure_biUnion_finset hpd fun k _ => (hAm k).inter (hBm k)]
    _ ≤ 2 * P {ω | K < |∑ j ∈ Finset.range N, ξ j ω|} := by gcongr

/-! ## Dyadic grids and continuous paths -/

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the `L`-th dyadic grid of `[s, T]`,
`t_k = s + (T − s)k/2^L`. -/
noncomputable def swpoGrid (s T : ℝ) (L k : ℕ) : ℝ := s + (T - s) * k / 2 ^ L

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the grid starts at `s` and ends at `T`. -/
theorem swpoGrid_zero_last (s T : ℝ) (L : ℕ) :
    swpoGrid s T L 0 = s ∧ swpoGrid s T L (2 ^ L) = T := by
  refine ⟨by simp [swpoGrid], ?_⟩
  simp only [swpoGrid]
  push_cast
  field_simp
  ring

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the grids are nested, `t^L_k = t^{L+1}_{2k}`. -/
theorem swpoGrid_succ (s T : ℝ) (L k : ℕ) : swpoGrid s T L k = swpoGrid s T (L + 1) (2 * k) := by
  simp only [swpoGrid]
  push_cast
  rw [pow_succ]
  field_simp

/-- Cochrane (2023), §20.2.2, p. 474 (tool): the grid is strictly increasing for `s < T`. -/
theorem swpoGrid_lt {s T : ℝ} (hsT : s < T) (L : ℕ) {j k : ℕ} (hjk : j < k) :
    swpoGrid s T L j < swpoGrid s T L k := by
  simp only [swpoGrid]
  have : (j : ℝ) < k := by exact_mod_cast hjk
  have h2 : (0 : ℝ) < 2 ^ L := by positivity
  have h3 : (T - s) * j < (T - s) * k := mul_lt_mul_of_pos_left this (by linarith)
  have := div_lt_div_of_pos_right h3 h2
  linarith

/-- Cochrane (2023), §20.2.2, p. 474 (tool): grid points with `k ≤ 2^L` lie in `[s, T]`. -/
theorem swpoGrid_mem {s T : ℝ} (hsT : s < T) (L : ℕ) {k : ℕ} (hk : k ≤ 2 ^ L) :
    swpoGrid s T L k ∈ Set.Icc s T := by
  obtain ⟨h0, hT⟩ := swpoGrid_zero_last s T L
  constructor
  · rcases (Nat.zero_le k).eq_or_lt with h | h
    · rw [← h, h0]
    · have := (swpoGrid_lt hsT L h).le
      rwa [h0] at this
  · rcases hk.eq_or_lt with h | h
    · rw [h, hT]
    · have := (swpoGrid_lt hsT L h).le
      rwa [hT] at this

/-- Cochrane (2023), §20.2.2, p. 474 (tool): Ottaviani's inequality on the `L`-th dyadic grid of
`[s, T]`, for a process whose grid increments are a.s. equal to measurable independent `ξ_j`. -/
theorem swpo_grid [IsProbabilityMeasure P] {M : ℝ → Ω → ℝ} (s T : ℝ) (L : ℕ)
    {ξ : ℕ → Ω → ℝ} (hξm : ∀ j, Measurable (ξ j)) (hind : iIndepFun (fun j : Fin (2 ^ L) => ξ j) P)
    (hae : ∀ j : ℕ, (fun ω => M (swpoGrid s T L (j + 1)) ω - M (swpoGrid s T L j) ω) =ᵐ[P] ξ j)
    {K : ℝ} (hhalf : ∀ k ≤ 2 ^ L, P {ω | K < |M T ω - M (swpoGrid s T L k) ω|} ≤ 1 / 2) :
    P {ω | ∃ k ≤ 2 ^ L, 2 * K < |M (swpoGrid s T L k) ω - M s ω|} ≤
      2 * P {ω | K < |M T ω - M s ω|} := by
  obtain ⟨h0, hT⟩ := swpoGrid_zero_last s T L
  have hall : ∀ᵐ ω ∂P, ∀ j : ℕ,
      M (swpoGrid s T L (j + 1)) ω - M (swpoGrid s T L j) ω = ξ j ω := ae_all_iff.2 hae
  have hsum : ∀ᵐ ω ∂P, ∀ k, ∑ j ∈ Finset.range k, ξ j ω = M (swpoGrid s T L k) ω - M s ω := by
    filter_upwards [hall] with ω hω k
    simp only [← hω]
    rw [Finset.sum_range_sub (f := fun j => M (swpoGrid s T L j) ω), h0]
  have hIco : ∀ᵐ ω ∂P, ∀ k ≤ 2 ^ L, ∑ j ∈ Finset.Ico k (2 ^ L), ξ j ω =
      M T ω - M (swpoGrid s T L k) ω := by
    filter_upwards [hsum] with ω hω k hk
    rw [Finset.sum_Ico_eq_sub _ hk, hω, hω, hT]
    ring
  have h := swpo_discrete (P := P) hξm (N := 2 ^ L) hind (K := K) fun k hk => by
    have e : {ω | K < |∑ j ∈ Finset.Ico k (2 ^ L), ξ j ω|} =ᵐ[P]
        {ω | K < |M T ω - M (swpoGrid s T L k) ω|} := by
      filter_upwards [hIco] with ω hω
      simp only [hω k hk]
    rw [measure_congr e]; exact hhalf k hk
  have e1 : {ω | ∃ k ≤ 2 ^ L, 2 * K < |∑ j ∈ Finset.range k, ξ j ω|} =ᵐ[P]
      {ω | ∃ k ≤ 2 ^ L, 2 * K < |M (swpoGrid s T L k) ω - M s ω|} := by
    filter_upwards [hsum] with ω hω
    simp only [hω]
  have e2 : {ω | K < |∑ j ∈ Finset.range (2 ^ L), ξ j ω|} =ᵐ[P]
      {ω | K < |M T ω - M s ω|} := by
    filter_upwards [hsum] with ω hω
    simp only [hω, hT]
  rwa [measure_congr e1, measure_congr e2] at h

/-- **Cochrane (2023), §20.2.2, p. 474 (tool): Ottaviani's inequality for a process with
continuous paths.** If `M` has continuous paths, `s < T`, the increments over every dyadic grid
of `[s, T]` are a.s. equal to measurable independent random variables, and
`P(|M_T − M_u| > K) ≤ 1/2` for `u ∈ [s, T]`, then
`P(∃ u ∈ [s, T], |M_u − M_s| > 2K) ≤ 2P(|M_T − M_s| > K)`. -/
theorem swpo_cont [IsProbabilityMeasure P] {M : ℝ → Ω → ℝ}
    (hMc : ∀ ω, Continuous fun t => M t ω) {s T : ℝ} (hsT : s < T)
    (hind : ∀ L : ℕ, ∃ ξ : ℕ → Ω → ℝ, (∀ j, Measurable (ξ j)) ∧
      iIndepFun (fun j : Fin (2 ^ L) => ξ j) P ∧
      ∀ j : ℕ, (fun ω => M (swpoGrid s T L (j + 1)) ω - M (swpoGrid s T L j) ω) =ᵐ[P] ξ j)
    {K : ℝ}
    (hhalf : ∀ u ∈ Set.Icc s T, P {ω | K < |M T ω - M u ω|} ≤ 1 / 2) :
    P {ω | ∃ u ∈ Set.Icc s T, 2 * K < |M u ω - M s ω|} ≤
      2 * P {ω | K < |M T ω - M s ω|} := by
  set E : ℕ → Set Ω := fun L =>
    {ω | ∃ k ≤ 2 ^ L, 2 * K < |M (swpoGrid s T L k) ω - M s ω|} with hE
  have hmono : Monotone E := by
    refine monotone_nat_of_le_succ fun L ω hω => ?_
    obtain ⟨k, hk, hkK⟩ := hω
    refine ⟨2 * k, by rw [pow_succ]; omega, ?_⟩
    rwa [← swpoGrid_succ]
  have hcover : {ω | ∃ u ∈ Set.Icc s T, 2 * K < |M u ω - M s ω|} ⊆ ⋃ L, E L := by
    intro ω hω
    obtain ⟨u, hu, huK⟩ := hω
    have hcf : Continuous fun t => |M t ω - M s ω| := by
      have := hMc ω; fun_prop
    have hopen : IsOpen {t | 2 * K < |M t ω - M s ω|} := isOpen_lt continuous_const hcf
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen u huK
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt ((T - s) / ε) (one_lt_two (α := ℝ))
    have hTs : 0 < T - s := by linarith
    have h2L : (0 : ℝ) < 2 ^ L := by positivity
    set x : ℝ := (u - s) * 2 ^ L / (T - s) with hx
    have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith [hu.1]) h2L.le) hTs.le
    have hx1 : x ≤ 2 ^ L := by
      rw [hx, div_le_iff₀ hTs]
      nlinarith [hu.2]
    set k := ⌊x⌋₊ with hk
    have hk1 : k ≤ 2 ^ L := by
      have := Nat.floor_le_floor hx1
      rwa [show ((2 : ℝ) ^ L) = ((2 ^ L : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast] at this
    refine Set.mem_iUnion.2 ⟨L, k, hk1, ?_⟩
    have hdist : dist (swpoGrid s T L k) u < ε := by
      have hfl := Nat.floor_le hx0
      have hlt := Nat.lt_floor_add_one x
      rw [← hk] at hfl hlt
      have e1 : swpoGrid s T L k = s + (T - s) * k / 2 ^ L := rfl
      have e2 : u = s + (T - s) * x / 2 ^ L := by
        rw [hx]; field_simp; ring
      rw [Real.dist_eq, e1, e2]
      have e3 : s + (T - s) * k / 2 ^ L - (s + (T - s) * x / 2 ^ L) =
          -((T - s) * (x - k) / 2 ^ L) := by ring
      rw [e3, abs_neg, abs_of_nonneg (by
        have : 0 ≤ x - k := by linarith
        positivity)]
      have h4 : (T - s) * (x - k) / 2 ^ L ≤ (T - s) / 2 ^ L := by
        rw [div_le_div_iff_of_pos_right h2L]
        have : x - k ≤ 1 := by linarith
        nlinarith
      have h5 : (T - s) / 2 ^ L < ε := by
        rw [div_lt_iff₀ h2L]
        rw [div_lt_iff₀ hε] at hL
        linarith
      linarith
    exact hball hdist
  calc P {ω | ∃ u ∈ Set.Icc s T, 2 * K < |M u ω - M s ω|}
      ≤ P (⋃ L, E L) := measure_mono hcover
    _ = ⨆ L, P (E L) := hmono.measure_iUnion
    _ ≤ 2 * P {ω | K < |M T ω - M s ω|} := iSup_le fun L => by
        obtain ⟨ξ, hξm, hξi, hξe⟩ := hind L
        exact swpo_grid s T L hξm hξi hξe fun k hk => hhalf _ (swpoGrid_mem hsT L hk)

/-! ## Wiener integrals -/

/-- Cochrane (2023), §20.2.2, p. 474 (tool): Chebyshev's inequality in the form
`E[X²] ≤ K²/2 ⇒ P(|X| > K) ≤ 1/2`. -/
theorem swpo_cheb [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) {K : ℝ}
    (hK : 0 < K) (h2 : ∫ ω, X ω ^ 2 ∂P ≤ K ^ 2 / 2) : P {ω | K < |X ω|} ≤ 1 / 2 := by
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (ae_of_all _ fun ω => sq_nonneg (X ω)) hX.integrable_sq (K ^ 2)
  have hsub : {ω | K < |X ω|} ⊆ {ω | K ^ 2 ≤ X ω ^ 2} := fun ω hω => by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← sq_abs (X ω)]
    exact pow_le_pow_left₀ hK.le hω.le 2
  have hK2 : 0 < K ^ 2 := by positivity
  have hreal : P.real {ω | K ^ 2 ≤ X ω ^ 2} ≤ 1 / 2 :=
    le_of_mul_le_mul_left (by linarith : K ^ 2 * P.real {ω | K ^ 2 ≤ X ω ^ 2} ≤
      K ^ 2 * (1 / 2)) hK2
  calc P {ω | K < |X ω|} ≤ P {ω | K ^ 2 ≤ X ω ^ 2} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | K ^ 2 ≤ X ω ^ 2}) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hreal
    _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos two_pos]; simp

/-- Cochrane (2023), §20.2.2, p. 474 (tool): increments of a version of `∫_0^t h dW` are the
integrals over the interval, `M_b − M_a = ∫_a^b h dW` a.s. for `0 ≤ a ≤ b`. -/
theorem swpo_incr (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {h : ℝ → ℝ} {M : ℝ → Ω → ℝ}
    (hM : ∀ t, 0 ≤ t → M t =ᵐ[P] mrepInt P 𝓕 W (fun u _ => h u) 0 t)
    (hL : ∀ t, MemLp h 2 (volume.restrict (Set.Ioc 0 t))) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (fun ω => M b ω - M a ω) =ᵐ[P] mrepInt P 𝓕 W (fun u _ => h u) a b := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hH := swloc_mrepIntegrand_det (P := P) 𝓕 (hL b)
  filter_upwards [hM a ha, hM b (ha.trans hab), mrepInt_add_mrepInt hB hW h𝓕 le_rfl ha hab hH]
    with ω h1 h2 h3
  rw [h1, h2, h3]
  ring

/-- Cochrane (2023), §20.2.2, p. 474 (tool): `L²` on `(0, t]` gives `L²` on `(a, b] ⊆ (0, t]`. -/
theorem swpo_memLp_sub {h : ℝ → ℝ} (hL : ∀ t, MemLp h 2 (volume.restrict (Set.Ioc 0 t)))
    {a b : ℝ} (ha : 0 ≤ a) : MemLp h 2 (volume.restrict (Set.Ioc a b)) :=
  (hL b).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_left ha) le_rfl)

/-- **Cochrane (2023), §20.2.2, p. 474 (tool): Ottaviani's inequality for Wiener integrals.**
Let `W` be pre-Brownian with measurable values, `𝓕` admissible, `h` measurable deterministic in
`L²((0, t])` for every `t`, and `M` with continuous paths and `M_t = ∫_0^t h dW` a.s. for
`t ≥ 0`. For `0 ≤ s < T` and `K > 0` with `∫_{(s,T]} h² ≤ K²/2`,
`P(∃ u ∈ [s, T], |M_u − M_s| > 2K) ≤ 2P(|M_T − M_s| > K)`. -/
theorem swpo_wiener (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {h : ℝ → ℝ} {M : ℝ → Ω → ℝ}
    (hM : ∀ t, 0 ≤ t → M t =ᵐ[P] mrepInt P 𝓕 W (fun u _ => h u) 0 t)
    (hMc : ∀ ω, Continuous fun t => M t ω)
    (hL : ∀ t, MemLp h 2 (volume.restrict (Set.Ioc 0 t))) {s T : ℝ} (hs : 0 ≤ s) (hsT : s < T)
    {K : ℝ} (hK : 0 < K) (hq : ∫ u in Set.Ioc s T, h u ^ 2 ≤ K ^ 2 / 2) :
    P {ω | ∃ u ∈ Set.Icc s T, 2 * K < |M u ω - M s ω|} ≤
      2 * P {ω | K < |M T ω - M s ω|} := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  refine swpo_cont hMc hsT (fun L => ?_) fun u hu => ?_
  · have hg0 : ∀ j : ℕ, 0 ≤ swpoGrid s T L j := fun j => by
      rcases (Nat.zero_le j).eq_or_lt with h | h
      · rw [← h, (swpoGrid_zero_last s T L).1]; exact hs
      · have := (swpoGrid_lt hsT L h).le
        rw [(swpoGrid_zero_last s T L).1] at this
        linarith
    have hgle : ∀ j : ℕ, swpoGrid s T L j ≤ swpoGrid s T L (j + 1) := fun j =>
      (swpoGrid_lt hsT L (Nat.lt_add_one _)).le
    have hI := swpg_iIndepFun (P := P) hB hW h𝓕 (ι := Fin (2 ^ L)) (h := h)
      (s := fun j => swpoGrid s T L j) (t := fun j => swpoGrid s T L ((j : ℕ) + 1))
      (fun j => hg0 j) (fun j => swpoGrid_lt hsT L (Nat.lt_succ_self _))
      (fun i j hij => by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h1
        · left
          rcases (Nat.lt_iff_add_one_le.1 h1).eq_or_lt with h2 | h2
          · rw [h2]
          · exact (swpoGrid_lt hsT L h2).le
        · right
          rcases (Nat.lt_iff_add_one_le.1 h1).eq_or_lt with h2 | h2
          · rw [h2]
          · exact (swpoGrid_lt hsT L h2).le)
      (fun j => swpo_memLp_sub hL (hg0 j))
    refine ⟨fun j => mrepInt P 𝓕 W (fun u _ => h u) (swpoGrid s T L j)
      (swpoGrid s T L (j + 1)), fun j => ?_, hI, fun j => swpo_incr hB hW h𝓕 hM hL (hg0 j)
        (hgle j)⟩
    exact ((stronglyMeasurable_mrepInt hB hW h𝓕 (hg0 j)
      (swloc_mrepIntegrand_det (P := P) 𝓕 (swpo_memLp_sub hL (hg0 j)))).mono
        (𝓕.le _)).measurable
  · have hu0 : 0 ≤ u := hs.trans hu.1
    have hincr := swpo_incr hB hW h𝓕 hM hL hu0 hu.2
    have hLu := swpo_memLp_sub hL (b := T) hu0
    have hH := swloc_mrepIntegrand_det (P := P) 𝓕 hLu
    have hmem : MemLp (fun ω => M T ω - M u ω) 2 P :=
      (memLp_mrepInt hB hW h𝓕 hu0 hH).ae_eq hincr.symm
    refine swpo_cheb hmem hK ?_
    have hsq : (fun ω => (M T ω - M u ω) ^ 2) =ᵐ[P]
        fun ω => mrepInt P 𝓕 W (fun u _ => h u) u T ω ^ 2 :=
      hincr.mono fun ω hω => by
        change (M T ω - M u ω) ^ 2 = mrepInt P 𝓕 W (fun u _ => h u) u T ω ^ 2
        rw [show M T ω - M u ω = mrepInt P 𝓕 W (fun u _ => h u) u T ω from hω]
    rw [integral_congr_ae hsq,
      mrep_isometry hB hW h𝓕 hu0 hH, swloc_integral_sq]
    refine le_trans ?_ hq
    refine setIntegral_mono_set ((swpo_memLp_sub hL hs).integrable_sq)
      (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall ?_)
    exact Set.Ioc_subset_Ioc_left hu.1

end Cochrane.ZeroBound.TidyR11StochWerningPathsOttaviani
