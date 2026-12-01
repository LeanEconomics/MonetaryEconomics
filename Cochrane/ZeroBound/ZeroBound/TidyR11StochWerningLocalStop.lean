/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Floor

/-!
# Stopping a continuous martingale when it first moves by `n`

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, pp. 474–476
("multiple forward-stable equilibrium inflation paths, indexed by the free constant `C`",
p. 475). Under uncertainty the equilibria of the trap experiment are
`π_t = wPi(0)_t + e^{−λ^b t}M_t` with `M` a continuous martingale whose `e^{−λ^b t}M_t` is
bounded in `L¹` (TidyR8StochWerningMartingale). To write such an `M` as a stochastic integral
when `M_t` is only integrable, `M` is localised: it is stopped when it first moves by `n` from
`M_0`, which makes it bounded. This module proves the optional stopping theorem needed for that,
in continuous time, for every path continuous martingales and these hitting times.

## Main results

* `swlHit M n ω`: the first time `t ∈ [0, n]` with `|M_t − M_0| ≥ n`, and `n` if there is none
  (a hitting time capped at `n`); `swlStop M n t = M_{t ∧ τ_n}`.
* `swlstop_hit_mem`, `swlstop_lt_of_lt_hit`, `swlstop_bdd` (`|M_{t ∧ τ_n} − M_0| ≤ n` for
  `t ≥ 0`), `swlstop_hit_mono`, `swlstop_eventually_eq` (`τ_n → ∞` along every path, so
  `M_{t ∧ τ_n} = M_t` for all large `n`).
* `swlstop_measurableSet_lt_hit` (`{r < τ_n} ∈ 𝓖_r`: a stopping time),
  `swlstop_stronglyMeasurable` (the stopped process is adapted), `swlstop_continuous`.
* `swlstop_grid_setIntegral`: optional sampling at a random grid time, by hand.
* **`swlstop_martingale`** (optional stopping): `E[M_{t ∧ τ_n} | 𝓖_s] = M_{s ∧ τ_n}` for
  `0 ≤ s ≤ t`. The stopping time is approximated from above on dyadic grids of `[s, t]`; the
  values at the grid times are uniformly integrable (they are bounded by conditional
  expectations of `|M_t|` on the sets where they are large) and Vitali's theorem
  (`MeasureTheory.tendsto_Lp_finite_of_tendsto_ae`) passes to the limit.
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningLocalStop

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ## The hitting time and the stopped process -/

/-- Cochrane (2023), §20.2.2, p. 475 (tool): the set of candidate stopping dates of `M` at level
`n`: the `t ∈ [0, n]` with `|M_t − M_0| ≥ n`, together with `n`. -/
def swlHitSet (M : ℝ → Ω → ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  {t | t ∈ Set.Icc (0 : ℝ) n ∧ (n : ℝ) ≤ |M t ω - M 0 ω|} ∪ {(n : ℝ)}

/-- Cochrane (2023), §20.2.2, p. 475 (tool): **the localising time** `τ_n`: the first
`t ∈ [0, n]` at which `M` has moved by `n` from `M_0`, and `n` if it does not. -/
noncomputable def swlHit (M : ℝ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sInf (swlHitSet M n ω)

/-- Cochrane (2023), §20.2.2, p. 475 (tool): **the stopped process** `M_{t ∧ τ_n}`. -/
noncomputable def swlStop (M : ℝ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  M (min t (swlHit M n ω)) ω

variable {M : ℝ → Ω → ℝ} {n : ℕ}

/-- Cochrane (2023), §20.2.2, p. 475 (tool): the candidate set is closed for a continuous
path. -/
theorem swlstop_isClosed {ω : Ω} (hc : Continuous fun t => M t ω) :
    IsClosed (swlHitSet M n ω) := by
  refine IsClosed.union ?_ isClosed_singleton
  exact isClosed_Icc.inter (isClosed_le continuous_const
    ((hc.sub continuous_const).abs))

/-- Cochrane (2023), §20.2.2, p. 475 (tool): the candidate set is bounded below by `0`. -/
theorem swlstop_bddBelow (ω : Ω) : BddBelow (swlHitSet M n ω) := by
  refine ⟨0, fun x hx => ?_⟩
  rcases hx with hx | hx
  · exact hx.1.1
  · rw [Set.mem_singleton_iff.1 hx]
    exact Nat.cast_nonneg n

/-- Cochrane (2023), §20.2.2, p. 475 (tool): `n` is a candidate. -/
theorem swlstop_n_mem (ω : Ω) : (n : ℝ) ∈ swlHitSet M n ω :=
  Or.inr rfl

/-- Cochrane (2023), §20.2.2, p. 475 (tool): for a continuous path `τ_n` is itself a candidate
(the infimum is attained). -/
theorem swlstop_hit_mem {ω : Ω} (hc : Continuous fun t => M t ω) :
    swlHit M n ω ∈ swlHitSet M n ω :=
  (swlstop_isClosed hc).csInf_mem ⟨_, swlstop_n_mem ω⟩ (swlstop_bddBelow ω)

/-- Cochrane (2023), §20.2.2, p. 475 (tool): `0 ≤ τ_n`. -/
theorem swlstop_hit_nonneg (ω : Ω) : 0 ≤ swlHit M n ω :=
  le_csInf ⟨_, swlstop_n_mem ω⟩ fun _ hx => by
    rcases hx with hx | hx
    · exact hx.1.1
    · rw [Set.mem_singleton_iff.1 hx]
      exact Nat.cast_nonneg n

/-- Cochrane (2023), §20.2.2, p. 475 (tool): `τ_n ≤ n`. -/
theorem swlstop_hit_le (ω : Ω) : swlHit M n ω ≤ n :=
  csInf_le (swlstop_bddBelow ω) (swlstop_n_mem ω)

/-- Cochrane (2023), §20.2.2, p. 475 (tool): before `τ_n` the path has moved by less than
`n`. -/
theorem swlstop_lt_of_lt_hit {ω : Ω} {u : ℝ} (hu0 : 0 ≤ u) (hu : u < swlHit M n ω) :
    |M u ω - M 0 ω| < n := by
  by_contra h
  push Not at h
  have hmem : u ∈ swlHitSet M n ω :=
    Or.inl ⟨⟨hu0, hu.le.trans (swlstop_hit_le ω)⟩, h⟩
  exact absurd (csInf_le (swlstop_bddBelow ω) hmem) (not_le.2 hu)

/-- Cochrane (2023), §20.2.2, p. 475 (tool): **the stopped process stays within `n` of
`M_0`** on `[0, ∞)`, for a continuous path. -/
theorem swlstop_bdd {ω : Ω} (hc : Continuous fun t => M t ω) {t : ℝ} (ht : 0 ≤ t) :
    |swlStop M n t ω - M 0 ω| ≤ n := by
  unfold swlStop
  set τ := swlHit M n ω with hτ
  have hτ0 : 0 ≤ τ := swlstop_hit_nonneg ω
  rcases (min_le_right t τ).lt_or_eq with hlt | heq
  · exact (swlstop_lt_of_lt_hit (le_min ht hτ0) hlt).le
  · rw [heq]
    rcases hτ0.lt_or_eq with hpos | hzero
    · have hcl : IsClosed {u : ℝ | |M u ω - M 0 ω| ≤ n} :=
        isClosed_le ((hc.sub continuous_const).abs) continuous_const
      have hsub : Set.Ico 0 τ ⊆ {u : ℝ | |M u ω - M 0 ω| ≤ n} := fun u hu =>
        (swlstop_lt_of_lt_hit hu.1 hu.2).le
      have hmem : τ ∈ closure (Set.Ico 0 τ) := by
        rw [closure_Ico hpos.ne]
        exact ⟨hτ0, le_rfl⟩
      exact hcl.closure_subset_iff.2 hsub hmem
    · rw [← hzero]
      simp

/-- Cochrane (2023), §20.2.2, p. 475 (tool): every path of the stopped process is
continuous. -/
theorem swlstop_continuous {ω : Ω} (hc : Continuous fun t => M t ω) :
    Continuous fun t => swlStop M n t ω :=
  hc.comp (continuous_id.min continuous_const)

/-- Cochrane (2023), §20.2.2, p. 475 (tool): before `n`, `r < τ_n` exactly when the path has
moved by less than `n` on `[0, r]`. -/
theorem swlstop_lt_hit_iff {ω : Ω} (hc : Continuous fun t => M t ω) {r : ℝ} (hrn : r < n) :
    r < swlHit M n ω ↔ ∀ u ∈ Set.Icc 0 r, |M u ω - M 0 ω| < n := by
  constructor
  · intro h u hu
    exact swlstop_lt_of_lt_hit hu.1 (hu.2.trans_lt h)
  · intro h
    by_contra hle
    push Not at hle
    rcases swlstop_hit_mem (n := n) hc with hm | hm
    · exact absurd hm.2 (not_le.2 (h _ ⟨swlstop_hit_nonneg ω, hle⟩))
    · rw [Set.mem_singleton_iff.1 hm] at hle
      linarith

/-- Cochrane (2023), §20.2.2, p. 475 (tool): the localising times increase with `n`. -/
theorem swlstop_hit_mono {ω : Ω} (hc : Continuous fun t => M t ω) (n : ℕ) :
    swlHit M n ω ≤ swlHit M (n + 1) ω := by
  by_contra h
  push Not at h
  have hlt := swlstop_lt_of_lt_hit (n := n) (swlstop_hit_nonneg ω) h
  rcases swlstop_hit_mem (n := n + 1) hc with hm | hm
  · have := hm.2
    push_cast at this
    linarith
  · rw [Set.mem_singleton_iff.1 hm] at h
    have := swlstop_hit_le (M := M) (n := n) ω
    push_cast at h
    linarith

/-- Cochrane (2023), §20.2.2, p. 475 (tool): **`τ_n → ∞` along every continuous path**: for
every `t ≥ 0` and all large `n`, `t < τ_n`, so `M_{t ∧ τ_n} = M_t`. -/
theorem swlstop_eventually_lt {ω : Ω} (hc : Continuous fun t => M t ω) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in atTop, t < swlHit M n ω := by
  obtain ⟨u0, -, hu0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_isMaxOn
    (Set.nonempty_Icc.2 ht) ((hc.sub continuous_const).abs.continuousOn)
  obtain ⟨N, hN⟩ := exists_nat_gt (max t (|M u0 ω - M 0 ω|))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.2 hn
  refine (swlstop_lt_hit_iff hc ?_).2 fun u hu => ?_
  · exact lt_of_lt_of_le ((le_max_left _ _).trans_lt hN) hNn
  · exact lt_of_le_of_lt (hu0 hu) (lt_of_lt_of_le ((le_max_right _ _).trans_lt hN) hNn)

/-- Cochrane (2023), §20.2.2, p. 475 (tool): `M_{t ∧ τ_n} = M_t` for all large `n`, along
every continuous path. -/
theorem swlstop_eventually_eq {ω : Ω} (hc : Continuous fun t => M t ω) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, swlStop M n t ω = M t ω := by
  rcases le_or_gt 0 t with ht | ht
  · filter_upwards [swlstop_eventually_lt hc ht] with n hn
    simp only [swlStop, min_eq_left hn.le]
  · exact Eventually.of_forall fun n => by
      simp only [swlStop, min_eq_left (ht.le.trans (swlstop_hit_nonneg ω))]

/-! ## Measurability: a stopping time and an adapted stopped process -/

/-- Cochrane (2023), §20.2.2, p. 475 (tool): for a continuous `f`, `|f| < c` on `[0, r]`
exactly when, for some `m`, `|f| ≤ c − 1/(m + 1)` at the rationals of `[0, r]` and at `r`. -/
theorem swlstop_forall_lt_iff {f : ℝ → ℝ} (hf : Continuous f) {r c : ℝ} (hr : 0 ≤ r) :
    (∀ u ∈ Set.Icc 0 r, |f u| < c) ↔ ∃ m : ℕ, (∀ q : ℚ, (q : ℝ) ∈ Set.Icc 0 r →
      |f q| ≤ c - 1 / ((m : ℝ) + 1)) ∧ |f r| ≤ c - 1 / ((m : ℝ) + 1) := by
  constructor
  · intro h
    obtain ⟨u0, hu0, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r)).exists_isMaxOn
      (Set.nonempty_Icc.2 hr) hf.abs.continuousOn
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (h u0 hu0))
    refine ⟨m, fun q hq => ?_, ?_⟩
    · have := hmax hq
      simp only [Set.mem_ofPred_eq] at this
      linarith
    · have := hmax (Set.right_mem_Icc.2 hr)
      simp only [Set.mem_ofPred_eq] at this
      linarith
  · rintro ⟨m, hq, hr'⟩ u hu
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hle : |f u| ≤ c - 1 / ((m : ℝ) + 1) := by
      rcases hu.2.lt_or_eq with hlt | heq
      · have hcl : IsClosed {x : ℝ | |f x| ≤ c - 1 / ((m : ℝ) + 1)} :=
          isClosed_le hf.abs continuous_const
        have hsub : {x : ℝ | x ∈ Set.Icc 0 r ∧ ∃ q : ℚ, (q : ℝ) = x} ⊆
            {x : ℝ | |f x| ≤ c - 1 / ((m : ℝ) + 1)} := fun x hx => by
          obtain ⟨hx1, q, rfl⟩ := hx
          exact hq q hx1
        refine hcl.closure_subset_iff.2 hsub ?_
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right u hε) hlt)
        refine ⟨q, ⟨⟨hu.1.trans hq1.le, (hq2.trans_le (min_le_right _ _)).le⟩, q, rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hq1)]
        linarith [hq2.trans_le (min_le_left _ _)]
      · rw [heq]
        exact hr'
    linarith

variable {𝓖 : Filtration ℝ mΩ}

/-- Cochrane (2023), §20.2.2, p. 475 (tool): **`τ_n` is a stopping time**: `{r < τ_n} ∈ 𝓖_r`
for every `r`, when `M` is adapted with every path continuous. -/
theorem swlstop_measurableSet_lt_hit (hc : ∀ ω, Continuous fun t => M t ω)
    (hMm : ∀ t, StronglyMeasurable[𝓖 t] (M t)) (r : ℝ) :
    MeasurableSet[𝓖 r] {ω | r < swlHit M n ω} := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · have : {ω | r < swlHit M n ω} = Set.univ :=
      Set.eq_univ_of_forall fun ω => hr0.trans_le (swlstop_hit_nonneg ω)
    rw [this]
    exact MeasurableSet.univ
  rcases le_or_gt (n : ℝ) r with hrn | hrn
  · have : {ω | r < swlHit M n ω} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h => absurd ((swlstop_hit_le ω).trans hrn) (not_le.2 h)
    rw [this]
    exact @MeasurableSet.empty Ω (𝓖 r)
  have hset : {ω | r < swlHit M n ω} = ⋃ m : ℕ, ((⋂ q : ℚ, {ω | (q : ℝ) ∈ Set.Icc 0 r →
      |M q ω - M 0 ω| ≤ n - 1 / ((m : ℝ) + 1)}) ∩
        {ω | |M r ω - M 0 ω| ≤ n - 1 / ((m : ℝ) + 1)}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
    rw [swlstop_lt_hit_iff (hc ω) hrn,
      swlstop_forall_lt_iff (f := fun u => M u ω - M 0 ω) ((hc ω).sub continuous_const) hr0]
  have hm : ∀ u, u ≤ r → Measurable[𝓖 r] fun ω => |M u ω - M 0 ω| := fun u hu =>
    continuous_abs.measurable.comp (((hMm u).mono (𝓖.mono hu)).measurable.sub
      ((hMm 0).mono (𝓖.mono hr0)).measurable)
  rw [hset]
  refine MeasurableSet.iUnion fun m => MeasurableSet.inter (MeasurableSet.iInter fun q => ?_)
    (measurableSet_le (mδ := 𝓖 r) (hm r le_rfl) measurable_const)
  by_cases hq : (q : ℝ) ∈ Set.Icc 0 r
  · simp only [hq, true_implies]
    exact measurableSet_le (mδ := 𝓖 r) (hm q hq.2) measurable_const
  · simp only [hq, false_implies, Set.ofPred_true]
    exact MeasurableSet.univ

/-- Cochrane (2023), §20.2.2, p. 475 (tool): `{τ_n ≤ r} ∈ 𝓖_r`. -/
theorem swlstop_measurableSet_hit_le (hc : ∀ ω, Continuous fun t => M t ω)
    (hMm : ∀ t, StronglyMeasurable[𝓖 t] (M t)) (r : ℝ) :
    MeasurableSet[𝓖 r] {ω | swlHit M n ω ≤ r} := by
  have : {ω | swlHit M n ω ≤ r} = {ω | r < swlHit M n ω}ᶜ := by
    ext ω
    simp
  rw [this]
  exact (swlstop_measurableSet_lt_hit hc hMm r).compl

/-- Cochrane (2023), §20.2.2, p. 475 (tool): `{τ_n < r} ∈ 𝓖_r`. -/
theorem swlstop_measurableSet_hit_lt (hc : ∀ ω, Continuous fun t => M t ω)
    (hMm : ∀ t, StronglyMeasurable[𝓖 t] (M t)) (r : ℝ) :
    MeasurableSet[𝓖 r] {ω | swlHit M n ω < r} := by
  have : {ω | swlHit M n ω < r} = ⋃ m : ℕ, {ω | swlHit M n ω ≤ r - 1 / ((m : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      exact ⟨m, by linarith⟩
    · rintro ⟨m, hm⟩
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  rw [this]
  refine MeasurableSet.iUnion fun m => ?_
  have hle : r - 1 / ((m : ℝ) + 1) ≤ r := by
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  exact 𝓖.mono hle _ (swlstop_measurableSet_hit_le hc hMm _)

/-- Cochrane (2023), §20.2.2, p. 475 (tool): `τ_n` is measurable. -/
theorem swlstop_measurable_hit (hc : ∀ ω, Continuous fun t => M t ω)
    (hMm : ∀ t, StronglyMeasurable[𝓖 t] (M t)) : Measurable (swlHit M n) :=
  measurable_of_Ioi fun r => 𝓖.le r _ (swlstop_measurableSet_lt_hit hc hMm r)

/-- Cochrane (2023), §20.2.2, p. 475 (tool): **the stopped process is adapted**:
`M_{t ∧ τ_n}` is `𝓖_t`-strongly measurable. -/
theorem swlstop_stronglyMeasurable (hc : ∀ ω, Continuous fun t => M t ω)
    (hMm : ∀ t, StronglyMeasurable[𝓖 t] (M t)) (t : ℝ) :
    StronglyMeasurable[𝓖 t] (swlStop M n t) := by
  have hFu : ∀ u : ℝ, Measurable[𝓖 t] (fun ω => M (min u t) ω) := fun u =>
    ((hMm (min u t)).mono (𝓖.mono (min_le_right u t))).measurable
  have hF := measurable_uncurry_of_continuous_of_measurable (m := 𝓖 t)
    (u := fun u ω => M (min u t) ω) (fun ω => (hc ω).comp (continuous_id.min continuous_const))
    hFu
  have hτ : Measurable[𝓖 t] (fun ω => min t (swlHit M n ω)) := by
    refine measurable_of_Ioi fun a => ?_
    by_cases ha : a < t
    · have : (fun ω => min t (swlHit M n ω)) ⁻¹' Set.Ioi a = {ω | a < swlHit M n ω} := by
        ext ω
        simp [lt_min_iff, ha]
      rw [this]
      exact 𝓖.mono ha.le _ (swlstop_measurableSet_lt_hit hc hMm a)
    · have : (fun ω => min t (swlHit M n ω)) ⁻¹' Set.Ioi a = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Ioi, lt_min_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        exact fun h => absurd h ha
      rw [this]
      exact @MeasurableSet.empty Ω (𝓖 t)
  have hpair :=
    @Measurable.prodMk Ω (𝓖 t) ℝ Ω _ (𝓖 t) _ _ hτ (@measurable_id Ω (𝓖 t))
  have he : swlStop M n t = (Function.uncurry fun u ω => M (min u t) ω) ∘
      (fun ω => (min t (swlHit M n ω), ω)) := by
    funext ω
    simp [swlStop, Function.uncurry]
  rw [he]
  exact (hF.comp hpair).stronglyMeasurable

/-- Cochrane (2023), §20.2.2, p. 475 (tool): the stopped process is integrable at every
`t ≥ 0` (it is within `n` of the integrable `M_0`). -/
theorem swlstop_integrable [IsFiniteMeasure P] (hc : ∀ ω, Continuous fun t => M t ω)
    (hMm : ∀ t, StronglyMeasurable[𝓖 t] (M t)) (hM0 : Integrable (M 0) P) {t : ℝ}
    (ht : 0 ≤ t) : Integrable (swlStop M n t) P := by
  refine Integrable.mono' (hM0.abs.add (integrable_const (n : ℝ)))
    ((swlstop_stronglyMeasurable hc hMm t).mono (𝓖.le t)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  have h := swlstop_bdd (n := n) (hc ω) ht
  rw [Real.norm_eq_abs]
  have := abs_sub_abs_le_abs_sub (swlStop M n t ω) (M 0 ω)
  simp only [Pi.add_apply]
  linarith

/-! ## Optional stopping -/

/-- Cochrane (2023), §20.2.2, p. 475 (tool): the `L¹` norm of `f` on `E` as an integral. -/
theorem swlstop_eLpNorm_indicator {f : Ω → ℝ} (hf : Integrable f P) {E : Set Ω}
    (hE : MeasurableSet E) :
    eLpNorm (E.indicator f) 1 P = ENNReal.ofReal (∫ ω in E, |f ω| ∂P) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hE, eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm hf.integrableOn]
  · simp only [Real.norm_eq_abs]
  · exact hf.1.restrict

/-- Cochrane (2023), §20.2.2, p. 475 (tool): **optional sampling at a random grid time.** If
`M_{g_j} = E[Z | 𝓖_{g_j}]` for `j ≤ m`, `ι ≤ m` is a random index and `F ∩ {ι = j} ∈ 𝓖_{g_j}`
for each `j`, then `∫_F M_{g_ι} = ∫_F Z` and `∫_F |M_{g_ι}| ≤ ∫_F |Z|`. -/
theorem swlstop_grid_setIntegral [IsFiniteMeasure P] {m : ℕ} {g : ℕ → ℝ} {ι : Ω → ℕ}
    (hι : ∀ ω, ι ω ≤ m) {F : Set Ω}
    (hF : ∀ j ≤ m, MeasurableSet[𝓖 (g j)] (F ∩ {ω | ι ω = j})) {Z : Ω → ℝ}
    (hZ : Integrable Z P) (hY : ∀ j ≤ m, P[Z | 𝓖 (g j)] =ᵐ[P] M (g j))
    (hYi : ∀ j ≤ m, Integrable (M (g j)) P) :
    ∫ ω in F, M (g (ι ω)) ω ∂P = ∫ ω in F, Z ω ∂P ∧
      ∫ ω in F, |M (g (ι ω)) ω| ∂P ≤ ∫ ω in F, |Z ω| ∂P := by
  set S : ℕ → Set Ω := fun j => F ∩ {ω | ι ω = j} with hSdef
  have hmem : ∀ j ∈ Finset.range (m + 1), j ≤ m := fun j hj =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hSm : ∀ j ∈ Finset.range (m + 1), MeasurableSet (S j) := fun j hj =>
    𝓖.le _ _ (hF j (hmem j hj))
  have hdisj : Set.Pairwise (↑(Finset.range (m + 1)) : Set ℕ) (Function.onFun Disjoint S) :=
    fun i _ j _ hij => Set.disjoint_left.2 fun ω h1 h2 => hij (h1.2.symm.trans h2.2)
  have hU : F = ⋃ j ∈ Finset.range (m + 1), S j := by
    ext ω
    simp only [hSdef, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_prop]
    exact ⟨fun h => ⟨ι ω, Nat.lt_succ_of_le (hι ω), h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  have heq : ∀ j, Set.EqOn (fun ω => M (g (ι ω)) ω) (M (g j)) (S j) := fun j ω hω => by
    simp only
    rw [hω.2]
  have hiF : ∀ j ∈ Finset.range (m + 1), IntegrableOn (fun ω => M (g (ι ω)) ω) (S j) P :=
    fun j hj => (hYi j (hmem j hj)).integrableOn.congr_fun (heq j).symm (hSm j hj)
  have hiFa : ∀ j ∈ Finset.range (m + 1), IntegrableOn (fun ω => |M (g (ι ω)) ω|) (S j) P :=
    fun j hj => (hiF j hj).abs
  have hcell : ∀ j ∈ Finset.range (m + 1), ∫ ω in S j, M (g (ι ω)) ω ∂P = ∫ ω in S j, Z ω ∂P ∧
      ∫ ω in S j, |M (g (ι ω)) ω| ∂P ≤ ∫ ω in S j, |Z ω| ∂P := by
    intro j hj
    have hjm := hmem j hj
    have e1 : ∫ ω in S j, M (g (ι ω)) ω ∂P = ∫ ω in S j, P[Z | 𝓖 (g j)] ω ∂P := by
      rw [setIntegral_congr_fun (hSm j hj) (heq j)]
      exact integral_congr_ae (ae_restrict_of_ae (hY j hjm).symm)
    have e2 : ∫ ω in S j, |M (g (ι ω)) ω| ∂P = ∫ ω in S j, |P[Z | 𝓖 (g j)] ω| ∂P := by
      rw [setIntegral_congr_fun (hSm j hj) (fun ω hω => congrArg abs (heq j hω))]
      exact integral_congr_ae ((ae_restrict_of_ae (hY j hjm)).mono fun ω hω => by
        simp only [hω])
    refine ⟨e1.trans (setIntegral_condExp (𝓖.le _) hZ (hF j hjm)), ?_⟩
    rw [e2]
    exact setIntegral_abs_condExp_le (hF j hjm) Z
  have hiZ : ∀ j ∈ Finset.range (m + 1), IntegrableOn Z (S j) P := fun _ _ => hZ.integrableOn
  have hiZa : ∀ j ∈ Finset.range (m + 1), IntegrableOn (fun ω => |Z ω|) (S j) P :=
    fun _ _ => hZ.abs.integrableOn
  refine ⟨?_, ?_⟩
  · rw [hU, integral_biUnion_finset _ hSm hdisj hiF, integral_biUnion_finset _ hSm hdisj hiZ]
    exact Finset.sum_congr rfl fun j hj => (hcell j hj).1
  · rw [hU, integral_biUnion_finset _ hSm hdisj hiFa, integral_biUnion_finset _ hSm hdisj hiZa]
    exact Finset.sum_le_sum fun j hj => (hcell j hj).2

/-- Cochrane (2023), §20.2.2, p. 475 (tool): **sampling at the stopping time from above.** For
a continuous adapted martingale `M` on `[0, ∞)`, `0 ≤ s < t` and `F ∈ 𝓖_s`,
`∫_F M_ρ = ∫_F M_t` with `ρ = max(s, min(t, τ_n))`. The time `ρ` is approximated from above by
the dyadic grid points `g_k(ι_k) ∈ [ρ, ρ + (t − s)/2^k)`; the sampled values are uniformly
integrable and converge to `M_ρ` along every path. -/
theorem swlstop_setIntegral_rho [IsFiniteMeasure P] (hc : ∀ ω, Continuous fun t => M t ω)
    (hMm : ∀ t, StronglyMeasurable[𝓖 t] (M t)) (hMi : ∀ t, 0 ≤ t → Integrable (M t) P)
    (hmart : ∀ s t, 0 ≤ s → s ≤ t → P[M t | 𝓖 s] =ᵐ[P] M s) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) {F : Set Ω} (hF : MeasurableSet[𝓖 s] F) :
    ∫ ω in F, M (max s (min t (swlHit M n ω))) ω ∂P = ∫ ω in F, M t ω ∂P := by
  set ρ : Ω → ℝ := fun ω => max s (min t (swlHit M n ω)) with hρdef
  have hρs : ∀ ω, s ≤ ρ ω := fun ω => le_max_left _ _
  have hρt : ∀ ω, ρ ω ≤ t := fun ω => max_le hst.le (min_le_left _ _)
  have hτm := swlstop_measurable_hit (n := n) hc hMm
  have hρm : Measurable ρ := measurable_const.max (measurable_const.min hτm)
  set h : ℕ → ℝ := fun k => (t - s) / 2 ^ k with hhdef
  have hhpos : ∀ k, 0 < h k := fun k => div_pos (sub_pos.2 hst) (by positivity)
  set g : ℕ → ℕ → ℝ := fun k j => s + j * h k with hgdef
  set ι : ℕ → Ω → ℕ := fun k ω => ⌈(ρ ω - s) / h k⌉₊ with hιdef
  have hh2 : ∀ k, (2 : ℝ) ^ k * h k = t - s := fun k => by
    simp only [hhdef]
    field_simp
  have hιle : ∀ k ω, ι k ω ≤ 2 ^ k := fun k ω => by
    refine Nat.ceil_le.2 ((div_le_iff₀ (hhpos k)).2 ?_)
    push_cast
    rw [hh2 k]
    linarith [hρt ω]
  have hg_ge : ∀ k ω, ρ ω ≤ g k (ι k ω) := fun k ω => by
    have := Nat.le_ceil ((ρ ω - s) / h k)
    have e : ρ ω - s = (ρ ω - s) / h k * h k := by field_simp [(hhpos k).ne']
    simp only [hgdef, hιdef]
    nlinarith [hhpos k]
  have hg_lt : ∀ k ω, g k (ι k ω) < ρ ω + h k := fun k ω => by
    have hx : 0 ≤ (ρ ω - s) / h k := div_nonneg (by linarith [hρs ω]) (hhpos k).le
    have := Nat.ceil_lt_add_one hx
    have e : ρ ω - s = (ρ ω - s) / h k * h k := by field_simp [(hhpos k).ne']
    simp only [hgdef, hιdef]
    nlinarith [hhpos k]
  have hgs : ∀ k j, s ≤ g k j := fun k j => by
    simp only [hgdef]
    nlinarith [hhpos k, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hgt : ∀ k j, j ≤ 2 ^ k → g k j ≤ t := fun k j hj => by
    have hj' : (j : ℝ) ≤ 2 ^ k := by exact_mod_cast hj
    simp only [hgdef]
    nlinarith [hhpos k, hh2 k]
  have hιle_iff : ∀ k j ω, ι k ω ≤ j ↔ ρ ω ≤ g k j := fun k j ω => by
    simp only [hιdef, hgdef]
    rw [Nat.ceil_le, div_le_iff₀ (hhpos k)]
    constructor <;> intro h' <;> linarith
  have hρle : ∀ r, s ≤ r → MeasurableSet[𝓖 r] {ω | ρ ω ≤ r} := fun r hr => by
    by_cases htr : t ≤ r
    · have : {ω | ρ ω ≤ r} = Set.univ :=
        Set.eq_univ_of_forall fun ω => (hρt ω).trans htr
      rw [this]
      exact @MeasurableSet.univ Ω (𝓖 r)
    · have : {ω | ρ ω ≤ r} = {ω | swlHit M n ω ≤ r} := by
        ext ω
        simp only [hρdef, Set.mem_ofPred_eq, max_le_iff, min_le_iff]
        constructor
        · rintro ⟨-, h1 | h1⟩
          · exact absurd h1 htr
          · exact h1
        · intro h1
          exact ⟨hr, Or.inr h1⟩
      rw [this]
      exact swlstop_measurableSet_hit_le hc hMm r
  have hιeq : ∀ k j, MeasurableSet[𝓖 (g k j)] {ω | ι k ω = j} := fun k j => by
    rcases j with _ | j
    · have : {ω | ι k ω = 0} = {ω | ρ ω ≤ g k 0} := by
        ext ω
        simp only [Set.mem_ofPred_eq, ← hιle_iff, Nat.le_zero]
      rw [this]
      exact hρle _ (hgs k 0)
    · have : {ω | ι k ω = j + 1} = {ω | ρ ω ≤ g k (j + 1)} ∩ {ω | ρ ω ≤ g k j}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, ← hιle_iff]
        omega
      rw [this]
      have hmono : g k j ≤ g k (j + 1) := by
        simp only [hgdef]
        push_cast
        nlinarith [hhpos k]
      exact (hρle _ (hgs k _)).inter (𝓖.mono hmono _ (hρle _ (hgs k j))).compl
  have hιm : ∀ k, Measurable (ι k) := fun k =>
    Measurable.nat_ceil ((hρm.sub_const s).div_const (h k))
  set f : ℕ → Ω → ℝ := fun k ω => M (g k (ι k ω)) ω with hfdef
  have hfm : ∀ k, Measurable (f k) := fun k => by
    have h1 : Measurable fun p : Ω × ℕ => M (g k p.2) p.1 :=
      measurable_from_prod_countable_left fun j => ((hMm (g k j)).mono (𝓖.le _)).measurable
    exact h1.comp (measurable_id.prodMk (hιm k))
  have hgi : ∀ k j, Integrable (M (g k j)) P := fun k j =>
    hMi _ (hs.trans (hgs k j))
  have hfi : ∀ k, Integrable (f k) P := fun k => by
    refine Integrable.mono' (integrable_finsetSum (Finset.range (2 ^ k + 1))
      fun j _ => (hgi k j).abs) (hfm k).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    have hmem : ι k ω ∈ Finset.range (2 ^ k + 1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (hιle k ω))
    have := Finset.single_le_sum (f := fun j => |M (g k j) ω|) (fun j _ => abs_nonneg _) hmem
    simpa only [Finset.sum_apply] using this
  have hgos : ∀ k {E : Set Ω}, (∀ j ≤ 2 ^ k, MeasurableSet[𝓖 (g k j)] (E ∩ {ω | ι k ω = j})) →
      ∫ ω in E, f k ω ∂P = ∫ ω in E, M t ω ∂P ∧
        ∫ ω in E, |f k ω| ∂P ≤ ∫ ω in E, |M t ω| ∂P := fun k E hE =>
    swlstop_grid_setIntegral (hιle k) hE (hMi t (hs.trans hst.le))
      (fun j hj => hmart _ _ (hs.trans (hgs k j)) (hgt k j hj)) (fun j _ => hgi k j)
  -- the sampled values converge to `M_ρ` along every path
  have hgconv : ∀ ω, Tendsto (fun k => g k (ι k ω)) atTop (𝓝 (ρ ω)) := fun ω => by
    have hh0 : Tendsto h atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have hup : Tendsto (fun k => ρ ω + h k) atTop (𝓝 (ρ ω)) := by
      simpa using (tendsto_const_nhds (x := ρ ω)).add hh0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun k => hg_ge k ω) (fun k => (hg_lt k ω).le)
  set G : Ω → ℝ := fun ω => M (ρ ω) ω with hGdef
  have hfG : ∀ ω, Tendsto (fun k => f k ω) atTop (𝓝 (G ω)) := fun ω =>
    ((hc ω).tendsto (ρ ω)).comp (hgconv ω)
  -- `M_ρ` is integrable
  have hjoint : Measurable (Function.uncurry M) :=
    measurable_uncurry_of_continuous_of_measurable hc
      (fun t => ((hMm t).mono (𝓖.le t)).measurable)
  have hGm : Measurable G := hjoint.comp (hρm.prodMk measurable_id)
  have hGi : Integrable G P := by
    refine Integrable.mono' ((swlstop_integrable (n := n) hc hMm (hMi 0 le_rfl)
      (hs.trans hst.le)).abs.add (hMi s hs).abs) hGm.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    by_cases hτs : s ≤ swlHit M n ω
    · have e : G ω = swlStop M n t ω := by
        simp only [hGdef, hρdef, swlStop, max_eq_right (le_min hst.le hτs)]
      rw [e]
      linarith [abs_nonneg (M s ω)]
    · have e : G ω = M s ω := by
        have : min t (swlHit M n ω) ≤ s :=
          (min_le_right _ _).trans (not_le.1 hτs).le
        simp only [hGdef, hρdef, max_eq_left this]
      rw [e]
      linarith [abs_nonneg (swlStop M n t ω)]
  -- uniform integrability
  have hMt1 : MemLp (M t) 1 P := memLp_one_iff_integrable.2 (hMi t (hs.trans hst.le))
  have hui : UnifIntegrable f 1 P := by
    refine unifIntegrable_of le_rfl ENNReal.one_ne_top (fun k => (hfm k).aestronglyMeasurable)
      fun ε hε => ?_
    obtain ⟨δ, hδ, hδε⟩ := hMt1.eLpNorm_indicator_le le_rfl ENNReal.one_ne_top hε
    set d : ℝ := (min δ 1).toReal with hd
    have hdpos : 0 < d := ENNReal.toReal_pos (ne_of_gt (lt_min hδ one_pos))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
    set A : ℝ := ∫ ω, |M t ω| ∂P with hA
    have hA0 : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
    have hCr : 0 < A / d + 1 := by
      have := div_nonneg hA0 hdpos.le
      linarith
    refine ⟨⟨A / d + 1, hCr.le⟩, fun k => ?_⟩
    set C : ℝ≥0 := ⟨A / d + 1, hCr.le⟩ with hC
    have hCcoe : (C : ℝ) = A / d + 1 := rfl
    set E : Set Ω := {x | C ≤ ‖f k x‖₊} with hE
    have hEm : MeasurableSet E := measurableSet_le measurable_const (hfm k).nnnorm
    have hEj : ∀ j ≤ 2 ^ k, MeasurableSet[𝓖 (g k j)] (E ∩ {ω | ι k ω = j}) := by
      intro j _
      have e : E ∩ {ω | ι k ω = j} = {x | C ≤ ‖M (g k j) x‖₊} ∩ {ω | ι k ω = j} := by
        ext ω
        simp only [hE, hfdef, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩
          rw [h2] at h1
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          rw [← h2] at h1
          exact ⟨h1, h2⟩
      rw [e]
      exact (measurableSet_le (mδ := 𝓖 (g k j)) measurable_const
        (measurable_nnnorm.comp (hMm (g k j)).measurable)).inter (hιeq k j)
    have hEint := (hgos k hEj).2
    have hEuniv : ∫ ω, |f k ω| ∂P ≤ A := by
      have := (hgos k (E := Set.univ) fun j _ => by
        rw [Set.univ_inter]
        exact hιeq k j).2
      simpa only [Measure.restrict_univ] using this
    have hCE : (C : ℝ) * P.real E ≤ A := by
      have h1 : ∫ _ in E, (C : ℝ) ∂P ≤ ∫ ω in E, |f k ω| ∂P := by
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
          (hfi k).abs.integrableOn hEm fun ω hω => ?_
        have : (C : ℝ) ≤ ‖f k ω‖₊ := by exact_mod_cast hω
        simpa [Real.norm_eq_abs] using this
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      have h2 : ∫ ω in E, |f k ω| ∂P ≤ ∫ ω, |f k ω| ∂P :=
        setIntegral_le_integral (hfi k).abs (Eventually.of_forall fun _ => abs_nonneg _)
      linarith
    have hPE : P E ≤ δ := by
      have hCpos : (0 : ℝ) < C := by rw [hCcoe]; exact hCr
      have hreal : P.real E < d := by
        have h1 : P.real E ≤ A / C := by
          rw [le_div_iff₀ hCpos]
          linarith
        have h2 : A / (C : ℝ) < d := by
          rw [div_lt_iff₀ hCpos, hCcoe, mul_add, mul_div_cancel₀ _ hdpos.ne', mul_one]
          linarith
        linarith
      calc P E = ENNReal.ofReal (P.real E) := (ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal d := ENNReal.ofReal_le_ofReal hreal.le
        _ = min δ 1 := ENNReal.ofReal_toReal
            (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
        _ ≤ δ := min_le_left _ _
    calc eLpNorm (E.indicator (f k)) 1 P = ENNReal.ofReal (∫ ω in E, |f k ω| ∂P) :=
          swlstop_eLpNorm_indicator (hfi k) hEm
      _ ≤ ENNReal.ofReal (∫ ω in E, |M t ω| ∂P) := ENNReal.ofReal_le_ofReal hEint
      _ = eLpNorm (E.indicator (M t)) 1 P :=
          (swlstop_eLpNorm_indicator (hMi t (hs.trans hst.le)) hEm).symm
      _ ≤ ε := hδε E hEm hPE
  -- Vitali
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun k => (hfm k).aestronglyMeasurable) (memLp_one_iff_integrable.2 hGi) hui
    (Eventually.of_forall hfG)
  have hlin : Tendsto (fun k => ∫⁻ x, ‖f k x - G x‖ₑ ∂P) atTop (𝓝 0) := by
    refine hL1.congr fun k => ?_
    rw [eLpNorm_one_eq_lintegral_enorm ((hfm k).aestronglyMeasurable.sub hGm.aestronglyMeasurable)]
    rfl
  have hlim := tendsto_setIntegral_of_L1 G hGi.aestronglyMeasurable
    (Eventually.of_forall hfi) hlin F
  have hconst : ∀ k, ∫ ω in F, f k ω ∂P = ∫ ω in F, M t ω ∂P := fun k =>
    (hgos k fun j _ => (𝓖.mono (hgs k j) _ hF).inter (hιeq k j)).1
  simp only [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **Cochrane (2023), §20.2.2, pp. 474–476 (tool): optional stopping in continuous time.** If
`M` has every path continuous, is adapted to `𝓖`, integrable on `[0, ∞)` and a martingale there
(`E[M_t | 𝓖_s] = M_s`, `0 ≤ s ≤ t`), then so is the stopped process `M_{t ∧ τ_n}`:
`E[M_{t ∧ τ_n} | 𝓖_s] = M_{s ∧ τ_n}` a.s. for `0 ≤ s ≤ t`. -/
theorem swlstop_martingale [IsFiniteMeasure P] (hc : ∀ ω, Continuous fun t => M t ω)
    (hMm : ∀ t, StronglyMeasurable[𝓖 t] (M t)) (hMi : ∀ t, 0 ≤ t → Integrable (M t) P)
    (hmart : ∀ s t, 0 ≤ s → s ≤ t → P[M t | 𝓖 s] =ᵐ[P] M s) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : P[swlStop M n t | 𝓖 s] =ᵐ[P] swlStop M n s := by
  have hSi : ∀ r, 0 ≤ r → Integrable (swlStop M n r) P := fun r hr =>
    swlstop_integrable hc hMm (hMi 0 le_rfl) hr
  rcases hst.lt_or_eq with hlt | heq
  swap
  · rw [heq]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝓖.le t)
      (swlstop_stronglyMeasurable hc hMm t) (hSi t (heq ▸ hs)))
  have hlts : MeasurableSet[𝓖 s] {ω | swlHit M n ω < s} := swlstop_measurableSet_hit_lt hc hMm s
  have hset : ∀ F, MeasurableSet[𝓖 s] F →
      ∫ ω in F, swlStop M n s ω ∂P = ∫ ω in F, swlStop M n t ω ∂P := by
    intro F hF
    set F1 := F ∩ {ω | swlHit M n ω < s}ᶜ with hF1
    set F2 := F ∩ {ω | swlHit M n ω < s} with hF2
    have hF1m : MeasurableSet[𝓖 s] F1 := hF.inter hlts.compl
    have hF2m : MeasurableSet[𝓖 s] F2 := hF.inter hlts
    have hFU : F = F1 ∪ F2 := by
      rw [hF1, hF2, ← Set.inter_union_distrib_left, Set.compl_union_self, Set.inter_univ]
    have hdisj : Disjoint F1 F2 :=
      Set.disjoint_left.2 fun ω h1 h2 => h1.2 h2.2
    have e2 : ∀ r, s ≤ r → Set.EqOn (swlStop M n r) (fun ω => M (swlHit M n ω) ω) F2 :=
      fun r hr ω hω => by
        simp only [swlStop, min_eq_right ((show swlHit M n ω < s from hω.2).le.trans hr)]
    have hrho := swlstop_setIntegral_rho (n := n) hc hMm hMi hmart hs hlt hF1m
    have e1t : Set.EqOn (swlStop M n t) (fun ω => M (max s (min t (swlHit M n ω))) ω) F1 :=
      fun ω hω => by
        have hτ : s ≤ swlHit M n ω := not_lt.1 hω.2
        simp only [swlStop, max_eq_right (le_min hlt.le hτ)]
    have e1s : Set.EqOn (swlStop M n s) (M s) F1 := fun ω hω => by
      have hτ : s ≤ swlHit M n ω := not_lt.1 hω.2
      simp only [swlStop, min_eq_left hτ]
    have hm1 : MeasurableSet F1 := 𝓖.le s _ hF1m
    have hm2 : MeasurableSet F2 := 𝓖.le s _ hF2m
    have hI1 : ∫ ω in F1, swlStop M n s ω ∂P = ∫ ω in F1, swlStop M n t ω ∂P := by
      rw [setIntegral_congr_fun hm1 e1s, setIntegral_congr_fun hm1 e1t, hrho,
        ← setIntegral_condExp (𝓖.le s) (hMi t (hs.trans hlt.le)) hF1m]
      exact integral_congr_ae (ae_restrict_of_ae (hmart s t hs hlt.le).symm)
    have hI2 : ∫ ω in F2, swlStop M n s ω ∂P = ∫ ω in F2, swlStop M n t ω ∂P := by
      rw [setIntegral_congr_fun hm2 (e2 s le_rfl), setIntegral_congr_fun hm2 (e2 t hlt.le)]
    rw [hFU, setIntegral_union hdisj hm2 (hSi s hs).integrableOn (hSi s hs).integrableOn,
      setIntegral_union hdisj hm2 (hSi t (hs.trans hlt.le)).integrableOn
        (hSi t (hs.trans hlt.le)).integrableOn, hI1, hI2]
  exact (ae_eq_condExp_of_forall_setIntegral_eq (𝓖.le s) (hSi t (hs.trans hlt.le))
    (fun F _ _ => (hSi s hs).integrableOn) (fun F hF _ => hset F hF)
    ((swlstop_stronglyMeasurable hc hMm s).aestronglyMeasurable)).symm

end Cochrane.ZeroBound.TidyR11StochWerningLocalStop
