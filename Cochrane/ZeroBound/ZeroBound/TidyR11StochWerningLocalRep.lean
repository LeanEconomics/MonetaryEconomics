/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR11StochWerningLocalStop
import ZeroBound.TidyR11StochWerningLocalGrid
import ZeroBound.TidyR9StochWerningInnovations

/-!
# Continuous `L¹` martingales of the Brownian filtration as localised Itô integrals

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, pp. 474–476: the
equilibria of the trap experiment are "indexed by the free constant `C`" (p. 475). Under
uncertainty they are `π_t = wPi(0)_t + e^{−λ^b t}M_t` with `M` a continuous martingale and
`e^{−λ^b t}M_t` bounded in `L¹` (TidyR8StochWerningMartingale); TidyR9StochWerningInnovations
wrote `M` as `c + ∫_0^t H dW` when `M_t ∈ L²`. Here `M_t` is only integrable.

The localised integral. For `H : ℝ → Ω → ℝ` and random times `σ_n`, `swlCut H σ_n` is `H` on
`{u ≤ σ_n}` and `0` after; `σ` **localises** `H` (`SwlLocalising`) when the `σ_n` are
measurable, stopping times of the completed filtration, nondecreasing, tend to `∞` along every
path, and every `swlCut H σ_n` is in the extended class of `TidyR13MRepIntegral` on every
`[0, T]`. The **localised integral** is `swlLocInt H σ t = lim_n ∫_0^t swlCut H σ_n dW`.

## Main results

* `swlrep_rep_augment`: the `L²` representation (`TidyR9StochWerningMRepVersion`) for
  martingales of the completed filtration.
* `swlrep_initial_const`: an integrable `𝓖_0`-measurable variable is a.s. constant (`𝓖_0` is
  trivial).
* `swlrep_stopped_rep`: each stopped martingale `M_{t ∧ τ_n} − M_0` (bounded,
  TidyR11StochWerningLocalStop) is `∫_0^t H_n dW` with `H_n` jointly measurable.
* `swlrep_consistent`: `H_{n+1} = H_n` on `{u ≤ τ_n}` and `H_n = 0` on `{u > τ_n}`
  (TidyR11StochWerningLocalGrid).
* **`swlrep_martingale_rep`** (martingale representation in `L¹`): every martingale `M` of the
  completed Brownian filtration with EVERY path continuous and `M_t ∈ L¹` is
  `M_t = E[M_0] + ∫_0^t H dW` a.s. for every `t ≥ 0`, with ONE jointly measurable `H`
  localised by the hitting times `τ_n` of `M`, `∫_0^T H(u, ω)² du < ∞` for a.e. `ω` and every
  `T`, and `M_{t ∧ τ_n} − M_0 = ∫_0^t 1_{u ≤ τ_n} H dW`.
* **`swlrep_unique`**: `H` is unique `dt × dP`-a.e. on every `[0, T]` among such integrands.
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningLocalRep

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR7ItoL2 Cochrane.ZeroBound.TidyR10DoobAugment
  Cochrane.ZeroBound.TidyR13MRepIntegral Cochrane.ZeroBound.TidyR13MRepDensity
  Cochrane.ZeroBound.TidyR13MRepTheorem Cochrane.ZeroBound.TidyR13MRepMonetarism
  Cochrane.ZeroBound.TidyR9StochWerningMRepVersion Cochrane.ZeroBound.TidyR9StochWerningInnovations
  Cochrane.ZeroBound.TidyR11StochWerningLocalStop Cochrane.ZeroBound.TidyR11StochWerningLocalGrid
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-! ## The localised integral -/

/-- Cochrane (2023), §20.2.2, p. 475: the integrand `H` switched off after the random time
`σ`: `H` on `{u ≤ σ}`, `0` on `{u > σ}`. -/
noncomputable def swlCut (H : ℝ → Ω → ℝ) (σ : Ω → ℝ) : ℝ → Ω → ℝ :=
  fun u ω => if u ≤ σ ω then H u ω else 0

/-- Cochrane (2023), §20.2.2, p. 475: **`σ` localises `H`**: measurable stopping times of the
completed filtration, nondecreasing, tending to `∞` along every path, with every
`swlCut H σ_n` in the extended integrand class on every `[0, T]`. -/
def SwlLocalising (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (H : ℝ → Ω → ℝ)
    (σ : ℕ → Ω → ℝ) : Prop :=
  (∀ n, Measurable (σ n)) ∧ (∀ n r, MeasurableSet[augment P 𝓕 r] {ω | r < σ n ω}) ∧
    (∀ n ω, σ n ω ≤ σ (n + 1) ω) ∧ (∀ ω t, ∀ᶠ n in atTop, t ≤ σ n ω) ∧
    ∀ n T, MRepIntegrand P 𝓕 (swlCut H (σ n)) 0 T

/-- Cochrane (2023), §20.2.2, p. 475: **the localised Itô integral**
`∫_0^t H dW = lim_n ∫_0^t swlCut H σ_n dW` (pathwise limit; `0` where it does not exist, by
the convention of `limUnder`). -/
noncomputable def swlLocInt (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (W : ℝ≥0 → Ω → ℝ)
    (H : ℝ → Ω → ℝ) (σ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  limUnder atTop fun n => mrepInt P 𝓕 W (swlCut H (σ n)) 0 t ω

/-! ## Tools -/

/-- Cochrane (2023), §20.2.2, p. 475 (tool): **the `L²` representation for the completed
filtration.** A martingale `X` of `augment P 𝓕` on `[0, ∞)` with `X_t ∈ L²` is
`E[X_0] + ∫_0^t H dW` a.s. for every `t ≥ 0`, with `H` in the extended class (for `𝓕`) on every
`[0, T]`. Combines `TidyR9StochWerningInnovations.swinnov_martingale_of_augment` and
`TidyR9StochWerningMRepVersion.swmrep_martingale_rep`. -/
theorem swlrep_rep_augment (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hcont : ∀ ω, Continuous fun t => W t ω)
    (h𝓕T : ∀ T, 0 ≤ T → 𝓕 T ≤ mrepNat W T) {X : ℝ → Ω → ℝ}
    (hXm : ∀ t, StronglyMeasurable[augment P 𝓕 t] (X t))
    (hmart : ∀ s t, 0 ≤ s → s ≤ t → P[X t | augment P 𝓕 s] =ᵐ[P] X s)
    (hX2 : ∀ t, 0 ≤ t → MemLp (X t) 2 P) :
    ∃ H : ℝ → Ω → ℝ, (∀ T, MRepIntegrand P 𝓕 H 0 T) ∧
      ∀ t, 0 ≤ t → X t =ᵐ[P] fun ω => (∫ ω, X 0 ω ∂P) + mrepInt P 𝓕 W H 0 t ω := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hm', hXX', hmart'⟩ := swinnov_martingale_of_augment hXm
    (fun t ht => (hX2 t ht).integrable one_le_two) hmart
  obtain ⟨H, hH, hrep⟩ := swmrep_martingale_rep hB hW h𝓕 hcont h𝓕T hm' hmart'
    (fun t ht => (hX2 t ht).ae_eq (hXX' t ht))
  have hc : ∫ ω, P[X 0 | 𝓕 0] ω ∂P = ∫ ω, X 0 ω ∂P := integral_condExp (𝓕.le 0)
  refine ⟨H, hH, fun t ht => ?_⟩
  rw [hc] at hrep
  exact (hXX' t ht).trans (hrep t ht)

/-- Cochrane (2023), §20.2.2, p. 475 (tool): **a variable known at date `0` is a.s.
constant** on the completed Brownian filtration: `M_0 = E[M_0]` a.s. (apply
`swlrep_rep_augment` to the constant martingales `max(−k, min(k, M_0))`). -/
theorem swlrep_initial_const (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hcont : ∀ ω, Continuous fun t => W t ω)
    (h𝓕T : ∀ T, 0 ≤ T → 𝓕 T ≤ mrepNat W T) {Y : Ω → ℝ}
    (hYm : StronglyMeasurable[augment P 𝓕 0] Y) : Y =ᵐ[P] fun _ => ∫ ω, Y ω ∂P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set Yk : ℕ → Ω → ℝ := fun k ω => max (-(k : ℝ)) (min (k : ℝ) (Y ω)) with hYk
  have hYkm : ∀ k, StronglyMeasurable[augment P 𝓕 0] (Yk k) := fun k =>
    (Measurable.max (mδ := augment P 𝓕 0) measurable_const
      (Measurable.min (mδ := augment P 𝓕 0) measurable_const hYm.measurable)).stronglyMeasurable
  have hYkb : ∀ k ω, |Yk k ω| ≤ k := fun k ω => by
    simp only [hYk]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      (min_le_left _ _)⟩
  have hconst : ∀ k, Yk k =ᵐ[P] fun _ => ∫ ω, Yk k ω ∂P := by
    intro k
    set X : ℝ → Ω → ℝ := fun t ω => if 0 ≤ t then Yk k ω else 0 with hX
    have hXm : ∀ t, StronglyMeasurable[augment P 𝓕 t] (X t) := fun t => by
      by_cases ht : 0 ≤ t
      · simp only [hX, ht, ↓reduceIte]
        exact (hYkm k).mono ((augment P 𝓕).mono ht)
      · simp only [hX, ht, ↓reduceIte]
        exact stronglyMeasurable_const
    have hmeas : Measurable (Yk k) := ((hYkm k).mono ((augment P 𝓕).le 0)).measurable
    have hX2 : ∀ t, 0 ≤ t → MemLp (X t) 2 P := fun t ht => by
      simp only [hX, ht, ↓reduceIte]
      exact memLp_of_bound hmeas (hYkb k)
    have hmart : ∀ s t, 0 ≤ s → s ≤ t → P[X t | augment P 𝓕 s] =ᵐ[P] X s := by
      intro s t hs hst
      have e : X t = X s := by simp only [hX, hs, hs.trans hst, ↓reduceIte]
      rw [e]
      exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable ((augment P 𝓕).le s) (hXm s)
        ((hX2 s hs).integrable one_le_two))
    obtain ⟨H, hH, hrep⟩ := swlrep_rep_augment hB hW h𝓕 hcont h𝓕T hXm hmart hX2
    have hX0 : X 0 = Yk k := by simp [hX]
    filter_upwards [hrep 0 le_rfl, mrepInt_self hB hW h𝓕 le_rfl (hH 0)] with ω e1 e2
    rw [← hX0, e1, e2]
    simp
  have hall : ∀ᵐ ω ∂P, ∀ k, Yk k ω = ∫ ω, Yk k ω ∂P := ae_all_iff.2 hconst
  obtain ⟨ω₀, hω₀⟩ := hall.exists
  have hYeq : ∀ᵐ ω ∂P, Y ω = Y ω₀ := by
    filter_upwards [hall] with ω hω
    obtain ⟨k, hk⟩ := exists_nat_ge (max |Y ω| |Y ω₀|)
    have hclamp : ∀ x : ℝ, |x| ≤ k → max (-(k : ℝ)) (min (k : ℝ) x) = x := fun x hx => by
      rw [abs_le] at hx
      rw [min_eq_right hx.2, max_eq_right hx.1]
    have h1 := hω k
    have h2 := hω₀ k
    simp only [hYk] at h1 h2
    rw [hclamp _ ((le_max_left _ _).trans hk)] at h1
    rw [hclamp _ ((le_max_right _ _).trans hk)] at h2
    rw [h1, h2]
  have hint : ∫ ω, Y ω ∂P = Y ω₀ := by
    rw [integral_congr_ae hYeq, integral_const, probReal_univ, one_smul]
  rw [hint]
  exact hYeq

/-- Cochrane (2023), §20.2.2, p. 475 (tool): an integrand in the extended class on every
`[0, T]` has a jointly measurable version, equal to it `dt × dP`-a.e. on every `[0, T]`. -/
theorem swlrep_measurable_version [IsFiniteMeasure P] {H : ℝ → Ω → ℝ}
    (hH : ∀ T, MRepIntegrand P 𝓕 H 0 T) :
    ∃ G : ℝ → Ω → ℝ, Measurable (Function.uncurry G) ∧
      ∀ T, Function.uncurry H =ᵐ[mrepMeasure P 0 T] Function.uncurry G := by
  set ν : Measure (ℝ × Ω) := (volume : Measure ℝ).prod P with hν
  have hU : (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Ω)) =
      ⋃ m : ℕ, (Set.Ioc (0 : ℝ) m ×ˢ (Set.univ : Set Ω)) := by
    ext x
    simp only [Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro h
      obtain ⟨m, hm⟩ := exists_nat_ge x.1
      exact ⟨m, h, hm⟩
    · rintro ⟨m, h, -⟩
      exact h
  have hae : AEStronglyMeasurable (Function.uncurry H)
      (ν.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Ω))) := by
    rw [hU, aestronglyMeasurable_iUnion_iff]
    intro m
    rw [hν, ← swmrep_measure_eq]
    exact (hH m).memLp.aestronglyMeasurable
  refine ⟨Function.curry (hae.mk _), ?_, fun T => ?_⟩
  · simpa only [Function.uncurry_curry] using hae.stronglyMeasurable_mk.measurable
  · rw [Function.uncurry_curry]
    have hle : mrepMeasure P 0 T ≤ ν.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Ω)) := by
      rw [swmrep_measure_eq]
      exact Measure.restrict_mono (Set.prod_mono Set.Ioc_subset_Ioi_self le_rfl) le_rfl
    exact ae_mono hle hae.ae_eq_mk

/-! ## The stopped martingales -/

variable {M : ℝ → Ω → ℝ}

/-- **Cochrane (2023), §20.2.2, p. 475 (tool): each stopped martingale is an Itô integral.** If
`M` has every path continuous, is adapted to `augment P 𝓕`, integrable and a martingale on
`[0, ∞)`, then for every `n` there is a jointly measurable `G`, in the extended class on every
`[0, T]`, with `M_{t ∧ τ_n} − M_0 = ∫_0^t G dW` a.s. for every `t ≥ 0`. -/
theorem swlrep_stopped_rep (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hcont : ∀ ω, Continuous fun t => W t ω)
    (h𝓕T : ∀ T, 0 ≤ T → 𝓕 T ≤ mrepNat W T) (hMc : ∀ ω, Continuous fun t => M t ω)
    (hMm : ∀ t, StronglyMeasurable[augment P 𝓕 t] (M t))
    (hMi : ∀ t, 0 ≤ t → Integrable (M t) P)
    (hmart : ∀ s t, 0 ≤ s → s ≤ t → P[M t | augment P 𝓕 s] =ᵐ[P] M s) (n : ℕ) :
    ∃ G : ℝ → Ω → ℝ, Measurable (Function.uncurry G) ∧ (∀ T, MRepIntegrand P 𝓕 G 0 T) ∧
      ∀ t, 0 ≤ t → mrepInt P 𝓕 W G 0 t =ᵐ[P] fun ω => swlStop M n t ω - M 0 ω := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set X : ℝ → Ω → ℝ := fun t ω => if 0 ≤ t then swlStop M n t ω - M 0 ω else 0 with hX
  have hXt : ∀ t, 0 ≤ t → X t = fun ω => swlStop M n t ω - M 0 ω := fun t ht => by
    simp only [hX, ht, ↓reduceIte]
  have hXm : ∀ t, StronglyMeasurable[augment P 𝓕 t] (X t) := fun t => by
    by_cases ht : 0 ≤ t
    · rw [hXt t ht]
      exact (swlstop_stronglyMeasurable hMc hMm t).sub ((hMm 0).mono ((augment P 𝓕).mono ht))
    · simp only [hX, ht, ↓reduceIte]
      exact stronglyMeasurable_const
  have hX2 : ∀ t, 0 ≤ t → MemLp (X t) 2 P := fun t ht => by
    rw [hXt t ht]
    exact memLp_of_bound
      (((swlstop_stronglyMeasurable hMc hMm t).mono ((augment P 𝓕).le t)).measurable.sub
        ((hMm 0).mono ((augment P 𝓕).le 0)).measurable) fun ω => swlstop_bdd (hMc ω) ht
  have hmart' : ∀ s t, 0 ≤ s → s ≤ t → P[X t | augment P 𝓕 s] =ᵐ[P] X s := by
    intro s t hs hst
    rw [hXt t (hs.trans hst), hXt s hs]
    have hi1 := swlstop_integrable (n := n) hMc hMm (hMi 0 le_rfl) (hs.trans hst)
    have h1 := condExp_sub hi1 (hMi 0 le_rfl) (augment P 𝓕 s)
    rw [condExp_of_stronglyMeasurable ((augment P 𝓕).le s)
      ((hMm 0).mono ((augment P 𝓕).mono hs)) (hMi 0 le_rfl)] at h1
    filter_upwards [h1, swlstop_martingale (n := n) hMc hMm hMi hmart hs hst] with ω e1 e2
    change P[swlStop M n t - M 0 | augment P 𝓕 s] ω = _
    rw [e1, Pi.sub_apply, e2]
  obtain ⟨H, hH, hrep⟩ := swlrep_rep_augment hB hW h𝓕 hcont h𝓕T hXm hmart' hX2
  have hX0 : ∫ ω, X 0 ω ∂P = 0 := by
    rw [hXt 0 le_rfl]
    simp [swlStop, min_eq_left (swlstop_hit_nonneg _)]
  obtain ⟨G, hGm, hHG⟩ := swlrep_measurable_version hH
  have hG : ∀ T, MRepIntegrand P 𝓕 G 0 T := fun T => swmrep_integrand_congr_ae (hH T) (hHG T)
  refine ⟨G, hGm, hG, fun t ht => ?_⟩
  filter_upwards [hrep t ht, mrepInt_congr_ae hB hW h𝓕 le_rfl (hH t) (hG t) (hHG t)]
    with ω e1 e2
  rw [e2, hX0, zero_add] at e1
  rw [← e1, hXt t ht]

/-- Cochrane (2023), §20.2.2, p. 475 (tool): the increments of a stopped representation:
`∫_a^b G dW = M_{b ∧ τ_n} − M_{a ∧ τ_n}` a.s. for `0 ≤ a ≤ b`. -/
theorem swlrep_incr (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {n : ℕ} {G : ℝ → Ω → ℝ} (hG : ∀ T, MRepIntegrand P 𝓕 G 0 T)
    (hrep : ∀ t, 0 ≤ t → mrepInt P 𝓕 W G 0 t =ᵐ[P] fun ω => swlStop M n t ω - M 0 ω)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    mrepInt P 𝓕 W G a b =ᵐ[P] fun ω => swlStop M n b ω - swlStop M n a ω := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  filter_upwards [mrepInt_add_mrepInt hB hW h𝓕 le_rfl ha hab (hG b), hrep a ha,
    hrep b (ha.trans hab)] with ω e1 e2 e3
  rw [e3, e2] at e1
  linarith

/-- **Cochrane (2023), §20.2.2, p. 475 (tool): the stopped integrands are consistent.** With
`G_n` representing `M_{t ∧ τ_n} − M_0`, on every `[0, T]`: `G_{n+1} = G_n` a.e. on
`{u ≤ τ_n}` (`swlgrid_vanish_before`, with `D = M_{· ∧ τ_{n+1}} − M_{· ∧ τ_n}`, bounded by
`2n + 1` and `0` on `[0, τ_n]`) and `G_n = 0` a.e. on `{u > τ_n}` (`swlgrid_vanish_after`). -/
theorem swlrep_consistent (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hMc : ∀ ω, Continuous fun t => M t ω)
    (hMm : ∀ t, StronglyMeasurable[augment P 𝓕 t] (M t)) {G : ℕ → ℝ → Ω → ℝ}
    (hG : ∀ n T, MRepIntegrand P 𝓕 (G n) 0 T)
    (hrep : ∀ n t, 0 ≤ t → mrepInt P 𝓕 W (G n) 0 t =ᵐ[P] fun ω => swlStop M n t ω - M 0 ω)
    (n : ℕ) (T : ℝ) :
    (∀ᵐ x ∂mrepMeasure P 0 T, x.1 ≤ swlHit M n x.2 →
      Function.uncurry (G (n + 1)) x = Function.uncurry (G n) x) ∧
      ∀ᵐ x ∂mrepMeasure P 0 T, swlHit M n x.2 < x.1 → Function.uncurry (G n) x = 0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  rcases le_or_gt T 0 with hT | hT
  · rw [mrepMeasure_of_le hT]
    simp
  have hτm : Measurable (swlHit M n) := swlstop_measurable_hit hMc hMm
  have hSm : ∀ m t, Measurable (swlStop M m t) := fun m t =>
    ((swlstop_stronglyMeasurable hMc hMm t).mono ((augment P 𝓕).le t)).measurable
  refine ⟨?_, ?_⟩
  · set D : ℝ → Ω → ℝ := fun t ω => swlStop M (n + 1) t ω - swlStop M n t ω with hD
    have hK := mrep_sub (hG (n + 1) T) (hG n T)
    have h := swlgrid_vanish_before hB hW h𝓕 hT hK hτm
      (fun r _ => swlstop_measurableSet_lt_hit hMc hMm r) (D := D)
      (fun ω => (swlstop_continuous (hMc ω)).sub (swlstop_continuous (hMc ω)))
      (fun t => (hSm _ t).sub (hSm _ t)) (Bd := ((n : ℝ) + 1) + n)
      (fun t ω ht => by
        have h1 := swlstop_bdd (n := n + 1) (hMc ω) ht
        have h2 := swlstop_bdd (n := n) (hMc ω) ht
        push_cast at h1
        simp only [hD]
        calc |swlStop M (n + 1) t ω - swlStop M n t ω|
            = |(swlStop M (n + 1) t ω - M 0 ω) - (swlStop M n t ω - M 0 ω)| := by ring_nf
          _ ≤ |swlStop M (n + 1) t ω - M 0 ω| + |swlStop M n t ω - M 0 ω| := abs_sub _ _
          _ ≤ ((n : ℝ) + 1) + n := add_le_add h1 h2)
      (fun t ω _ htτ => by
        simp only [hD, swlStop, min_eq_left htτ,
          min_eq_left (htτ.trans (swlstop_hit_mono (hMc ω) n)), sub_self])
      (fun a b ha hab _ => by
        filter_upwards [mrepInt_sub hB hW h𝓕 ha (mrep_mono (hG (n + 1) b) ha le_rfl)
          (mrep_mono (hG n b) ha le_rfl), swlrep_incr hB hW h𝓕 (hG (n + 1)) (hrep (n + 1)) ha hab,
          swlrep_incr hB hW h𝓕 (hG n) (hrep n) ha hab] with ω e1 e2 e3
        rw [e1, e2, e3]
        simp only [hD]
        ring)
    filter_upwards [h] with x hx hxτ
    have := hx hxτ
    simp only [Function.uncurry] at this ⊢
    linarith
  · exact swlgrid_vanish_after hB hW h𝓕 hT (hG n T) hτm
      (fun r _ => swlstop_measurableSet_hit_le hMc hMm r) fun a b ha hab _ => by
        filter_upwards [swlrep_incr hB hW h𝓕 (hG n) (hrep n) ha hab] with ω hω hτ
        rw [hω]
        simp only [swlStop, min_eq_right hτ, min_eq_right (hτ.trans hab), sub_self]

/-- Cochrane (2023), §20.2.2, p. 475 (tool): `τ_m ≤ τ_{m+k}` along a continuous path. -/
theorem swlrep_hit_mono_add {ω : Ω} (hc : Continuous fun t => M t ω) (m k : ℕ) :
    swlHit M m ω ≤ swlHit M (m + k) ω := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (swlstop_hit_mono hc (m + k))

/-- Cochrane (2023), §20.2.2, p. 475 (tool): every date `u` is before some `τ_n`. -/
theorem swlrep_exists_hit {ω : Ω} (hc : Continuous fun t => M t ω) (u : ℝ) :
    ∃ n, u ≤ swlHit M n ω := by
  rcases lt_or_ge u 0 with hu | hu
  · exact ⟨0, hu.le.trans (swlstop_hit_nonneg ω)⟩
  · obtain ⟨n, hn⟩ := (swlstop_eventually_lt hc hu).exists
    exact ⟨n, hn.le⟩

/-- **Cochrane (2023), §20.2.2, pp. 474–476: the martingale representation theorem in `L¹`.**
Let `W` be pre-Brownian with measurable values and EVERY path continuous, `𝓕` admissible with
`𝓕_T ⊆ σ(W_r : 0 ≤ r ≤ T)` (e.g. `bmFiltrationReal`), and `M` a martingale on `[0, ∞)` of the
completed filtration `augment P 𝓕` with every path continuous and `M_t` integrable (NOT
necessarily square integrable). Then there is ONE jointly measurable `H`, localised by the
hitting times `τ_n = swlHit M n` (`SwlLocalising`), with
* `M_{t ∧ τ_n} − M_0 = ∫_0^t 1_{u ≤ τ_n} H dW` a.s. for every `n` and `t ≥ 0`;
* `M_0 = E[M_0]` a.s.;
* `M_t = E[M_0] + ∫_0^t H dW` a.s. for every `t ≥ 0` (the localised integral `swlLocInt`);
* `∫_0^T H(u, ω)² du < ∞` for a.e. `ω`, for every `T`.
Generalises `TidyR9StochWerningMRepVersion.swmrep_martingale_rep` (`M_t ∈ L²`). -/
theorem swlrep_martingale_rep (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hcont : ∀ ω, Continuous fun t => W t ω)
    (h𝓕T : ∀ T, 0 ≤ T → 𝓕 T ≤ mrepNat W T) (hMc : ∀ ω, Continuous fun t => M t ω)
    (hMm : ∀ t, StronglyMeasurable[augment P 𝓕 t] (M t))
    (hMi : ∀ t, 0 ≤ t → Integrable (M t) P)
    (hmart : ∀ s t, 0 ≤ s → s ≤ t → P[M t | augment P 𝓕 s] =ᵐ[P] M s) :
    ∃ H : ℝ → Ω → ℝ, Measurable (Function.uncurry H) ∧
      SwlLocalising P 𝓕 H (fun n => swlHit M n) ∧
      (∀ n t, 0 ≤ t → mrepInt P 𝓕 W (swlCut H (swlHit M n)) 0 t =ᵐ[P]
        fun ω => swlStop M n t ω - M 0 ω) ∧
      (M 0 =ᵐ[P] fun _ => ∫ ω, M 0 ω ∂P) ∧
      (∀ t, 0 ≤ t → M t =ᵐ[P] fun ω =>
        (∫ ω, M 0 ω ∂P) + swlLocInt P 𝓕 W H (fun n => swlHit M n) t ω) ∧
      ∀ T, ∀ᵐ ω ∂P, IntegrableOn (fun u => H u ω ^ 2) (Set.Ioc 0 T) := by
  classical
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  choose G hGm hG hrep using
    swlrep_stopped_rep hB hW h𝓕 hcont h𝓕T hMc hMm hMi hmart
  have hcons := swlrep_consistent hB hW h𝓕 hMc hMm hG hrep
  have hchain : ∀ T m k, ∀ᵐ x ∂mrepMeasure P 0 T, x.1 ≤ swlHit M m x.2 →
      Function.uncurry (G (m + k)) x = Function.uncurry (G m) x := by
    intro T m k
    induction k with
    | zero => exact Eventually.of_forall fun _ _ => rfl
    | succ k ih =>
      filter_upwards [ih, (hcons (m + k) T).1] with x h1 h2 hx
      rw [← add_assoc, h2 (hx.trans (swlrep_hit_mono_add (hMc x.2) m k)), h1 hx]
  have hex : ∀ x : ℝ × Ω, ∃ n, x.1 ≤ swlHit M n x.2 := fun x => swlrep_exists_hit (hMc x.2) x.1
  set N : ℝ × Ω → ℕ := fun x => Nat.find (hex x) with hNdef
  have hτm : ∀ n, Measurable (swlHit M n) := fun n => swlstop_measurable_hit hMc hMm
  have hNm : Measurable N := measurable_find hex fun k =>
    measurableSet_le measurable_fst ((hτm k).comp measurable_snd)
  set H : ℝ → Ω → ℝ := fun u ω => G (N (u, ω)) u ω with hHdef
  have hHm : Measurable (Function.uncurry H) := by
    have h1 : Measurable fun p : (ℝ × Ω) × ℕ => Function.uncurry (G p.2) p.1 :=
      measurable_from_prod_countable_left fun k => hGm k
    exact h1.comp (measurable_id.prodMk hNm)
  have hcut : ∀ n T, Function.uncurry (swlCut H (swlHit M n)) =ᵐ[mrepMeasure P 0 T]
      Function.uncurry (G n) := by
    intro n T
    filter_upwards [ae_all_iff.2 fun m => ae_all_iff.2 fun k => hchain T m k, (hcons n T).2]
      with x hx h2
    by_cases hxn : x.1 ≤ swlHit M n x.2
    · have hle : N x ≤ n := Nat.find_min' (hex x) hxn
      have hspec : x.1 ≤ swlHit M (N x) x.2 := Nat.find_spec (hex x)
      have h := hx (N x) (n - N x) hspec
      rw [Nat.add_sub_cancel' hle] at h
      simp only [Function.uncurry, swlCut, hxn, ↓reduceIte, hHdef] at h ⊢
      exact h.symm
    · have := h2 (not_le.1 hxn)
      simp only [Function.uncurry, swlCut, hxn, ↓reduceIte] at this ⊢
      exact this.symm
  have hcutI : ∀ n T, MRepIntegrand P 𝓕 (swlCut H (swlHit M n)) 0 T := fun n T =>
    swmrep_integrand_congr_ae (hG n T) (hcut n T).symm
  have hcutrep : ∀ n t, 0 ≤ t → mrepInt P 𝓕 W (swlCut H (swlHit M n)) 0 t =ᵐ[P]
      fun ω => swlStop M n t ω - M 0 ω := fun n t ht =>
    (mrepInt_congr_ae hB hW h𝓕 le_rfl (hcutI n t) (hG n t) (hcut n t)).trans (hrep n t ht)
  have hM0 := swlrep_initial_const hB hW h𝓕 hcont h𝓕T (hMm 0)
  refine ⟨H, hHm, ⟨hτm, fun n r => swlstop_measurableSet_lt_hit hMc hMm r,
    fun n ω => swlstop_hit_mono (hMc ω) n, fun ω t => ?_, hcutI⟩, hcutrep, hM0,
    fun t ht => ?_, fun T => ?_⟩
  · rcases lt_or_ge t 0 with ht | ht
    · exact Eventually.of_forall fun n => ht.le.trans (swlstop_hit_nonneg ω)
    · exact (swlstop_eventually_lt (hMc ω) ht).mono fun n hn => hn.le
  · filter_upwards [ae_all_iff.2 fun n => hcutrep n t ht, hM0] with ω hω h0
    have hlim : Tendsto (fun n => mrepInt P 𝓕 W (swlCut H (swlHit M n)) 0 t ω) atTop
        (𝓝 (M t ω - M 0 ω)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [swlstop_eventually_eq (hMc ω) t] with n hn
      rw [hω n, hn]
    rw [swlLocInt, hlim.limUnder_eq, h0]
    ring
  · have hint : ∀ n, ∀ᵐ ω ∂P, Integrable (fun u => swlCut H (swlHit M n) u ω ^ 2)
        (volume.restrict (Set.Ioc 0 T)) := fun n =>
      (hcutI n T).memLp.integrable_sq.prod_left_ae
    filter_upwards [ae_all_iff.2 hint] with ω hω
    obtain ⟨n, hn⟩ := swlrep_exists_hit (hMc ω) T
    refine IntegrableOn.congr_fun (hω n) (fun u hu => ?_) measurableSet_Ioc
    simp only [swlCut, hu.2.trans hn, ↓reduceIte]

/-- **Cochrane (2023), §20.2.2, pp. 474–476: the localised integrand is unique.** Under the
hypotheses of `swlrep_martingale_rep`, if `H` and `H'` both represent the stopped martingales,
`M_{t ∧ τ_n} − M_0 = ∫_0^t 1_{u ≤ τ_n} H dW = ∫_0^t 1_{u ≤ τ_n} H' dW` a.s. for all `n` and
`t ≥ 0` (cut integrands in the extended class), then `H = H'` `dt × dP`-a.e. on `(0, T] × Ω`
for every `T`. -/
theorem swlrep_unique (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hMc : ∀ ω, Continuous fun t => M t ω) {H H' : ℝ → Ω → ℝ}
    (hH : ∀ n T, MRepIntegrand P 𝓕 (swlCut H (swlHit M n)) 0 T)
    (hH' : ∀ n T, MRepIntegrand P 𝓕 (swlCut H' (swlHit M n)) 0 T)
    (hrep : ∀ n t, 0 ≤ t → mrepInt P 𝓕 W (swlCut H (swlHit M n)) 0 t =ᵐ[P]
      fun ω => swlStop M n t ω - M 0 ω)
    (hrep' : ∀ n t, 0 ≤ t → mrepInt P 𝓕 W (swlCut H' (swlHit M n)) 0 t =ᵐ[P]
      fun ω => swlStop M n t ω - M 0 ω) (T : ℝ) :
    Function.uncurry H =ᵐ[mrepMeasure P 0 T] Function.uncurry H' := by
  rcases lt_or_ge T 0 with hT | hT
  · rw [mrepMeasure_of_le hT.le, EventuallyEq, ae_zero]
    exact Filter.eventually_bot
  have hn : ∀ n, Function.uncurry (swlCut H (swlHit M n)) =ᵐ[mrepMeasure P 0 T]
      Function.uncurry (swlCut H' (swlHit M n)) := fun n =>
    (mrep_unique hB hW h𝓕 (c := 0) (c' := 0) (hH n T) (hH' n T)
      (by
        filter_upwards [hrep n T hT, hrep' n T hT] with ω e1 e2
        rw [e1, e2])).2
  filter_upwards [ae_all_iff.2 hn] with x hx
  obtain ⟨n, hxn⟩ := swlrep_exists_hit (hMc x.2) x.1
  have := hx n
  simp only [Function.uncurry, swlCut, hxn, ↓reduceIte] at this
  exact this

end Cochrane.ZeroBound.TidyR11StochWerningLocalRep
