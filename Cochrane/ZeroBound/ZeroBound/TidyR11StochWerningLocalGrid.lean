/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR11StochWerningLocalIsom

/-!
# An integrand vanishes where its integral does not move

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, pp. 474–476
("multiple forward-stable equilibrium inflation paths, indexed by the free constant `C`",
p. 475). Tools for gluing the integrands of the stopped martingales that index the equilibria
of the trap experiment (TidyR11StochWerningLocalRep). Two facts about the extended Itô integral
`∫ K dW` of `TidyR13MRepIntegral` and a random time `ρ`, proved on dyadic grids of `[0, T]` with
the conditional isometry of TidyR11StochWerningLocalIsom:

* **`swlgrid_vanish_after`**: if `∫_a^b K dW = 0` a.s. on `{ρ ≤ a}` (the integral is frozen
  after `ρ`), then `K = 0` `dt × dP`-a.e. on `{ρ < u}`.
* **`swlgrid_vanish_before`**: if `∫_a^b K dW = D_b − D_a` for a bounded process `D` with
  continuous paths that vanishes on `[0, ρ]`, then `K = 0` a.e. on `{u ≤ ρ}`.

On the grid of mesh `h = T/2^k`, the indicator of `{ρ ≤ ℓ(u)}` (resp. `{ℓ(u) < ρ}`), `ℓ(u)` the
left end of the cell of `u`, is predictable; `swlgrid_integral_phi` writes `∫ 1 K²` as a sum of
conditional isometries, and dominated convergence lets `h → 0`.
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningLocalGrid

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR10DoobAugment Cochrane.ZeroBound.TidyR13MRepIntegral
  Cochrane.ZeroBound.TidyR11StochWerningLocalIsom
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-! ## Dyadic cells -/

/-- Cochrane (2023), §20.2.2, p. 475 (tool): the mesh `T/2^k` of the `k`-th dyadic grid of
`[0, T]`. -/
noncomputable def swlgH (T : ℝ) (k : ℕ) : ℝ := T / 2 ^ k

/-- Cochrane (2023), §20.2.2, p. 475 (tool): the `j`-th cell `(jh, (j + 1)h]` of the `k`-th
grid. -/
def swlgCell (T : ℝ) (k j : ℕ) : Set ℝ :=
  Set.Ioc (j * swlgH T k) (((j : ℝ) + 1) * swlgH T k)

/-- Cochrane (2023), §20.2.2, p. 475 (tool): the predictable indicator
`φ(u, ω) = Σ_j 1{u ∈ cell_j, ω ∈ S_j}` built from events `S_j` attached to the grid times. -/
noncomputable def swlgPhi (T : ℝ) (k : ℕ) (S : ℕ → Set Ω) (x : ℝ × Ω) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ k), (swlgCell T k j ×ˢ S j).indicator (fun _ => (1 : ℝ)) x

/-- Cochrane (2023), §20.2.2, p. 475 (tool): the mesh is positive. -/
theorem swlgrid_h_pos {T : ℝ} (hT : 0 < T) (k : ℕ) : 0 < swlgH T k :=
  div_pos hT (by positivity)

/-- Cochrane (2023), §20.2.2, p. 475 (tool): the mesh tends to `0`. -/
theorem swlgrid_h_tendsto (T : ℝ) : Tendsto (swlgH T) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- Cochrane (2023), §20.2.2, p. 475 (tool): `u` lies in the `j`-th cell exactly when
`⌈u/h⌉ = j + 1`. -/
theorem swlgrid_mem_cell_iff {T : ℝ} (hT : 0 < T) (k j : ℕ) (u : ℝ) :
    u ∈ swlgCell T k j ↔ ⌈u / swlgH T k⌉₊ = j + 1 := by
  have hh := swlgrid_h_pos hT k
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero j), swlgCell, Set.mem_Ioc, lt_div_iff₀ hh,
    div_le_iff₀ hh]
  push_cast
  simp

/-- Cochrane (2023), §20.2.2, p. 475 (tool): the grid points `jh`, `j ≤ 2^k`, lie in
`[0, T]`. -/
theorem swlgrid_point_mem {T : ℝ} (hT : 0 < T) {k j : ℕ} (hj : j ≤ 2 ^ k) :
    0 ≤ (j : ℝ) * swlgH T k ∧ (j : ℝ) * swlgH T k ≤ T := by
  have hh := swlgrid_h_pos hT k
  refine ⟨by positivity, ?_⟩
  have hj' : (j : ℝ) ≤ 2 ^ k := by exact_mod_cast hj
  calc (j : ℝ) * swlgH T k ≤ 2 ^ k * swlgH T k := mul_le_mul_of_nonneg_right hj' hh.le
    _ = T := by rw [swlgH]; field_simp

/-- Cochrane (2023), §20.2.2, p. 475 (tool): the cells of the grid lie in `(0, T]`. -/
theorem swlgrid_cell_subset {T : ℝ} (hT : 0 < T) {k j : ℕ} (hj : j < 2 ^ k) :
    swlgCell T k j ⊆ Set.Ioc 0 T := fun u hu => by
  have h1 := swlgrid_point_mem hT hj.le
  have h2 := swlgrid_point_mem hT (Nat.succ_le_of_lt hj)
  push_cast at h2
  exact ⟨h1.1.trans_lt hu.1, hu.2.trans h2.2⟩

/-- Cochrane (2023), §20.2.2, p. 475 (tool): for `u ∈ (0, T]` the index `j(u) = ⌈u/h⌉ − 1`
of its cell is a grid index, and the left end `ℓ(u) = j(u)h` satisfies `u − h ≤ ℓ(u) < u`. -/
theorem swlgrid_index {T : ℝ} (hT : 0 < T) (k : ℕ) {u : ℝ} (hu : u ∈ Set.Ioc 0 T) :
    ⌈u / swlgH T k⌉₊ - 1 < 2 ^ k ∧ u ∈ swlgCell T k (⌈u / swlgH T k⌉₊ - 1) ∧
      u - swlgH T k ≤ ((⌈u / swlgH T k⌉₊ - 1 : ℕ) : ℝ) * swlgH T k ∧
      ((⌈u / swlgH T k⌉₊ - 1 : ℕ) : ℝ) * swlgH T k < u := by
  have hh := swlgrid_h_pos hT k
  have hpos : 0 < ⌈u / swlgH T k⌉₊ := Nat.ceil_pos.2 (div_pos hu.1 hh)
  have hle : ⌈u / swlgH T k⌉₊ ≤ 2 ^ k := by
    refine Nat.ceil_le.2 ((div_le_iff₀ hh).2 ?_)
    rw [swlgH]
    push_cast
    field_simp
    exact hu.2
  have hcell : u ∈ swlgCell T k (⌈u / swlgH T k⌉₊ - 1) :=
    (swlgrid_mem_cell_iff hT k _ u).2 (Nat.sub_add_cancel hpos).symm
  refine ⟨by omega, hcell, ?_, hcell.1⟩
  have h2 := hcell.2
  linarith

/-- Cochrane (2023), §20.2.2, p. 475 (tool): on `(0, T] × Ω`, `φ(u, ω) = 1_{S_{j(u)}}(ω)`. -/
theorem swlgrid_phi_eq {T : ℝ} (hT : 0 < T) (k : ℕ) (S : ℕ → Set Ω) {x : ℝ × Ω}
    (hx : x.1 ∈ Set.Ioc 0 T) :
    swlgPhi T k S x = (S (⌈x.1 / swlgH T k⌉₊ - 1)).indicator (fun _ => (1 : ℝ)) x.2 := by
  obtain ⟨hj, hcell, -, -⟩ := swlgrid_index hT k hx
  unfold swlgPhi
  rw [Finset.sum_eq_single (⌈x.1 / swlgH T k⌉₊ - 1)]
  · by_cases h : x.2 ∈ S (⌈x.1 / swlgH T k⌉₊ - 1)
    · have hm : x ∈ swlgCell T k (⌈x.1 / swlgH T k⌉₊ - 1) ×ˢ S (⌈x.1 / swlgH T k⌉₊ - 1) :=
        ⟨hcell, h⟩
      simp [hm, h]
    · have hm : x ∉ swlgCell T k (⌈x.1 / swlgH T k⌉₊ - 1) ×ˢ S (⌈x.1 / swlgH T k⌉₊ - 1) :=
        fun hm => h hm.2
      simp [hm, h]
  · intro j _ hj'
    have hnot : x.1 ∉ swlgCell T k j := fun hm => by
      have := (swlgrid_mem_cell_iff hT k j x.1).1 hm
      omega
    have hm : x ∉ swlgCell T k j ×ˢ S j := fun hm => hnot hm.1
    simp [hm]
  · intro h
    exact absurd (Finset.mem_range.2 hj) h

/-- Cochrane (2023), §20.2.2, p. 475 (tool): `0 ≤ φ ≤ 1` on `(0, T] × Ω`. -/
theorem swlgrid_phi_mem {T : ℝ} (hT : 0 < T) (k : ℕ) (S : ℕ → Set Ω) {x : ℝ × Ω}
    (hx : x.1 ∈ Set.Ioc 0 T) : 0 ≤ swlgPhi T k S x ∧ swlgPhi T k S x ≤ 1 := by
  rw [swlgrid_phi_eq hT k S hx]
  by_cases h : x.2 ∈ S (⌈x.1 / swlgH T k⌉₊ - 1) <;> simp [h]

/-- Cochrane (2023), §20.2.2, p. 475 (tool): `μ_{0,T}`-almost every `(u, ω)` has
`u ∈ (0, T]`. -/
theorem swlgrid_ae_mem [IsFiniteMeasure P] (T : ℝ) :
    ∀ᵐ x ∂mrepMeasure P 0 T, x.1 ∈ Set.Ioc 0 T := by
  rw [ae_iff]
  have e : {x : ℝ × Ω | ¬ x.1 ∈ Set.Ioc 0 T} = (Set.Ioc 0 T)ᶜ ×ˢ Set.univ := by
    ext x
    simp
  rw [e, mrepMeasure, Measure.prod_prod]
  simp

/-- Cochrane (2023), §20.2.2, p. 475 (tool): `φ` is measurable when the `S_j` are. -/
theorem swlgrid_phi_measurable (T : ℝ) (k : ℕ) {S : ℕ → Set Ω} (hS : ∀ j, MeasurableSet (S j)) :
    Measurable (swlgPhi T k S) := by
  unfold swlgPhi
  refine Finset.measurable_sum _ fun j _ => ?_
  exact measurable_const.indicator (measurableSet_Ioc.prod (hS j))

/-- **Cochrane (2023), §20.2.2, p. 475 (tool): `∫ φ K² dμ_{0,T}` as a sum over cells.** For
`K ∈ L²(μ_{0,T})` and measurable `S_j`,
`∫ φ K² dμ_{0,T} = Σ_j ∫ K² d(Leb_{cell_j} ⊗ P|_{S_j})`. -/
theorem swlgrid_integral_phi [IsFiniteMeasure P] {T : ℝ} (hT : 0 < T) (k : ℕ)
    {S : ℕ → Set Ω} (hS : ∀ j, MeasurableSet (S j)) {K : ℝ → Ω → ℝ}
    (hK : MemLp (Function.uncurry K) 2 (mrepMeasure P 0 T)) :
    ∫ x, swlgPhi T k S x * Function.uncurry K x ^ 2 ∂mrepMeasure P 0 T =
      ∑ j ∈ Finset.range (2 ^ k),
        ∫ x, Function.uncurry K x ^ 2 ∂((volume.restrict (swlgCell T k j)).prod
          (P.restrict (S j))) := by
  have hK2 := hK.integrable_sq
  have hm : ∀ j, MeasurableSet (swlgCell T k j ×ˢ S j) := fun j =>
    measurableSet_Ioc.prod (hS j)
  unfold swlgPhi
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have e1 : (fun x => (swlgCell T k j ×ˢ S j).indicator (fun _ => (1 : ℝ)) x *
        Function.uncurry K x ^ 2) =
        (swlgCell T k j ×ˢ S j).indicator fun x => Function.uncurry K x ^ 2 := by
      funext x
      by_cases h : x ∈ swlgCell T k j ×ˢ S j <;> simp [h]
    rw [e1, integral_indicator (hm j)]
    have hsub := swlgrid_cell_subset hT (Finset.mem_range.1 hj)
    have e2 : (mrepMeasure P 0 T).restrict (swlgCell T k j ×ˢ S j) =
        (volume.restrict (swlgCell T k j)).prod (P.restrict (S j)) := by
      rw [mrepMeasure, ← Measure.prod_restrict,
        Measure.restrict_restrict (show MeasurableSet (swlgCell T k j) from measurableSet_Ioc),
        Set.inter_eq_left.2 hsub]
    rw [e2]
  · intro j _
    refine (hK2.indicator (hm j)).congr (Eventually.of_forall fun x => ?_)
    by_cases h : x ∈ swlgCell T k j ×ˢ S j <;> simp [h]

/-- Cochrane (2023), §20.2.2, p. 475 (tool): **the cell sum as conditional isometries.** For `K`
in the extended class on `[0, T]` and events `S_j` in the completed filtration at the grid times
`jh`, `∫ φ K² dμ_{0,T} = Σ_j ∫_{S_j} (∫_{jh}^{(j+1)h} K dW)² dP`. -/
theorem swlgrid_integral_phi_isom (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {T : ℝ} (hT : 0 < T) (k : ℕ) {S : ℕ → Set Ω}
    (hSm : ∀ j, MeasurableSet (S j))
    (hS : ∀ j : ℕ, j < 2 ^ k → MeasurableSet[augment P 𝓕 ((j : ℝ) * swlgH T k)] (S j))
    {K : ℝ → Ω → ℝ} (hK : MRepIntegrand P 𝓕 K 0 T) :
    ∫ x, swlgPhi T k S x * Function.uncurry K x ^ 2 ∂mrepMeasure P 0 T =
      ∑ j ∈ Finset.range (2 ^ k), ∫ ω in S j,
        mrepInt P 𝓕 W K ((j : ℝ) * swlgH T k) (((j : ℝ) + 1) * swlgH T k) ω ^ 2 ∂P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  rw [swlgrid_integral_phi hT k hSm hK.memLp]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk := Finset.mem_range.1 hj
  have h1 := swlgrid_point_mem hT hjk.le
  have h2 := swlgrid_point_mem hT (Nat.succ_le_of_lt hjk)
  push_cast at h2
  exact (swlisom_cond_isometry_augment hB hW h𝓕 h1.1 (mrep_mono hK h1.1 h2.2) (hS j hjk)).symm

/-- **Cochrane (2023), §20.2.2, p. 475 (tool): an integrand vanishes after its integral is
frozen.** Let `K` be in the extended class on `[0, T]`, `T > 0`, and `ρ` a measurable random
time with `{ρ ≤ r}` in the completed filtration at `r ≥ 0`. If `∫_a^b K dW = 0` a.s. on
`{ρ ≤ a}` for `0 ≤ a ≤ b ≤ T`, then `K = 0` `dt × dP`-a.e. on `{(u, ω) : ρ(ω) < u}`. -/
theorem swlgrid_vanish_after (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {T : ℝ} (hT : 0 < T) {K : ℝ → Ω → ℝ}
    (hK : MRepIntegrand P 𝓕 K 0 T) {ρ : Ω → ℝ} (hρm : Measurable ρ)
    (hρ : ∀ r, 0 ≤ r → MeasurableSet[augment P 𝓕 r] {ω | ρ ω ≤ r})
    (hz : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      ∀ᵐ ω ∂P, ρ ω ≤ a → mrepInt P 𝓕 W K a b ω = 0) :
    ∀ᵐ x ∂mrepMeasure P 0 T, ρ x.2 < x.1 → Function.uncurry K x = 0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set S : ℕ → ℕ → Set Ω := fun k j => {ω | ρ ω ≤ (j : ℝ) * swlgH T k} with hSdef
  have hSm : ∀ k j, MeasurableSet (S k j) := fun k j => measurableSet_le hρm measurable_const
  have hS : ∀ k, ∀ j : ℕ, j < 2 ^ k →
      MeasurableSet[augment P 𝓕 ((j : ℝ) * swlgH T k)] (S k j) :=
    fun k j hj => hρ _ (swlgrid_point_mem hT hj.le).1
  have hK2 := hK.memLp.integrable_sq
  -- every cell sum vanishes
  have hzero : ∀ k, ∫ x, swlgPhi T k (S k) x * Function.uncurry K x ^ 2 ∂mrepMeasure P 0 T
      = 0 := fun k => by
    rw [swlgrid_integral_phi_isom hB hW h𝓕 hT k (hSm k) (hS k) hK]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk := Finset.mem_range.1 hj
    have h1 := swlgrid_point_mem hT hjk.le
    have h2 := swlgrid_point_mem hT (Nat.succ_le_of_lt hjk)
    push_cast at h2
    have hab : (j : ℝ) * swlgH T k ≤ ((j : ℝ) + 1) * swlgH T k := by
      nlinarith [swlgrid_h_pos hT k]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hz _ _ h1.1 hab h2.2] with ω hω hωS
    rw [hω hωS]
    simp
  -- dominated convergence
  set L : ℝ × Ω → ℝ := fun x => {x : ℝ × Ω | ρ x.2 < x.1}.indicator (fun _ => (1 : ℝ)) x *
    Function.uncurry K x ^ 2 with hLdef
  have hLim : ∀ᵐ x ∂mrepMeasure P 0 T, Tendsto (fun k => swlgPhi T k (S k) x *
      Function.uncurry K x ^ 2) atTop (𝓝 (L x)) := by
    filter_upwards [swlgrid_ae_mem T] with x hx
    refine Tendsto.mul_const _ ?_
    by_cases hρu : ρ x.2 < x.1
    · have hev : ∀ᶠ k in atTop, swlgPhi T k (S k) x = 1 := by
        have h0 := (swlgrid_h_tendsto T).eventually (gt_mem_nhds (sub_pos.2 hρu))
        filter_upwards [h0] with k hk
        rw [swlgrid_phi_eq hT k (S k) hx]
        obtain ⟨-, -, hl, -⟩ := swlgrid_index hT k hx
        have hmem : x.2 ∈ S k (⌈x.1 / swlgH T k⌉₊ - 1) := by
          change ρ x.2 ≤ _
          linarith
        simp [hmem]
      have hval : {x : ℝ × Ω | ρ x.2 < x.1}.indicator (fun _ => (1 : ℝ)) x = 1 := by
        simp [hρu]
      rw [hval]
      exact tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm)
    · have hval : {x : ℝ × Ω | ρ x.2 < x.1}.indicator (fun _ => (1 : ℝ)) x = 0 := by
        simp [hρu]
      rw [hval]
      refine tendsto_const_nhds.congr fun k => ?_
      rw [swlgrid_phi_eq hT k (S k) hx]
      obtain ⟨-, -, -, hl⟩ := swlgrid_index hT k hx
      have hnot : x.2 ∉ S k (⌈x.1 / swlgH T k⌉₊ - 1) := by
        change ¬ ρ x.2 ≤ _
        push Not at hρu ⊢
        linarith
      simp [hnot]
  have hdom : ∀ k, ∀ᵐ x ∂mrepMeasure P 0 T,
      ‖swlgPhi T k (S k) x * Function.uncurry K x ^ 2‖ ≤ Function.uncurry K x ^ 2 := fun k => by
    filter_upwards [swlgrid_ae_mem T] with x hx
    obtain ⟨h0, h1⟩ := swlgrid_phi_mem hT k (S k) hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (Function.uncurry K x)]
  have hmeasF : ∀ k, AEStronglyMeasurable (fun x => swlgPhi T k (S k) x *
      Function.uncurry K x ^ 2) (mrepMeasure P 0 T) := fun k =>
    (swlgrid_phi_measurable T k (hSm k)).aestronglyMeasurable.mul hK2.1
  have hT' := tendsto_integral_of_dominated_convergence (fun x => Function.uncurry K x ^ 2)
    hmeasF hK2 hdom hLim
  simp only [hzero] at hT'
  have hL0 : ∫ x, L x ∂mrepMeasure P 0 T = 0 := tendsto_nhds_unique hT' tendsto_const_nhds
  have hLnn : ∀ x, 0 ≤ L x := fun x => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (sq_nonneg _)
  have hLi : Integrable L (mrepMeasure P 0 T) := by
    refine hK2.mono' ((measurable_const.indicator (measurableSet_lt (hρm.comp measurable_snd)
      measurable_fst)).aestronglyMeasurable.mul hK2.1) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hLnn x)]
    by_cases h : ρ x.2 < x.1
    · simp [hLdef, h]
    · simp [hLdef, h, sq_nonneg]
  have hae := (integral_eq_zero_iff_of_nonneg hLnn hLi).1 hL0
  filter_upwards [hae] with x hx hρx
  have : L x = Function.uncurry K x ^ 2 := by simp [hLdef, hρx]
  rw [hx] at this
  exact pow_eq_zero_iff two_ne_zero |>.1 this.symm

/-- **Cochrane (2023), §20.2.2, p. 475 (tool): an integrand vanishes before its integral
moves.** Let `K` be in the extended class on `[0, T]`, `T > 0`, `ρ` a measurable random time with
`{r < ρ}` in the completed filtration at `r ≥ 0`, and `D` a process with continuous paths,
measurable sections and `|D_t| ≤ B` for `t ≥ 0`, vanishing on `[0, ρ]`, with
`∫_a^b K dW = D_b − D_a` a.s. for `0 ≤ a ≤ b ≤ T`. Then `K = 0` `dt × dP`-a.e. on
`{(u, ω) : u ≤ ρ(ω)}`. -/
theorem swlgrid_vanish_before (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {T : ℝ} (hT : 0 < T) {K : ℝ → Ω → ℝ}
    (hK : MRepIntegrand P 𝓕 K 0 T) {ρ : Ω → ℝ} (hρm : Measurable ρ)
    (hρ : ∀ r, 0 ≤ r → MeasurableSet[augment P 𝓕 r] {ω | r < ρ ω}) {D : ℝ → Ω → ℝ}
    (hDc : ∀ ω, Continuous fun t => D t ω) (hDm : ∀ t, Measurable (D t)) {Bd : ℝ}
    (hDb : ∀ t ω, 0 ≤ t → |D t ω| ≤ Bd) (hD0 : ∀ t ω, 0 ≤ t → t ≤ ρ ω → D t ω = 0)
    (hDI : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      mrepInt P 𝓕 W K a b =ᵐ[P] fun ω => D b ω - D a ω) :
    ∀ᵐ x ∂mrepMeasure P 0 T, x.1 ≤ ρ x.2 → Function.uncurry K x = 0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set S : ℕ → ℕ → Set Ω := fun k j => {ω | (j : ℝ) * swlgH T k < ρ ω} with hSdef
  have hSm : ∀ k j, MeasurableSet (S k j) := fun k j => measurableSet_lt measurable_const hρm
  have hS : ∀ k, ∀ j : ℕ, j < 2 ^ k →
      MeasurableSet[augment P 𝓕 ((j : ℝ) * swlgH T k)] (S k j) :=
    fun k j hj => hρ _ (swlgrid_point_mem hT hj.le).1
  have hK2 := hK.memLp.integrable_sq
  -- the cell sums are `∫ ψ_k dP`
  set ψ : ℕ → Ω → ℝ := fun k ω => ∑ j ∈ Finset.range (2 ^ k),
    (S k j).indicator (fun ω => D (((j : ℝ) + 1) * swlgH T k) ω ^ 2) ω with hψdef
  have hcell : ∀ k, ∫ x, swlgPhi T k (S k) x * Function.uncurry K x ^ 2 ∂mrepMeasure P 0 T
      = ∫ ω, ψ k ω ∂P := fun k => by
    rw [swlgrid_integral_phi_isom hB hW h𝓕 hT k (hSm k) (hS k) hK, hψdef,
      integral_finsetSum]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjk := Finset.mem_range.1 hj
      have h1 := swlgrid_point_mem hT hjk.le
      have h2 := swlgrid_point_mem hT (Nat.succ_le_of_lt hjk)
      push_cast at h2
      have hab : (j : ℝ) * swlgH T k ≤ ((j : ℝ) + 1) * swlgH T k := by
        nlinarith [swlgrid_h_pos hT k]
      rw [integral_indicator (hSm k j)]
      refine setIntegral_congr_ae (hSm k j) ?_
      filter_upwards [hDI _ _ h1.1 hab h2.2] with ω hω hωS
      rw [hω, hD0 _ ω h1.1 (le_of_lt hωS), sub_zero]
    · intro j _
      refine (Integrable.of_bound (C := Bd ^ 2) ?_ (Eventually.of_forall fun ω => ?_)).indicator
        (hSm k j)
      · exact ((hDm _).pow_const 2).aestronglyMeasurable
      · have h := hDb (((j : ℝ) + 1) * swlgH T k) ω
          (mul_nonneg (by positivity) (swlgrid_h_pos hT k).le)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [abs_nonneg (D (((j : ℝ) + 1) * swlgH T k) ω), sq_abs (D (((j : ℝ) + 1) *
          swlgH T k) ω)]
  -- `ψ_k(ω) ≤ D(c_k)²` with `c_k → ρ(ω)`
  have hψle : ∀ k ω, 0 < ρ ω → ψ k ω ≤ D (⌈ρ ω / swlgH T k⌉₊ * swlgH T k) ω ^ 2 := by
    intro k ω hρ0
    have hpos : 0 < ⌈ρ ω / swlgH T k⌉₊ := Nat.ceil_pos.2 (div_pos hρ0 (swlgrid_h_pos hT k))
    have hterm : ∀ j ∈ Finset.range (2 ^ k), (S k j).indicator
        (fun ω => D (((j : ℝ) + 1) * swlgH T k) ω ^ 2) ω ≤
        if j = ⌈ρ ω / swlgH T k⌉₊ - 1 then D (⌈ρ ω / swlgH T k⌉₊ * swlgH T k) ω ^ 2 else 0 := by
      intro j _
      by_cases hωS : ω ∈ S k j
      · rw [Set.indicator_of_mem hωS]
        by_cases hj : j = ⌈ρ ω / swlgH T k⌉₊ - 1
        · simp only [hj, ↓reduceIte]
          have e : (((⌈ρ ω / swlgH T k⌉₊ - 1 : ℕ) : ℝ) + 1) = (⌈ρ ω / swlgH T k⌉₊ : ℝ) := by
            rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hpos.ne'), Nat.cast_one]
            ring
          rw [e]
        · simp only [hj, ↓reduceIte]
          have hnot : ρ ω ∉ swlgCell T k j := fun hm => by
            have := (swlgrid_mem_cell_iff hT k j (ρ ω)).1 hm
            omega
          have hgt : ((j : ℝ) + 1) * swlgH T k ≤ ρ ω := by
            by_contra hc
            push Not at hc
            exact hnot ⟨hωS, hc.le⟩
          rw [hD0 _ ω (mul_nonneg (by positivity) (swlgrid_h_pos hT k).le) hgt]
          simp
      · rw [Set.indicator_of_notMem hωS]
        split_ifs <;> simp [sq_nonneg]
    calc ψ k ω ≤ ∑ j ∈ Finset.range (2 ^ k), (if j = ⌈ρ ω / swlgH T k⌉₊ - 1 then
          D (⌈ρ ω / swlgH T k⌉₊ * swlgH T k) ω ^ 2 else 0) := Finset.sum_le_sum hterm
      _ ≤ D (⌈ρ ω / swlgH T k⌉₊ * swlgH T k) ω ^ 2 := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> simp [sq_nonneg]
  have hψnn : ∀ k ω, 0 ≤ ψ k ω := fun k ω =>
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hψ0 : ∀ k ω, ρ ω ≤ 0 → ψ k ω = 0 := fun k ω hρ0 => Finset.sum_eq_zero fun j _ => by
    refine Set.indicator_of_notMem (fun h => ?_) _
    change (j : ℝ) * swlgH T k < ρ ω at h
    have h0 : 0 ≤ (j : ℝ) * swlgH T k := mul_nonneg (Nat.cast_nonneg j) (swlgrid_h_pos hT k).le
    linarith
  have hψlim : ∀ ω, Tendsto (fun k => ψ k ω) atTop (𝓝 0) := by
    intro ω
    rcases le_or_gt (ρ ω) 0 with hρ0 | hρ0
    · exact tendsto_const_nhds.congr fun k => (hψ0 k ω hρ0).symm
    · have hc : Tendsto (fun k => (⌈ρ ω / swlgH T k⌉₊ : ℝ) * swlgH T k) atTop (𝓝 (ρ ω)) := by
        have hup : Tendsto (fun k => ρ ω + swlgH T k) atTop (𝓝 (ρ ω)) := by
          simpa using (tendsto_const_nhds (x := ρ ω)).add (swlgrid_h_tendsto T)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => ?_)
          (fun k => ?_)
        · have := Nat.le_ceil (ρ ω / swlgH T k)
          have hh := swlgrid_h_pos hT k
          have e : ρ ω = ρ ω / swlgH T k * swlgH T k := by field_simp
          nlinarith
        · have hh := swlgrid_h_pos hT k
          have := Nat.ceil_lt_add_one (div_nonneg hρ0.le hh.le)
          have e : ρ ω = ρ ω / swlgH T k * swlgH T k := by field_simp
          nlinarith
      have hD : Tendsto (fun k => D ((⌈ρ ω / swlgH T k⌉₊ : ℝ) * swlgH T k) ω ^ 2) atTop
          (𝓝 (D (ρ ω) ω ^ 2)) := (((hDc ω).tendsto (ρ ω)).comp hc).pow 2
      rw [hD0 (ρ ω) ω hρ0.le le_rfl] at hD
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hD
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD
        (fun k => hψnn k ω) (fun k => hψle k ω hρ0)
  have hψint : Tendsto (fun k => ∫ ω, ψ k ω ∂P) atTop (𝓝 0) := by
    have hbd : ∀ k ω, ψ k ω ≤ Bd ^ 2 := fun k ω => by
      rcases le_or_gt (ρ ω) 0 with hρ0 | hρ0
      · rw [hψ0 k ω hρ0]
        exact sq_nonneg _
      · refine (hψle k ω hρ0).trans ?_
        have h := hDb ((⌈ρ ω / swlgH T k⌉₊ : ℝ) * swlgH T k) ω
          (mul_nonneg (Nat.cast_nonneg _) (swlgrid_h_pos hT k).le)
        nlinarith [abs_nonneg (D ((⌈ρ ω / swlgH T k⌉₊ : ℝ) * swlgH T k) ω),
          sq_abs (D ((⌈ρ ω / swlgH T k⌉₊ : ℝ) * swlgH T k) ω)]
    have hψm : ∀ k, AEStronglyMeasurable (ψ k) P := fun k =>
      (Finset.measurable_sum _ fun j _ => ((hDm _).pow_const 2).indicator
        (hSm k j)).aestronglyMeasurable
    have := tendsto_integral_of_dominated_convergence (fun _ => Bd ^ 2) hψm
      (integrable_const _) (fun k => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hψnn k ω)]
        exact hbd k ω) (Eventually.of_forall hψlim)
    simpa using this
  -- dominated convergence on `μ_{0,T}`
  set L : ℝ × Ω → ℝ := fun x => {x : ℝ × Ω | x.1 ≤ ρ x.2}.indicator (fun _ => (1 : ℝ)) x *
    Function.uncurry K x ^ 2 with hLdef
  have hLim : ∀ᵐ x ∂mrepMeasure P 0 T, Tendsto (fun k => swlgPhi T k (S k) x *
      Function.uncurry K x ^ 2) atTop (𝓝 (L x)) := by
    filter_upwards [swlgrid_ae_mem T] with x hx
    refine Tendsto.mul_const _ ?_
    by_cases hρu : x.1 ≤ ρ x.2
    · have hval : {x : ℝ × Ω | x.1 ≤ ρ x.2}.indicator (fun _ => (1 : ℝ)) x = 1 := by
        simp [hρu]
      rw [hval]
      refine tendsto_const_nhds.congr fun k => ?_
      rw [swlgrid_phi_eq hT k (S k) hx]
      obtain ⟨-, -, -, hl⟩ := swlgrid_index hT k hx
      have hmem : x.2 ∈ S k (⌈x.1 / swlgH T k⌉₊ - 1) := by
        change _ < ρ x.2
        linarith
      simp [hmem]
    · have hval : {x : ℝ × Ω | x.1 ≤ ρ x.2}.indicator (fun _ => (1 : ℝ)) x = 0 := by
        simp [hρu]
      push Not at hρu
      have hev : ∀ᶠ k in atTop, swlgPhi T k (S k) x = 0 := by
        have h0 := (swlgrid_h_tendsto T).eventually (gt_mem_nhds (sub_pos.2 hρu))
        filter_upwards [h0] with k hk
        rw [swlgrid_phi_eq hT k (S k) hx]
        obtain ⟨-, -, hl, -⟩ := swlgrid_index hT k hx
        have hnot : x.2 ∉ S k (⌈x.1 / swlgH T k⌉₊ - 1) := by
          change ¬ _ < ρ x.2
          push Not
          linarith
        simp [hnot]
      rw [hval]
      exact tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm)
  have hdom : ∀ k, ∀ᵐ x ∂mrepMeasure P 0 T,
      ‖swlgPhi T k (S k) x * Function.uncurry K x ^ 2‖ ≤ Function.uncurry K x ^ 2 := fun k => by
    filter_upwards [swlgrid_ae_mem T] with x hx
    obtain ⟨h0, h1⟩ := swlgrid_phi_mem hT k (S k) hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (Function.uncurry K x)]
  have hmeasF : ∀ k, AEStronglyMeasurable (fun x => swlgPhi T k (S k) x *
      Function.uncurry K x ^ 2) (mrepMeasure P 0 T) := fun k =>
    (swlgrid_phi_measurable T k (hSm k)).aestronglyMeasurable.mul hK2.1
  have hT' := tendsto_integral_of_dominated_convergence (fun x => Function.uncurry K x ^ 2)
    hmeasF hK2 hdom hLim
  simp only [hcell] at hT'
  have hL0 : ∫ x, L x ∂mrepMeasure P 0 T = 0 := tendsto_nhds_unique hT' hψint
  have hLnn : ∀ x, 0 ≤ L x := fun x => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (sq_nonneg _)
  have hLi : Integrable L (mrepMeasure P 0 T) := by
    refine hK2.mono' ((measurable_const.indicator (measurableSet_le measurable_fst
      (hρm.comp measurable_snd))).aestronglyMeasurable.mul hK2.1)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hLnn x)]
    by_cases h : x.1 ≤ ρ x.2
    · simp [hLdef, h]
    · simp [hLdef, h, sq_nonneg]
  have hae := (integral_eq_zero_iff_of_nonneg hLnn hLi).1 hL0
  filter_upwards [hae] with x hx hρx
  have : L x = Function.uncurry K x ^ 2 := by simp [hLdef, hρx]
  rw [hx] at this
  exact pow_eq_zero_iff two_ne_zero |>.1 this.symm

end Cochrane.ZeroBound.TidyR11StochWerningLocalGrid
