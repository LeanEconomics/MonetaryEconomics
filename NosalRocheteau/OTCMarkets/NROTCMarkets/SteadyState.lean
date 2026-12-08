/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NROTCMarkets.Valuation

/-!
# The steady state of the over-the-counter market

Nosal and Rocheteau (2011), Chapter 12, Section 12.2, pp. 323–326, eqs. (12.2), (12.15)–(12.20).

State `ij` means: holding `k_i` (chosen when last rebalancing as type `i`), current type `j`.

* **Flow balance (12.15)–(12.18).** For `σ > 0` the distribution (12.17)–(12.18) is the unique
  solution of (12.15)–(12.16) with total mass one (`flowBalance_iff`); its marginals are `π`
  (`nss_row_sum`, `nss_col_sum`) and it is symmetric (`nss_symm`).
* **Comparative statics in `σ`.** `∂n_ij/∂σ = −δπ_iπ_j/(σ + δ)² < 0` for `i ≠ j`
  (`hasDerivAt_nss_offdiag`); `∂n_ii/∂σ = δπ_i(1 − π_i)/(σ + δ)²`, positive iff `π_i < 1`
  (`hasDerivAt_nss_diag`, `deriv_nss_diag_pos_iff`). With a single type it is `0`
  (`nss_diag_const_of_subsingleton`): the book's "`∂n_ii/∂σ > 0`" needs at least two types.
* **Market clearing (12.19) and the price.** `Σ_ij n_ij k_i = Σ_i π_i k_i` (`clearing_1219`);
  aggregate demand `Σ_i π_i f̄_i'⁻¹(rp)` is continuous and strictly decreasing from `∞` to `0`
  (`aggDemand_strictAntiOn`, `aggDemand_continuousOn`, `tendsto_aggDemand_zero`,
  `tendsto_aggDemand_atTop`), so there is a unique market-clearing price for every `K > 0`
  (`existsUnique_clearing`, `steadyState_existsUnique`).
* **Frictionless limit (12.20).** For `θ < 1`, as `σ → ∞`: `k_i → f_i'⁻¹(rp)`
  (`tendsto_demand_sigma`), the price converges to the Walrasian price solving
  `Σ_i π_i f_i'⁻¹(rp) = K` (`tendsto_price_sigma`), equilibrium holdings converge
  (`tendsto_eqDemand_sigma`), fees vanish (`tendsto_fee_sigma`), `n_ii → π_i`, `n_ij → 0`
  (`tendsto_nss_diag`, `tendsto_nss_offdiag`). At `θ = 1` fees do not depend on `σ` and stay
  positive off the target (`fee_theta_one_const`, `not_tendsto_fee_theta_one`): the book's
  limits need `θ < 1`.
* **Dealers' value (12.2)** in the steady state (`dealerValue`, `dealerValue_nonneg`).
-/

namespace NosalRocheteau.OTCMarkets.SteadyState

open Filter Topology NosalRocheteau.OTCMarkets.Valuation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Econ ι)

/-! ### Flow balance (12.15)–(12.18) -/

/-- Nosal and Rocheteau (2011), p. 323, eqs. (12.15)–(12.16): the steady-state flow balance of
the measures `n_ij` of investors holding `k_i` with current type `j`. -/
def FlowBalance (σ : ℝ) (n : ι → ι → ℝ) : Prop :=
  (∀ i j, j ≠ i → E.δ * E.π j * ∑ k ∈ Finset.univ.erase j, n i k -
      E.δ * (1 - E.π j) * n i j - σ * n i j = 0) ∧
    ∀ i, σ * ∑ k ∈ Finset.univ.erase i, n k i + E.δ * E.π i * ∑ k ∈ Finset.univ.erase i, n i k -
      E.δ * (1 - E.π i) * n i i = 0

/-- Nosal and Rocheteau (2011), p. 324, eqs. (12.17)–(12.18): `n_ij = δπ_iπ_j/(σ + δ)` for
`j ≠ i` and `n_ii = (δπ_i² + σπ_i)/(σ + δ)`. -/
noncomputable def nss (σ : ℝ) (i j : ι) : ℝ :=
  if i = j then (E.δ * E.π i ^ 2 + σ * E.π i) / (σ + E.δ) else E.δ * E.π i * E.π j / (σ + E.δ)

/-- Nosal and Rocheteau (2011), p. 325: the row sums `n_i· = Σ_j n_ij`. -/
def rowSum (n : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, n i j

/-- Nosal and Rocheteau (2011), p. 325: the column sums `n_·j = Σ_i n_ij`. -/
def colSum (n : ι → ι → ℝ) (j : ι) : ℝ := ∑ i, n i j

/-- Nosal and Rocheteau (2011), p. 323, eqs. (12.15)–(12.16): `Σ_{k ≠ i} x_k = Σ_k x_k − x_i`. -/
theorem sum_erase_eq (x : ι → ℝ) (i : ι) :
    ∑ k ∈ Finset.univ.erase i, x k = ∑ k, x k - x i := by
  rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)]
  ring

/-- Nosal and Rocheteau (2011), pp. 323–324, eqs. (12.15)–(12.16) rewritten with row and column
sums: `(σ + δ) n_ij = δπ_j n_i·` for `j ≠ i` and `(σ + δ) n_ii = σ n_·i + δπ_i n_i·`. -/
theorem flowBalance_iff_sums (σ : ℝ) (n : ι → ι → ℝ) :
    FlowBalance E σ n ↔ (∀ i j, j ≠ i → (σ + E.δ) * n i j = E.δ * E.π j * rowSum n i) ∧
      ∀ i, (σ + E.δ) * n i i = σ * colSum n i + E.δ * E.π i * rowSum n i := by
  unfold FlowBalance rowSum colSum
  simp only [sum_erase_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j hij => by linarith [h1 i j hij], fun i => by linarith [h2 i]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j hij => by linarith [h1 i j hij], fun i => by linarith [h2 i]⟩

/-- Nosal and Rocheteau (2011), p. 323: `Σ_{k ≠ i} π_k = 1 − π_i`. -/
theorem sum_erase_pi (i : ι) : ∑ k ∈ Finset.univ.erase i, E.π k = 1 - E.π i := by
  rw [sum_erase_eq, E.π_sum]

/-- Nosal and Rocheteau (2011), p. 325: the rows of (12.17)–(12.18) sum to `π_i`. -/
theorem nss_row_sum {σ : ℝ} (hσ : 0 ≤ σ) (i : ι) : rowSum (nss E σ) i = E.π i := by
  have hd : σ + E.δ ≠ 0 := by have := E.δ_pos; positivity
  unfold rowSum
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have h : ∑ j ∈ Finset.univ.erase i, nss E σ i j =
      ∑ j ∈ Finset.univ.erase i, E.δ * E.π i / (σ + E.δ) * E.π j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : i ≠ j := fun h => (Finset.ne_of_mem_erase hj) h.symm
    simp only [nss, hji, ↓reduceIte]
    ring
  rw [h, ← Finset.mul_sum, sum_erase_pi]
  simp only [nss, ↓reduceIte]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 325: the distribution (12.17)–(12.18) is symmetric,
`n_ij = n_ji`. -/
theorem nss_symm (σ : ℝ) (i j : ι) : nss E σ i j = nss E σ j i := by
  by_cases h : i = j
  · rw [h]
  · simp only [nss, h, Ne.symm h, ↓reduceIte]
    ring

/-- Nosal and Rocheteau (2011), p. 325: the columns of (12.17)–(12.18) sum to `π_j`. -/
theorem nss_col_sum {σ : ℝ} (hσ : 0 ≤ σ) (j : ι) : colSum (nss E σ) j = E.π j := by
  unfold colSum
  simp only [nss_symm E σ _ j]
  exact nss_row_sum E hσ j

/-- Nosal and Rocheteau (2011), pp. 323–324, eqs. (12.15)–(12.18): for `σ > 0`, a family `n`
satisfies the flow balance (12.15)–(12.16) and has total mass one iff it is (12.17)–(12.18):
the steady-state distribution exists and is unique. -/
theorem flowBalance_iff {σ : ℝ} (hσ : 0 < σ) (n : ι → ι → ℝ) :
    (FlowBalance E σ n ∧ ∑ i, ∑ j, n i j = 1) ↔ n = nss E σ := by
  have hδ := E.δ_pos
  have hd : σ + E.δ ≠ 0 := by positivity
  constructor
  · rintro ⟨hf, htot⟩
    obtain ⟨h1, h2⟩ := (flowBalance_iff_sums E σ n).1 hf
    have hoff : ∀ i j, j ≠ i → n i j = E.δ * E.π j * rowSum n i / (σ + E.δ) := by
      intro i j hij; rw [eq_div_iff hd]; linarith [h1 i j hij]
    have hrow : ∀ i, rowSum n i = n i i + E.δ * rowSum n i * (1 - E.π i) / (σ + E.δ) := by
      intro i
      conv_lhs => rw [rowSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      rw [← sum_erase_pi E i, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hoff i j (Finset.ne_of_mem_erase hj)]
      ring
    have hRC : ∀ i, rowSum n i = colSum n i := by
      intro i
      have e1 := hrow i
      have e2 := h2 i
      field_simp at e1
      have : σ * rowSum n i = σ * colSum n i := by nlinarith
      exact mul_left_cancel₀ hσ.ne' this
    have htotR : ∑ i, rowSum n i = 1 := htot
    have hcol : ∀ j, colSum n j = n j j + E.δ * E.π j * (1 - rowSum n j) / (σ + E.δ) := by
      intro j
      conv_lhs => rw [colSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      rw [← htotR, ← sum_erase_eq, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hoff i j (fun h => Finset.ne_of_mem_erase hi h.symm)]
    have hC : ∀ j, colSum n j = E.π j := by
      intro j
      have e1 := hcol j
      have e2 := h2 j
      rw [← hRC j] at e1 e2
      field_simp at e1
      have : E.δ * rowSum n j = E.δ * E.π j := by nlinarith
      rw [← hRC j]
      exact mul_left_cancel₀ hδ.ne' this
    have hR : ∀ i, rowSum n i = E.π i := fun i => (hRC i).trans (hC i)
    funext i j
    by_cases hij : i = j
    · subst hij
      simp only [nss, ↓reduceIte]
      rw [eq_div_iff hd]
      have := h2 i
      rw [hR i, hC i] at this
      linarith
    · simp only [nss, hij, ↓reduceIte]
      rw [hoff i j (Ne.symm hij), hR i]
      ring
  · rintro rfl
    refine ⟨(flowBalance_iff_sums E σ _).2 ⟨fun i j hij => ?_, fun i => ?_⟩, ?_⟩
    · rw [nss_row_sum E hσ.le]
      simp only [nss, Ne.symm hij, ↓reduceIte]
      field_simp
    · rw [nss_row_sum E hσ.le, nss_col_sum E hσ.le]
      simp only [nss, ↓reduceIte]
      field_simp
      ring
    · have : ∀ i, ∑ j, nss E σ i j = E.π i := fun i => nss_row_sum E hσ.le i
      simp only [this, E.π_sum]

/-! ### Comparative statics and limits of the distribution in `σ` -/

/-- Nosal and Rocheteau (2011), p. 325: for `i ≠ j`,
`∂n_ij/∂σ = −δπ_iπ_j/(σ + δ)² < 0`. -/
theorem hasDerivAt_nss_offdiag {i j : ι} (hij : i ≠ j) {σ : ℝ} (hσ : 0 ≤ σ) :
    HasDerivAt (fun σ => nss E σ i j) (-(E.δ * E.π i * E.π j) / (σ + E.δ) ^ 2) σ ∧
      -(E.δ * E.π i * E.π j) / (σ + E.δ) ^ 2 < 0 := by
  have hδ := E.δ_pos
  have hd : σ + E.δ ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · have h := ((hasDerivAt_id' σ).add_const E.δ).inv hd
    have h2 := h.const_mul (E.δ * E.π i * E.π j)
    convert h2 using 1
    · funext x; simp only [nss, hij, ↓reduceIte, div_eq_mul_inv, Pi.inv_apply]
    · field_simp
  · have := E.π_pos i
    have := E.π_pos j
    have : 0 < (σ + E.δ) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by nlinarith [mul_pos (mul_pos hδ (E.π_pos i)) (E.π_pos j)])
      this

/-- Nosal and Rocheteau (2011), p. 325: `∂n_ii/∂σ = δπ_i(1 − π_i)/(σ + δ)²`. -/
theorem hasDerivAt_nss_diag (i : ι) {σ : ℝ} (hσ : 0 ≤ σ) :
    HasDerivAt (fun σ => nss E σ i i) (E.δ * E.π i * (1 - E.π i) / (σ + E.δ) ^ 2) σ := by
  have hδ := E.δ_pos
  have hd : σ + E.δ ≠ 0 := by positivity
  have heq : (fun σ => nss E σ i i) =ᶠ[𝓝 σ]
      fun σ => E.π i - E.δ * E.π i * (1 - E.π i) * (σ + E.δ)⁻¹ := by
    filter_upwards [Ioi_mem_nhds (by linarith : -E.δ < σ)] with x hx
    have hx' : x + E.δ ≠ 0 := by have : -E.δ < x := hx; linarith
    simp only [nss, ↓reduceIte]
    field_simp
    ring
  have h := (((hasDerivAt_id' σ).add_const E.δ).inv hd).const_mul (E.δ * E.π i * (1 - E.π i))
  have h3 := (hasDerivAt_const σ (E.π i)).sub h
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  convert h3 using 1
  field_simp
  ring

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325: `∂n_ii/∂σ > 0` iff `π_i < 1`, i.e. iff some other type
has positive probability. -/
theorem deriv_nss_diag_pos_iff (i : ι) {σ : ℝ} (hσ : 0 ≤ σ) :
    0 < E.δ * E.π i * (1 - E.π i) / (σ + E.δ) ^ 2 ↔ E.π i < 1 := by
  have hδ := E.δ_pos
  have hπ := E.π_pos i
  have : 0 < (σ + E.δ) ^ 2 := by positivity
  rw [div_pos_iff_of_pos_right this]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    nlinarith [mul_pos hδ hπ]
  · intro h
    have : 0 < 1 - E.π i := by linarith
    positivity

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325: with at least two types every `π_i < 1`. -/
theorem pi_lt_one_of_ne {i j : ι} (hij : i ≠ j) : E.π i < 1 := by
  classical
  have h := sum_erase_pi E i
  have hj : E.π j ≤ ∑ k ∈ Finset.univ.erase i, E.π k :=
    Finset.single_le_sum (fun k _ => (E.π_pos k).le) (Finset.mem_erase.mpr ⟨Ne.symm hij,
      Finset.mem_univ j⟩)
  linarith [E.π_pos j]

/-- Nosal and Rocheteau (2011), p. 325 (correction): with a single type, `n_ii = 1` for every
`σ`, so `∂n_ii/∂σ = 0`: "`∂n_ii/∂σ > 0`" needs at least two types. -/
theorem nss_diag_const_of_subsingleton [Subsingleton ι] (i : ι) {σ : ℝ} (hσ : 0 ≤ σ) :
    nss E σ i i = 1 ∧ HasDerivAt (fun σ => nss E σ i i) 0 σ := by
  have hπ : E.π i = 1 := by
    have h := E.π_sum
    rw [Finset.sum_eq_single i (fun b _ hb => absurd (Subsingleton.elim b i) hb)
      (fun h => absurd (Finset.mem_univ i) h)] at h
    exact h
  have h := hasDerivAt_nss_diag E i hσ
  rw [hπ, sub_self, mul_zero, zero_div] at h
  refine ⟨?_, h⟩
  have hd : σ + E.δ ≠ 0 := by have := E.δ_pos; positivity
  simp only [nss, ↓reduceIte, hπ]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 326: as `σ → ∞`, `n_ii → π_i`. -/
theorem tendsto_nss_diag (i : ι) : Tendsto (fun σ => nss E σ i i) atTop (𝓝 (E.π i)) := by
  have hδ := E.δ_pos
  have hinv : Tendsto (fun σ => (σ + E.δ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h := (tendsto_const_nhds (x := E.π i)).sub (hinv.const_mul (E.δ * E.π i * (1 - E.π i)))
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with σ hσ
  have hd : σ + E.δ ≠ 0 := by positivity
  simp only [nss, ↓reduceIte]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 326: as `σ → ∞`, `n_ij → 0` for `j ≠ i`. -/
theorem tendsto_nss_offdiag {i j : ι} (hij : i ≠ j) :
    Tendsto (fun σ => nss E σ i j) atTop (𝓝 0) := by
  have hinv : Tendsto (fun σ => (σ + E.δ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h := hinv.const_mul (E.δ * E.π i * E.π j)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun σ => ?_)
  simp only [nss, hij, ↓reduceIte, div_eq_mul_inv]

/-! ### Market clearing (12.19) -/

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325, eq. (12.19): if the rows sum to `π_i`,
`Σ_ij n_ij k_i = Σ_i π_i k_i`, so market clearing `Σ_ij n_ij k_i = K` is `Σ_i π_i k_i = K`. -/
theorem clearing_1219 (n : ι → ι → ℝ) (hrow : ∀ i, rowSum n i = E.π i) (k : ι → ℝ) :
    ∑ i, ∑ j, n i j * k i = ∑ i, E.π i * k i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, ← hrow i, rowSum]

/-- Nosal and Rocheteau (2011), p. 325: aggregate demand `Σ_i π_i (G_i)⁻¹(rp)` for marginal
products `G_i` (here `f̄_i'`, or `f_i'` in the frictionless limit). -/
noncomputable def aggDemand (G : ι → ℝ → ℝ) (p : ℝ) : ℝ := ∑ i, E.π i * margInv (G i) (E.r * p)

variable {E}

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325: aggregate demand is strictly decreasing in `p > 0`. -/
theorem aggDemand_strictAntiOn [Nonempty ι] {G : ι → ℝ → ℝ} (hG : ∀ i, IsMarginal (G i)) :
    StrictAntiOn (aggDemand E G) (Set.Ioi 0) := by
  intro p1 hp1 p2 hp2 hlt
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  exact mul_lt_mul_of_pos_left (margInv_strictAntiOn (hG i)
    (Set.mem_Ioi.mpr (mul_pos E.r_pos hp1)) (Set.mem_Ioi.mpr (mul_pos E.r_pos hp2))
    (mul_lt_mul_of_pos_left hlt E.r_pos)) (E.π_pos i)

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325: aggregate demand is continuous in `p > 0`. -/
theorem aggDemand_continuousOn {G : ι → ℝ → ℝ} (hG : ∀ i, IsMarginal (G i)) :
    ContinuousOn (aggDemand E G) (Set.Ioi 0) := by
  unfold aggDemand
  refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
  exact (margInv_continuousOn (hG i)).comp (continuousOn_const.mul continuousOn_id)
    fun p hp => Set.mem_Ioi.mpr (mul_pos E.r_pos hp)

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325: aggregate demand tends to `∞` as `p → 0⁺`. -/
theorem tendsto_aggDemand_zero [Nonempty ι] {G : ι → ℝ → ℝ} (hG : ∀ i, IsMarginal (G i)) :
    Tendsto (aggDemand E G) (𝓝[>] 0) atTop := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hrp : Tendsto (fun p => E.r * p) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := ((tendsto_id (x := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).const_mul E.r
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact mul_pos E.r_pos hp
  have h1 := ((tendsto_margInv_zero (hG i0)).comp hrp).const_mul_atTop (E.π_pos i0)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact Finset.single_le_sum (f := fun i => E.π i * margInv (G i) (E.r * p))
    (fun i _ => (mul_pos (E.π_pos i) (margInv_spec (hG i) (mul_pos E.r_pos hp)).1).le)
    (Finset.mem_univ i0)

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325: aggregate demand tends to `0` as `p → ∞`. -/
theorem tendsto_aggDemand_atTop {G : ι → ℝ → ℝ} (hG : ∀ i, IsMarginal (G i)) :
    Tendsto (aggDemand E G) atTop (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    ((tendsto_margInv_atTop (hG i)).comp (tendsto_id.const_mul_atTop E.r_pos)).const_mul (E.π i)
  simp only [mul_zero, Finset.sum_const_zero] at h
  exact h

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325: for every `K > 0` there is a unique price `p > 0` with
`Σ_i π_i (G_i)⁻¹(rp) = K`. -/
theorem existsUnique_clearing [Nonempty ι] {G : ι → ℝ → ℝ} (hG : ∀ i, IsMarginal (G i))
    {K : ℝ} (hK : 0 < K) : ∃! p, 0 < p ∧ aggDemand E G p = K := by
  obtain ⟨a, ha, ha0⟩ := ((tendsto_aggDemand_zero (E := E) hG).eventually
    (eventually_gt_atTop K)).and self_mem_nhdsWithin |>.exists
  obtain ⟨b, hb, hab⟩ := ((tendsto_aggDemand_atTop (E := E) hG).eventually
    (gt_mem_nhds hK)).and (eventually_gt_atTop a) |>.exists
  have ha0' : 0 < a := ha0
  have hcont : ContinuousOn (aggDemand E G) (Set.Icc a b) :=
    (aggDemand_continuousOn hG).mono fun x hx => lt_of_lt_of_le ha0' hx.1
  obtain ⟨c, hc, hDc⟩ := intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
  refine ⟨c, ⟨lt_of_lt_of_le ha0' hc.1, hDc⟩, ?_⟩
  rintro y ⟨hy, hDy⟩
  exact (aggDemand_strictAntiOn hG).injOn hy (lt_of_lt_of_le ha0' hc.1) (hDy.trans hDc.symm)

variable (E) in
open Classical in
/-- Nosal and Rocheteau (2011), p. 325: the market-clearing price (the unique `p > 0` with
`Σ_i π_i (G_i)⁻¹(rp) = K` when it exists; `0` otherwise). -/
noncomputable def clearingPrice (G : ι → ℝ → ℝ) (K : ℝ) : ℝ :=
  if h : ∃ p, 0 < p ∧ aggDemand E G p = K then Classical.choose h else 0

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 325: the market-clearing price is positive and clears the
market. -/
theorem clearingPrice_spec [Nonempty ι] {G : ι → ℝ → ℝ} (hG : ∀ i, IsMarginal (G i)) {K : ℝ}
    (hK : 0 < K) : 0 < clearingPrice E G K ∧ aggDemand E G (clearingPrice E G K) = K := by
  have h := (existsUnique_clearing (E := E) hG hK).exists
  simp only [clearingPrice, h, ↓reduceDIte]
  exact Classical.choose_spec h

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 326 (continuity of the price in the marginal products): if
`G a → G∞` pointwise on `(0, ∞)`, then the market-clearing prices converge. -/
theorem tendsto_clearingPrice [Nonempty ι] {α : Type*} {l : Filter α} {G : α → ι → ℝ → ℝ}
    {Ginf : ι → ℝ → ℝ} (hG : ∀ᶠ a in l, ∀ i, IsMarginal (G a i))
    (hGinf : ∀ i, IsMarginal (Ginf i))
    (hpt : ∀ i k, 0 < k → Tendsto (fun a => G a i k) l (𝓝 (Ginf i k))) {K : ℝ} (hK : 0 < K) :
    Tendsto (fun a => clearingPrice E (G a) K) l (𝓝 (clearingPrice E Ginf K)) := by
  obtain ⟨hp0, hD0⟩ := clearingPrice_spec (E := E) hGinf hK
  have hDpt : ∀ p, 0 < p → Tendsto (fun a => aggDemand E (G a) p) l
      (𝓝 (aggDemand E Ginf p)) := by
    intro p hp
    exact tendsto_finsetSum Finset.univ fun i _ => (tendsto_margInv_of_tendsto
      (hG.mono fun a ha => ha i) (hGinf i) (hpt i) tendsto_const_nhds
      (mul_pos E.r_pos hp)).const_mul (E.π i)
  rw [tendsto_order]
  constructor
  · intro c hc
    rcases le_or_gt c 0 with h0 | h0
    · filter_upwards [hG] with a ha
      exact lt_of_le_of_lt h0 (clearingPrice_spec ha hK).1
    · have hDc : K < aggDemand E Ginf c := by
        rw [← hD0]; exact aggDemand_strictAntiOn (E := E) hGinf h0 hp0 hc
      filter_upwards [hG, (hDpt c h0).eventually (lt_mem_nhds hDc)] with a ha hca
      obtain ⟨hpa, hDa⟩ := clearingPrice_spec ha hK
      by_contra hle
      push Not at hle
      rcases hle.lt_or_eq with h | h
      · have := aggDemand_strictAntiOn (E := E) ha hpa h0 h
        linarith
      · rw [h] at hDa; linarith
  · intro c hc
    have hc0 : 0 < c := lt_trans hp0 hc
    have hDc : aggDemand E Ginf c < K := by
      rw [← hD0]; exact aggDemand_strictAntiOn (E := E) hGinf hp0 hc0 hc
    filter_upwards [hG, (hDpt c hc0).eventually (gt_mem_nhds hDc)] with a ha hca
    obtain ⟨hpa, hDa⟩ := clearingPrice_spec ha hK
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with h | h
    · have := aggDemand_strictAntiOn (E := E) ha hc0 hpa h
      linarith
    · rw [← h] at hDa; linarith

/-! ### The steady-state equilibrium -/

variable {T : Tech ι}

/-- Nosal and Rocheteau (2011), p. 325 ("there exists a unique steady-state equilibrium"): for
`σ > 0`, `θ ∈ [0, 1]` and `K > 0`, with the Inada conditions, there is a unique price `p > 0`
clearing the market `Σ_ij n_ij k_i(p) = K` at the steady-state distribution (12.17)–(12.18) and
the demands `k_i(p) = f̄_i'⁻¹(rp)` (the distribution is unique by `flowBalance_iff`). -/
theorem steadyState_existsUnique [Nonempty ι] (S : SmoothTech T) {σ θ K : ℝ} (hσ : 0 < σ)
    (hθ1 : θ ≤ 1) (hK : 0 < K) :
    ∃! p, 0 < p ∧ ∑ i, ∑ j, nss E σ i j * demand E S (σ * (1 - θ)) p i = K := by
  have hs : 0 ≤ σ * (1 - θ) := mul_nonneg hσ.le (by linarith)
  have hG : ∀ i, IsMarginal (fbar E S.f' (σ * (1 - θ)) i) := fun i => fbar_isMarginal S hs i
  have heq : ∀ p, ∑ i, ∑ j, nss E σ i j * demand E S (σ * (1 - θ)) p i =
      aggDemand E (fun i => fbar E S.f' (σ * (1 - θ)) i) p := by
    intro p
    rw [clearing_1219 E _ (nss_row_sum E hσ.le)]
    rfl
  simp only [heq]
  exact existsUnique_clearing hG hK

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 326, eq. (12.20): for `θ < 1` and `p > 0`, as `σ → ∞`,
`k_i → f_i'⁻¹(rp)`, the frictionless choice with `f_i'(k_i) = rp`. -/
theorem tendsto_demand_sigma (S : SmoothTech T) {θ p : ℝ} (hθ : θ < 1) (hp : 0 < p) (i : ι) :
    Tendsto (fun σ => demand E S (σ * (1 - θ)) p i) atTop
      (𝓝 (margInv (S.f' i) (E.r * p))) := by
  have hs : Tendsto (fun σ : ℝ => σ * (1 - θ)) atTop atTop :=
    tendsto_id.atTop_mul_const (by linarith)
  refine tendsto_margInv_of_tendsto ?_ (S.isMarginal i)
    (fun k _ => (tendsto_fbar E S.f' i k).comp hs) tendsto_const_nhds (mul_pos E.r_pos hp)
  filter_upwards [hs.eventually (eventually_ge_atTop 0)] with σ hσ
  exact fbar_isMarginal S hσ i

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 326: for `θ < 1` and `K > 0`, as `σ → ∞` the equilibrium
price converges to the Walrasian price, the solution of `Σ_i π_i f_i'⁻¹(rp) = K`. -/
theorem tendsto_price_sigma [Nonempty ι] (S : SmoothTech T) {θ K : ℝ} (hθ : θ < 1)
    (hK : 0 < K) :
    Tendsto (fun σ => clearingPrice E (fun i => fbar E S.f' (σ * (1 - θ)) i) K) atTop
      (𝓝 (clearingPrice E S.f' K)) := by
  have hs : Tendsto (fun σ : ℝ => σ * (1 - θ)) atTop atTop :=
    tendsto_id.atTop_mul_const (by linarith)
  refine tendsto_clearingPrice ?_ (fun i => S.isMarginal i)
    (fun i k _ => (tendsto_fbar E S.f' i k).comp hs) hK
  filter_upwards [hs.eventually (eventually_ge_atTop 0)] with σ hσ
  exact fun i => fbar_isMarginal S hσ i

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 326: for `θ < 1`, as `σ → ∞` the equilibrium holdings
`k_i(σ) = f̄_i'⁻¹(r p(σ))` converge to the Walrasian holdings `f_i'⁻¹(r p∞)`. -/
theorem tendsto_eqDemand_sigma [Nonempty ι] (S : SmoothTech T) {θ K : ℝ} (hθ : θ < 1)
    (hK : 0 < K) (i : ι) :
    Tendsto (fun σ => demand E S (σ * (1 - θ))
        (clearingPrice E (fun i => fbar E S.f' (σ * (1 - θ)) i) K) i) atTop
      (𝓝 (margInv (S.f' i) (E.r * clearingPrice E S.f' K))) := by
  have hs : Tendsto (fun σ : ℝ => σ * (1 - θ)) atTop atTop :=
    tendsto_id.atTop_mul_const (by linarith)
  refine tendsto_margInv_of_tendsto ?_ (S.isMarginal i)
    (fun k _ => (tendsto_fbar E S.f' i k).comp hs)
    ((tendsto_price_sigma S hθ hK).const_mul E.r)
    (mul_pos E.r_pos (clearingPrice_spec (fun i => S.isMarginal i) hK).1)
  filter_upwards [hs.eventually (eventually_ge_atTop 0)] with σ hσ
  exact fbar_isMarginal S hσ i

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 322, eq. (12.12): `f̄_{s(a)}(x(a)) → f_i(x₀)` if `s(a) → ∞`
and every `f_j(x(a)) → f_j(x₀)`. -/
theorem tendsto_fbar_comp {α : Type*} {l : Filter α} (f : ι → ℝ → ℝ) {s x : α → ℝ} {x0 : ℝ}
    (hs : Tendsto s l atTop) (hx : ∀ j, Tendsto (fun a => f j (x a)) l (𝓝 (f j x0))) (i : ι) :
    Tendsto (fun a => fbar E f (s a) i (x a)) l (𝓝 (f i x0)) := by
  have hr := E.r_pos
  have hδ := E.δ_pos
  have hinv : Tendsto (fun a => (E.r + s a + E.δ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_left _ _ hs))
  have havg : Tendsto (fun a => avg E (fun j => f j (x a))) l (𝓝 (avg E (fun j => f j x0))) :=
    tendsto_finsetSum Finset.univ fun j _ => (hx j).const_mul (E.π j)
  have h := (hx i).sub ((((hx i).sub havg).const_mul E.δ).mul hinv)
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hs.eventually (eventually_ge_atTop 0)] with a ha
  have : E.r + s a + E.δ ≠ 0 := by positivity
  simp only [fbar]
  field_simp
  ring

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 326 ("from (12.14) we see that `φ_i(k) → 0` for all `k` and `i`
when `σ → ∞`"): for `θ < 1`, at the equilibrium price and holdings, the fee (12.14) of a type-`i`
investor holding `k` tends to `0`. -/
theorem tendsto_fee_sigma [Nonempty ι] (S : SmoothTech T) {θ K : ℝ} (hθ : θ < 1) (hK : 0 < K)
    (i : ι) (k : ℝ) :
    Tendsto (fun σ => θ / (E.r + σ * (1 - θ)) *
      (fbar E T.f (σ * (1 - θ)) i (demand E S (σ * (1 - θ))
          (clearingPrice E (fun i => fbar E S.f' (σ * (1 - θ)) i) K) i) -
        fbar E T.f (σ * (1 - θ)) i k -
        E.r * clearingPrice E (fun i => fbar E S.f' (σ * (1 - θ)) i) K *
          (demand E S (σ * (1 - θ))
            (clearingPrice E (fun i => fbar E S.f' (σ * (1 - θ)) i) K) i - k))) atTop
      (𝓝 0) := by
  have hs : Tendsto (fun σ : ℝ => σ * (1 - θ)) atTop atTop :=
    tendsto_id.atTop_mul_const (by linarith)
  have hk' := tendsto_eqDemand_sigma (E := E) S hθ hK i
  have hp := tendsto_price_sigma (E := E) S hθ hK
  set kinf := margInv (S.f' i) (E.r * clearingPrice E S.f' K)
  have hkpos : 0 < kinf :=
    (margInv_spec (S.isMarginal i) (mul_pos E.r_pos
      (clearingPrice_spec (fun i => S.isMarginal i) hK).1)).1
  have hcont : ∀ j, Tendsto (fun σ => T.f j (demand E S (σ * (1 - θ))
      (clearingPrice E (fun i => fbar E S.f' (σ * (1 - θ)) i) K) i)) atTop
      (𝓝 (T.f j kinf)) := fun j =>
    ((T.cont j).continuousAt (Ici_mem_nhds hkpos)).tendsto.comp hk'
  have h1 := tendsto_fbar_comp (E := E) T.f hs hcont i
  have h2 := tendsto_fbar_comp (E := E) T.f hs (x := fun _ => k) (x0 := k)
    (fun j => tendsto_const_nhds) i
  have hB := (h1.sub h2).sub ((hp.const_mul E.r).mul (hk'.sub (tendsto_const_nhds (x := k))))
  have hfac : Tendsto (fun σ => θ / (E.r + σ * (1 - θ))) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ hs))
  have := hfac.mul hB
  rw [zero_mul] at this
  exact this

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 326 (correction): at `θ = 1` the effective contact rate is
`0`, so `f̄_i` and `k_i` do not depend on `σ` and the fee (12.14) is the same for every `σ`. -/
theorem fee_theta_one_const (f : ι → ℝ → ℝ) (p : ℝ) (kt : ι → ℝ) (i : ι) (k σ : ℝ) :
    1 / (E.r + σ * (1 - 1)) * (fbar E f (σ * (1 - 1)) i (kt i) - fbar E f (σ * (1 - 1)) i k -
      E.r * p * (kt i - k)) =
      1 / E.r * (fbar E f 0 i (kt i) - fbar E f 0 i k - E.r * p * (kt i - k)) := by
  simp only [sub_self, mul_zero, add_zero]

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 326 (correction): at `θ = 1`, for `p > 0` and `k ≠ k_i`, the
fee (12.14) is positive and constant in `σ`, so it does not tend to `0` as `σ → ∞`: the book's
"`φ_i(k) → 0` when `σ → ∞`" needs `θ < 1`. -/
theorem not_tendsto_fee_theta_one (S : SmoothTech T) {p : ℝ} (hp : 0 < p) (i : ι) {k : ℝ}
    (hk : 0 ≤ k) (hne : k ≠ demand E S 0 p i) :
    ¬ Tendsto (fun σ => 1 / (E.r + σ * (1 - 1)) *
      (fbar E T.f (σ * (1 - 1)) i (demand E S (σ * (1 - 1)) p i) -
        fbar E T.f (σ * (1 - 1)) i k - E.r * p * (demand E S (σ * (1 - 1)) p i - k))) atTop
      (𝓝 0) := by
  intro h
  simp only [sub_self, mul_zero, add_zero] at h
  have h0 := tendsto_nhds_unique tendsto_const_nhds h
  have hlt := demand_strict_max (E := E) S le_rfl hp i k hk hne
  have hr := E.r_pos
  have : 0 < 1 / E.r * (fbar E T.f 0 i (demand E S 0 p i) - fbar E T.f 0 i k -
      E.r * p * (demand E S 0 p i - k)) := by
    apply mul_pos (by positivity)
    linarith
  linarith

/-! ### Dealers' value (12.2) -/

variable (E) in
/-- Nosal and Rocheteau (2011), p. 320, eq. (12.2): in a steady state the dealer's value
`V^d = (σ/r) Σ_ij n_ij φ_j(k_i)` (a dealer meets a random investor at rate `σ`; the investor in
state `ij` pays the fee `φ_j(k_i)`). -/
noncomputable def dealerValue (σ : ℝ) (n : ι → ι → ℝ) (φ : ι → ℝ → ℝ) (kt : ι → ℝ) : ℝ :=
  σ / E.r * ∑ i, ∑ j, n i j * φ j (kt i)

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 320, eq. (12.2): `rV^d = σ Σ_ij n_ij φ_j(k_i)`, and the dealer's
value is nonnegative when the measures and the fees are. -/
theorem dealerValue_nonneg {σ : ℝ} (hσ : 0 ≤ σ) {n : ι → ι → ℝ} {φ : ι → ℝ → ℝ} {kt : ι → ℝ}
    (hn : ∀ i j, 0 ≤ n i j) (hφ : ∀ i j, 0 ≤ φ j (kt i)) :
    E.r * dealerValue E σ n φ kt = σ * ∑ i, ∑ j, n i j * φ j (kt i) ∧
      0 ≤ dealerValue E σ n φ kt := by
  have hr := E.r_pos
  refine ⟨by simp only [dealerValue]; field_simp, ?_⟩
  exact mul_nonneg (div_nonneg hσ hr.le) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hn i j) (hφ i j))

end NosalRocheteau.OTCMarkets.SteadyState
