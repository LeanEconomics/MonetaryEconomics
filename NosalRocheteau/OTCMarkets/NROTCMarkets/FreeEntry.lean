/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NROTCMarkets.FeesSpreads
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Trading delays: free entry of dealers

Nosal and Rocheteau (2011), Chapter 12, Section 12.5, pp. 332–336, eqs. (12.28)–(12.31).

Investors meet dealers at rate `σ(υ)`, dealers meet investors at rate `σ(υ)/υ` (`υ` the measure
of dealers); `Matching` records the book's assumptions on `σ(·)`. A dealer's profit is
`(σ(υ)/υ) Φ(σ(υ))` with `Φ(σ) = Σ_ij n_ij φ_j(k_i)` the average fee, and free entry (12.28) sets
it equal to the flow cost `κ > 0`.

* **(12.28) ⇔ (12.29).** `Σ_ij n_ij (k_j − k_i) = 0` (`sum_nss_diff`), so the average fee is
  `θ/(r + s) Σ_ij n_ij [f̄_j(k_j) − f̄_j(k_i)]` (`avgFee_1229`). With `θ = 0` fees vanish and no
  `υ > 0` satisfies free entry (`no_entry_theta_zero`).
* **Existence, corrected.** If the profit exceeds `κ` at some `υ₀` there is an equilibrium
  `υ ≥ υ₀` (`exists_entry_of_lt`); this holds for every `κ` if `σ(υ)/υ → ∞` as `υ → 0⁺`
  (`σ'(0) = ∞`, `exists_entry`). The book's existence claim (pp. 332–333) relies on this, which its
  assumptions do not imply: `σ(υ) = 2√(1 + υ) − 2` satisfies all of them
  (`sigmaC_matching`, `sigmaC_hasDerivAt`) but `σ(υ)/υ < 1` (`sigmaC_ratio_lt_one`,
  `sigmaC_ratio_tendsto_one`), so for `κ` above the bound of the average fee no `υ > 0` is an
  equilibrium (`no_entry_sigmaC`, `no_entry_1230_sigmaC`, `no_entry_1231_sigmaC`). This also
  refutes "dealers' expected profits are strictly positive for small `υ`" (p. 335).
* **`κ → 0`.** Equilibrium measures of dealers tend to `∞` and so does `σ`
  (`tendsto_entry_kappa_zero`).
* **`θ = 1` (12.30).** The average fee is `δC/(σ + δ)` with `C ≥ 0` (`avgFee_theta_one`,
  `C1230_nonneg`); the profit is strictly decreasing (`lhs1230_strictAntiOn`), so there is at most
  one equilibrium (`entry_unique_1230`), and `dυ/dκ < 0` (`entry_kappa_anti_1230`).
* **Linear technologies (12.31).** The average fee is `δθ(A_I − Ā)K/((r + s + δ)(σ + δ))`
  (`avgFee_1231`); the equilibrium is unique (`entry_unique_1231`), `υ` falls with `κ` and rises
  with `θ` and with `K` (`entry_kappa_anti_1231`, `entry_theta_mono_1231`, `entry_K_mono_1231`);
  the effect of `δ` has the sign of `(r + σ(1 − θ))σ − δ₁δ₂` (`entry_delta_1231`), and both signs
  occur (`entry_delta_both_signs`).
* **Linear matching `σ₀υ`.** With a constant average fee `φ̄` the profit is `σ₀φ̄` for every `υ`
  (`linear_matching_profit`).

The "generically odd number of equilibria" and the hump shape of `φ̄(υ)` (pp. 335–336) are
narrative/numerical and not formalised.
-/

namespace NosalRocheteau.OTCMarkets.FreeEntry

open Filter Topology NosalRocheteau.OTCMarkets.Valuation NosalRocheteau.OTCMarkets.SteadyState
open NosalRocheteau.OTCMarkets.AssetPrices NosalRocheteau.OTCMarkets.FeesSpreads

/-! ### The free-entry condition (12.28)–(12.29) -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Econ ι)

/-- Nosal and Rocheteau (2011), p. 324, eqs. (12.17)–(12.18): `n_ij = δπ_iπ_j/(σ + δ)` plus
`σπ_i/(σ + δ)` on the diagonal. -/
theorem nss_eq_add (σ : ℝ) (i j : ι) :
    nss E σ i j =
      E.δ * E.π i * E.π j / (σ + E.δ) + if i = j then σ * E.π i / (σ + E.δ) else 0 := by
  by_cases h : i = j
  · subst h; simp only [nss, ↓reduceIte]; ring
  · simp only [nss, h, ↓reduceIte, add_zero]

/-- Nosal and Rocheteau (2011), p. 324:
`Σ_j n_ij x_j = δπ_i/(σ + δ) Σ_j π_j x_j + σπ_i x_i/(σ + δ)`. -/
theorem sum_nss_mul (σ : ℝ) (i : ι) (x : ι → ℝ) :
    ∑ j, nss E σ i j * x j =
      E.δ * E.π i / (σ + E.δ) * avg E x + σ * E.π i / (σ + E.δ) * x i := by
  simp only [nss_eq_add, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, avg, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Nosal and Rocheteau (2011), p. 332: with marginals `π`, `Σ_ij n_ij (k_j − k_i) = 0`. -/
theorem sum_nss_diff {σ : ℝ} (hσ : 0 ≤ σ) (k : ι → ℝ) :
    ∑ i, ∑ j, nss E σ i j * (k j - k i) = 0 := by
  have h1 : ∑ i, ∑ j, nss E σ i j * k j = ∑ j, E.π j * k j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← nss_col_sum E hσ j, colSum]
  have h2 : ∑ i, ∑ j, nss E σ i j * k i = ∑ i, E.π i * k i := clearing_1219 E _
    (nss_row_sum E hσ) k
  simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]

/-- Nosal and Rocheteau (2011), p. 332, eqs. (12.28)–(12.29): the average fee
`Σ_ij n_ij φ_j(k_i)` with the fees (12.14) is `θ/(r + s) Σ_ij n_ij [f̄_j(k_j) − f̄_j(k_i)]`. -/
theorem avgFee_1229 {σ : ℝ} (hσ : 0 ≤ σ) (F : ι → ℝ → ℝ) (θ s p : ℝ) (k : ι → ℝ) :
    ∑ i, ∑ j, nss E σ i j * (θ / (E.r + s) * (F j (k j) - F j (k i) - E.r * p * (k j - k i))) =
      θ / (E.r + s) * ∑ i, ∑ j, nss E σ i j * (F j (k j) - F j (k i)) := by
  have h := sum_nss_diff E hσ k
  have : ∀ i j, nss E σ i j * (θ / (E.r + s) * (F j (k j) - F j (k i) - E.r * p * (k j - k i))) =
      θ / (E.r + s) * (nss E σ i j * (F j (k j) - F j (k i))) -
        θ / (E.r + s) * E.r * p * (nss E σ i j * (k j - k i)) := fun i j => by ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_zero, sub_zero]

/-- Nosal and Rocheteau (2011), p. 332, eq. (12.28): the free-entry condition
`(σ(υ)/υ) Σ_ij n_ij φ_j(k_i) = κ`. -/
def FreeEntry1228 (συ υ κ avgFee : ℝ) : Prop := συ / υ * avgFee = κ

/-- Nosal and Rocheteau (2011), p. 332: with `θ = 0` every fee (12.14) is zero, so for `κ > 0` no
`υ > 0` satisfies free entry: `υ = 0`. -/
theorem no_entry_theta_zero {σ : ℝ} (F : ι → ℝ → ℝ) (s p : ℝ) (k : ι → ℝ) {υ κ : ℝ}
    (hκ : 0 < κ) :
    ¬ FreeEntry1228 σ υ κ
      (∑ i, ∑ j, nss E σ i j *
        (0 / (E.r + s) * (F j (k j) - F j (k i) - E.r * p * (k j - k i)))) := by
  unfold FreeEntry1228
  simp only [zero_div, zero_mul, mul_zero, Finset.sum_const_zero]
  exact hκ.ne

/-! ### Matching functions -/

variable (σm : ℝ → ℝ)

/-- Nosal and Rocheteau (2011), p. 332: the book's assumptions on the matching function:
`σ(0) = 0`, `σ` strictly increasing and continuous, `σ(υ)/υ` strictly decreasing,
`σ(∞) = ∞`, `σ(υ)/υ → 0`. -/
structure Matching where
  zero : σm 0 = 0
  mono : StrictMonoOn σm (Set.Ici 0)
  ratio_anti : StrictAntiOn (fun υ => σm υ / υ) (Set.Ioi 0)
  cont : ContinuousOn σm (Set.Ici 0)
  lim_top : Tendsto σm atTop atTop
  ratio_lim : Tendsto (fun υ => σm υ / υ) atTop (𝓝 0)

/-- Nosal and Rocheteau (2011), p. 332: a dealer's expected profit flow `(σ(υ)/υ) Φ(σ(υ))`
given the average fee `Φ` as a function of the contact rate. -/
noncomputable def profit (Φ : ℝ → ℝ) (υ : ℝ) : ℝ := σm υ / υ * Φ (σm υ)

variable {σm}

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 332: `σ(υ) ≥ 0` for `υ ≥ 0`. -/
theorem Matching.nonneg (hm : Matching σm) {υ : ℝ} (hυ : 0 ≤ υ) : 0 ≤ σm υ := by
  rcases hυ.eq_or_lt with h | h
  · rw [← h, hm.zero]
  · have := hm.mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hυ) h
    rw [hm.zero] at this; exact this.le

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 332: `σ(υ) > 0` for `υ > 0`. -/
theorem Matching.pos (hm : Matching σm) {υ : ℝ} (hυ : 0 < υ) : 0 < σm υ := by
  have := hm.mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hυ.le) hυ
  rwa [hm.zero] at this

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), pp. 332–333: the profit tends to `0` as `υ → ∞` when the average
fee is bounded and nonnegative. -/
theorem tendsto_profit_atTop (hm : Matching σm) {Φ : ℝ → ℝ} (hΦ0 : ∀ x, 0 ≤ x → 0 ≤ Φ x)
    {B : ℝ} (hB : ∀ x, 0 ≤ x → Φ x ≤ B) : Tendsto (profit σm Φ) atTop (𝓝 0) := by
  have hU := hm.ratio_lim.mul_const B
  rw [zero_mul] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with υ hυ
    exact mul_nonneg (div_nonneg (hm.nonneg hυ.le) hυ.le) (hΦ0 _ (hm.nonneg hυ.le))
  · filter_upwards [eventually_gt_atTop 0] with υ hυ
    exact mul_le_mul_of_nonneg_left (hB _ (hm.nonneg hυ.le)) (div_nonneg (hm.nonneg hυ.le) hυ.le)

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), pp. 332–333 (corrected existence): if the average fee is
continuous, nonnegative and bounded, and the profit exceeds `κ` at some `υ₀ > 0`, there is a
free-entry equilibrium `υ ≥ υ₀`. -/
theorem exists_entry_of_lt (hm : Matching σm) {Φ : ℝ → ℝ} (hΦc : ContinuousOn Φ (Set.Ici 0))
    (hΦ0 : ∀ x, 0 ≤ x → 0 ≤ Φ x) {B : ℝ} (hB : ∀ x, 0 ≤ x → Φ x ≤ B) {κ : ℝ} (hκ : 0 < κ)
    {υ0 : ℝ} (hυ0 : 0 < υ0) (hgt : κ < profit σm Φ υ0) :
    ∃ υ, υ0 ≤ υ ∧ profit σm Φ υ = κ := by
  obtain ⟨b, hb, hb0⟩ := ((tendsto_profit_atTop hm hΦ0 hB).eventually (gt_mem_nhds hκ)).and
    (eventually_gt_atTop υ0) |>.exists
  have hcont : ContinuousOn (profit σm Φ) (Set.Icc υ0 b) := by
    have hpos : ∀ x ∈ Set.Icc υ0 b, 0 < x := fun x hx => lt_of_lt_of_le hυ0 hx.1
    have hσc : ContinuousOn σm (Set.Icc υ0 b) :=
      hm.cont.mono fun x hx => Set.mem_Ici.mpr (hpos x hx).le
    have hΦσ : ContinuousOn (fun x => Φ (σm x)) (Set.Icc υ0 b) :=
      hΦc.comp hσc fun x hx => Set.mem_Ici.mpr (hm.nonneg (hpos x hx).le)
    exact (hσc.div continuousOn_id fun x hx => (hpos x hx).ne').mul hΦσ
  obtain ⟨c, hc, hpc⟩ := intermediate_value_Icc' hb0.le hcont ⟨hb.le, hgt.le⟩
  exact ⟨c, hc.1, hpc⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), pp. 332–333 (corrected existence): if `σ(υ)/υ → ∞` as `υ → 0⁺`
(i.e. `σ'(0) = ∞`) and the average fee is continuous, nonnegative, bounded and positive at
`σ = 0`, then for every `κ > 0` there is a free-entry equilibrium `υ > 0`. -/
theorem exists_entry (hm : Matching σm) {Φ : ℝ → ℝ} (hΦc : ContinuousOn Φ (Set.Ici 0))
    (hΦ0 : ∀ x, 0 ≤ x → 0 ≤ Φ x) {B : ℝ} (hB : ∀ x, 0 ≤ x → Φ x ≤ B) (hpos : 0 < Φ 0)
    (hinf : Tendsto (fun υ => σm υ / υ) (𝓝[>] 0) atTop) {κ : ℝ} (hκ : 0 < κ) :
    ∃ υ, 0 < υ ∧ profit σm Φ υ = κ := by
  have hσ0 : Tendsto σm (𝓝[>] 0) (𝓝[Set.Ici 0] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := (hm.cont 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
      rwa [hm.zero] at this
    · filter_upwards [self_mem_nhdsWithin] with υ hυ
      exact Set.mem_Ici.mpr (hm.nonneg (le_of_lt hυ))
  have hΦlim : Tendsto (fun υ => Φ (σm υ)) (𝓝[>] 0) (𝓝 (Φ 0)) :=
    (hΦc 0 (Set.mem_Ici.mpr le_rfl)).tendsto.comp hσ0
  have hP : Tendsto (profit σm Φ) (𝓝[>] 0) atTop := hinf.atTop_mul_pos hpos hΦlim
  obtain ⟨υ0, hgt, hυ0⟩ := ((hP.eventually (eventually_gt_atTop κ)).and
    self_mem_nhdsWithin).exists
  obtain ⟨υ, hle, heq⟩ := exists_entry_of_lt hm hΦc hΦ0 hB hκ hυ0 hgt
  exact ⟨υ, lt_of_lt_of_le hυ0 hle, heq⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 333 ("as `κ` tends to zero … `υ → ∞`, … `σ → ∞`"): if the
average fee is continuous and positive on `[0, ∞)`, every choice of free-entry equilibria
`υ(κ) > 0` tends to `∞` as `κ → 0⁺`, and so does `σ(υ(κ))`. -/
theorem tendsto_entry_kappa_zero (hm : Matching σm) {Φ : ℝ → ℝ}
    (hΦc : ContinuousOn Φ (Set.Ici 0)) (hΦpos : ∀ x, 0 ≤ x → 0 < Φ x) {υ : ℝ → ℝ}
    (hυ : ∀ᶠ κ in 𝓝[>] 0, 0 < υ κ ∧ profit σm Φ (υ κ) = κ) :
    Tendsto υ (𝓝[>] 0) atTop ∧ Tendsto (fun κ => σm (υ κ)) (𝓝[>] 0) atTop := by
  have h1 : Tendsto υ (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]
    intro M
    set M' := max M 1 with hM'
    have hM'pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (hm.nonneg hM'pos.le)) (hΦc.mono
        (Set.Icc_subset_Ici_self : Set.Icc 0 (σm M') ⊆ Set.Ici 0))
    have hmpos : 0 < Φ x0 := hΦpos x0 hx0.1
    have hrpos : 0 < σm M' / M' := div_pos (hm.pos hM'pos) hM'pos
    have hbound : ∀ x, 0 < x → x ≤ M' → σm M' / M' * Φ x0 ≤ profit σm Φ x := by
      intro x hx hxM
      have hr : σm M' / M' ≤ σm x / x := by
        rcases hxM.eq_or_lt with h | h
        · rw [h]
        · exact (hm.ratio_anti (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hM'pos) h).le
      have hΦx : Φ x0 ≤ Φ (σm x) := hmin ⟨hm.nonneg hx.le,
        (hm.mono.monotoneOn (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hM'pos.le) hxM)⟩
      exact mul_le_mul hr hΦx hmpos.le (div_nonneg (hm.nonneg hx.le) hx.le)
    filter_upwards [hυ, Ioo_mem_nhdsGT (mul_pos hrpos hmpos)] with κ hκ hκ'
    by_contra hlt
    push Not at hlt
    have := hbound (υ κ) hκ.1 (hlt.le.trans (le_max_left _ _))
    rw [hκ.2] at this
    linarith [hκ'.2]
  exact ⟨h1, hm.lim_top.comp h1⟩

/-! ### The counterexample to the book's existence claim -/

/-- Nosal and Rocheteau (2011), pp. 332–333 (counterexample): the matching function
`σ(υ) = 2√(1 + υ) − 2`. -/
noncomputable def sigmaC (υ : ℝ) : ℝ := 2 * Real.sqrt (1 + υ) - 2

/-- Nosal and Rocheteau (2011), p. 333: `σ(υ)/υ = 2/(√(1 + υ) + 1)` for `υ > 0`. -/
theorem sigmaC_ratio {υ : ℝ} (hυ : 0 < υ) : sigmaC υ / υ = 2 / (Real.sqrt (1 + υ) + 1) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + υ by linarith)
  have hpos : 0 < Real.sqrt (1 + υ) + 1 := by positivity
  rw [div_eq_div_iff hυ.ne' hpos.ne']
  unfold sigmaC
  nlinarith

/-- Nosal and Rocheteau (2011), p. 332 (counterexample): `σ(υ) = 2√(1 + υ) − 2` satisfies all of
the book's assumptions on the matching function. -/
theorem sigmaC_matching : Matching sigmaC where
  zero := by simp only [sigmaC, add_zero, Real.sqrt_one]; ring
  mono := by
    intro x hx y hy hxy
    have hx' : (0 : ℝ) ≤ x := hx
    have := Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 + x < 1 + y)
    unfold sigmaC
    linarith
  ratio_anti := by
    intro x hx y hy hxy
    simp only
    rw [sigmaC_ratio hx, sigmaC_ratio hy]
    have hx' : (0 : ℝ) < x := hx
    have := Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 + x < 1 + y)
    apply div_lt_div_of_pos_left two_pos (by positivity) (by linarith)
  cont := by
    unfold sigmaC
    exact ((continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.add continuous_id))).sub continuous_const).continuousOn
  lim_top := by
    have h := Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    exact tendsto_atTop_add_const_right _ (-2) (h.const_mul_atTop two_pos) |>.congr
      fun υ => by simp only [sigmaC, Function.comp_apply, id]; ring
  ratio_lim := by
    have h := Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    have h2 := (tendsto_atTop_add_const_right _ 1 h).inv_tendsto_atTop.const_mul 2
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with υ hυ
    rw [sigmaC_ratio hυ]
    simp only [Function.comp_apply, id, Pi.inv_apply, div_eq_mul_inv]

/-- Nosal and Rocheteau (2011), p. 332 (counterexample): `σ(υ) = 2√(1 + υ) − 2` is continuously
differentiable, `σ'(υ) = 1/√(1 + υ)` for `υ > −1`. -/
theorem sigmaC_hasDerivAt {υ : ℝ} (hυ : -1 < υ) :
    HasDerivAt sigmaC (1 / Real.sqrt (1 + υ)) υ := by
  have h1 : HasDerivAt (fun x => 1 + x) 1 υ := (hasDerivAt_id' υ).const_add 1
  have h2 := ((HasDerivAt.sqrt h1 (by linarith)).const_mul 2).sub_const 2
  unfold sigmaC
  convert h2 using 1
  have : 0 < Real.sqrt (1 + υ) := Real.sqrt_pos.mpr (by linarith)
  field_simp

/-- Nosal and Rocheteau (2011), p. 333 (counterexample): `σ(υ)/υ < 1` for every `υ > 0`. -/
theorem sigmaC_ratio_lt_one {υ : ℝ} (hυ : 0 < υ) : sigmaC υ / υ < 1 := by
  rw [sigmaC_ratio hυ, div_lt_one (by positivity)]
  have := Real.sqrt_lt_sqrt (by norm_num) (by linarith : (1 : ℝ) < 1 + υ)
  rw [Real.sqrt_one] at this
  linarith

/-- Nosal and Rocheteau (2011), p. 333 (counterexample): `σ(υ)/υ → 1` as `υ → 0⁺`: the rate at
which a dealer meets investors does not grow without bound as the number of dealers vanishes. -/
theorem sigmaC_ratio_tendsto_one : Tendsto (fun υ => sigmaC υ / υ) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous fun υ : ℝ => 2 / (Real.sqrt (1 + υ) + 1) :=
    continuous_const.div ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).add
      continuous_const) fun υ => by positivity
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero, Real.sqrt_one] at h
  norm_num at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with υ hυ
  rw [sigmaC_ratio hυ]

/-- Nosal and Rocheteau (2011), pp. 332–333 (counterexample): with `σ(υ) = 2√(1 + υ) − 2` and an
average fee `0 ≤ Φ ≤ B`, the profit is below `B` for every `υ > 0`, so for `κ ≥ B` no `υ > 0`
satisfies free entry. -/
theorem no_entry_sigmaC {Φ : ℝ → ℝ} (hΦ0 : ∀ x, 0 ≤ x → 0 ≤ Φ x) {B : ℝ}
    (hB : ∀ x, 0 ≤ x → Φ x ≤ B) {κ : ℝ} (hκ : 0 < κ) (hκB : B ≤ κ) {υ : ℝ} (hυ : 0 < υ) :
    profit sigmaC Φ υ < κ := by
  have hσ := sigmaC_matching.nonneg hυ.le
  have hr := sigmaC_ratio_lt_one hυ
  have hr0 : 0 ≤ sigmaC υ / υ := div_nonneg hσ hυ.le
  have h1 := hB _ hσ
  have h2 := hΦ0 _ hσ
  unfold profit
  rcases (h2.trans h1).eq_or_lt with hB0 | hBpos
  · rw [← hB0] at h1
    have : Φ (sigmaC υ) = 0 := le_antisymm h1 h2
    rw [this, mul_zero]; exact hκ
  · calc sigmaC υ / υ * Φ (sigmaC υ) ≤ sigmaC υ / υ * B := mul_le_mul_of_nonneg_left h1 hr0
      _ < 1 * B := mul_lt_mul_of_pos_right hr hBpos
      _ ≤ κ := by linarith

/-! ### The case `θ = 1` (12.30) -/

/-- Nosal and Rocheteau (2011), p. 333, eq. (12.30): with `θ = 1`, the constant
`C = Σ_ij π_iπ_j [f̄_j(k_j) − f̄_j(k_i)]/r` (with `f̄`, `k` at effective rate `0`). -/
noncomputable def C1230 (F : ι → ℝ → ℝ) (k : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, E.π i * E.π j * (F j (k j) - F j (k i)) / E.r

/-- Nosal and Rocheteau (2011), p. 333, eqs. (12.29)–(12.30): with `θ = 1` (effective rate `0`)
the average fee is `δC/(σ + δ)`. -/
theorem avgFee_theta_one {σ : ℝ} (hσ : 0 ≤ σ) (F : ι → ℝ → ℝ) (p : ℝ) (k : ι → ℝ) :
    ∑ i, ∑ j, nss E σ i j * (1 / (E.r + σ * (1 - 1)) *
      (F j (k j) - F j (k i) - E.r * p * (k j - k i))) = E.δ / (σ + E.δ) * C1230 E F k := by
  have hr := E.r_pos
  have hδ := E.δ_pos
  have hd : σ + E.δ ≠ 0 := by positivity
  rw [avgFee_1229 E hσ F 1 (σ * (1 - 1)) p k]
  simp only [sub_self, mul_zero, add_zero]
  have : ∀ i, ∑ j, nss E σ i j * (F j (k j) - F j (k i)) =
      ∑ j, E.δ * E.π i * E.π j / (σ + E.δ) * (F j (k j) - F j (k i)) := by
    intro i
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [nss_eq_add]
    by_cases h : i = j
    · subst h; simp only [sub_self, mul_zero]
    · simp only [h, ↓reduceIte, add_zero]
  simp only [this, C1230, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp

omit [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 333: if each `k_j ≥ 0` maximises `F_j(k) − rpk` on `[0, ∞)`
then `C ≥ 0`. -/
theorem C1230_nonneg (F : ι → ℝ → ℝ) (p : ℝ) (k : ι → ℝ) (hk : ∀ j, 0 ≤ k j)
    (hmax : ∀ j, IsMaxOn (fun x => F j x - E.r * p * x) (Set.Ici 0) (k j)) :
    0 ≤ C1230 E F k := by
  have hr := E.r_pos
  have hsym : ∑ i, ∑ j, E.π i * E.π j * (k j - k i) = 0 := by
    have h1 : ∑ i, ∑ j, E.π i * E.π j * (k j - k i) = ∑ i, ∑ j, E.π j * E.π i * (k i - k j) := by
      rw [Finset.sum_comm]
    have h2 : ∑ i, ∑ j, E.π j * E.π i * (k i - k j) = -∑ i, ∑ j, E.π i * E.π j * (k j - k i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hge : 0 ≤ ∑ i, ∑ j, E.π i * E.π j *
      ((F j (k j) - E.r * p * k j) - (F j (k i) - E.r * p * k i)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      have := hmax j (Set.mem_Ici.mpr (hk i))
      simp only [Set.mem_ofPred_eq] at this
      have := mul_pos (E.π_pos i) (E.π_pos j)
      nlinarith
  have heq : ∑ i, ∑ j, E.π i * E.π j * (F j (k j) - F j (k i)) =
      ∑ i, ∑ j, E.π i * E.π j * ((F j (k j) - E.r * p * k j) - (F j (k i) - E.r * p * k i)) +
        E.r * p * ∑ i, ∑ j, E.π i * E.π j * (k j - k i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold C1230
  simp only [← Finset.sum_div]
  apply div_nonneg _ hr.le
  rw [heq, hsym, mul_zero, add_zero]
  exact hge

/-- Nosal and Rocheteau (2011), p. 333, eq. (12.30): the left side
`(σ(υ)/υ) δC/(σ(υ) + δ)`. -/
noncomputable def lhs1230 (σm : ℝ → ℝ) (δ C υ : ℝ) : ℝ := profit σm (fun σ => δ / (σ + δ) * C) υ

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 333: for `C > 0` the left side of (12.30) is strictly
decreasing in `υ > 0`. -/
theorem lhs1230_strictAntiOn (hm : Matching σm) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    StrictAntiOn (lhs1230 σm δ C) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  have hr := hm.ratio_anti hx hy hxy
  simp only at hr
  have hσ := hm.mono (Set.mem_Ici.mpr hx'.le) (Set.mem_Ici.mpr hy'.le) hxy
  have hσx := hm.pos hx'
  have hσy := hm.pos hy'
  unfold lhs1230 profit
  have h1 : δ / (σm y + δ) * C < δ / (σm x + δ) * C :=
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hδ (by positivity) (by linarith)) hC
  have h0 : 0 < δ / (σm y + δ) * C := by positivity
  calc σm y / y * (δ / (σm y + δ) * C) < σm x / x * (δ / (σm y + δ) * C) :=
        mul_lt_mul_of_pos_right hr h0
    _ ≤ σm x / x * (δ / (σm x + δ) * C) :=
        mul_le_mul_of_nonneg_left h1.le (div_nonneg hσx.le hx'.le)

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 333: with `θ = 1` there is at most one free-entry equilibrium
`υ > 0` (for `C = 0` there is none). -/
theorem entry_unique_1230 (hm : Matching σm) {δ C κ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hκ : 0 < κ) {υ1 υ2 : ℝ} (h1 : 0 < υ1) (h2 : 0 < υ2) (e1 : lhs1230 σm δ C υ1 = κ)
    (e2 : lhs1230 σm δ C υ2 = κ) : υ1 = υ2 := by
  rcases hC.eq_or_lt with h | h
  · exfalso
    rw [← h] at e1
    simp only [lhs1230, profit, mul_zero] at e1
    linarith
  · exact (lhs1230_strictAntiOn hm hδ h).injOn h1 h2 (e1.trans e2.symm)

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 333: with `θ = 1`, higher operating costs reduce the measure
of dealers: `κ₁ < κ₂` implies `υ(κ₂) < υ(κ₁)` (`dυ/dκ < 0`). -/
theorem entry_kappa_anti_1230 (hm : Matching σm) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    {κ1 κ2 υ1 υ2 : ℝ} (h1 : 0 < υ1) (h2 : 0 < υ2) (e1 : lhs1230 σm δ C υ1 = κ1)
    (e2 : lhs1230 σm δ C υ2 = κ2) (hκ : κ1 < κ2) : υ2 < υ1 := by
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with h | h
  · rw [h] at e1; linarith
  · have := lhs1230_strictAntiOn hm hδ hC h1 h2 h; linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), pp. 332–333 (corrected existence, `θ = 1`): if `C > 0` and
`σ(υ)/υ → ∞` as `υ → 0⁺`, (12.30) has a solution `υ > 0` for every `κ > 0`. -/
theorem entry_exists_1230 (hm : Matching σm) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hinf : Tendsto (fun υ => σm υ / υ) (𝓝[>] 0) atTop) {κ : ℝ} (hκ : 0 < κ) :
    ∃ υ, 0 < υ ∧ lhs1230 σm δ C υ = κ := by
  refine exists_entry hm (Φ := fun σ => δ / (σ + δ) * C) ?_ (fun x hx => by positivity)
    (B := C) (fun x hx => ?_) (by simp only [zero_add, div_self hδ.ne', one_mul]; exact hC)
    hinf hκ
  · exact ((continuousOn_const.div (continuousOn_id.add continuousOn_const)
      fun x hx => by have : (0 : ℝ) ≤ x := hx; change x + δ ≠ 0; positivity).mul
        continuousOn_const)
  · have hx' : (0 : ℝ) ≤ x := hx
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), pp. 332–333 (counterexample, `θ = 1`): with
`σ(υ) = 2√(1 + υ) − 2` and `κ ≥ C`, no `υ > 0` solves (12.30). -/
theorem no_entry_1230_sigmaC {δ C κ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hκ : 0 < κ) (hκC : C ≤ κ)
    {υ : ℝ} (hυ : 0 < υ) : lhs1230 sigmaC δ C υ < κ := by
  refine no_entry_sigmaC (fun x hx => by positivity) (B := C) (fun x hx => ?_) hκ hκC hυ
  have hx' : (0 : ℝ) ≤ x := hx
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-! ### Linear technologies (12.31) -/

/-- Nosal and Rocheteau (2011), p. 334, eq. (12.31): the average fee as a function of the contact
rate, `δθc/((r + σ(1 − θ) + δ)(σ + δ))` with `c = (A_I − Ā)K`. -/
noncomputable def fee1231 (r δ θ c σ : ℝ) : ℝ := δ * θ * c / ((r + σ * (1 - θ) + δ) * (σ + δ))

/-- Nosal and Rocheteau (2011), pp. 333–334, eqs. (12.29)–(12.31): in the linear equilibrium of
(12.25), the average fee `Σ_ij n_ij φ_j(k_i)` at contact rate `σ` (effective rate
`s = σ(1 − θ)`) is `δθ(A_I − Ā)K/((r + s + δ)(σ + δ))`. -/
theorem avgFee_1231 [Nonempty ι] {A : ι → ℝ} {I : ι} (hI : ∀ j, j ≠ I → A j < A I) {σ θ : ℝ}
    (hσ : 0 ≤ σ) (hθ : θ ≤ 1) {K : ℝ} (hK : 0 < K) {p : ℝ} {k : ι → ℝ}
    (h : LinEq E A (σ * (1 - θ)) p k K) :
    ∑ i, ∑ j, nss E σ i j * linFee E A θ (σ * (1 - θ)) p k i j =
      fee1231 E.r E.δ θ ((A I - avg E A) * K) σ := by
  have hr := E.r_pos
  have hδ := E.δ_pos
  have hs : 0 ≤ σ * (1 - θ) := mul_nonneg hσ (by linarith)
  have hk := (linear_equilibrium_iff E A I hI hs hK p k).1 h
  have hπI := E.π_pos I
  set s := σ * (1 - θ) with hsdef
  have hfee : ∀ i j, linFee E A θ s p k i j =
      θ / (E.r + s) * (-(ab E A s j - ab E A s I) * k i) := by
    intro i j
    rw [linFee_eq hI hs hK h]
    by_cases hj : j = I
    · rw [hj]; ring
    · rw [hk.2.2 j hj]; ring
  have hrow : ∀ i, ∑ j, nss E σ i j * linFee E A θ s p k i j =
      θ / (E.r + s) * (-k i) * (E.δ * E.π i / (σ + E.δ) * (avg E A - ab E A s I) +
        σ * E.π i / (σ + E.δ) * (ab E A s i - ab E A s I)) := by
    intro i
    have := sum_nss_mul E σ i (fun j => ab E A s j - ab E A s I)
    rw [avg_sub, avg_ab E A hs, avg_const] at this
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hfee]; ring
  simp only [hrow]
  rw [Finset.sum_eq_single I (fun j _ hj => by rw [hk.2.2 j hj]; ring)
    (fun h => absurd (Finset.mem_univ I) h), hk.2.1]
  unfold fee1231 ab
  simp only [← hsdef]
  have hd1 : E.r + s + E.δ ≠ 0 := by positivity
  have hd2 : σ + E.δ ≠ 0 := by positivity
  have hd3 : E.r + s ≠ 0 := by positivity
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 334, eq. (12.31): the left side
`(σ(υ)/υ) δθc/((r + σ(υ)(1 − θ) + δ)(σ(υ) + δ))`. -/
noncomputable def lhs1231 (σm : ℝ → ℝ) (r δ θ c υ : ℝ) : ℝ := profit σm (fee1231 r δ θ c) υ

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334: for `0 ≤ θ ≤ 1`, the average fee (12.31) is strictly
decreasing in the contact rate `σ ≥ 0` when `δθc > 0`. -/
theorem fee1231_strictAntiOn {r δ θ c : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hc : 0 < c) : StrictAntiOn (fee1231 r δ θ c) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) ≤ x := hx
  have hy' : (0 : ℝ) ≤ y := hy
  have h1θ : 0 ≤ 1 - θ := by linarith
  unfold fee1231
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  have : x * (1 - θ) ≤ y * (1 - θ) := mul_le_mul_of_nonneg_right hxy.le h1θ
  have h2 : 0 < r + x * (1 - θ) + δ := by positivity
  nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334: the left side of (12.31) is strictly decreasing in
`υ > 0`. -/
theorem lhs1231_strictAntiOn (hm : Matching σm) {r δ θ c : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : 0 < c) : StrictAntiOn (lhs1231 σm r δ θ c) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  have hratio := hm.ratio_anti hx hy hxy
  simp only at hratio
  have hσ := hm.mono (Set.mem_Ici.mpr hx'.le) (Set.mem_Ici.mpr hy'.le) hxy
  have hf := fee1231_strictAntiOn hr hδ hθ0 hθ1 hc (Set.mem_Ici.mpr (hm.nonneg hx'.le))
    (Set.mem_Ici.mpr (hm.nonneg hy'.le)) hσ
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hfy : 0 < fee1231 r δ θ c (σm y) := by
    unfold fee1231; have := hm.nonneg hy'.le; positivity
  unfold lhs1231 profit
  calc σm y / y * fee1231 r δ θ c (σm y) < σm x / x * fee1231 r δ θ c (σm y) :=
        mul_lt_mul_of_pos_right hratio hfy
    _ ≤ σm x / x * fee1231 r δ θ c (σm x) :=
        mul_le_mul_of_nonneg_left hf.le (div_nonneg (hm.nonneg hx'.le) hx'.le)

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334: with linear technologies the free-entry equilibrium is
unique. -/
theorem entry_unique_1231 (hm : Matching σm) {r δ θ c κ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : 0 < c) {υ1 υ2 : ℝ} (h1 : 0 < υ1) (h2 : 0 < υ2)
    (e1 : lhs1231 σm r δ θ c υ1 = κ) (e2 : lhs1231 σm r δ θ c υ2 = κ) : υ1 = υ2 :=
  (lhs1231_strictAntiOn hm hr hδ hθ0 hθ1 hc).injOn h1 h2 (e1.trans e2.symm)

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334: a comparative-statics device: if the profit curves are
strictly decreasing and the second lies above the first, the second equilibrium is larger. -/
theorem entry_shift {G1 G2 : ℝ → ℝ} (hG2 : StrictAntiOn G2 (Set.Ioi 0))
    (habove : ∀ υ, 0 < υ → G1 υ < G2 υ) {υ1 υ2 κ : ℝ} (h1 : 0 < υ1) (h2 : 0 < υ2)
    (e1 : G1 υ1 = κ) (e2 : G2 υ2 = κ) : υ1 < υ2 := by
  by_contra hle
  push Not at hle
  have h3 := habove υ1 h1
  rcases hle.eq_or_lt with h | h
  · rw [h] at e2; linarith
  · have := hG2 h2 h1 h; linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334: `∂υ/∂κ < 0` in (12.31): `κ₁ < κ₂` gives `υ₂ < υ₁`. -/
theorem entry_kappa_anti_1231 (hm : Matching σm) {r δ θ c : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : 0 < c) {κ1 κ2 υ1 υ2 : ℝ} (h1 : 0 < υ1) (h2 : 0 < υ2)
    (e1 : lhs1231 σm r δ θ c υ1 = κ1) (e2 : lhs1231 σm r δ θ c υ2 = κ2) (hκ : κ1 < κ2) :
    υ2 < υ1 := by
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with h | h
  · rw [h] at e1; linarith
  · have := lhs1231_strictAntiOn hm hr hδ hθ0 hθ1 hc h1 h2 h; linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334: `∂υ/∂θ > 0` in (12.31): `θ₁ < θ₂` gives `υ₁ < υ₂`. -/
theorem entry_theta_mono_1231 (hm : Matching σm) {r δ c κ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hc : 0 < c) {θ1 θ2 υ1 υ2 : ℝ} (hθ1 : 0 < θ1) (h12 : θ1 < θ2) (hθ2 : θ2 ≤ 1)
    (h1 : 0 < υ1) (h2 : 0 < υ2) (e1 : lhs1231 σm r δ θ1 c υ1 = κ)
    (e2 : lhs1231 σm r δ θ2 c υ2 = κ) : υ1 < υ2 := by
  refine entry_shift (lhs1231_strictAntiOn hm hr hδ (hθ1.trans h12) hθ2 hc) (fun υ hυ => ?_)
    h1 h2 e1 e2
  have hσ := hm.nonneg hυ.le
  have hratio : 0 < σm υ / υ := div_pos (hm.pos hυ) hυ
  unfold lhs1231 profit fee1231
  apply mul_lt_mul_of_pos_left _ hratio
  rw [div_lt_div_iff₀ (by have : 0 ≤ 1 - θ1 := by linarith
                          positivity) (by have : 0 ≤ 1 - θ2 := by linarith
                                          positivity)]
  have : 0 < δ * c * (σm υ + δ) := by positivity
  nlinarith [mul_pos this (show 0 < θ2 - θ1 by linarith)]

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334: `∂υ/∂K > 0` in (12.31) (with `c = (A_I − Ā)K`,
`A_I > Ā`): `c₁ < c₂` gives `υ₁ < υ₂`. -/
theorem entry_K_mono_1231 (hm : Matching σm) {r δ θ κ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {c1 c2 υ1 υ2 : ℝ} (hc1 : 0 < c1) (h12 : c1 < c2)
    (h1 : 0 < υ1) (h2 : 0 < υ2) (e1 : lhs1231 σm r δ θ c1 υ1 = κ)
    (e2 : lhs1231 σm r δ θ c2 υ2 = κ) : υ1 < υ2 := by
  refine entry_shift (lhs1231_strictAntiOn hm hr hδ hθ0 hθ1 (hc1.trans h12)) (fun υ hυ => ?_)
    h1 h2 e1 e2
  have hσ := hm.nonneg hυ.le
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hratio : 0 < σm υ / υ := div_pos (hm.pos hυ) hυ
  unfold lhs1231 profit fee1231
  apply mul_lt_mul_of_pos_left _ hratio
  apply div_lt_div_of_pos_right _ (by positivity)
  exact mul_lt_mul_of_pos_left h12 (by positivity)

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334: at a given contact rate `σ` the average fee (12.31)
changes with `δ` by the sign of `aσ − δ₁δ₂`, `a = r + σ(1 − θ)`. -/
theorem fee1231_delta_sub {r θ c σ δ1 δ2 : ℝ} (hr : 0 < r) (hθ1 : θ ≤ 1) (hσ : 0 ≤ σ)
    (hδ1 : 0 < δ1) (hδ2 : 0 < δ2) :
    fee1231 r δ2 θ c σ - fee1231 r δ1 θ c σ =
      θ * c * (δ2 - δ1) * ((r + σ * (1 - θ)) * σ - δ1 * δ2) /
        ((r + σ * (1 - θ) + δ1) * (σ + δ1) * ((r + σ * (1 - θ) + δ2) * (σ + δ2))) := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  have : 0 < r + σ * (1 - θ) := by positivity
  unfold fee1231
  field_simp
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), p. 334 (`dυ/dδ ≷ 0`): let `υ₁` solve (12.31) with `δ₁` and `υ₂`
with `δ₂ > δ₁`, and `a = r + σ(υ₁)(1 − θ)`. If `δ₁δ₂ < aσ(υ₁)` then `υ₁ < υ₂`; if
`δ₁δ₂ > aσ(υ₁)` then `υ₂ < υ₁`. -/
theorem entry_delta_1231 (hm : Matching σm) {r θ c κ : ℝ} (hr : 0 < r) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hc : 0 < c) {δ1 δ2 υ1 υ2 : ℝ} (hδ1 : 0 < δ1) (h12 : δ1 < δ2) (h1 : 0 < υ1)
    (h2 : 0 < υ2) (e1 : lhs1231 σm r δ1 θ c υ1 = κ) (e2 : lhs1231 σm r δ2 θ c υ2 = κ) :
    (δ1 * δ2 < (r + σm υ1 * (1 - θ)) * σm υ1 → υ1 < υ2) ∧
      ((r + σm υ1 * (1 - θ)) * σm υ1 < δ1 * δ2 → υ2 < υ1) := by
  have hδ2 : 0 < δ2 := hδ1.trans h12
  have hσ := hm.nonneg h1.le
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hratio : 0 < σm υ1 / υ1 := div_pos (hm.pos h1) h1
  have hd := fee1231_delta_sub (c := c) hr hθ1 hσ hδ1 hδ2
  have hden : 0 < (r + σm υ1 * (1 - θ) + δ1) * (σm υ1 + δ1) *
      ((r + σm υ1 * (1 - θ) + δ2) * (σm υ1 + δ2)) := by positivity
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have hup : lhs1231 σm r δ1 θ c υ1 < lhs1231 σm r δ2 θ c υ1 := by
      unfold lhs1231 profit
      apply mul_lt_mul_of_pos_left _ hratio
      have : 0 < fee1231 r δ2 θ c (σm υ1) - fee1231 r δ1 θ c (σm υ1) := by
        rw [hd]
        apply div_pos _ hden
        have : 0 < δ2 - δ1 := by linarith
        have : 0 < (r + σm υ1 * (1 - θ)) * σm υ1 - δ1 * δ2 := by linarith
        positivity
      linarith
    rcases hle.eq_or_lt with h | h
    · rw [h] at e2; linarith
    · have := lhs1231_strictAntiOn hm hr hδ2 hθ0 hθ1 hc h2 h1 h; linarith
  · intro hgt
    by_contra hle
    push Not at hle
    have hdown : lhs1231 σm r δ2 θ c υ1 < lhs1231 σm r δ1 θ c υ1 := by
      unfold lhs1231 profit
      apply mul_lt_mul_of_pos_left _ hratio
      have : fee1231 r δ2 θ c (σm υ1) - fee1231 r δ1 θ c (σm υ1) < 0 := by
        rw [hd]
        apply div_neg_of_neg_of_pos _ hden
        have : 0 < δ2 - δ1 := by linarith
        have : 0 < θ * c * (δ2 - δ1) := by positivity
        nlinarith
      linarith
    rcases hle.eq_or_lt with h | h
    · rw [← h] at e2; linarith
    · have := lhs1231_strictAntiOn hm hr hδ2 hθ0 hθ1 hc h1 h2 h; linarith

/-- Nosal and Rocheteau (2011), p. 334: `σ(υ) = √υ` satisfies the book's assumptions on the
matching function, with `σ(υ)/υ → ∞` as `υ → 0⁺`. -/
theorem sqrt_matching : Matching Real.sqrt where
  zero := Real.sqrt_zero
  mono := fun x hx y _ hxy => Real.sqrt_lt_sqrt hx hxy
  ratio_anti := by
    intro x hx y hy hxy
    have hx' : (0 : ℝ) < x := hx
    have hy' : (0 : ℝ) < y := hy
    simp only
    rw [div_lt_div_iff₀ hy' hx']
    have h1 := Real.sqrt_lt_sqrt hx'.le hxy
    have hsx := Real.sq_sqrt hx'.le
    have hsy := Real.sq_sqrt hy'.le
    have hpx := Real.sqrt_pos.mpr hx'
    have hpy := Real.sqrt_pos.mpr hy'
    have e : Real.sqrt x * y - Real.sqrt y * x =
        Real.sqrt x * Real.sqrt y * (Real.sqrt y - Real.sqrt x) := by
      linear_combination (-Real.sqrt x) * hsy + (Real.sqrt y) * hsx
    have := mul_pos (mul_pos hpx hpy) (sub_pos.mpr h1)
    linarith
  cont := Real.continuous_sqrt.continuousOn
  lim_top := Real.tendsto_sqrt_atTop
  ratio_lim := by
    have h := Real.tendsto_sqrt_atTop.inv_tendsto_atTop
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with υ hυ
    have hs := Real.sq_sqrt hυ.le
    have : 0 < Real.sqrt υ := Real.sqrt_pos.mpr hυ
    simp only [Pi.inv_apply]
    field_simp
    nlinarith

/-- Nosal and Rocheteau (2011), p. 334: for `σ(υ) = √υ`, `σ(υ)/υ → ∞` as `υ → 0⁺`. -/
theorem sqrt_ratio_tendsto : Tendsto (fun υ => Real.sqrt υ / υ) (𝓝[>] 0) atTop := by
  have h : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [Real.sqrt_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with υ hυ
      exact Real.sqrt_pos.mpr hυ
  refine (tendsto_inv_nhdsGT_zero.comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with υ hυ
  have hυ' : (0 : ℝ) < υ := hυ
  have hs := Real.sq_sqrt hυ'.le
  have : 0 < Real.sqrt υ := Real.sqrt_pos.mpr hυ'
  simp only [Function.comp_apply]
  field_simp
  nlinarith

/-- Nosal and Rocheteau (2011), p. 334 (corrected existence, linear technologies): with
`σ(υ)/υ → ∞` as `υ → 0⁺`, (12.31) has a solution `υ > 0` for every `κ > 0`. -/
theorem entry_exists_1231 {σm : ℝ → ℝ} (hm : Matching σm) {r δ θ c : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : 0 < c)
    (hinf : Tendsto (fun υ => σm υ / υ) (𝓝[>] 0) atTop) {κ : ℝ} (hκ : 0 < κ) :
    ∃ υ, 0 < υ ∧ lhs1231 σm r δ θ c υ = κ := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  refine exists_entry hm (Φ := fee1231 r δ θ c) ?_ (fun x hx => ?_) (B := fee1231 r δ θ c 0)
    (fun x hx => ?_) ?_ hinf hκ
  · unfold fee1231
    refine continuousOn_const.div (((continuousOn_const.add (continuousOn_id.mul
      continuousOn_const)).add continuousOn_const).mul (continuousOn_id.add continuousOn_const))
      fun x hx => ?_
    have : (0 : ℝ) ≤ x := hx
    positivity
  · have : (0 : ℝ) ≤ x := hx
    unfold fee1231; positivity
  · rcases hx.eq_or_lt with h | h
    · rw [← h]
    · exact (fee1231_strictAntiOn hr hδ hθ0 hθ1 hc (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr hx) h).le
  · unfold fee1231; positivity

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), pp. 332–334 (counterexample, linear technologies, any
`θ ∈ (0, 1]`): with `σ(υ) = 2√(1 + υ) − 2` and `κ ≥ θc/(r + δ)` no `υ > 0` solves (12.31),
although dealers have bargaining power `θ > 0`. -/
theorem no_entry_1231_sigmaC {r δ θ c κ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hc : 0 < c) (hκ : 0 < κ) (hκc : fee1231 r δ θ c 0 ≤ κ) {υ : ℝ}
    (hυ : 0 < υ) : lhs1231 sigmaC r δ θ c υ < κ := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  refine no_entry_sigmaC (fun x hx => ?_) (B := fee1231 r δ θ c 0) (fun x hx => ?_) hκ hκc hυ
  · have : (0 : ℝ) ≤ x := hx
    unfold fee1231; positivity
  · rcases hx.eq_or_lt with h | h
    · rw [← h]
    · exact (fee1231_strictAntiOn hr hδ hθ0 hθ1 hc (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr hx) h).le

/-- Nosal and Rocheteau (2011), p. 334 ("`dυ/dδ ≷ 0`": both signs occur): with `σ(υ) = √υ`,
`r = 1`, `θ = 1/2`, `c = 1`, the equilibrium measure of dealers rises from `δ = 1/2` to `δ = 1`
(at `κ` making `υ = 1` the equilibrium for `δ = 1/2`) and falls from `δ = 2` to `δ = 3` (at `κ`
making `υ = 1` the equilibrium for `δ = 2`). -/
theorem entry_delta_both_signs :
    (∃ υ2, 1 < υ2 ∧ lhs1231 Real.sqrt 1 1 (1 / 2) 1 υ2 = lhs1231 Real.sqrt 1 (1 / 2) (1 / 2) 1 1) ∧
      ∃ υ2, 0 < υ2 ∧ υ2 < 1 ∧
        lhs1231 Real.sqrt 1 3 (1 / 2) 1 υ2 = lhs1231 Real.sqrt 1 2 (1 / 2) 1 1 := by
  have hκ1 : 0 < lhs1231 Real.sqrt 1 (1 / 2) (1 / 2) 1 1 := by
    unfold lhs1231 profit fee1231; simp only [Real.sqrt_one]; norm_num
  have hκ2 : 0 < lhs1231 Real.sqrt 1 2 (1 / 2) 1 1 := by
    unfold lhs1231 profit fee1231; simp only [Real.sqrt_one]; norm_num
  obtain ⟨u, hu, hue⟩ := entry_exists_1231 sqrt_matching (θ := 1 / 2) (c := 1) one_pos one_pos
    (by norm_num) (by norm_num) one_pos sqrt_ratio_tendsto hκ1
  obtain ⟨v, hv, hve⟩ := entry_exists_1231 sqrt_matching (θ := 1 / 2) (c := 1) one_pos
    (by norm_num : (0 : ℝ) < 3) (by norm_num) (by norm_num) one_pos sqrt_ratio_tendsto hκ2
  refine ⟨⟨u, ?_, hue⟩, ⟨v, hv, ?_, hve⟩⟩
  · exact (entry_delta_1231 sqrt_matching one_pos (by norm_num) (by norm_num) one_pos
      (by norm_num) (by norm_num) one_pos hu rfl hue).1 (by simp only [Real.sqrt_one]; norm_num)
  · exact (entry_delta_1231 sqrt_matching one_pos (by norm_num) (by norm_num) one_pos
      (by norm_num) (by norm_num) one_pos hv rfl hve).2 (by simp only [Real.sqrt_one]; norm_num)

/-! ### Linear matching -/

omit [Fintype ι] [DecidableEq ι] in
/-- Nosal and Rocheteau (2011), pp. 335–336: with linear matching `σ(υ) = σ₀υ` and a constant
average fee `φ̄`, the profit is `σ₀φ̄` for every `υ > 0`: no `υ > 0` is an equilibrium if
`σ₀φ̄ < κ` (`υ = 0`), profits are positive for every `υ` if `σ₀φ̄ > κ` (`υ = ∞`), and every `υ` is
an equilibrium if `σ₀φ̄ = κ`. -/
theorem linear_matching_profit {σ0 φbar : ℝ} {υ : ℝ} (hυ : 0 < υ) :
    profit (fun υ => σ0 * υ) (fun _ => φbar) υ = σ0 * φbar := by
  unfold profit
  field_simp

end NosalRocheteau.OTCMarkets.FreeEntry
