/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NROTCMarkets.AssetPrices

/-!
# Intermediation fees and bid–ask spreads

Nosal and Rocheteau (2011), Chapter 12, Section 12.4, pp. 329–332, eqs. (12.26)–(12.27).

* **Cobb–Douglas fees (12.26).** (12.14) with `f̄_j(k) = ā_j k^α` is (12.26) (`fee_1226`). In
  equilibrium everything depends on `(r, s)` only through the weight `w = (r + s)/(r + s + δ)`:
  `k_j = K ā_j^(1/(1−α)) / Σ π ā^(1/(1−α))`, `rp = α (Σ π ā^(1/(1−α)) / K)^(1−α)`
  (`demand_cd_eq_kW`, `rp_cd_eq`), so the equilibrium fee is `feeW` (`fee_cd_eq_feeW`).
* **Signs and limits.** The fee is nonnegative and bounded by
  `θ(A_j − A_i)(k_j^α − k_i^α)/(r + s + δ)` (`feeW_nonneg`, `feeW_le`); it is strictly positive
  when `θ > 0` and `A_i ≠ A_j` for every `r > 0`, `s ≥ 0` (`feeW_pos`). As `σ → ∞` (with `θ < 1`)
  it tends to `0` (`tendsto_feeW_sigma_atTop`). The p. 330 claim "as `σ → 0` the fee goes to `0`"
  holds in the stated patient regime: as `r + s → 0` the fee tends to `0`
  (`tendsto_feeW_patient`); with `r > 0` fixed it is false: as `σ → 0⁺` the fee tends to the
  positive value at `σ = 0` (`tendsto_feeW_sigma_zero`, `not_tendsto_feeW_sigma_zero`).
* **The limit `α → 1⁻` (p. 331).** The Cobb–Douglas equilibrium converges to the linear one:
  `k_j → 0` for `j ≠ I`, `k_I → K/π_I`, `rp → ā_I` (`tendsto_kW_alpha_one_off`,
  `tendsto_kW_alpha_one_top`, `tendsto_rpW_alpha_one`); fees tend to `0` except in states `(I, j)`,
  `j ≠ I` (`tendsto_feeW_alpha_one_zero`), where they tend to (12.27)
  (`tendsto_feeW_alpha_one_1227`).
* **Linear technologies (12.27), bid–ask spreads.** In the linear equilibrium of (12.25) fees are
  zero except in states `(I, j)`, `j ≠ I` (`linFee_eq_zero`), where the fee is (12.27)
  `θ(A_I − A_j)k_I/(r + s + δ)` (`linFee_1227`); the ask price is `p`, the bid price is
  `p − θ(A_I − A_j)/(r + s + δ) < p` (`bid_eq`, `bid_lt`); the spread decreases in `σ` (for
  `0 < θ < 1`) and in `δ`, increases in `θ` and in `A_I − A_j` (`hasDerivAt_spread_sigma`,
  `hasDerivAt_spread_delta`, `hasDerivAt_spread_theta`, `spread_strictMono_gap`). The book's
  "decreasing in `σ`" fails at `θ = 1`, where the spread does not depend on `σ`
  (`spread_theta_one`).
-/

namespace NosalRocheteau.OTCMarkets.FeesSpreads

open Filter Topology NosalRocheteau.OTCMarkets.Valuation NosalRocheteau.OTCMarkets.SteadyState
open NosalRocheteau.OTCMarkets.AssetPrices

variable {ι : Type*} [Fintype ι] (E : Econ ι)

/-! ### The Cobb–Douglas maximisation -/

/-- Nosal and Rocheteau (2011), p. 326: for `a, c > 0` and `0 < α < 1`,
`k* = (αa/c)^(1/(1−α))` is the strict maximiser of `a k^α − ck` on `[0, ∞)`. -/
theorem cd_strict_max {a c α : ℝ} (ha : 0 < a) (hc : 0 < c) (h0 : 0 < α) (h1 : α < 1) :
    ∀ x, 0 ≤ x → x ≠ (α * a / c) ^ (1 / (1 - α)) →
      a * x ^ α - c * x <
        a * ((α * a / c) ^ (1 / (1 - α))) ^ α - c * (α * a / c) ^ (1 / (1 - α)) := by
  have hx : 0 < α * a / c := by positivity
  have hm : margInv ((cobbDouglasSmooth (ι := Unit) (fun _ => a) (fun _ => ha) α h0 h1).f' ())
      c = (α * a / c) ^ (1 / (1 - α)) := by
    rw [margInv_eq_iff ((cobbDouglasSmooth (ι := Unit) (fun _ => a) (fun _ => ha) α h0
      h1).isMarginal ()) hc (Real.rpow_pos_of_pos hx _)]
    change a * (α * ((α * a / c) ^ (1 / (1 - α))) ^ (α - 1)) = c
    rw [rpow_beta_alpha_sub_one h1 hx.le]
    field_simp
  have := marginal_argmax ((cobbDouglasSmooth (ι := Unit) (fun _ => a) (fun _ => ha) α h0
    h1).isMarginal ()) ((cobbDouglas (ι := Unit) (fun _ => a) (fun _ => ha) α h0 h1).cont ())
    ((cobbDouglasSmooth (ι := Unit) (fun _ => a) (fun _ => ha) α h0 h1).hasDeriv ()) hc
  rw [hm] at this
  exact this

/-! ### Equilibrium objects as functions of the weight `w` -/

/-- Nosal and Rocheteau (2011), p. 327: `ā_j = Ā + w(A_j − Ā)` as a function of `w`. -/
noncomputable def abW (A : ι → ℝ) (w : ℝ) (j : ι) : ℝ := avg E A + w * (A j - avg E A)

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): `M = Σ_j π_j ā_j^(1/(1−α))`. -/
noncomputable def Mw (A : ι → ℝ) (α w : ℝ) : ℝ := avg E (fun j => abW E A w j ^ (1 / (1 - α)))

/-- Nosal and Rocheteau (2011), pp. 326–327, eqs. (12.21)–(12.22): equilibrium holdings
`k_j = K ā_j^(1/(1−α)) / M`. -/
noncomputable def kW (A : ι → ℝ) (α K w : ℝ) (j : ι) : ℝ :=
  K * abW E A w j ^ (1 / (1 - α)) / Mw E A α w

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): the flow price `rp = α (M/K)^(1−α)`. -/
noncomputable def rpW (A : ι → ℝ) (α K w : ℝ) : ℝ := α * (Mw E A α w / K) ^ (1 - α)

/-- Nosal and Rocheteau (2011), p. 330, eq. (12.26): the bracket
`ā_j(k_j^α − k_i^α) − rp(k_j − k_i)` of the fee of an investor holding `k_i` who wants `k_j`. -/
noncomputable def bracketW (A : ι → ℝ) (α K w : ℝ) (i j : ι) : ℝ :=
  abW E A w j * (kW E A α K w j ^ α - kW E A α K w i ^ α) -
    rpW E A α K w * (kW E A α K w j - kW E A α K w i)

/-- Nosal and Rocheteau (2011), p. 326: the weight `w = (r + s)/(r + s + δ)` with `r` free. -/
noncomputable def wtR (r s : ℝ) : ℝ := (r + s) / (r + s + E.δ)

/-- Nosal and Rocheteau (2011), p. 330, eq. (12.26): the equilibrium fee
`φ_j(k_i) = θ/(r + s) [ā_j(k_j^α − k_i^α) − rp(k_j − k_i)]` as a function of `(r, s)`. -/
noncomputable def feeW (A : ι → ℝ) (α K θ r s : ℝ) (i j : ι) : ℝ :=
  θ / (r + s) * bracketW E A α K (wtR E r s) i j

variable {E}

/-- Nosal and Rocheteau (2011), p. 327: `ā_j = (1 − w)Ā + wA_j > 0` for `w ∈ [0, 1]`. -/
theorem abW_pos [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {w : ℝ} (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (j : ι) : 0 < abW E A w j := by
  have hAb := avg_pos E hA
  have : abW E A w j = (1 - w) * avg E A + w * A j := by unfold abW; ring
  rw [this]
  rcases hw0.eq_or_lt with h | h
  · rw [← h]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hAb
  · have := hA j
    have : 0 ≤ 1 - w := by linarith
    positivity

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): `Σ_j π_j ā_j^(1/(1−α)) > 0`. -/
theorem Mw_pos [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) (α : ℝ) {w : ℝ} (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) : 0 < Mw E A α w :=
  Finset.sum_pos (fun j _ => mul_pos (E.π_pos j) (Real.rpow_pos_of_pos
    (abW_pos hA hw0 hw1 j) _)) Finset.univ_nonempty

/-- Nosal and Rocheteau (2011), p. 326, eq. (12.21): the equilibrium holdings are positive. -/
theorem kW_pos [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) (α : ℝ) {K w : ℝ} (hK : 0 < K)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (j : ι) : 0 < kW E A α K w j := by
  have := Mw_pos (E := E) hA α hw0 hw1
  have := Real.rpow_pos_of_pos (abW_pos (E := E) hA hw0 hw1 j) (1 / (1 - α))
  unfold kW
  positivity

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): the flow price `rp` is positive. -/
theorem rpW_pos [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h0 : 0 < α) {K w : ℝ}
    (hK : 0 < K) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : 0 < rpW E A α K w :=
  mul_pos h0 (Real.rpow_pos_of_pos (div_pos (Mw_pos hA α hw0 hw1) hK) _)

/-- Nosal and Rocheteau (2011), p. 326, eq. (12.21): `k_j = (αā_j/(rp))^(1/(1−α))` at the flow
price `rpW`. -/
theorem kW_eq [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {K w : ℝ} (hK : 0 < K) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (j : ι) :
    kW E A α K w j = (α * abW E A w j / rpW E A α K w) ^ (1 / (1 - α)) := by
  have hM := Mw_pos (E := E) hA α hw0 hw1
  have hab := abW_pos (E := E) hA hw0 hw1 j
  have hX : 0 < (Mw E A α w / K) ^ (1 - α) := Real.rpow_pos_of_pos (div_pos hM hK) _
  unfold rpW
  rw [show α * abW E A w j / (α * (Mw E A α w / K) ^ (1 - α)) =
      abW E A w j / (Mw E A α w / K) ^ (1 - α) by field_simp,
    Real.div_rpow hab.le hX.le, rpow_one_sub_beta h1 (div_pos hM hK).le]
  unfold kW
  field_simp

/-- Nosal and Rocheteau (2011), p. 330, eq. (12.26): `k_j` maximises `ā_j k^α − rpk`, so the
bracket is nonnegative, and it is positive when `k_i ≠ k_j`. -/
theorem bracketW_nonneg [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {K w : ℝ} (hK : 0 < K) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (i j : ι) :
    0 ≤ bracketW E A α K w i j ∧
      (kW E A α K w i ≠ kW E A α K w j → 0 < bracketW E A α K w i j) := by
  have hmax := cd_strict_max (abW_pos (E := E) hA hw0 hw1 j) (rpW_pos (E := E) hA h0 hK hw0 hw1)
    h0 h1
  rw [← kW_eq hA h0 h1 hK hw0 hw1 j] at hmax
  have hki := (kW_pos (E := E) hA α hK hw0 hw1 i).le
  unfold bracketW
  constructor
  · by_cases h : kW E A α K w i = kW E A α K w j
    · rw [h]; simp
    · have := hmax _ hki h
      linarith
  · intro h
    have := hmax _ hki h
    linarith

/-- Nosal and Rocheteau (2011), pp. 330–331: the bracket is at most
`(ā_j − ā_i)(k_j^α − k_i^α)`, because `k_i` maximises `ā_i k^α − rpk`. -/
theorem bracketW_le [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {K w : ℝ} (hK : 0 < K) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (i j : ι) :
    bracketW E A α K w i j ≤
      (abW E A w j - abW E A w i) * (kW E A α K w j ^ α - kW E A α K w i ^ α) := by
  have hmax := cd_strict_max (abW_pos (E := E) hA hw0 hw1 i) (rpW_pos (E := E) hA h0 hK hw0 hw1)
    h0 h1
  rw [← kW_eq hA h0 h1 hK hw0 hw1 i] at hmax
  have hkj := (kW_pos (E := E) hA α hK hw0 hw1 j).le
  have hle : abW E A w i * kW E A α K w j ^ α - rpW E A α K w * kW E A α K w j ≤
      abW E A w i * kW E A α K w i ^ α - rpW E A α K w * kW E A α K w i := by
    by_cases h : kW E A α K w j = kW E A α K w i
    · rw [h]
    · exact (hmax _ hkj h).le
  unfold bracketW
  nlinarith

/-- Nosal and Rocheteau (2011), p. 330: for `w > 0` and `A_i ≠ A_j`, `k_i ≠ k_j`. -/
theorem kW_ne [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h1 : α < 1) {K w : ℝ}
    (hK : 0 < K) (hw0 : 0 < w) (hw1 : w ≤ 1) {i j : ι} (hij : A i ≠ A j) :
    kW E A α K w i ≠ kW E A α K w j := by
  have hM := Mw_pos (E := E) hA α hw0.le hw1
  have hb : 0 < 1 / (1 - α) := by have : 0 < 1 - α := by linarith
                                  positivity
  have hai := abW_pos (E := E) hA hw0.le hw1 i
  have haj := abW_pos (E := E) hA hw0.le hw1 j
  have hne : abW E A w i ≠ abW E A w j := by
    unfold abW
    intro h
    apply hij
    have : w * (A i - A j) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  intro h
  unfold kW at h
  rw [div_left_inj' hM.ne', mul_right_inj' hK.ne'] at h
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd h (Real.rpow_lt_rpow hai.le hlt hb).ne
  · exact absurd h (Real.rpow_lt_rpow haj.le hlt hb).ne'

/-! ### The link with the economy -/

/-- Nosal and Rocheteau (2011), p. 330, eq. (12.26): with `f_j(k) = A_j k^α`, the fee (12.14)
is `θ/(r + s)[ā_j(k_j^α − k_i^α) − rp(k_j − k_i)]`. -/
theorem fee_1226 (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (θ s p : ℝ) (kt : ι → ℝ) (i j : ι) :
    θ / (E.r + s) * (fbar E (cobbDouglas A hA α h0 h1).f s j (kt j) -
      fbar E (cobbDouglas A hA α h0 h1).f s j (kt i) - E.r * p * (kt j - kt i)) =
      θ / (E.r + s) * (ab E A s j * (kt j ^ α - kt i ^ α) - E.r * p * (kt j - kt i)) := by
  have e1 := fbar_mul E A (fun k => k ^ α) s j (kt j)
  have e2 := fbar_mul E A (fun k => k ^ α) s j (kt i)
  simp only [cobbDouglas]
  rw [e1, e2]
  ring

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): `r p = α (M/K)^(1−α)` at the price (12.22). -/
theorem rp_cd_eq [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {K s : ℝ} (hs : 0 ≤ s) (hK : 0 < K) :
    E.r * priceCD E A α K s = rpW E A α K (wt E s) := by
  have hr := E.r_pos
  have hw := wt_mem E hs
  have hM := Mw_pos (E := E) hA α hw.1.le hw.2.le
  have hc : 0 < α / E.r := div_pos h0 hr
  have hsum : ∑ j, E.π j * (α * ab E A s j / E.r) ^ (1 / (1 - α)) =
      (α / E.r) ^ (1 / (1 - α)) * Mw E A α (wt E s) := by
    unfold Mw avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hab := abW_pos (E := E) hA hw.1.le hw.2.le j
    rw [show α * ab E A s j / E.r = (α / E.r) * abW E A (wt E s) j by
      rw [ab_eq E A hs]; unfold abW; ring, Real.mul_rpow hc.le hab.le]
    ring
  unfold priceCD rpW
  rw [hsum, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hc.le _) (div_pos hM hK).le,
    rpow_beta_one_sub h1 hc.le]
  field_simp

/-- Nosal and Rocheteau (2011), pp. 326–327: the equilibrium holdings are
`k_j = K ā_j^(1/(1−α))/M`. -/
theorem demand_cd_eq_kW [Nonempty ι] (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {K s : ℝ} (hs : 0 ≤ s) (hK : 0 < K) (j : ι) :
    demand E (cobbDouglasSmooth A hA α h0 h1) s
      (clearingPrice E (fun i => fbar E (cobbDouglasSmooth A hA α h0 h1).f' s i) K) j =
      kW E A α K (wt E s) j := by
  have hw := wt_mem E hs
  rw [clearingPrice_cd E A hA h0 h1 hs hK, demand_cd E A hA h0 h1 hs
    (priceCD_pos E hA h0 hs hK) j, rp_cd_eq hA h0 h1 hs hK, kW_eq hA h0 h1 hK hw.1.le hw.2.le,
    ab_eq E A hs]
  rfl

/-- Nosal and Rocheteau (2011), p. 330, eq. (12.26): the equilibrium fee (12.14) of the
Cobb–Douglas economy (demands (12.21), price (12.22)) is `feeW` evaluated at `r = E.r`. -/
theorem fee_cd_eq_feeW [Nonempty ι] (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {θ K s : ℝ} (hs : 0 ≤ s) (hK : 0 < K) (i j : ι) :
    let S := cobbDouglasSmooth A hA α h0 h1
    let p := clearingPrice E (fun i => fbar E S.f' s i) K
    θ / (E.r + s) * (fbar E (cobbDouglas A hA α h0 h1).f s j (demand E S s p j) -
      fbar E (cobbDouglas A hA α h0 h1).f s j (demand E S s p i) -
      E.r * p * (demand E S s p j - demand E S s p i)) = feeW E A α K θ E.r s i j := by
  intro S p
  rw [fee_1226 A hA h0 h1]
  have hk : ∀ l, demand E S s p l = kW E A α K (wt E s) l :=
    fun l => demand_cd_eq_kW (E := E) A hA h0 h1 hs hK l
  have hrp : E.r * p = rpW E A α K (wt E s) := by
    simp only [p, S]
    rw [clearingPrice_cd E A hA h0 h1 hs hK]
    exact rp_cd_eq hA h0 h1 hs hK
  rw [hk i, hk j, hrp, ab_eq E A hs]
  rfl

/-! ### Signs and limits of the fee -/

/-- Nosal and Rocheteau (2011), p. 330: `0 ≤ w < 1` for `r > 0`, `s ≥ 0`. -/
theorem wtR_mem {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) : 0 < wtR E r s ∧ wtR E r s < 1 := by
  have := E.δ_pos
  refine ⟨by unfold wtR; positivity, ?_⟩
  unfold wtR
  rw [div_lt_one (by positivity)]
  linarith

/-- Nosal and Rocheteau (2011), p. 330: the fee is nonnegative. -/
theorem feeW_nonneg [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {K θ r s : ℝ} (hK : 0 < K) (hθ : 0 ≤ θ) (hr : 0 < r) (hs : 0 ≤ s)
    (i j : ι) : 0 ≤ feeW E A α K θ r s i j := by
  have hw := wtR_mem (E := E) hr hs
  exact mul_nonneg (by positivity) (bracketW_nonneg hA h0 h1 hK hw.1.le hw.2.le i j).1

/-- Nosal and Rocheteau (2011), pp. 330–331: "when `σ` is neither too small nor too large,
`k_i ≠ k_j` so that intermediation fees are positive": for `θ > 0`, `r > 0`, `s ≥ 0` and
`A_i ≠ A_j` the fee is positive. -/
theorem feeW_pos [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {K θ r s : ℝ} (hK : 0 < K) (hθ : 0 < θ) (hr : 0 < r) (hs : 0 ≤ s) {i j : ι}
    (hij : A i ≠ A j) : 0 < feeW E A α K θ r s i j := by
  have hw := wtR_mem (E := E) hr hs
  exact mul_pos (by positivity) ((bracketW_nonneg hA h0 h1 hK hw.1.le hw.2.le i j).2
    (kW_ne hA h1 hK hw.1 hw.2.le hij))

/-- Nosal and Rocheteau (2011), pp. 330–331: the fee is at most
`θ(A_j − A_i)(k_j^α − k_i^α)/(r + s + δ)`. -/
theorem feeW_le [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {K θ r s : ℝ} (hK : 0 < K) (hθ : 0 ≤ θ) (hr : 0 < r) (hs : 0 ≤ s)
    (i j : ι) :
    feeW E A α K θ r s i j ≤ θ * ((A j - A i) * (kW E A α K (wtR E r s) j ^ α -
      kW E A α K (wtR E r s) i ^ α)) / (r + s + E.δ) := by
  have hδ := E.δ_pos
  have hw := wtR_mem (E := E) hr hs
  have hle := bracketW_le (E := E) hA h0 h1 hK hw.1.le hw.2.le i j
  have hab : abW E A (wtR E r s) j - abW E A (wtR E r s) i =
      (r + s) / (r + s + E.δ) * (A j - A i) := by
    unfold abW wtR; ring
  rw [hab] at hle
  unfold feeW
  calc θ / (r + s) * bracketW E A α K (wtR E r s) i j
      ≤ θ / (r + s) * ((r + s) / (r + s + E.δ) * (A j - A i) *
        (kW E A α K (wtR E r s) j ^ α - kW E A α K (wtR E r s) i ^ α)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by field_simp

/-- Nosal and Rocheteau (2011), p. 330: continuity of the equilibrium objects in `w ∈ [0, 1]`:
if `w(t) → w₀ ∈ [0, 1]` then the bracket of (12.26) converges, and so do `k_j` and `k_j^α`. -/
theorem tendsto_bracketW [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ} {K : ℝ}
    (hK : 0 < K) {β : Type*} {l : Filter β} {w : β → ℝ} {w0 : ℝ}
    (hw : Tendsto w l (𝓝 w0)) (hw0 : 0 ≤ w0) (hw1 : w0 ≤ 1) (i j : ι) :
    Tendsto (fun t => kW E A α K (w t) j ^ α) l (𝓝 (kW E A α K w0 j ^ α)) ∧
      Tendsto (fun t => bracketW E A α K (w t) i j) l (𝓝 (bracketW E A α K w0 i j)) := by
  have hab : ∀ m, Tendsto (fun t => abW E A (w t) m) l (𝓝 (abW E A w0 m)) := fun m =>
    tendsto_const_nhds.add (hw.mul tendsto_const_nhds)
  have habp : ∀ m, Tendsto (fun t => abW E A (w t) m ^ (1 / (1 - α))) l
      (𝓝 (abW E A w0 m ^ (1 / (1 - α)))) := fun m =>
    (hab m).rpow_const (Or.inl (abW_pos hA hw0 hw1 m).ne')
  have hM : Tendsto (fun t => Mw E A α (w t)) l (𝓝 (Mw E A α w0)) :=
    tendsto_finsetSum Finset.univ fun m _ => (habp m).const_mul (E.π m)
  have hk : ∀ m, Tendsto (fun t => kW E A α K (w t) m) l (𝓝 (kW E A α K w0 m)) := fun m =>
    ((habp m).const_mul K).div hM (Mw_pos hA α hw0 hw1).ne'
  have hkα : ∀ m, Tendsto (fun t => kW E A α K (w t) m ^ α) l (𝓝 (kW E A α K w0 m ^ α)) :=
    fun m => (hk m).rpow_const (Or.inl (kW_pos hA α hK hw0 hw1 m).ne')
  have hrp : Tendsto (fun t => rpW E A α K (w t)) l (𝓝 (rpW E A α K w0)) :=
    ((hM.div_const K).rpow_const (Or.inl (div_pos (Mw_pos hA α hw0 hw1) hK).ne')).const_mul α
  exact ⟨hkα j, ((hab j).mul ((hkα j).sub (hkα i))).sub (hrp.mul ((hk j).sub (hk i)))⟩

/-- Nosal and Rocheteau (2011), p. 330 ("if `σ` tends to infinity … `φ_j(k_i)` approaches
`0`"): for `θ < 1` and `r > 0`, the fee tends to `0` as `σ → ∞`. -/
theorem tendsto_feeW_sigma_atTop [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ}
    {K θ r : ℝ} (hK : 0 < K) (hθ : θ < 1) (hr : 0 < r) (i j : ι) :
    Tendsto (fun σ => feeW E A α K θ r (σ * (1 - θ)) i j) atTop (𝓝 0) := by
  have hδ := E.δ_pos
  have hs : Tendsto (fun σ : ℝ => σ * (1 - θ)) atTop atTop :=
    tendsto_id.atTop_mul_const (by linarith)
  have hrs : Tendsto (fun σ : ℝ => r + σ * (1 - θ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ hs
  have hw : Tendsto (fun σ => wtR E r (σ * (1 - θ))) atTop (𝓝 1) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ E.δ hrs)).const_mul
      E.δ
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [mul_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hs.eventually (eventually_ge_atTop 0)] with σ hσ
    have : r + σ * (1 - θ) + E.δ ≠ 0 := by positivity
    simp only [wtR, Function.comp_apply]
    field_simp
    ring
  have hB := (tendsto_bracketW (E := E) (α := α) hA hK hw zero_le_one le_rfl i j).2
  have hf : Tendsto (fun σ => θ / (r + σ * (1 - θ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hrs
  have := hf.mul hB
  rw [zero_mul] at this
  exact this

/-- Nosal and Rocheteau (2011), p. 330 (the patient regime, made precise): if `r → 0` and
`s → 0` jointly (`r > 0`, `s ≥ 0`), the fee tends to `0`: holdings reflect average productivity
and trade sizes vanish faster than the factor `θ/(r + s)` grows. -/
theorem tendsto_feeW_patient [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) {K θ : ℝ} (hK : 0 < K) (hθ : 0 ≤ θ) {β : Type*} {l : Filter β}
    {r s : β → ℝ} (hpos : ∀ᶠ t in l, 0 < r t ∧ 0 ≤ s t)
    (hlim : Tendsto (fun t => r t + s t) l (𝓝 0)) (i j : ι) :
    Tendsto (fun t => feeW E A α K θ (r t) (s t) i j) l (𝓝 0) := by
  have hδ := E.δ_pos
  have hw : Tendsto (fun t => wtR E (r t) (s t)) l (𝓝 0) := by
    have := hlim.div (hlim.add_const E.δ) (by simp only [zero_add]; exact hδ.ne')
    rw [zero_div] at this
    exact this
  obtain ⟨hkj, _⟩ := tendsto_bracketW (E := E) (α := α) hA hK hw le_rfl zero_le_one i j
  obtain ⟨hki, _⟩ := tendsto_bracketW (E := E) (α := α) hA hK hw le_rfl zero_le_one j i
  have hk0 : kW E A α K 0 j = kW E A α K 0 i := by
    simp only [kW, abW, zero_mul, add_zero]
  have hU := ((((tendsto_const_nhds (x := A j - A i)).mul (hkj.sub hki)).const_mul θ).div
    (hlim.add_const E.δ) (by simp only [zero_add]; exact hδ.ne'))
  rw [hk0, sub_self, mul_zero, mul_zero, zero_div] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [hpos] with t ht
    exact feeW_nonneg hA h0 h1 hK hθ ht.1 ht.2 i j
  · filter_upwards [hpos] with t ht
    exact (feeW_le (E := E) hA h0 h1 hK hθ ht.1 ht.2 i j).trans_eq rfl

/-- Nosal and Rocheteau (2011), p. 330: with `r > 0` fixed, as `σ → 0⁺` the fee tends to its
value at `σ = 0`. -/
theorem tendsto_feeW_sigma_zero [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ}
    {K θ r : ℝ} (hK : 0 < K) (hr : 0 < r) (i j : ι) :
    Tendsto (fun σ => feeW E A α K θ r (σ * (1 - θ)) i j) (𝓝[>] 0)
      (𝓝 (feeW E A α K θ r 0 i j)) := by
  have hδ := E.δ_pos
  have hs : Tendsto (fun σ : ℝ => σ * (1 - θ)) (𝓝[>] 0) (𝓝 0) := by
    have := ((tendsto_id (x := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).mul_const (1 - θ)
    simpa only [id, zero_mul] using this
  have hrs : Tendsto (fun σ : ℝ => r + σ * (1 - θ)) (𝓝[>] 0) (𝓝 (r + 0)) :=
    tendsto_const_nhds.add hs
  have hw : Tendsto (fun σ => wtR E r (σ * (1 - θ))) (𝓝[>] 0) (𝓝 (wtR E r 0)) :=
    hrs.div (hrs.add_const E.δ) (by positivity)
  have hw0 := wtR_mem (E := E) hr le_rfl
  have hB := (tendsto_bracketW (E := E) (α := α) hA hK hw hw0.1.le hw0.2.le i j).2
  have hf : Tendsto (fun σ => θ / (r + σ * (1 - θ))) (𝓝[>] 0) (𝓝 (θ / (r + 0))) :=
    tendsto_const_nhds.div hrs (by positivity)
  exact hf.mul hB

/-- Nosal and Rocheteau (2011), p. 330 (correction, counterexample): "if `σ` tends to zero … the
intermediation fee goes to `0`" is false with `r > 0` fixed: for `θ > 0` and `A_i ≠ A_j` the
fee tends to a positive limit as `σ → 0⁺` (investors with different productivities still choose
different holdings at `σ = 0`, as p. 333 says); it holds only as `r → 0` too
(`tendsto_feeW_patient`). -/
theorem not_tendsto_feeW_sigma_zero [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) {K θ r : ℝ} (hK : 0 < K) (hθ : 0 < θ) (hr : 0 < r) {i j : ι}
    (hij : A i ≠ A j) :
    ¬ Tendsto (fun σ => feeW E A α K θ r (σ * (1 - θ)) i j) (𝓝[>] 0) (𝓝 0) := by
  intro h
  have := tendsto_nhds_unique (tendsto_feeW_sigma_zero (E := E) (α := α) hA hK hr i j) h
  have hpos := feeW_pos (E := E) hA h0 h1 hK hθ hr le_rfl hij
  linarith

/-! ### The linear limit `α → 1` (p. 331) -/

/-- Nosal and Rocheteau (2011), p. 331: as `α → 1⁻`, the exponent `1/(1−α) → ∞`. -/
theorem tendsto_beta : Tendsto (fun α : ℝ => 1 / (1 - α)) (𝓝[<] 1) atTop := by
  have h : Tendsto (fun α : ℝ => 1 - α) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_id (x := 𝓝[<] (1 : ℝ))).mono_right nhdsWithin_le_nhds)
      simpa only [id, sub_self] using this
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact sub_pos.mpr (Set.mem_Iio.mp hα)
  refine (tendsto_inv_nhdsGT_zero.comp h).congr fun α => ?_
  simp only [Function.comp_apply, one_div]

/-- Nosal and Rocheteau (2011), p. 331: for `0 ≤ q < 1`, `q^(1/(1−α)) → 0` as `α → 1⁻`. -/
theorem tendsto_ratio_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun α : ℝ => q ^ (1 / (1 - α))) (𝓝[<] 1) (𝓝 0) :=
  (tendsto_rpow_atTop_of_base_lt_one q (by linarith) hq1).comp tendsto_beta

variable (E) in
/-- Nosal and Rocheteau (2011), p. 331: `D = Σ_m π_m (ā_m/ā_I)^(1/(1−α))`, the normalised sum. -/
noncomputable def Dnorm (A : ι → ℝ) (I : ι) (α w : ℝ) : ℝ :=
  avg E (fun m => (abW E A w m / abW E A w I) ^ (1 / (1 - α)))

variable (E) in
/-- Nosal and Rocheteau (2011), p. 331: `k_j = K (ā_j/ā_I)^(1/(1−α)) / D`. -/
theorem kW_eq_ratio [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) (α : ℝ) {K w : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (I j : ι) :
    kW E A α K w j = K * (abW E A w j / abW E A w I) ^ (1 / (1 - α)) / Dnorm E A I α w := by
  have hI := abW_pos (E := E) hA hw0 hw1 I
  have hbI : 0 < abW E A w I ^ (1 / (1 - α)) := Real.rpow_pos_of_pos hI _
  have hM := Mw_pos (E := E) hA α hw0 hw1
  have hD : Dnorm E A I α w = Mw E A α w / abW E A w I ^ (1 / (1 - α)) := by
    unfold Dnorm Mw avg
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    beta_reduce
    rw [Real.div_rpow (abW_pos hA hw0 hw1 m).le hI.le]
    ring
  rw [hD, Real.div_rpow (abW_pos hA hw0 hw1 j).le hI.le]
  unfold kW
  field_simp

/-- Nosal and Rocheteau (2011), p. 331: if `A_j < A_I` for `j ≠ I` and `w > 0`, then as `α → 1⁻`
the normalised sum tends to `π_I`. -/
theorem tendsto_Dnorm [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {I : ι}
    (hI : ∀ j, j ≠ I → A j < A I) {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    Tendsto (fun α => Dnorm E A I α w) (𝓝[<] 1) (𝓝 (E.π I)) := by
  classical
  have hIpos := abW_pos (E := E) hA hw0.le hw1 I
  have hterm : ∀ m, Tendsto (fun α : ℝ => E.π m * (abW E A w m / abW E A w I) ^ (1 / (1 - α)))
      (𝓝[<] 1) (𝓝 (if m = I then E.π I else 0)) := by
    intro m
    by_cases hm : m = I
    · rw [hm, div_self hIpos.ne']
      simp only [Real.one_rpow, mul_one, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [hm, ↓reduceIte]
      have hlt : abW E A w m < abW E A w I := by
        unfold abW
        nlinarith [hI m hm]
      have := (tendsto_ratio_pow (div_nonneg (abW_pos hA hw0.le hw1 m).le hIpos.le)
        ((div_lt_one hIpos).2 hlt)).const_mul (E.π m)
      rwa [mul_zero] at this
  have h := tendsto_finsetSum Finset.univ fun m (_ : m ∈ Finset.univ) => hterm m
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h

/-- Nosal and Rocheteau (2011), p. 331: as `α → 1⁻`, `k_j → 0` for `j ≠ I`. -/
theorem tendsto_kW_alpha_one_off [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {I : ι}
    (hI : ∀ j, j ≠ I → A j < A I) {K w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) {j : ι} (hj : j ≠ I) :
    Tendsto (fun α => kW E A α K w j) (𝓝[<] 1) (𝓝 0) := by
  have hIpos := abW_pos (E := E) hA hw0.le hw1 I
  have hlt : abW E A w j < abW E A w I := by unfold abW; nlinarith [hI j hj]
  have h := ((tendsto_ratio_pow (div_nonneg (abW_pos (E := E) hA hw0.le hw1 j).le hIpos.le)
    ((div_lt_one hIpos).2 hlt)).const_mul K).div (tendsto_Dnorm hA hI hw0 hw1)
    (E.π_pos I).ne'
  rw [mul_zero, zero_div] at h
  exact h.congr fun α => (kW_eq_ratio E hA α hw0.le hw1 I j).symm

/-- Nosal and Rocheteau (2011), p. 331: as `α → 1⁻`, `k_I → K/π_I`. -/
theorem tendsto_kW_alpha_one_top [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {I : ι}
    (hI : ∀ j, j ≠ I → A j < A I) {K w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    Tendsto (fun α => kW E A α K w I) (𝓝[<] 1) (𝓝 (K / E.π I)) := by
  have hIpos := abW_pos (E := E) hA hw0.le hw1 I
  have h := (tendsto_const_nhds (x := K)).div (tendsto_Dnorm hA hI hw0 hw1) (E.π_pos I).ne'
  refine h.congr fun α => ?_
  simp only [Pi.div_apply]
  rw [kW_eq_ratio E hA α hw0.le hw1 I I, div_self hIpos.ne', Real.one_rpow, mul_one]

/-- Nosal and Rocheteau (2011), p. 331: as `α → 1⁻`, `rp → ā_I = [(r + s)A_I + δĀ]/(r + s + δ)`,
the linear price (12.25). -/
theorem tendsto_rpW_alpha_one [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {I : ι}
    (hI : ∀ j, j ≠ I → A j < A I) {K w : ℝ} (hK : 0 < K) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    Tendsto (fun α => rpW E A α K w) (𝓝[<] 1) (𝓝 (abW E A w I)) := by
  have hIpos := abW_pos (E := E) hA hw0.le hw1 I
  have hα : Tendsto (fun α : ℝ => α) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have h1α : Tendsto (fun α : ℝ => 1 - α) (𝓝[<] 1) (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hα
    rwa [sub_self] at this
  have hpow := ((tendsto_Dnorm (E := E) hA hI hw0 hw1).div_const K).rpow h1α
    (Or.inl (div_pos (E.π_pos I) hK).ne')
  rw [Real.rpow_zero] at hpow
  have h := (hα.mul (tendsto_const_nhds (x := abW E A w I))).mul hpow
  rw [one_mul, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα1
  have hα1' : α < 1 := hα1
  have hD : Mw E A α w = abW E A w I ^ (1 / (1 - α)) * Dnorm E A I α w := by
    unfold Mw Dnorm avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    beta_reduce
    rw [Real.div_rpow (abW_pos hA hw0.le hw1 m).le hIpos.le]
    have : 0 < abW E A w I ^ (1 / (1 - α)) := Real.rpow_pos_of_pos hIpos _
    field_simp
  have hDpos : 0 < Dnorm E A I α w := by
    have := Mw_pos (E := E) hA α hw0.le hw1
    rw [hD] at this
    exact pos_of_mul_pos_right this (Real.rpow_pos_of_pos hIpos _).le
  unfold rpW
  rw [hD, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hIpos.le _) (div_pos hDpos hK).le,
    rpow_beta_one_sub hα1' hIpos.le]
  ring

/-- Nosal and Rocheteau (2011), p. 331: as `α → 1⁻` the bracket of (12.26) tends to
`(ā_j − ā_I)(L_j − L_i)` where `L` are the limit holdings. -/
theorem tendsto_bracketW_alpha_one [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {I : ι}
    (hI : ∀ j, j ≠ I → A j < A I) {K w : ℝ} (hK : 0 < K) (hw0 : 0 < w) (hw1 : w ≤ 1) {i j : ι}
    {Li Lj : ℝ} (hi : Tendsto (fun α => kW E A α K w i) (𝓝[<] 1) (𝓝 Li))
    (hj : Tendsto (fun α => kW E A α K w j) (𝓝[<] 1) (𝓝 Lj)) :
    Tendsto (fun α => bracketW E A α K w i j) (𝓝[<] 1)
      (𝓝 ((abW E A w j - abW E A w I) * (Lj - Li))) := by
  have hα : Tendsto (fun α : ℝ => α) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hiα := hi.rpow hα (Or.inr one_pos)
  have hjα := hj.rpow hα (Or.inr one_pos)
  rw [Real.rpow_one] at hiα hjα
  have h := ((tendsto_const_nhds (x := abW E A w j)).mul (hjα.sub hiα)).sub
    ((tendsto_rpW_alpha_one (E := E) hA hI hK hw0 hw1).mul (hj.sub hi))
  have e : abW E A w j * (Lj - Li) - abW E A w I * (Lj - Li) =
      (abW E A w j - abW E A w I) * (Lj - Li) := by ring
  rw [e] at h
  exact h

/-- Nosal and Rocheteau (2011), p. 331: as `α → 1⁻` the fee `φ_j(k_i)` tends to `0` for all
`(i, j) ∉ {I} × {j ≠ I}`: no fee when investors keep or buy the asset. -/
theorem tendsto_feeW_alpha_one_zero [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {I : ι}
    (hI : ∀ j, j ≠ I → A j < A I) {K θ r s : ℝ} (hK : 0 < K) (hr : 0 < r) (hs : 0 ≤ s)
    {i j : ι} (hij : ¬ (i = I ∧ j ≠ I)) :
    Tendsto (fun α => feeW E A α K θ r s i j) (𝓝[<] 1) (𝓝 0) := by
  have hw := wtR_mem (E := E) hr hs
  have hlim : ∀ m, ∃ L, Tendsto (fun α => kW E A α K (wtR E r s) m) (𝓝[<] 1) (𝓝 L) ∧
      (m ≠ I → L = 0) := by
    intro m
    by_cases hm : m = I
    · rw [hm]
      exact ⟨_, tendsto_kW_alpha_one_top hA hI hw.1 hw.2.le, fun h => absurd rfl h⟩
    · exact ⟨0, tendsto_kW_alpha_one_off hA hI hw.1 hw.2.le hm, fun _ => rfl⟩
  obtain ⟨Li, hi, hLi⟩ := hlim i
  obtain ⟨Lj, hj, hLj⟩ := hlim j
  have h := (tendsto_bracketW_alpha_one (E := E) hA hI hK hw.1 hw.2.le hi hj).const_mul
    (θ / (r + s))
  have hz : (abW E A (wtR E r s) j - abW E A (wtR E r s) I) * (Lj - Li) = 0 := by
    by_cases hjI : j = I
    · rw [hjI, sub_self, zero_mul]
    · have hiI : i ≠ I := fun h => hij ⟨h, hjI⟩
      rw [hLi hiI, hLj hjI, sub_self, mul_zero]
  rw [hz, mul_zero] at h
  exact h

/-- Nosal and Rocheteau (2011), p. 331, eq. (12.27) as the limit `α → 1⁻`: for `j ≠ I` the fee of
an investor holding `k_I` tends to `θ(A_I − A_j) k_I/(r + s + δ)` with `k_I = K/π_I`. -/
theorem tendsto_feeW_alpha_one_1227 [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {I : ι}
    (hI : ∀ j, j ≠ I → A j < A I) {K θ r s : ℝ} (hK : 0 < K) (hr : 0 < r) (hs : 0 ≤ s)
    {j : ι} (hj : j ≠ I) :
    Tendsto (fun α => feeW E A α K θ r s I j) (𝓝[<] 1)
      (𝓝 (θ * (A I - A j) / (r + s + E.δ) * (K / E.π I))) := by
  have hδ := E.δ_pos
  have hw := wtR_mem (E := E) hr hs
  have h := (tendsto_bracketW_alpha_one (E := E) hA hI hK hw.1 hw.2.le
    (tendsto_kW_alpha_one_top (K := K) hA hI hw.1 hw.2.le)
    (tendsto_kW_alpha_one_off hA hI hw.1 hw.2.le hj)).const_mul (θ / (r + s))
  have e : θ * (A I - A j) / (r + s + E.δ) * (K / E.π I) =
      θ / (r + s) * ((abW E A (wtR E r s) j - abW E A (wtR E r s) I) * (0 - K / E.π I)) := by
    unfold abW wtR
    have : r + s ≠ 0 := by positivity
    have : r + s + E.δ ≠ 0 := by positivity
    have := E.π_pos I
    field_simp
    ring
  rw [e]
  exact h

/-! ### Linear technologies: fees (12.27) and bid–ask spreads -/

variable (E) in
/-- Nosal and Rocheteau (2011), p. 331, eq. (12.14) with `f_j(k) = A_j k`: the fee of an investor
holding `k_i` who wants `k_j`. -/
noncomputable def linFee (A : ι → ℝ) (θ s p : ℝ) (k : ι → ℝ) (i j : ι) : ℝ :=
  θ / (E.r + s) * (fbar E (fun j x => A j * x) s j (k j) - fbar E (fun j x => A j * x) s j (k i) -
    E.r * p * (k j - k i))

/-- Nosal and Rocheteau (2011), p. 331: in the linear equilibrium the fee is
`θ/(r + s) (ā_j − ā_I)(k_j − k_i)`. -/
theorem linFee_eq [Nonempty ι] {A : ι → ℝ} {I : ι} (hI : ∀ j, j ≠ I → A j < A I) {s : ℝ}
    (hs : 0 ≤ s) {K : ℝ} (hK : 0 < K) {p : ℝ} {k : ι → ℝ} (h : LinEq E A s p k K) (θ : ℝ)
    (i j : ι) :
    linFee E A θ s p k i j = θ / (E.r + s) * ((ab E A s j - ab E A s I) * (k j - k i)) := by
  have hp := ((linear_equilibrium_iff E A I hI hs hK p k).1 h).1
  unfold linFee
  rw [fbar_mul E A (fun x => x), fbar_mul E A (fun x => x), hp]
  ring

/-- Nosal and Rocheteau (2011), p. 331: in the linear equilibrium fees are zero except in states
`(I, j)` with `j ≠ I` (investors selling the asset): no fee when investors buy or keep it. -/
theorem linFee_eq_zero [Nonempty ι] {A : ι → ℝ} {I : ι} (hI : ∀ j, j ≠ I → A j < A I) {s : ℝ}
    (hs : 0 ≤ s) {K : ℝ} (hK : 0 < K) {p : ℝ} {k : ι → ℝ} (h : LinEq E A s p k K) (θ : ℝ)
    {i j : ι} (hij : ¬ (i = I ∧ j ≠ I)) : linFee E A θ s p k i j = 0 := by
  have hk := (linear_equilibrium_iff E A I hI hs hK p k).1 h
  rw [linFee_eq hI hs hK h]
  by_cases hj : j = I
  · rw [hj, sub_self, zero_mul, mul_zero]
  · have hi : i ≠ I := fun hi => hij ⟨hi, hj⟩
    rw [hk.2.2 j hj, hk.2.2 i hi, sub_self, mul_zero, mul_zero]

/-- Nosal and Rocheteau (2011), p. 331, eq. (12.27): an investor of type `j ≠ I` holding `k_I`
pays `φ_j(k_I) = θ(A_I − A_j) k_I/(r + s + δ)`, proportional to the quantity traded. -/
theorem linFee_1227 [Nonempty ι] {A : ι → ℝ} {I : ι} (hI : ∀ j, j ≠ I → A j < A I) {s : ℝ}
    (hs : 0 ≤ s) {K : ℝ} (hK : 0 < K) {p : ℝ} {k : ι → ℝ} (h : LinEq E A s p k K) (θ : ℝ)
    {j : ι} (hj : j ≠ I) :
    linFee E A θ s p k I j = θ * (A I - A j) / (E.r + s + E.δ) * k I := by
  have hr := E.r_pos
  have hδ := E.δ_pos
  have hk := (linear_equilibrium_iff E A I hI hs hK p k).1 h
  rw [linFee_eq hI hs hK h, hk.2.2 j hj]
  unfold ab
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 331: the bid price `p_j^b = p − θ(A_I − A_j)/(r + s + δ)`:
an investor of type `j ≠ I` selling `k_I` receives `p k_I − φ_j(k_I) = p_j^b k_I`. -/
theorem bid_eq [Nonempty ι] {A : ι → ℝ} {I : ι} (hI : ∀ j, j ≠ I → A j < A I) {s : ℝ}
    (hs : 0 ≤ s) {K : ℝ} (hK : 0 < K) {p : ℝ} {k : ι → ℝ} (h : LinEq E A s p k K) (θ : ℝ)
    {j : ι} (hj : j ≠ I) :
    p * k I - linFee E A θ s p k I j = (p - θ * (A I - A j) / (E.r + s + E.δ)) * k I := by
  rw [linFee_1227 hI hs hK h θ hj]
  ring

/-- Nosal and Rocheteau (2011), p. 331: for `θ > 0` the bid price is below the ask price `p`
(the price at which investors buy, paying no fee). -/
theorem bid_lt {A : ι → ℝ} {I j : ι} (hI : ∀ j, j ≠ I → A j < A I) (hj : j ≠ I) {θ s p : ℝ}
    (hθ : 0 < θ) (hs : 0 ≤ s) : p - θ * (A I - A j) / (E.r + s + E.δ) < p := by
  have := E.r_pos
  have := E.δ_pos
  have : 0 < A I - A j := by linarith [hI j hj]
  have : 0 < θ * (A I - A j) / (E.r + s + E.δ) := by positivity
  linarith

/-- Nosal and Rocheteau (2011), p. 331: the bid–ask spread `p^a − p_j^b = θ d/(r + σ(1 − θ) + δ)`
with `d = A_I − A_j`. -/
noncomputable def spread (r δ θ σ d : ℝ) : ℝ := θ * d / (r + σ * (1 - θ) + δ)

/-- Nosal and Rocheteau (2011), p. 331: `∂spread/∂σ = −θ(1 − θ)d/(r + σ(1 − θ) + δ)² < 0` for
`0 < θ < 1`, `d > 0`. -/
theorem hasDerivAt_spread_sigma {r δ θ σ d : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hσ : 0 ≤ σ) (hd : 0 < d) :
    HasDerivAt (fun σ => spread r δ θ σ d) (-(θ * (1 - θ) * d) / (r + σ * (1 - θ) + δ) ^ 2) σ ∧
      -(θ * (1 - θ) * d) / (r + σ * (1 - θ) + δ) ^ 2 < 0 := by
  have h1θ : 0 < 1 - θ := by linarith
  have hD : r + σ * (1 - θ) + δ ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · have hden := (((hasDerivAt_id' σ).mul_const (1 - θ)).const_add r).add_const δ
    have := (hasDerivAt_const σ (θ * d)).div hden hD
    unfold spread
    convert this using 1
    field_simp
    ring
  · have : 0 < θ * (1 - θ) * d := by positivity
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Nosal and Rocheteau (2011), p. 331 (correction): at `θ = 1` the spread `d/(r + δ)` does not
depend on `σ`, so "the spread is decreasing in `σ`" needs `θ < 1`. -/
theorem spread_theta_one (r δ σ1 σ2 d : ℝ) : spread r δ 1 σ1 d = spread r δ 1 σ2 d := by
  simp only [spread, sub_self, mul_zero]

/-- Nosal and Rocheteau (2011), p. 331: `∂spread/∂δ = −θd/(r + σ(1 − θ) + δ)² < 0` for `θ > 0`,
`d > 0`. -/
theorem hasDerivAt_spread_delta {r δ θ σ d : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hσ : 0 ≤ σ) (hd : 0 < d) :
    HasDerivAt (fun δ => spread r δ θ σ d) (-(θ * d) / (r + σ * (1 - θ) + δ) ^ 2) δ ∧
      -(θ * d) / (r + σ * (1 - θ) + δ) ^ 2 < 0 := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hD : r + σ * (1 - θ) + δ ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · have hden := (hasDerivAt_id' δ).const_add (r + σ * (1 - θ))
    have := (hasDerivAt_const δ (θ * d)).div hden hD
    unfold spread
    convert this using 1
    field_simp
    ring
  · have : 0 < θ * d := by positivity
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Nosal and Rocheteau (2011), p. 331: `∂spread/∂θ = d(r + σ + δ)/(r + σ(1 − θ) + δ)² > 0` for
`d > 0`. -/
theorem hasDerivAt_spread_theta {r δ θ σ d : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hθ1 : θ ≤ 1)
    (hσ : 0 ≤ σ) (hd : 0 < d) :
    HasDerivAt (fun θ => spread r δ θ σ d) (d * (r + σ + δ) / (r + σ * (1 - θ) + δ) ^ 2) θ ∧
      0 < d * (r + σ + δ) / (r + σ * (1 - θ) + δ) ^ 2 := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hD : r + σ * (1 - θ) + δ ≠ 0 := by positivity
  refine ⟨?_, by positivity⟩
  have hnum := (hasDerivAt_id' θ).mul_const d
  have hden := ((((hasDerivAt_id' θ).const_sub 1).const_mul σ).const_add r).add_const δ
  have := hnum.div hden hD
  unfold spread
  convert this using 1
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 332: for `θ > 0` the spread is strictly increasing in the
productivity gap `d = A_I − A_j`. -/
theorem spread_strictMono_gap {r δ θ σ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hσ : 0 ≤ σ) : StrictMono (fun d => spread r δ θ σ d) := by
  intro d1 d2 h
  have h1θ : 0 ≤ 1 - θ := by linarith
  unfold spread
  apply div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h hθ0) (by positivity)

end NosalRocheteau.OTCMarkets.FeesSpreads
