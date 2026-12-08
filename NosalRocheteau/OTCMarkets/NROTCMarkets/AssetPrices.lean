/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NROTCMarkets.SteadyState
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Trading frictions and asset prices

Nosal and Rocheteau (2011), Chapter 12, Section 12.3, pp. 326–329, eqs. (12.21)–(12.25).

With technologies `f_j(k) = A_j h(k)`, `f̄_j(k) = ā_j h(k)` where
`ā_j = [(r + s)A_j + δĀ]/(r + s + δ) = Ā + w(A_j − Ā)`, `w = (r + s)/(r + s + δ)`,
`Ā = Σ_j π_j A_j` and `s = σ(1 − θ)` (`fbar_mul`, `ab_eq`).

* **Cobb–Douglas (12.21)–(12.22).** `k_j = (αā_j/(rp))^(1/(1−α))` (`demand_cd`), the power mean
  of the frictionless `k_j^∞` and `k̄` (`demand_cd_powerMean`); for `θ < 1`, `k_j` increases with
  `σ` iff `A_j > Ā` and decreases iff `A_j < Ā` (`demand_cd_lt_iff`, `demand_cd_gt_iff`). At
  `θ = 1` it does not depend on `σ` (`demand_theta_one`, `cd_theta_one_counterex`): the
  book's claim needs `θ < 1`. The price is (12.22) (`priceCD_eq_1222`, `clearingPrice_cd`); the
  bracketed terms have constant mean `αĀ/r` (`avg_bracket`); the price is nondecreasing in `σ`
  (`priceCD_mono`) and strictly increasing if `θ < 1` and `A` is not constant
  (`priceCD_strictMono`), by Jensen's inequality for the convex `x^(1/(1−α))` applied to the
  mean-preserving spread `Ā + w(A_j − Ā)` (`convex_spread_le`, `strictConvex_spread_lt`).
* **Logarithmic case (12.23)–(12.24).** `k_j = ā_j/(rp) − 1` (`log_isMaxOn`); with interior
  holdings the price is `p = Ā/(r(1 + K))` (`price_log_1224`) and conversely this price clears the
  market whenever the holdings are interior (`price_log_exists`): independent of `σ` and `θ`.
* **Linear case (12.25).** An equilibrium has `k_j = 0` for `j ≠ I`, `k_I = K/π_I` and
  `rp = ā_I` (`linear_equilibrium_iff`), i.e. (12.25); `∂p/∂σ > 0` (needs `θ < 1`),
  `∂p/∂θ < 0`, `∂p/∂δ < 0` (`hasDerivAt_linPrice_sigma`, `hasDerivAt_linPrice_theta`,
  `hasDerivAt_linPrice_delta`).
-/

namespace NosalRocheteau.OTCMarkets.AssetPrices

open Filter Topology NosalRocheteau.OTCMarkets.Valuation NosalRocheteau.OTCMarkets.SteadyState

variable {ι : Type*} [Fintype ι] (E : Econ ι)

/-- Nosal and Rocheteau (2011), p. 326: `ā_j = [(r + s)A_j + δĀ]/(r + s + δ)`, the expected
productivity entering (12.21). -/
noncomputable def ab (A : ι → ℝ) (s : ℝ) (j : ι) : ℝ :=
  ((E.r + s) * A j + E.δ * avg E A) / (E.r + s + E.δ)

/-- Nosal and Rocheteau (2011), p. 326: the weight `w = (r + s)/(r + s + δ)` on current
productivity. -/
noncomputable def wt (s : ℝ) : ℝ := (E.r + s) / (E.r + s + E.δ)

/-- Nosal and Rocheteau (2011), p. 326: for technologies `A_j h(k)`, `f̄_j(k) = ā_j h(k)`. -/
theorem fbar_mul (A : ι → ℝ) (h : ℝ → ℝ) (s : ℝ) (j : ι) (k : ℝ) :
    fbar E (fun j k => A j * h k) s j k = ab E A s j * h k := by
  simp only [fbar, ab, avg]
  have : ∑ x, E.π x * (A x * h k) = (∑ x, E.π x * A x) * h k := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [this]
  ring

/-- Nosal and Rocheteau (2011), p. 327: `ā_j = Ā + w(A_j − Ā)`. -/
theorem ab_eq (A : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) (j : ι) :
    ab E A s j = avg E A + wt E s * (A j - avg E A) := by
  have : E.r + s + E.δ ≠ 0 := by have := E.r_pos; have := E.δ_pos; positivity
  simp only [ab, wt]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 326: `0 < w < 1` for `s ≥ 0`. -/
theorem wt_mem {s : ℝ} (hs : 0 ≤ s) : 0 < wt E s ∧ wt E s < 1 := by
  have := E.r_pos
  have := E.δ_pos
  refine ⟨by unfold wt; positivity, ?_⟩
  unfold wt
  rw [div_lt_one (by positivity)]
  linarith

/-- Nosal and Rocheteau (2011), p. 326: `w` is strictly increasing in `s ≥ 0`. -/
theorem wt_lt {s1 s2 : ℝ} (h1 : 0 ≤ s1) (h12 : s1 < s2) : wt E s1 < wt E s2 := by
  have : 0 ≤ s2 := by linarith
  have := E.r_pos
  have := E.δ_pos
  unfold wt
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 326: `Ā > 0` if every `A_j > 0`. -/
theorem avg_pos {A : ι → ℝ} [Nonempty ι] (hA : ∀ j, 0 < A j) : 0 < avg E A :=
  Finset.sum_pos (fun j _ => mul_pos (E.π_pos j) (hA j)) Finset.univ_nonempty

/-- Nosal and Rocheteau (2011), p. 326: `ā_j > 0` if every `A_j > 0`. -/
theorem ab_pos [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {s : ℝ} (hs : 0 ≤ s) (j : ι) :
    0 < ab E A s j := by
  have := E.r_pos
  have := E.δ_pos
  have := avg_pos E hA
  have := hA j
  unfold ab
  positivity

/-- Nosal and Rocheteau (2011), p. 327: the mean of `ā_j` is `Ā`. -/
theorem avg_ab (A : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) : avg E (ab E A s) = avg E A :=
  avg_fbar E (fun j (_ : ℝ) => A j) hs 0

/-- Nosal and Rocheteau (2011), p. 327: `ā_{j}(s₁) < ā_j(s₂)` for `s₁ < s₂` iff `A_j > Ā`. -/
theorem ab_lt_iff (A : ι → ℝ) {s1 s2 : ℝ} (h1 : 0 ≤ s1) (h12 : s1 < s2) (j : ι) :
    ab E A s1 j < ab E A s2 j ↔ avg E A < A j := by
  have hw := wt_lt E h1 h12
  rw [ab_eq E A h1, ab_eq E A (h1.trans h12.le), ← sub_pos]
  have key : avg E A + wt E s2 * (A j - avg E A) - (avg E A + wt E s1 * (A j - avg E A)) =
      (wt E s2 - wt E s1) * (A j - avg E A) := by ring
  rw [key, mul_pos_iff_of_pos_left (by linarith), sub_pos]

/-- Nosal and Rocheteau (2011), p. 327: `ā_j(s₂) < ā_j(s₁)` for `s₁ < s₂` iff `A_j < Ā`. -/
theorem ab_gt_iff (A : ι → ℝ) {s1 s2 : ℝ} (h1 : 0 ≤ s1) (h12 : s1 < s2) (j : ι) :
    ab E A s2 j < ab E A s1 j ↔ A j < avg E A := by
  have hw := wt_lt E h1 h12
  rw [ab_eq E A h1, ab_eq E A (h1.trans h12.le), ← sub_pos]
  have key : avg E A + wt E s1 * (A j - avg E A) - (avg E A + wt E s2 * (A j - avg E A)) =
      (wt E s2 - wt E s1) * (avg E A - A j) := by ring
  rw [key, mul_pos_iff_of_pos_left (by linarith), sub_pos]

/-! ### Cobb–Douglas: demands (12.21) -/

/-- Nosal and Rocheteau (2011), p. 326: `(x^(1/(1−α)))^(α−1) = x⁻¹` for `x ≥ 0`, `α < 1`. -/
theorem rpow_beta_alpha_sub_one {α x : ℝ} (h1 : α < 1) (hx : 0 ≤ x) :
    (x ^ (1 / (1 - α))) ^ (α - 1) = x⁻¹ := by
  rw [← Real.rpow_mul hx, show 1 / (1 - α) * (α - 1) = -1 by
    field_simp [show 1 - α ≠ 0 by linarith]; ring, Real.rpow_neg_one]

/-- Nosal and Rocheteau (2011), p. 327: `(x^(1/(1−α)))^(1−α) = x` for `x ≥ 0`, `α < 1`. -/
theorem rpow_beta_one_sub {α x : ℝ} (h1 : α < 1) (hx : 0 ≤ x) :
    (x ^ (1 / (1 - α))) ^ (1 - α) = x := by
  rw [← Real.rpow_mul hx, show 1 / (1 - α) * (1 - α) = 1 by
    field_simp [show 1 - α ≠ 0 by linarith], Real.rpow_one]

/-- Nosal and Rocheteau (2011), p. 327: `(x^(1−α))^(1/(1−α)) = x` for `x ≥ 0`, `α < 1`. -/
theorem rpow_one_sub_beta {α x : ℝ} (h1 : α < 1) (hx : 0 ≤ x) :
    (x ^ (1 - α)) ^ (1 / (1 - α)) = x := by
  rw [← Real.rpow_mul hx, show (1 - α) * (1 / (1 - α)) = 1 by
    field_simp [show 1 - α ≠ 0 by linarith], Real.rpow_one]

/-- Nosal and Rocheteau (2011), p. 326, eq. (12.21): with `f_j(k) = A_j k^α`, the demand of a
type-`j` investor is `k_j = [α ā_j/(rp)]^(1/(1−α))`. -/
theorem demand_cd [Nonempty ι] (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {s p : ℝ} (hs : 0 ≤ s) (hp : 0 < p) (j : ι) :
    demand E (cobbDouglasSmooth A hA α h0 h1) s p j =
      (α * ab E A s j / (E.r * p)) ^ (1 / (1 - α)) := by
  have hr := E.r_pos
  have hab := ab_pos E hA hs j
  have hx : 0 < α * ab E A s j / (E.r * p) := by positivity
  unfold demand
  rw [margInv_eq_iff (fbar_isMarginal _ hs j) (mul_pos hr hp) (Real.rpow_pos_of_pos hx _)]
  have := fbar_mul E A (fun k => α * k ^ (α - 1)) s j
    ((α * ab E A s j / (E.r * p)) ^ (1 / (1 - α)))
  simp only [cobbDouglasSmooth]
  rw [this, rpow_beta_alpha_sub_one h1 hx.le]
  field_simp

/-- Nosal and Rocheteau (2011), p. 327: `k_j` is the power mean
`[w (k_j^∞)^(1−α) + (1 − w) k̄^(1−α)]^(1/(1−α))` of the frictionless holdings
`k_j^∞ = (αA_j/(rp))^(1/(1−α))` and `k̄ = (αĀ/(rp))^(1/(1−α))`. -/
theorem demand_cd_powerMean [Nonempty ι] (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {s p : ℝ} (hs : 0 ≤ s) (hp : 0 < p) (j : ι) :
    demand E (cobbDouglasSmooth A hA α h0 h1) s p j =
      (wt E s * ((α * A j / (E.r * p)) ^ (1 / (1 - α))) ^ (1 - α) +
        (1 - wt E s) * ((α * avg E A / (E.r * p)) ^ (1 / (1 - α))) ^ (1 - α)) ^
        (1 / (1 - α)) := by
  have hr := E.r_pos
  have := avg_pos E hA
  have := hA j
  rw [demand_cd E A hA h0 h1 hs hp j, rpow_beta_one_sub h1 (by positivity),
    rpow_beta_one_sub h1 (by positivity), ab_eq E A hs]
  congr 1
  field_simp
  ring

/-- Nosal and Rocheteau (2011), pp. 326–327: for `θ < 1`, `p > 0` and `0 ≤ σ₁ < σ₂`,
`k_j(σ₁) < k_j(σ₂)` iff `A_j > Ā`: investors with above-average productivity demand more
capital when `σ` rises. -/
theorem demand_cd_lt_iff [Nonempty ι] (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {θ σ1 σ2 p : ℝ} (hθ : θ < 1) (hσ1 : 0 ≤ σ1) (h12 : σ1 < σ2) (hp : 0 < p)
    (j : ι) :
    demand E (cobbDouglasSmooth A hA α h0 h1) (σ1 * (1 - θ)) p j <
        demand E (cobbDouglasSmooth A hA α h0 h1) (σ2 * (1 - θ)) p j ↔ avg E A < A j := by
  have hr := E.r_pos
  have hs1 : 0 ≤ σ1 * (1 - θ) := mul_nonneg hσ1 (by linarith)
  have hs12 : σ1 * (1 - θ) < σ2 * (1 - θ) := mul_lt_mul_of_pos_right h12 (by linarith)
  have hs2 : 0 ≤ σ2 * (1 - θ) := hs1.trans hs12.le
  have hb : 0 < 1 / (1 - α) := by have : 0 < 1 - α := by linarith
                                  positivity
  have hab1 := ab_pos E hA hs1 j
  have hab2 := ab_pos E hA hs2 j
  rw [demand_cd E A hA h0 h1 hs1 hp j, demand_cd E A hA h0 h1 hs2 hp j,
    Real.rpow_lt_rpow_iff (by positivity) (by positivity) hb,
    div_lt_div_iff_of_pos_right (by positivity), mul_lt_mul_iff_right₀ h0]
  exact ab_lt_iff E A hs1 hs12 j

/-- Nosal and Rocheteau (2011), p. 327: for `θ < 1`, `p > 0` and `0 ≤ σ₁ < σ₂`,
`k_j(σ₂) < k_j(σ₁)` iff `A_j < Ā`. -/
theorem demand_cd_gt_iff [Nonempty ι] (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {θ σ1 σ2 p : ℝ} (hθ : θ < 1) (hσ1 : 0 ≤ σ1) (h12 : σ1 < σ2) (hp : 0 < p)
    (j : ι) :
    demand E (cobbDouglasSmooth A hA α h0 h1) (σ2 * (1 - θ)) p j <
        demand E (cobbDouglasSmooth A hA α h0 h1) (σ1 * (1 - θ)) p j ↔ A j < avg E A := by
  have hr := E.r_pos
  have hs1 : 0 ≤ σ1 * (1 - θ) := mul_nonneg hσ1 (by linarith)
  have hs12 : σ1 * (1 - θ) < σ2 * (1 - θ) := mul_lt_mul_of_pos_right h12 (by linarith)
  have hs2 : 0 ≤ σ2 * (1 - θ) := hs1.trans hs12.le
  have hb : 0 < 1 / (1 - α) := by have : 0 < 1 - α := by linarith
                                  positivity
  have hab1 := ab_pos E hA hs1 j
  have hab2 := ab_pos E hA hs2 j
  rw [demand_cd E A hA h0 h1 hs1 hp j, demand_cd E A hA h0 h1 hs2 hp j,
    Real.rpow_lt_rpow_iff (by positivity) (by positivity) hb,
    div_lt_div_iff_of_pos_right (by positivity), mul_lt_mul_iff_right₀ h0]
  exact ab_gt_iff E A hs1 hs12 j

/-- Nosal and Rocheteau (2011), pp. 326–327 (correction): at `θ = 1` the effective contact rate
`σ(1 − θ)` is `0`, so the demand does not depend on `σ`. -/
theorem demand_theta_one {T : Tech ι} (S : SmoothTech T) (σ1 σ2 p : ℝ) (j : ι) :
    demand E S (σ1 * (1 - 1)) p j = demand E S (σ2 * (1 - 1)) p j := by
  simp only [sub_self, mul_zero]

/-- Nosal and Rocheteau (2011), pp. 326–327 (correction, counterexample): "`k_j` increases with
`σ` as long as `A_j > Ā`" fails at `θ = 1`: two equally likely types with `A = (1, 2)`, `α = 1/2`,
`r = δ = 1`: type `1` has `A_1 = 2 > Ā = 3/2`, yet `k_1(σ = 1) = k_1(σ = 2)`. -/
theorem cd_theta_one_counterex :
    let A : Fin 2 → ℝ := fun j => (j : ℝ) + 1
    ∀ (hA : ∀ i, 0 < A i), avg (uniformEcon 1) A < A 1 ∧
      ¬ (demand (uniformEcon 1) (cobbDouglasSmooth A hA (1 / 2) (by norm_num) (by norm_num))
          (1 * (1 - 1)) 1 1 <
        demand (uniformEcon 1) (cobbDouglasSmooth A hA (1 / 2) (by norm_num) (by norm_num))
          (2 * (1 - 1)) 1 1) := by
  intro A hA
  refine ⟨?_, ?_⟩
  · simp only [avg, uniformEcon, A]
    rw [Fin.sum_univ_two]
    norm_num
  · rw [demand_theta_one (uniformEcon 1) _ 1 2]
    exact lt_irrefl _

/-! ### Cobb–Douglas: the price (12.22) -/

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): the price
`p = (Σ_j π_j (αā_j/r)^(1/(1−α)) / K)^(1−α)`. -/
noncomputable def priceCD (A : ι → ℝ) (α K s : ℝ) : ℝ :=
  ((∑ j, E.π j * (α * ab E A s j / E.r) ^ (1 / (1 - α))) / K) ^ (1 - α)

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): the sum `Σ_j π_j (αā_j/r)^(1/(1−α))` is
positive. -/
theorem sumCD_pos [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α s : ℝ} (h0 : 0 < α)
    (hs : 0 ≤ s) : 0 < ∑ j, E.π j * (α * ab E A s j / E.r) ^ (1 / (1 - α)) := by
  have hr := E.r_pos
  refine Finset.sum_pos (fun j _ => mul_pos (E.π_pos j) (Real.rpow_pos_of_pos ?_ _))
    Finset.univ_nonempty
  have := ab_pos E hA hs j
  positivity

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): the printed form
`p = K^(−(1−α)) [Σ_j π_j (αā_j/r)^(1/(1−α))]^(1−α)`. -/
theorem priceCD_eq_1222 [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α K s : ℝ} (h0 : 0 < α)
    (hs : 0 ≤ s) (hK : 0 < K) :
    priceCD E A α K s =
      K ^ (-(1 - α)) * (∑ j, E.π j * (α * ab E A s j / E.r) ^ (1 / (1 - α))) ^ (1 - α) := by
  have hM := sumCD_pos E hA h0 hs
  unfold priceCD
  rw [Real.div_rpow hM.le hK.le, Real.rpow_neg hK.le, div_eq_mul_inv, mul_comm]

/-- Nosal and Rocheteau (2011), p. 327: the price (12.22) is positive. -/
theorem priceCD_pos [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α K s : ℝ} (h0 : 0 < α)
    (hs : 0 ≤ s) (hK : 0 < K) : 0 < priceCD E A α K s :=
  Real.rpow_pos_of_pos (div_pos (sumCD_pos E hA h0 hs) hK) _

/-- Nosal and Rocheteau (2011), p. 327, eqs. (12.19), (12.21)–(12.22): at the price (12.22) the
Cobb–Douglas demands clear the market, `Σ_j π_j k_j = K`. -/
theorem aggDemand_priceCD [Nonempty ι] (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {s K : ℝ} (hs : 0 ≤ s) (hK : 0 < K) :
    aggDemand E (fun i => fbar E (cobbDouglasSmooth A hA α h0 h1).f' s i)
      (priceCD E A α K s) = K := by
  have hr := E.r_pos
  have hM := sumCD_pos E hA h0 hs
  have hp := priceCD_pos E hA h0 hs hK
  have hpb : priceCD E A α K s ^ (1 / (1 - α)) =
      (∑ j, E.π j * (α * ab E A s j / E.r) ^ (1 / (1 - α))) / K :=
    rpow_one_sub_beta h1 (div_pos hM hK).le
  have hterm : ∀ j, E.π j * margInv (fbar E (cobbDouglasSmooth A hA α h0 h1).f' s j)
      (E.r * priceCD E A α K s) = E.π j * (α * ab E A s j / E.r) ^ (1 / (1 - α)) /
        ((∑ j, E.π j * (α * ab E A s j / E.r) ^ (1 / (1 - α))) / K) := by
    intro j
    have := ab_pos E hA hs j
    have hd := demand_cd E A hA h0 h1 hs hp j
    unfold demand at hd
    rw [hd, show α * ab E A s j / (E.r * priceCD E A α K s) =
      (α * ab E A s j / E.r) / priceCD E A α K s by field_simp,
      Real.div_rpow (by positivity) hp.le, hpb]
    ring
  unfold aggDemand
  simp only [hterm]
  rw [← Finset.sum_div]
  field_simp

/-- Nosal and Rocheteau (2011), p. 327, eq. (12.22): the market-clearing price of the
Cobb–Douglas economy is (12.22). -/
theorem clearingPrice_cd [Nonempty ι] (A : ι → ℝ) (hA : ∀ i, 0 < A i) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {s K : ℝ} (hs : 0 ≤ s) (hK : 0 < K) :
    clearingPrice E (fun i => fbar E (cobbDouglasSmooth A hA α h0 h1).f' s i) K =
      priceCD E A α K s := by
  have hG : ∀ i, IsMarginal (fbar E (cobbDouglasSmooth A hA α h0 h1).f' s i) :=
    fun i => fbar_isMarginal _ hs i
  exact (existsUnique_clearing (E := E) hG hK).unique (clearingPrice_spec hG hK)
    ⟨priceCD_pos E hA h0 hs hK, aggDemand_priceCD E A hA h0 h1 hs hK⟩

/-- Nosal and Rocheteau (2011), p. 327: the mean of the bracketed terms of (12.22) is constant,
`Σ_j π_j αā_j/r = αĀ/r`. -/
theorem avg_bracket (A : ι → ℝ) (α : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    avg E (fun j => α * ab E A s j / E.r) = α * avg E A / E.r := by
  have : (fun j => α * ab E A s j / E.r) = fun j => (α / E.r) * ab E A s j := by
    funext j; ring
  rw [this, avg_smul, avg_ab E A hs]
  ring

/-! ### Jensen's inequality for the mean-preserving spread -/

/-- Nosal and Rocheteau (2011), pp. 327–328: for `φ` convex on `[0, ∞)`, `A_j ≥ 0` and
`0 ≤ w₁ ≤ w₂ ≤ 1`, the spread `Ā + w(A_j − Ā)` (mean `Ā`) raises the mean of `φ`. -/
theorem convex_spread_le {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Ici 0) φ) {A : ι → ℝ}
    (hA : ∀ j, 0 ≤ A j) {w1 w2 : ℝ} (h0 : 0 ≤ w1) (h12 : w1 ≤ w2) (h2 : w2 ≤ 1) :
    avg E (fun j => φ (avg E A + w1 * (A j - avg E A))) ≤
      avg E (fun j => φ (avg E A + w2 * (A j - avg E A))) := by
  set Ab := avg E A with hAbdef
  have hAb : 0 ≤ Ab := Finset.sum_nonneg fun j _ => mul_nonneg (E.π_pos j).le (hA j)
  rcases (h0.trans h12).eq_or_lt with hw2 | hw2
  · have : w1 = 0 := by linarith
    rw [this, ← hw2]
  set x : ι → ℝ := fun j => Ab + w2 * (A j - Ab) with hxdef
  have hx : ∀ j, x j ∈ Set.Ici 0 := fun j => by
    simp only [hxdef, Set.mem_Ici]; nlinarith [hA j]
  have hxavg : avg E x = Ab := by
    rw [hxdef, avg_add, avg_const, avg_smul, avg_sub, avg_const]; ring
  set l := w1 / w2 with hl
  have hl0 : 0 ≤ l := div_nonneg h0 hw2.le
  have hl1 : l ≤ 1 := (div_le_one hw2).2 h12
  have hpt : ∀ j, Ab + w1 * (A j - Ab) = l * x j + (1 - l) * Ab := by
    intro j; simp only [hl, hxdef]; field_simp; ring
  have hconv : ∀ j, φ (Ab + w1 * (A j - Ab)) ≤ l * φ (x j) + (1 - l) * φ Ab := by
    intro j
    rw [hpt j]
    have := hφ.2 (hx j) (Set.mem_Ici.mpr hAb) hl0 (show 0 ≤ 1 - l by linarith)
      (show l + (1 - l) = 1 by ring)
    simpa only [smul_eq_mul] using this
  have hjen : φ Ab ≤ avg E (fun j => φ (x j)) := by
    have := hφ.map_sum_le (t := Finset.univ) (w := E.π) (p := x)
      (fun j _ => (E.π_pos j).le) E.π_sum (fun j _ => hx j)
    simp only [smul_eq_mul] at this
    rw [← hxavg]
    exact this
  calc avg E (fun j => φ (Ab + w1 * (A j - Ab)))
      ≤ avg E (fun j => l * φ (x j) + (1 - l) * φ Ab) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hconv j) (E.π_pos j).le
    _ = l * avg E (fun j => φ (x j)) + (1 - l) * φ Ab := by
        rw [avg_add, avg_smul, avg_const]
    _ ≤ l * avg E (fun j => φ (x j)) + (1 - l) * avg E (fun j => φ (x j)) := by
        nlinarith
    _ = avg E (fun j => φ (x j)) := by ring

/-- Nosal and Rocheteau (2011), pp. 327–328: for `φ` strictly convex on `[0, ∞)`, `A_j ≥ 0` not all
equal and `0 ≤ w₁ < w₂ ≤ 1`, the spread strictly raises the mean of `φ`. -/
theorem strictConvex_spread_lt {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ (Set.Ici 0) φ)
    {A : ι → ℝ} (hA : ∀ j, 0 ≤ A j) (hne : ∃ j, A j ≠ avg E A) {w1 w2 : ℝ} (h0 : 0 ≤ w1)
    (h12 : w1 < w2) (h2 : w2 ≤ 1) :
    avg E (fun j => φ (avg E A + w1 * (A j - avg E A))) <
      avg E (fun j => φ (avg E A + w2 * (A j - avg E A))) := by
  set Ab := avg E A with hAbdef
  have hAb : 0 ≤ Ab := Finset.sum_nonneg fun j _ => mul_nonneg (E.π_pos j).le (hA j)
  have hw2 : 0 < w2 := lt_of_le_of_lt h0 h12
  set x : ι → ℝ := fun j => Ab + w2 * (A j - Ab) with hxdef
  have hx : ∀ j, x j ∈ Set.Ici 0 := fun j => by
    simp only [hxdef, Set.mem_Ici]; nlinarith [hA j]
  have hxavg : avg E x = Ab := by
    rw [hxdef, avg_add, avg_const, avg_smul, avg_sub, avg_const]; ring
  set l := w1 / w2 with hl
  have hl0 : 0 ≤ l := div_nonneg h0 hw2.le
  have hl1 : l < 1 := (div_lt_one hw2).2 h12
  have hpt : ∀ j, Ab + w1 * (A j - Ab) = l * x j + (1 - l) * Ab := by
    intro j; simp only [hl, hxdef]; field_simp; ring
  have hconv : ∀ j, φ (Ab + w1 * (A j - Ab)) ≤ l * φ (x j) + (1 - l) * φ Ab := by
    intro j
    rw [hpt j]
    have := hφ.convexOn.2 (hx j) (Set.mem_Ici.mpr hAb) hl0 (show 0 ≤ 1 - l by linarith)
      (show l + (1 - l) = 1 by ring)
    simpa only [smul_eq_mul] using this
  obtain ⟨j0, hj0⟩ := hne
  have hk : ∃ k, A k ≠ A j0 := by
    by_contra hall
    push Not at hall
    apply hj0
    rw [hAbdef, show A = fun _ => A j0 from funext hall, avg_const]
  obtain ⟨k0, hk0⟩ := hk
  have hjen : φ Ab < avg E (fun j => φ (x j)) := by
    have := hφ.map_sum_lt (t := Finset.univ) (w := E.π) (p := x)
      (fun j _ => E.π_pos j) E.π_sum (fun j _ => hx j)
      ⟨j0, Finset.mem_univ _, k0, Finset.mem_univ _, fun h => by
        simp only [hxdef] at h
        have : w2 * (A j0 - A k0) = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · exact hk0 (by linarith)⟩
    simp only [smul_eq_mul] at this
    rw [← hxavg]
    exact this
  calc avg E (fun j => φ (Ab + w1 * (A j - Ab)))
      ≤ avg E (fun j => l * φ (x j) + (1 - l) * φ Ab) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hconv j) (E.π_pos j).le
    _ = l * avg E (fun j => φ (x j)) + (1 - l) * φ Ab := by
        rw [avg_add, avg_smul, avg_const]
    _ < l * avg E (fun j => φ (x j)) + (1 - l) * avg E (fun j => φ (x j)) := by
        have : 0 < 1 - l := by linarith
        nlinarith
    _ = avg E (fun j => φ (x j)) := by ring

/-- Nosal and Rocheteau (2011), p. 327: `x ↦ (cx)^(1/(1−α))` is strictly convex on `[0, ∞)` for
`c > 0`, `0 < α < 1`. -/
theorem strictConvexOn_scaled_rpow {c α : ℝ} (hc : 0 < c) (h0 : 0 < α) (h1 : α < 1) :
    StrictConvexOn ℝ (Set.Ici 0) (fun x => (c * x) ^ (1 / (1 - α))) := by
  have hβ : 1 < 1 / (1 - α) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h := (strictConvexOn_rpow hβ).2 hx hy hxy ha hb hab
  have hx' : (0 : ℝ) ≤ x := hx
  have hy' : (0 : ℝ) ≤ y := hy
  simp only [smul_eq_mul] at h ⊢
  rw [Real.mul_rpow hc.le hx', Real.mul_rpow hc.le hy', Real.mul_rpow hc.le (by positivity)]
  have hcb : 0 < c ^ (1 / (1 - α)) := Real.rpow_pos_of_pos hc _
  calc c ^ (1 / (1 - α)) * (a * x + b * y) ^ (1 / (1 - α))
      < c ^ (1 / (1 - α)) * (a * x ^ (1 / (1 - α)) + b * y ^ (1 / (1 - α))) :=
        mul_lt_mul_of_pos_left h hcb
    _ = _ := by ring

/-- Nosal and Rocheteau (2011), p. 327: the sum of (12.22) in terms of the spread `w(s)`. -/
theorem sumCD_eq_spread (A : ι → ℝ) (α : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∑ j, E.π j * (α * ab E A s j / E.r) ^ (1 / (1 - α)) =
      avg E (fun j => ((α / E.r) * (avg E A + wt E s * (A j - avg E A))) ^ (1 / (1 - α))) := by
  unfold avg
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ab_eq E A hs]
  congr 2
  simp only [avg]
  ring

/-- Nosal and Rocheteau (2011), pp. 327–328: with `f_j = A_j k^α` the price (12.22) is
nondecreasing in `σ` (for every `θ ∈ [0, 1]`). -/
theorem priceCD_mono [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {α θ K σ1 σ2 : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hθ : θ ≤ 1) (hK : 0 < K) (hσ1 : 0 ≤ σ1) (h12 : σ1 ≤ σ2) :
    priceCD E A α K (σ1 * (1 - θ)) ≤ priceCD E A α K (σ2 * (1 - θ)) := by
  have hr := E.r_pos
  have hs1 : 0 ≤ σ1 * (1 - θ) := mul_nonneg hσ1 (by linarith)
  have hs12 : σ1 * (1 - θ) ≤ σ2 * (1 - θ) := mul_le_mul_of_nonneg_right h12 (by linarith)
  have hs2 : 0 ≤ σ2 * (1 - θ) := hs1.trans hs12
  have hw : wt E (σ1 * (1 - θ)) ≤ wt E (σ2 * (1 - θ)) := by
    rcases hs12.eq_or_lt with h | h
    · rw [h]
    · exact (wt_lt E hs1 h).le
  have hM := convex_spread_le E (strictConvexOn_scaled_rpow (div_pos h0 hr) h0 h1).convexOn
    (fun j => (hA j).le) (wt_mem E hs1).1.le hw (wt_mem E hs2).2.le
  unfold priceCD
  rw [sumCD_eq_spread E A α hs1, sumCD_eq_spread E A α hs2]
  apply Real.rpow_le_rpow (div_nonneg (by
    rw [← sumCD_eq_spread E A α hs1]; exact (sumCD_pos E hA h0 hs1).le) hK.le)
    (div_le_div_of_nonneg_right hM hK.le) (by linarith)

/-- Nosal and Rocheteau (2011), pp. 327–328: with `f_j = A_j k^α`, `θ < 1` and productivities
not all equal, the price (12.22) is strictly increasing in `σ`: trading frictions lower the
asset price. -/
theorem priceCD_strictMono [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j)
    (hne : ∃ j, A j ≠ avg E A) {α θ K σ1 σ2 : ℝ} (h0 : 0 < α) (h1 : α < 1) (hθ : θ < 1)
    (hK : 0 < K) (hσ1 : 0 ≤ σ1) (h12 : σ1 < σ2) :
    priceCD E A α K (σ1 * (1 - θ)) < priceCD E A α K (σ2 * (1 - θ)) := by
  have hr := E.r_pos
  have hs1 : 0 ≤ σ1 * (1 - θ) := mul_nonneg hσ1 (by linarith)
  have hs12 : σ1 * (1 - θ) < σ2 * (1 - θ) := mul_lt_mul_of_pos_right h12 (by linarith)
  have hs2 : 0 ≤ σ2 * (1 - θ) := hs1.trans hs12.le
  have hM := strictConvex_spread_lt E (strictConvexOn_scaled_rpow (div_pos h0 hr) h0 h1)
    (fun j => (hA j).le) hne (wt_mem E hs1).1.le (wt_lt E hs1 hs12) (wt_mem E hs2).2.le
  unfold priceCD
  rw [sumCD_eq_spread E A α hs1, sumCD_eq_spread E A α hs2]
  apply Real.rpow_lt_rpow (div_nonneg (by
    rw [← sumCD_eq_spread E A α hs1]; exact (sumCD_pos E hA h0 hs1).le) hK.le)
    (div_lt_div_of_pos_right hM hK) (by linarith)

/-! ### The logarithmic case (12.23)–(12.24) -/

/-- Nosal and Rocheteau (2011), p. 328, eq. (12.23): for `a ≥ c > 0`, `k = a/c − 1 ≥ 0`
maximises `a ln(1 + k) − ck` on `[0, ∞)`. -/
theorem log_isMaxOn {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IsMaxOn (fun k => a * Real.log (1 + k) - c * k) (Set.Ici 0) (a / c - 1) := by
  intro k hk
  have hk' : (0 : ℝ) ≤ k := hk
  simp only [Set.mem_ofPred_eq]
  have hac : 0 < a / c := div_pos ha hc
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + k) / (a / c) by positivity)
  rw [Real.log_div (by positivity) hac.ne'] at h1
  rw [show 1 + (a / c - 1) = a / c by ring]
  have h2 := mul_le_mul_of_nonneg_left h1 ha.le
  have h3 : a * ((1 + k) / (a / c) - 1) = c * (1 + k) - a := by field_simp
  have h4 : c * (a / c - 1) = a - c := by field_simp
  nlinarith

/-- Nosal and Rocheteau (2011), p. 328: an interior maximiser `k > 0` of `a ln(1 + k) − ck` on
`[0, ∞)` satisfies the first-order condition `a/(1 + k) = c`. -/
theorem log_foc {a c k : ℝ} (hk : 0 < k)
    (hmax : IsMaxOn (fun k => a * Real.log (1 + k) - c * k) (Set.Ici 0) k) :
    a / (1 + k) = c := by
  have hloc := hmax.isLocalMax (Ici_mem_nhds hk)
  have hd : HasDerivAt (fun k => a * Real.log (1 + k) - c * k) (a * (1 / (1 + k)) - c * 1) k := by
    have h1 : HasDerivAt (fun k => 1 + k) 1 k := (hasDerivAt_id' k).const_add 1
    exact ((h1.log (by positivity)).const_mul a).sub ((hasDerivAt_id' k).const_mul c)
  have := hloc.hasDerivAt_eq_zero hd
  rw [mul_one_div] at this
  linarith

/-- Nosal and Rocheteau (2011), p. 328: with `f_j(k) = A_j ln(1 + k)`, `f̄_j(k) − rpk` is
`ā_j ln(1 + k) − rpk`. -/
theorem fbar_log (A : ι → ℝ) (s p : ℝ) (j : ι) :
    (fun x => fbar E (fun j x => A j * Real.log (1 + x)) s j x - E.r * p * x) =
      fun x => ab E A s j * Real.log (1 + x) - (E.r * p) * x := by
  funext x
  rw [fbar_mul E A (fun x => Real.log (1 + x))]

/-- Nosal and Rocheteau (2011), pp. 328–329, eqs. (12.23)–(12.24): with `f_j(k) = A_j ln(1 + k)`,
if every type holds an interior maximiser `k_j > 0` of `f̄_j(k) − rpk` and the market clears,
`Σ_j π_j k_j = K`, then `k_j = ā_j/(rp) − 1` (12.23) and `p = Ā/(r(1 + K))` (12.24), whatever
`σ` and `θ`. -/
theorem price_log_1224 {A : ι → ℝ} {s p K : ℝ} (hs : 0 ≤ s) (hp : 0 < p) (k : ι → ℝ)
    (hk : ∀ j, 0 < k j)
    (hmax : ∀ j, IsMaxOn (fun x => fbar E (fun j x => A j * Real.log (1 + x)) s j x -
      E.r * p * x) (Set.Ici 0) (k j))
    (hclear : ∑ j, E.π j * k j = K) :
    (∀ j, k j = ab E A s j / (E.r * p) - 1) ∧ p = avg E A / (E.r * (1 + K)) := by
  have hr := E.r_pos
  have hrp : 0 < E.r * p := mul_pos hr hp
  have hkj : ∀ j, k j = ab E A s j / (E.r * p) - 1 := by
    intro j
    have h := hmax j
    rw [fbar_log] at h
    have := log_foc (hk j) h
    have h1 : 0 < 1 + k j := by linarith [hk j]
    field_simp at this ⊢
    linarith
  refine ⟨hkj, ?_⟩
  have hsum : avg E k = avg E A / (E.r * p) - 1 := by
    rw [show k = fun j => (1 / (E.r * p)) * ab E A s j - 1 from funext fun j => by
      rw [hkj j]; ring, avg_sub, avg_smul, avg_const, avg_ab E A hs]
    ring
  have hK : avg E k = K := hclear
  rw [hK] at hsum
  have h1K : 0 < 1 + K := by
    have : 0 ≤ K := by
      rw [← hclear]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (E.π_pos j).le (hk j).le
    linarith
  field_simp
  field_simp at hsum
  linarith

/-- Nosal and Rocheteau (2011), pp. 328–329, eq. (12.24) (existence): at `p = Ā/(r(1 + K))`, if
holdings are interior (`rp ≤ ā_j` for all `j`), then `k_j = ā_j/(rp) − 1 ≥ 0` maximise
`f̄_j(k) − rpk` and clear the market: `p` is the equilibrium price for every `σ`, `θ`. -/
theorem price_log_exists [Nonempty ι] {A : ι → ℝ} (hA : ∀ j, 0 < A j) {s K : ℝ} (hs : 0 ≤ s)
    (hK : 0 ≤ K) (hint : ∀ j, avg E A / (1 + K) ≤ ab E A s j) :
    let p := avg E A / (E.r * (1 + K))
    (∀ j, 0 ≤ ab E A s j / (E.r * p) - 1) ∧
      (∀ j, IsMaxOn (fun x => fbar E (fun j x => A j * Real.log (1 + x)) s j x - E.r * p * x)
        (Set.Ici 0) (ab E A s j / (E.r * p) - 1)) ∧
      ∑ j, E.π j * (ab E A s j / (E.r * p) - 1) = K := by
  intro p
  have hr := E.r_pos
  have hAb := avg_pos E hA
  have hrp : E.r * p = avg E A / (1 + K) := by
    simp only [p]; field_simp
  have hrp0 : 0 < E.r * p := by rw [hrp]; positivity
  refine ⟨fun j => ?_, fun j => ?_, ?_⟩
  · rw [sub_nonneg, le_div_iff₀ hrp0, one_mul, hrp]; exact hint j
  · rw [fbar_log]; exact log_isMaxOn (ab_pos E hA hs j) hrp0
  · have : avg E (fun j => ab E A s j / (E.r * p) - 1) = K := by
      rw [show (fun j => ab E A s j / (E.r * p) - 1) =
        fun j => (1 / (E.r * p)) * ab E A s j - 1 from funext fun j => by ring,
        avg_sub, avg_smul, avg_const, avg_ab E A hs, hrp]
      field_simp
      ring
    exact this

/-! ### The linear case (12.25) -/

/-- Nosal and Rocheteau (2011), p. 329: an equilibrium of the economy with linear technologies
`f_j(k) = A_j k`: holdings `k_j ≥ 0` maximising `f̄_j(k) − rpk` on `[0, ∞)` and clearing the
market. -/
def LinEq (A : ι → ℝ) (s p : ℝ) (k : ι → ℝ) (K : ℝ) : Prop :=
  (∀ j, 0 ≤ k j) ∧
    (∀ j, IsMaxOn (fun x => fbar E (fun j x => A j * x) s j x - E.r * p * x) (Set.Ici 0) (k j)) ∧
    ∑ j, E.π j * k j = K

/-- Nosal and Rocheteau (2011), p. 329: `ā_j < ā_I` whenever `A_j < A_I`. -/
theorem ab_lt_of_lt (A : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) {j I : ι} (h : A j < A I) :
    ab E A s j < ab E A s I := by
  have := E.r_pos
  have := E.δ_pos
  unfold ab
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 329, eq. (12.25): with linear technologies, `A_j < A_I` for
`j ≠ I` and `K > 0`, `(k, p)` is an equilibrium iff only type `I` holds the asset, `k_I = K/π_I`,
and `rp = ā_I`, i.e. `p = [(r + s)A_I + δĀ]/(r(r + s + δ))`. -/
theorem linear_equilibrium_iff (A : ι → ℝ) (I : ι)
    (hI : ∀ j, j ≠ I → A j < A I) {s : ℝ} (hs : 0 ≤ s) {K : ℝ} (hK : 0 < K) (p : ℝ)
    (k : ι → ℝ) :
    LinEq E A s p k K ↔
      E.r * p = ab E A s I ∧ k I = K / E.π I ∧ ∀ j, j ≠ I → k j = 0 := by
  classical
  have hπI := E.π_pos I
  have hlin : ∀ j, (fun x => fbar E (fun j x => A j * x) s j x - E.r * p * x) =
      fun x => (ab E A s j - E.r * p) * x := by
    intro j; funext x
    rw [fbar_mul E A (fun x => x)]
    ring
  have hsum : ∀ k : ι → ℝ, (∀ j, j ≠ I → k j = 0) → ∑ j, E.π j * k j = E.π I * k I := by
    intro k hk
    rw [Finset.sum_eq_single I (fun j _ hj => by rw [hk j hj, mul_zero])
      (fun h => absurd (Finset.mem_univ I) h)]
  constructor
  · rintro ⟨hk0, hmax, hclear⟩
    have hle : ∀ j, ab E A s j ≤ E.r * p := by
      intro j
      by_contra hlt
      push Not at hlt
      have := hmax j (Set.mem_Ici.mpr (by linarith [hk0 j] : (0 : ℝ) ≤ k j + 1))
      rw [hlin j] at this
      simp only [Set.mem_ofPred_eq] at this
      nlinarith
    have heq : ∀ j, 0 < k j → ab E A s j = E.r * p := by
      intro j hj
      have := hmax j (Set.mem_Ici.mpr le_rfl)
      rw [hlin j] at this
      simp only [Set.mem_ofPred_eq, mul_zero] at this
      have h2 : 0 ≤ ab E A s j - E.r * p := by
        by_contra hneg
        push Not at hneg
        nlinarith
      linarith [hle j]
    have hzero : ∀ j, j ≠ I → k j = 0 := by
      intro j hj
      rcases (hk0 j).eq_or_lt with h | h
      · exact h.symm
      · have := heq j h
        have := ab_lt_of_lt E A hs (hI j hj)
        linarith [hle I]
    have hkI : k I = K / E.π I := by
      rw [hsum k hzero] at hclear
      field_simp
      linarith
    have hkIpos : 0 < k I := by rw [hkI]; positivity
    exact ⟨(heq I hkIpos).symm, hkI, hzero⟩
  · rintro ⟨hp, hkI, hzero⟩
    refine ⟨fun j => ?_, fun j => ?_, ?_⟩
    · by_cases hj : j = I
      · rw [hj, hkI]; positivity
      · rw [hzero j hj]
    · rw [hlin j]
      intro x hx
      have hx' : (0 : ℝ) ≤ x := hx
      simp only [Set.mem_ofPred_eq]
      by_cases hj : j = I
      · rw [hj, hp, sub_self, zero_mul, zero_mul]
      · rw [hzero j hj, mul_zero]
        have := ab_lt_of_lt E A hs (hI j hj)
        nlinarith
    · rw [hsum k hzero, hkI]
      field_simp

/-- Nosal and Rocheteau (2011), p. 329, eq. (12.25): the linear-technology price
`p = [(r + s)A_I + δĀ]/(r(r + s + δ))` as a function of `(r, δ, A_I, Ā, s)`. -/
noncomputable def linPrice (r δ AI Ab s : ℝ) : ℝ := ((r + s) * AI + δ * Ab) / (r * (r + s + δ))

/-- Nosal and Rocheteau (2011), p. 329, eq. (12.25): in a linear equilibrium `p` is (12.25). -/
theorem linear_price_1225 (A : ι → ℝ) (I : ι) (hI : ∀ j, j ≠ I → A j < A I)
    {s : ℝ} (hs : 0 ≤ s) {K : ℝ} (hK : 0 < K) {p : ℝ} {k : ι → ℝ} (h : LinEq E A s p k K) :
    p = linPrice E.r E.δ (A I) (avg E A) s := by
  have hr := E.r_pos
  have hδ := E.δ_pos
  have := ((linear_equilibrium_iff E A I hI hs hK p k).1 h).1
  unfold linPrice
  unfold ab at this
  field_simp
  field_simp at this
  linarith

/-- Nosal and Rocheteau (2011), p. 329: `A_I > Ā` when `A_j < A_I` for `j ≠ I` and there is a
second type. -/
theorem avg_lt_top {A : ι → ℝ} {I j : ι} (hI : ∀ j, j ≠ I → A j < A I) (hj : j ≠ I) :
    avg E A < A I := by
  classical
  have h1 : avg E A < avg E (fun _ => A I) := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i = I
      · rw [hi]
      · exact mul_le_mul_of_nonneg_left (hI i hi).le (E.π_pos i).le
    · exact ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hI j hj) (E.π_pos j)⟩
  rwa [avg_const] at h1

/-- Nosal and Rocheteau (2011), p. 329: `∂p/∂σ = δ(A_I − Ā)(1 − θ)/(r(r + σ(1 − θ) + δ)²)`,
positive iff `θ < 1` (for `A_I > Ā`). -/
theorem hasDerivAt_linPrice_sigma {r δ AI Ab θ σ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hθ : θ ≤ 1)
    (hσ : 0 ≤ σ) :
    HasDerivAt (fun σ => linPrice r δ AI Ab (σ * (1 - θ)))
      (δ * (AI - Ab) * (1 - θ) / (r * (r + σ * (1 - θ) + δ) ^ 2)) σ := by
  have hs : 0 ≤ σ * (1 - θ) := mul_nonneg hσ (by linarith)
  have hd : r * (r + σ * (1 - θ) + δ) ≠ 0 := by positivity
  have hc := ((((hasDerivAt_id' σ).mul_const (1 - θ)).const_add r).mul_const AI).add_const
    (δ * Ab)
  have hD := ((((hasDerivAt_id' σ).mul_const (1 - θ)).const_add r).add_const δ).const_mul r
  have := hc.div hD hd
  unfold linPrice
  convert this using 1
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 329: the price (12.25) is increasing in `σ` iff `θ < 1` (for
`A_I > Ā`); at `θ = 1` it does not depend on `σ`. -/
theorem linPrice_sigma_deriv_pos_iff {r δ AI Ab θ σ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hθ : θ ≤ 1) (hσ : 0 ≤ σ) (hA : Ab < AI) :
    0 < δ * (AI - Ab) * (1 - θ) / (r * (r + σ * (1 - θ) + δ) ^ 2) ↔ θ < 1 := by
  have hs : 0 ≤ σ * (1 - θ) := mul_nonneg hσ (by linarith)
  have hden : 0 < r * (r + σ * (1 - θ) + δ) ^ 2 := by positivity
  rw [div_pos_iff_of_pos_right hden]
  constructor
  · intro h
    by_contra h'
    have : θ = 1 := le_antisymm hθ (not_lt.1 h')
    rw [this, sub_self, mul_zero] at h
    exact lt_irrefl _ h
  · intro h
    have : 0 < 1 - θ := by linarith
    have : 0 < AI - Ab := by linarith
    positivity

/-- Nosal and Rocheteau (2011), p. 329: `∂p/∂θ = −δ(A_I − Ā)σ/(r(r + σ(1 − θ) + δ)²) < 0` for
`σ > 0`, `A_I > Ā`. -/
theorem hasDerivAt_linPrice_theta {r δ AI Ab θ σ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hθ : θ ≤ 1)
    (hσ : 0 < σ) (hA : Ab < AI) :
    HasDerivAt (fun θ => linPrice r δ AI Ab (σ * (1 - θ)))
      (-(δ * (AI - Ab) * σ) / (r * (r + σ * (1 - θ) + δ) ^ 2)) θ ∧
      -(δ * (AI - Ab) * σ) / (r * (r + σ * (1 - θ) + δ) ^ 2) < 0 := by
  have hs : 0 ≤ σ * (1 - θ) := mul_nonneg hσ.le (by linarith)
  have hd : r * (r + σ * (1 - θ) + δ) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · have hc := ((((hasDerivAt_id' θ).const_sub 1).const_mul σ).const_add r).mul_const AI
      |>.add_const (δ * Ab)
    have hD := ((((hasDerivAt_id' θ).const_sub 1).const_mul σ).const_add r).add_const δ
      |>.const_mul r
    have := hc.div hD hd
    unfold linPrice
    convert this using 1
    field_simp
    ring
  · have : 0 < δ * (AI - Ab) * σ := by
      have : 0 < AI - Ab := by linarith
      positivity
    have hden : 0 < r * (r + σ * (1 - θ) + δ) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by linarith) hden

/-- Nosal and Rocheteau (2011), p. 329: `∂p/∂δ = −(A_I − Ā)(r + s)/(r(r + s + δ)²) < 0` for
`A_I > Ā`. -/
theorem hasDerivAt_linPrice_delta {r δ AI Ab s : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hs : 0 ≤ s)
    (hA : Ab < AI) :
    HasDerivAt (fun δ => linPrice r δ AI Ab s)
      (-((AI - Ab) * (r + s)) / (r * (r + s + δ) ^ 2)) δ ∧
      -((AI - Ab) * (r + s)) / (r * (r + s + δ) ^ 2) < 0 := by
  have hd : r * (r + s + δ) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · have hc := ((hasDerivAt_id' δ).mul_const Ab).const_add ((r + s) * AI)
    have hD := ((hasDerivAt_id' δ).const_add (r + s)).const_mul r
    have := hc.div hD hd
    unfold linPrice
    convert this using 1
    field_simp
    ring
  · have : 0 < (AI - Ab) * (r + s) := by
      have : 0 < AI - Ab := by linarith
      positivity
    have hden : 0 < r * (r + s + δ) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by linarith) hden

end NosalRocheteau.OTCMarkets.AssetPrices
