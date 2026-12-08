/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRCompetingMedia.LinearStorage
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Money and capital with a concave storage technology; capital and inflation

Nosal and Rocheteau (2011), Chapter 10 "Competing Media of Exchange", Section 10.1.2
"Concave Storage Technology" and Section 10.1.3 "Capital and Inflation", pp. 257–262,
eqs. (10.8)–(10.17), Figs. 10.2–10.3.

The technology `f` (`StorageTech`): `f(0) = 0`, `f' > 0`, strictly concave, `f'(0⁺) = ∞`,
`f'(∞) = 0`; instance `f(k) = 2√k` (`sqrtTech`). All capital problems of the section have the
form `max_{k ≥ 0} −k + a f(k) + b T(f(k))` (`capObj`) with `T` concave, nondecreasing, continuous
and bounded: a maximiser exists, is positive (Inada), is unique, and is characterised by
`(a + bT'(f(k))) f'(k) = 1` (`exists_isMaxOn_capObj`, `pos_of_isMaxOn_capObj`,
`isMaxOn_capObj_unique`, `isMaxOn_capObj_iff`). With `b = 0` this gives `kOpt f a`, the root
of `a f'(k) = 1` (`deriv_kOpt`, `eq_kOpt_iff`): the efficient (and the seller's) capital
`k* = kOpt f β`, `βf'(k*) = 1` (`seller_isMaxOn_iff`), and the monetary capital
`k^m = f'⁻¹(1/γ) = kOpt f γ` (10.17). `kOpt` is strictly increasing and continuous
(`kOpt_strictMonoOn`, `kOpt_continuousAt`).

Nonmonetary equilibrium: the buyer's capital `k^n` (`kn`) is the unique solution of (10.11)
(`existsUnique_kn`, `eq_kn_iff`); `k^n ≥ k*` (`kstar_le_kn`), with `k^n = k*` iff
`f(k*) ≥ c(q*)` (`kn_eq_kstar_iff`, `kstar_lt_kn_iff`). Fig. 10.2: the left side of (10.11) is
strictly increasing from `−1` to `∞` and zero at `k*`; the right side is nonincreasing from `∞`,
zero iff `f(k) ≥ c(q*)` (`lhs1011_strictMonoOn`, `tendsto_lhs1011_zero`, `tendsto_lhs1011_top`,
`lhs1011_kstar`, `rhs1011_antitoneOn`, `rhs1011_eq_zero_iff`, `tendsto_rhs1011_zero`).

Monetary equilibrium with money growth `γ > β` (`i = (γ − β)/β`, problem (10.14), which is
(10.8) at `γ = 1`, `cm_objective_1014`): the Kuhn–Tucker conditions (10.15)–(10.16) are
necessary and sufficient (`foc_of_isMaxOn_1014`, `isMaxOn_1014_of_foc`); a portfolio with valued
money is optimal iff `k = k^m` and `c(q) = φM + f(k^m)` with `u'(q)/c'(q) = 1 + i/σ`
(`isMaxOn_monetary_iff`); a monetary equilibrium exists iff (10.12) (`exists_monetary_iff_1012`),
iff (10.13) (`iff_1012_1013`), iff `k^n > k^m` (`iff_1012_kn`); then `f'(k^n) < γ⁻¹`
(`deriv_kn_lt`) and `k* < k^n` (`kstar_lt_kn_of_1012`). Tobin effect: `k^m` strictly increasing
in `γ`, `q^m` strictly decreasing, `k^m → k*` and `q^m → q*` as `γ → β`
(`km_strictMonoOn`, `qm_strictAntiOn`, `tendsto_km`, `tendsto_qm`); as `β → 1`, `k* → k^m(1)`
(`tendsto_kstar_one`). At the Friedman rule `γ = β` the optima are exactly `k = k*` with `q = q*`
(`friedman_isMaxOn`, `friedman_foc`), and `(q*, k*)` maximises welfare (`planner_isMaxOn`).
Instance: `u = 2√q`, `c = q`, `f = 2√k`, `kOpt = a²`, and a monetary equilibrium at `β = 1/4`,
`γ = 3/10`, `σ = 1` (`sqrt_kOpt`, `sqrt_monetary_instance`).
-/

namespace NosalRocheteau.CompetingMedia.ConcaveStorage

open Filter Topology NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.SteadyState
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioExamples
open NosalRocheteau.MoneyInEquilibrium.PortfolioLink
open NosalRocheteau.CompetingMedia.LinearStorage

variable (f : ℝ → ℝ)

/-- Nosal and Rocheteau (2011), p. 257: the storage technology, `f(0) = 0`, `f' > 0`, `f'' < 0`
(strict concavity), and the Inada conditions `f'(0) = +∞`, `f'(+∞) = 0`. -/
structure StorageTech : Prop where
  map_zero : f 0 = 0
  continuousOn : ContinuousOn f (Set.Ici 0)
  strictConcaveOn : StrictConcaveOn ℝ (Set.Ici 0) f
  differentiableAt : ∀ k, 0 < k → DifferentiableAt ℝ f k
  deriv_pos : ∀ k, 0 < k → 0 < deriv f k
  inada_zero : Tendsto (deriv f) (𝓝[>] 0) atTop
  inada_top : Tendsto (deriv f) atTop (𝓝 0)

variable {f}

/-- Nosal and Rocheteau (2011), p. 257 (tangent inequality used for (10.9)–(10.16)): a function
concave on `[0, ∞)` with derivative `D` at `x ≥ 0` lies below its tangent there. -/
theorem concave_le_tangent {g : ℝ → ℝ} {x y D : ℝ} (hg : ConcaveOn ℝ (Set.Ici 0) g)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : HasDerivAt g D x) : g y ≤ g x + D * (y - x) := by
  rcases lt_trichotomy y x with h | h | h
  · have hs := hg.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hx) h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    nlinarith
  · rw [h]; simp
  · have hs := hg.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    nlinarith

namespace StorageTech

/-- Nosal and Rocheteau (2011), p. 257 (`f' > 0`): `f` is strictly increasing. -/
theorem strictMonoOn (hf : StorageTech f) : StrictMonoOn f (Set.Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) hf.continuousOn fun x hx => by
    rw [interior_Ici] at hx; exact hf.deriv_pos x hx

/-- Nosal and Rocheteau (2011), p. 257: `f(k) ≥ 0` for `k ≥ 0`. -/
theorem nonneg (hf : StorageTech f) {k : ℝ} (hk : 0 ≤ k) : 0 ≤ f k := by
  rw [← hf.map_zero]
  exact hf.strictMonoOn.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk) hk

/-- Nosal and Rocheteau (2011), p. 257: `f(k) > 0` for `k > 0`. -/
theorem pos (hf : StorageTech f) {k : ℝ} (hk : 0 < k) : 0 < f k := by
  rw [← hf.map_zero]
  exact hf.strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk.le) hk

/-- Nosal and Rocheteau (2011), p. 257 (`f'' < 0`): `f'` is strictly decreasing on `(0, ∞)`. -/
theorem deriv_strictAntiOn (hf : StorageTech f) : StrictAntiOn (deriv f) (Set.Ioi 0) :=
  (hf.strictConcaveOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv
    fun k hk => hf.differentiableAt k hk

/-- Nosal and Rocheteau (2011), p. 257: `f` has derivative `f'(k)` at `k > 0`. -/
theorem hasDerivAt (hf : StorageTech f) {k : ℝ} (hk : 0 < k) : HasDerivAt f (deriv f k) k :=
  (hf.differentiableAt k hk).hasDerivAt

/-- Nosal and Rocheteau (2011), p. 258 (from `f'(0) = ∞`): for every `a > 0` some `k > 0` has
`k < a f(k)`. -/
theorem exists_lt_mul (hf : StorageTech f) {a : ℝ} (ha : 0 < a) : ∃ k, 0 < k ∧ k < a * f k := by
  obtain ⟨k, hk1, hk2⟩ :=
    ((hf.inada_zero.eventually_gt_atTop (1 / a)).and self_mem_nhdsWithin).exists
  have hk : (0 : ℝ) < k := hk2
  have hs := hf.strictConcaveOn.concaveOn.le_slope_of_hasDerivAt (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hk.le) hk (hf.hasDerivAt hk)
  rw [slope_def_field, hf.map_zero, sub_zero, sub_zero, le_div_iff₀ hk] at hs
  refine ⟨k, hk, ?_⟩
  have h1 : 1 / a * k < deriv f k * k := mul_lt_mul_of_pos_right hk1 hk
  have h2 : a * (1 / a * k) = k := by field_simp
  nlinarith [mul_lt_mul_of_pos_left (h1.trans_le hs) ha]

/-- Nosal and Rocheteau (2011), p. 258 (from `f'(∞) = 0`): for every `a > 0` there is `C` with
`−k + a f(k) ≤ C − k/2` for all `k ≥ 0`. -/
theorem exists_bound (hf : StorageTech f) {a : ℝ} (ha : 0 < a) :
    ∃ C, ∀ k, 0 ≤ k → -k + a * f k ≤ C - k / 2 := by
  obtain ⟨k₀, hk1, hk2⟩ :=
    ((hf.inada_top.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * a)))).and
      (eventually_gt_atTop 0)).exists
  refine ⟨a * f k₀, fun k hk => ?_⟩
  have ht := concave_le_tangent hf.strictConcaveOn.concaveOn hk2.le hk (hf.hasDerivAt hk2)
  have hd := hf.deriv_pos k₀ hk2
  have h1 : a * deriv f k₀ < 1 / 2 := by
    have := mul_lt_mul_of_pos_left hk1 ha
    rwa [show a * (1 / (2 * a)) = 1 / 2 by field_simp] at this
  nlinarith [mul_le_mul_of_nonneg_left ht ha.le, mul_nonneg (mul_nonneg ha.le hd.le) hk2.le,
    mul_le_mul_of_nonneg_right h1.le hk]

end StorageTech

/-! ### The generic capital problem -/

/-- Nosal and Rocheteau (2011), (10.8) and (10.14), pp. 257 and 260 (the capital part of the
buyer's and seller's problems): `−k + a f(k) + b T(f(k))`. -/
def capObj (f T : ℝ → ℝ) (a b k : ℝ) : ℝ := -k + a * f k + b * T (f k)

variable {T : ℝ → ℝ} {a b : ℝ}

/-- Nosal and Rocheteau (2011), pp. 258–259: for `a > 0`, `b ≥ 0` and `T` nondecreasing,
continuous and bounded above on `[0, ∞)`, `−k + a f(k) + b T(f(k))` has a maximiser on
`[0, ∞)`. -/
theorem exists_isMaxOn_capObj (hf : StorageTech f) {Tb : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hTcont : ContinuousOn T (Set.Ici 0)) (hTb : ∀ y, 0 ≤ y → T y ≤ Tb) :
    ∃ k, 0 ≤ k ∧ IsMaxOn (capObj f T a b) (Set.Ici 0) k := by
  obtain ⟨C, hC⟩ := hf.exists_bound ha
  set K := max 0 (2 * (C + b * Tb - b * T 0)) with hK
  have hfc : ContinuousOn f (Set.Icc 0 K) := hf.continuousOn.mono Set.Icc_subset_Ici_self
  have hcont : ContinuousOn (capObj f T a b) (Set.Icc 0 K) := by
    have h3 : ContinuousOn (fun k => T (f k)) (Set.Icc 0 K) :=
      hTcont.comp hfc fun k hk => Set.mem_Ici.mpr (hf.nonneg hk.1)
    exact ((continuous_neg.continuousOn).add (continuousOn_const.mul hfc)).add
      (continuousOn_const.mul h3)
  obtain ⟨k, hk, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_max_left 0 _)) hcont
  refine ⟨k, hk.1, isMaxOn_iff.mpr fun y (hy : 0 ≤ y) => ?_⟩
  rcases le_total y K with hyK | hyK
  · exact (isMaxOn_iff.mp hmax) y ⟨hy, hyK⟩
  · have h0 := (isMaxOn_iff.mp hmax) 0 ⟨le_rfl, le_max_left 0 _⟩
    have h1 := hC y hy
    have h2 := mul_le_mul_of_nonneg_left (hTb (f y) (hf.nonneg hy)) hb
    have h3 := le_max_right 0 (2 * (C + b * Tb - b * T 0))
    simp only [capObj, hf.map_zero, mul_zero, neg_zero, zero_add] at h0 ⊢
    linarith

/-- Nosal and Rocheteau (2011), p. 258 ("From the Inada conditions on `f`, the solution ... is
interior"): for `a > 0`, `b ≥ 0`, `T` nondecreasing, a maximiser of `−k + a f(k) + b T(f(k))` on
`[0, ∞)` is positive. -/
theorem pos_of_isMaxOn_capObj (hf : StorageTech f) (ha : 0 < a) (hb : 0 ≤ b)
    (hTm : MonotoneOn T (Set.Ici 0)) {k : ℝ} (hk : 0 ≤ k)
    (hmax : IsMaxOn (capObj f T a b) (Set.Ici 0) k) : 0 < k := by
  rcases hk.lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨y, hy, hlt⟩ := hf.exists_lt_mul ha
  have h1 := (isMaxOn_iff.mp hmax) y (Set.mem_Ici.mpr hy.le)
  rw [← h] at h1
  have h2 := hTm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr (hf.nonneg hy.le))
    (hf.nonneg hy.le)
  simp only [capObj, hf.map_zero, mul_zero, neg_zero, zero_add] at h1
  nlinarith [mul_le_mul_of_nonneg_left h2 hb]

/-- Nosal and Rocheteau (2011), p. 258 ("there is a unique `k^n`"): for `a > 0`, `b ≥ 0`, `T`
concave and nondecreasing on `[0, ∞)`, `−k + a f(k) + b T(f(k))` has at most one maximiser on
`[0, ∞)` (strict concavity of `f`). -/
theorem isMaxOn_capObj_unique (hf : StorageTech f) (ha : 0 < a) (hb : 0 ≤ b)
    (hTc : ConcaveOn ℝ (Set.Ici 0) T) (hTm : MonotoneOn T (Set.Ici 0)) {k₁ k₂ : ℝ}
    (h₁ : 0 ≤ k₁) (h₂ : 0 ≤ k₂) (hm₁ : IsMaxOn (capObj f T a b) (Set.Ici 0) k₁)
    (hm₂ : IsMaxOn (capObj f T a b) (Set.Ici 0) k₂) : k₁ = k₂ := by
  by_contra hne
  have hfc := hf.strictConcaveOn.2 (Set.mem_Ici.mpr h₁) (Set.mem_Ici.mpr h₂) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hfc
  have hm0 : 0 ≤ 1 / 2 * k₁ + 1 / 2 * k₂ := by positivity
  have hT := hTc.2 (Set.mem_Ici.mpr (hf.nonneg h₁)) (Set.mem_Ici.mpr (hf.nonneg h₂))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hT
  have hmid : 0 ≤ 1 / 2 * f k₁ + 1 / 2 * f k₂ := by
    have := hf.nonneg h₁; have := hf.nonneg h₂; positivity
  have hT2 := hTm (Set.mem_Ici.mpr hmid) (Set.mem_Ici.mpr (hf.nonneg hm0)) hfc.le
  have a1 := (isMaxOn_iff.mp hm₁) _ (Set.mem_Ici.mpr hm0)
  have a2 := (isMaxOn_iff.mp hm₁) k₂ (Set.mem_Ici.mpr h₂)
  have a3 := (isMaxOn_iff.mp hm₂) k₁ (Set.mem_Ici.mpr h₁)
  simp only [capObj] at a1 a2 a3
  nlinarith [mul_lt_mul_of_pos_left hfc ha, mul_le_mul_of_nonneg_left (hT.trans hT2) hb]

/-- Nosal and Rocheteau (2011), (10.10)–(10.11) and (10.16)–(10.17), pp. 257–261 (first-order
condition, necessary and sufficient): for `a > 0`, `b ≥ 0`, `T` concave on `[0, ∞)` with
derivative `D ≥ 0` at `f(k)`, `k > 0` maximises `−k + a f(k) + b T(f(k))` iff
`(a + bD) f'(k) = 1`. -/
theorem isMaxOn_capObj_iff (hf : StorageTech f) (ha : 0 < a) (hb : 0 ≤ b)
    (hTc : ConcaveOn ℝ (Set.Ici 0) T) {k D : ℝ} (hk : 0 < k) (hD : HasDerivAt T D (f k))
    (hD0 : 0 ≤ D) : IsMaxOn (capObj f T a b) (Set.Ici 0) k ↔ (a + b * D) * deriv f k = 1 := by
  have hfk := hf.hasDerivAt hk
  have hG : HasDerivAt (capObj f T a b) (-1 + a * deriv f k + b * (D * deriv f k)) k :=
    ((hasDerivAt_id k).neg.add (hfk.const_mul a)).add ((hD.comp k hfk).const_mul b)
  constructor
  · intro hmax
    have := (hmax.isLocalMax (Ici_mem_nhds hk)).hasDerivAt_eq_zero hG
    linear_combination this
  · intro hfoc
    refine isMaxOn_iff.mpr fun y (hy : 0 ≤ y) => ?_
    have h1 := concave_le_tangent hf.strictConcaveOn.concaveOn hk.le hy hfk
    have h2 := concave_le_tangent hTc (hf.nonneg hk.le) (hf.nonneg hy) hD
    have hpos : 0 ≤ a + b * D := by positivity
    have h3 : (a + b * D) * (deriv f k * (y - k)) = y - k := by rw [← mul_assoc, hfoc, one_mul]
    simp only [capObj]
    nlinarith [mul_le_mul_of_nonneg_left h1 hpos, mul_le_mul_of_nonneg_left h2 hb]

/-! ### The efficient capital `k*` and the monetary capital `k^m` -/

/-- Nosal and Rocheteau (2011), p. 257 and (10.17) p. 261: `kOpt f a` maximises `−k + a f(k)`
on `[0, ∞)`, the root of `a f'(k) = 1`: `k* = kOpt f β` (`βf'(k*) = 1`) and
`k^m = kOpt f γ` (`f'(k^m) = γ⁻¹`). -/
noncomputable def kOpt (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  Classical.epsilon fun k => 0 < k ∧ IsMaxOn (fun k => -k + a * f k) (Set.Ici 0) k

/-- Nosal and Rocheteau (2011), p. 257: `−k + a f(k)` is `capObj` with `b = 0`. -/
theorem kObj_eq_capObj (a : ℝ) :
    (fun k => -k + a * f k) = capObj f (fun _ => (0 : ℝ)) a 0 := by
  funext k; simp [capObj]

/-- Nosal and Rocheteau (2011), p. 257: for `a > 0`, `kOpt f a > 0` maximises `−k + a f(k)`. -/
theorem kOpt_spec (hf : StorageTech f) (ha : 0 < a) :
    0 < kOpt f a ∧ IsMaxOn (fun k => -k + a * f k) (Set.Ici 0) (kOpt f a) := by
  have hex : ∃ k, 0 < k ∧ IsMaxOn (fun k => -k + a * f k) (Set.Ici 0) k := by
    obtain ⟨k, hk, hmax⟩ := exists_isMaxOn_capObj (T := fun _ => (0 : ℝ)) (Tb := 0) hf ha
      le_rfl continuousOn_const (fun _ _ => le_rfl)
    refine ⟨k, pos_of_isMaxOn_capObj hf ha le_rfl monotoneOn_const hk hmax, ?_⟩
    rw [kObj_eq_capObj]; exact hmax
  exact Classical.epsilon_spec hex

/-- Nosal and Rocheteau (2011), p. 257: for `a > 0` and `k > 0`, `k` maximises `−k + a f(k)` iff
`a f'(k) = 1`. -/
theorem isMaxOn_kObj_iff_deriv (hf : StorageTech f) (ha : 0 < a) {k : ℝ} (hk : 0 < k) :
    IsMaxOn (fun k => -k + a * f k) (Set.Ici 0) k ↔ a * deriv f k = 1 := by
  rw [kObj_eq_capObj, isMaxOn_capObj_iff hf ha le_rfl (concaveOn_const _ (convex_Ici 0)) hk
    (hasDerivAt_const _ _) le_rfl]
  simp

/-- Nosal and Rocheteau (2011), p. 257 and (10.17) p. 261: `f'(kOpt f a) = 1/a`. -/
theorem deriv_kOpt (hf : StorageTech f) (ha : 0 < a) : deriv f (kOpt f a) = 1 / a := by
  have h := (isMaxOn_kObj_iff_deriv hf ha (kOpt_spec hf ha).1).mp (kOpt_spec hf ha).2
  field_simp
  linarith

/-- Nosal and Rocheteau (2011), p. 257 and (10.17) p. 261: `kOpt f a` is the unique positive root
of `f'(k) = 1/a`. -/
theorem eq_kOpt_iff (hf : StorageTech f) (ha : 0 < a) {k : ℝ} (hk : 0 < k) :
    deriv f k = 1 / a ↔ k = kOpt f a := by
  constructor
  · intro h
    rcases lt_trichotomy k (kOpt f a) with hlt | heq | hgt
    · have := hf.deriv_strictAntiOn hk (kOpt_spec hf ha).1 hlt
      rw [h, deriv_kOpt hf ha] at this
      exact absurd this (lt_irrefl _)
    · exact heq
    · have := hf.deriv_strictAntiOn (kOpt_spec hf ha).1 hk hgt
      rw [h, deriv_kOpt hf ha] at this
      exact absurd this (lt_irrefl _)
  · rintro rfl; exact deriv_kOpt hf ha

/-- Nosal and Rocheteau (2011), p. 259 ("The seller maximizes `−k + βf(k)`, and his capital
choice is `k*`"): for `β > 0`, `k ≥ 0` is a seller's optimal capital iff `k = k* = kOpt f β`. -/
theorem seller_isMaxOn_iff (hf : StorageTech f) {β k : ℝ} (hβ : 0 < β) (hk : 0 ≤ k) :
    IsMaxOn (fun k => -k + β * f k) (Set.Ici 0) k ↔ k = kOpt f β := by
  constructor
  · intro hmax
    rw [kObj_eq_capObj] at hmax
    have h2 := (kOpt_spec hf hβ).2
    rw [kObj_eq_capObj] at h2
    exact isMaxOn_capObj_unique hf hβ le_rfl (concaveOn_const _ (convex_Ici 0)) monotoneOn_const
      hk (kOpt_spec hf hβ).1.le hmax h2
  · rintro rfl; exact (kOpt_spec hf hβ).2

/-- Nosal and Rocheteau (2011), p. 261 (Tobin effect: "as the inflation rate ... increases ...
buyers accumulate more capital"): `kOpt f` is strictly increasing on `(0, ∞)`; in particular
`k^m = kOpt f 1 > k* = kOpt f β` for `β < 1` (p. 259). -/
theorem kOpt_strictMonoOn (hf : StorageTech f) : StrictMonoOn (kOpt f) (Set.Ioi 0) := by
  intro a₁ (h₁ : 0 < a₁) a₂ (h₂ : 0 < a₂) hlt
  have e₁ := deriv_kOpt hf h₁
  have e₂ := deriv_kOpt hf h₂
  by_contra hle
  push Not at hle
  have hd : deriv f (kOpt f a₂) ≥ deriv f (kOpt f a₁) :=
    hf.deriv_strictAntiOn.antitoneOn (kOpt_spec hf h₂).1 (kOpt_spec hf h₁).1 hle
  rw [e₁, e₂] at hd
  exact absurd hd (not_le.mpr (one_div_lt_one_div_of_lt h₁ hlt))

/-- Nosal and Rocheteau (2011), p. 262 ("As `γ` approaches `β`, `k^m` tends to `k*`") and p. 260:
`kOpt f` is continuous at every `a > 0` (a strictly increasing map of `(0, ∞)` onto `(0, ∞)`). -/
theorem kOpt_continuousAt (hf : StorageTech f) (ha : 0 < a) : ContinuousAt (kOpt f) a := by
  have himg : kOpt f '' Set.Ioi 0 = Set.Ioi 0 := by
    ext k
    constructor
    · rintro ⟨a', ha', rfl⟩; exact (kOpt_spec hf ha').1
    · intro (hk : 0 < k)
      have hd := hf.deriv_pos k hk
      refine ⟨1 / deriv f k, one_div_pos.mpr hd, ?_⟩
      exact ((eq_kOpt_iff hf (one_div_pos.mpr hd) hk).mp (one_div_one_div _).symm).symm
  refine continuousAt_of_monotoneOn_of_image_mem_nhds (kOpt_strictMonoOn hf).monotoneOn
    (Ioi_mem_nhds ha) ?_
  rw [himg]
  exact Ioi_mem_nhds (kOpt_spec hf ha).1

/-! ### The nonmonetary equilibrium (10.11) -/

/-- Nosal and Rocheteau (2011), (10.8) p. 257 and (10.14) p. 260: the buyer's portfolio objective
with real balances `z = φ_{t+1} m`, `−iz − (k − βf(k))/β + σ[u(q) − c(q)]`,
`c(q) = min(c(q*), f(k) + z)`; (10.8) is the case `i = r = (1 − β)/β`. -/
noncomputable def obj1014 (P : DMPrefs) (f : ℝ → ℝ) (β σ i z k : ℝ) : ℝ :=
  -(i * z) - (k - β * f k) / β + σ * tioliSurplus P (z + f k)

/-- Nosal and Rocheteau (2011), (10.8) p. 257: the surplus term of `obj1014` is
`u(q) − c(q)` with `q = min(q*, c⁻¹(z + f(k)))`. -/
theorem tioliSurplus_eq_surplus {P : DMPrefs} {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    tioliSurplus P Ω = P.surplus (tq P Ω) := by
  rw [← tS_eq_tioliSurplus hΩ, tS_eq_surplus]

/-- Nosal and Rocheteau (2011), (10.14) p. 260: with `φ_t = γφ_{t+1}` and `i = (γ − β)/β`, the CM
objective `−φ_t m − k + β(σ[u(q) − c(q)] + φ_{t+1} m + f(k))` equals `β` times (10.14). -/
theorem cm_objective_1014 {P : DMPrefs} {β σ γ φ m k : ℝ} (hβ : 0 < β) :
    -(γ * φ * m) - k + β * (σ * tioliSurplus P (φ * m + f k) + φ * m + f k) =
      β * obj1014 P f β σ ((γ - β) / β) (φ * m) k := by
  unfold obj1014
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (10.8) p. 257 with `m = 0`: `β` times the buyer's nonmonetary
objective is `capObj f S β (βσ)`. -/
theorem capObj_eq_obj1014 {P : DMPrefs} {β σ i k : ℝ} (hβ : 0 < β) :
    capObj f (tioliSurplus P) β (β * σ) k = β * obj1014 P f β σ i 0 k := by
  unfold capObj obj1014
  field_simp
  ring_nf

/-- Nosal and Rocheteau (2011), (10.11) p. 258: the nonmonetary capital stock `k^n`, the buyer's
optimal capital when money is not valued. -/
noncomputable def kn (P : DMPrefs) (f : ℝ → ℝ) (β σ : ℝ) : ℝ :=
  Classical.epsilon fun k => 0 < k ∧ IsMaxOn (capObj f (tioliSurplus P) β (β * σ)) (Set.Ici 0) k

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), p. 258: for `β > 0`, `σ ≥ 0`, `k^n > 0` solves the nonmonetary
problem. -/
theorem kn_spec (hf : StorageTech f) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) :
    0 < kn P f β σ ∧ IsMaxOn (capObj f (tioliSurplus P) β (β * σ)) (Set.Ici 0) (kn P f β σ) := by
  have hb : 0 ≤ β * σ := mul_nonneg hβ.le hσ
  have hex : ∃ k, 0 < k ∧ IsMaxOn (capObj f (tioliSurplus P) β (β * σ)) (Set.Ici 0) k := by
    obtain ⟨k, hk, hmax⟩ := exists_isMaxOn_capObj hf hβ hb
      (tioliSurplus_shape P).continuousOn_Ici fun y hy => (tioliSurplus_shape P).le_sat hy
    exact ⟨k, pos_of_isMaxOn_capObj hf hβ hb (tioliSurplus_shape P).monotoneOn_Ici hk hmax, hmax⟩
  exact Classical.epsilon_spec hex

/-- Nosal and Rocheteau (2011), p. 258 ("there is a unique `k^n`"): for `β > 0`, `σ ≥ 0`, `k ≥ 0`
solves the nonmonetary problem `max −(k − βf(k))/β + σ[u(q) − c(q)]`, `c(q) = min(c(q*), f(k))`,
iff `k = k^n`. -/
theorem isMaxOn_kn_iff (hf : StorageTech f) {β σ i k : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ)
    (hk : 0 ≤ k) :
    IsMaxOn (fun k => obj1014 P f β σ i 0 k) (Set.Ici 0) k ↔ k = kn P f β σ := by
  have hscale : ∀ k', IsMaxOn (fun k => obj1014 P f β σ i 0 k) (Set.Ici 0) k' ↔
      IsMaxOn (capObj f (tioliSurplus P) β (β * σ)) (Set.Ici 0) k' := by
    intro k'
    simp only [isMaxOn_iff, capObj_eq_obj1014 (P := P) (σ := σ) (i := i) hβ]
    exact forall₂_congr fun y _ => (mul_le_mul_iff_of_pos_left hβ).symm
  rw [hscale]
  constructor
  · intro hmax
    exact isMaxOn_capObj_unique hf hβ (mul_nonneg hβ.le hσ) (tioliSurplus_shape P).concaveOn_Ici
      (tioliSurplus_shape P).monotoneOn_Ici hk (kn_spec hf hβ hσ).1.le hmax (kn_spec hf hβ hσ).2
  · rintro rfl; exact (kn_spec hf hβ hσ).2

/-- Nosal and Rocheteau (2011), p. 258: the nonmonetary capital stock exists and is unique. -/
theorem existsUnique_kn (hf : StorageTech f) {β σ i : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) :
    ∃! k, 0 ≤ k ∧ IsMaxOn (fun k => obj1014 P f β σ i 0 k) (Set.Ici 0) k :=
  ⟨kn P f β σ, ⟨(kn_spec hf hβ hσ).1.le, (isMaxOn_kn_iff hf hβ hσ (kn_spec hf hβ hσ).1.le).mpr rfl⟩,
    fun _ hk => (isMaxOn_kn_iff hf hβ hσ hk.1).mp hk.2⟩

/-- Nosal and Rocheteau (2011), (10.11) p. 258: the first-order condition
`(β + βσL) f'(k) = 1` is `1/(βf'(k)) − 1 = σL`. -/
theorem foc_iff_1011 {β σ L F : ℝ} (hβ : 0 < β) (hF : 0 < F) :
    (β + β * σ * L) * F = 1 ↔ 1 / (β * F) - 1 = σ * L := by
  have hne : β * F ≠ 0 := (mul_pos hβ hF).ne'
  rw [sub_eq_iff_eq_add, div_eq_iff hne]
  constructor <;> intro h <;> linear_combination -h

/-- Nosal and Rocheteau (2011), (10.11) p. 258: under `DMPrefs.Smooth`, for `β > 0`, `σ ≥ 0`, a
positive `k` solves `1/(βf'(k)) − 1 = σ[u'(q)/c'(q) − 1]`, `q = min(q*, c⁻¹(f(k)))`, iff
`k = k^n`. -/
theorem eq_kn_iff (hS : P.Smooth) (hf : StorageTech f) {β σ k : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ)
    (hk : 0 < k) : 1 / (β * deriv f k) - 1 = σ * liqReturn P (f k) ↔ k = kn P f β σ := by
  have hb : 0 ≤ β * σ := mul_nonneg hβ.le hσ
  rw [← foc_iff_1011 hβ (hf.deriv_pos k hk), ← isMaxOn_capObj_iff hf hβ hb
    (tioliSurplus_shape P).concaveOn_Ici hk (hasDerivAt_tioliSurplus hS (hf.pos hk))
    (liqReturn_nonneg hS (hf.pos hk))]
  constructor
  · intro hmax
    exact isMaxOn_capObj_unique hf hβ hb (tioliSurplus_shape P).concaveOn_Ici
      (tioliSurplus_shape P).monotoneOn_Ici hk.le (kn_spec hf hβ hσ).1.le hmax
      (kn_spec hf hβ hσ).2
  · rintro rfl; exact (kn_spec hf hβ hσ).2

/-- Nosal and Rocheteau (2011), (10.11) p. 258: `k^n` solves (10.11). -/
theorem kn_1011 (hS : P.Smooth) (hf : StorageTech f) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) :
    1 / (β * deriv f (kn P f β σ)) - 1 = σ * liqReturn P (f (kn P f β σ)) :=
  (eq_kn_iff hS hf hβ hσ (kn_spec hf hβ hσ).1).mpr rfl

/-- Nosal and Rocheteau (2011), p. 258: `1/(βf'(k*)) − 1 = 0`. -/
theorem lhs_kstar (hf : StorageTech f) {β : ℝ} (hβ : 0 < β) :
    1 / (β * deriv f (kOpt f β)) - 1 = 0 := by
  rw [deriv_kOpt hf hβ]; field_simp; ring

/-- Nosal and Rocheteau (2011), p. 258 ("there is a unique `k^n ≥ k*`"): `k* ≤ k^n`. -/
theorem kstar_le_kn (hS : P.Smooth) (hf : StorageTech f) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) :
    kOpt f β ≤ kn P f β σ := by
  have h := kn_1011 (P := P) hS hf hβ hσ
  have hn := (kn_spec (P := P) hf hβ hσ).1
  have hL := liqReturn_nonneg hS (P := P) (hf.pos hn)
  have hpos : 0 < β * deriv f (kn P f β σ) := mul_pos hβ (hf.deriv_pos _ hn)
  have h1 : 1 ≤ 1 / (β * deriv f (kn P f β σ)) := by nlinarith [mul_nonneg hσ hL]
  rw [one_le_div hpos] at h1
  by_contra hlt
  push Not at hlt
  have := hf.deriv_strictAntiOn hn (kOpt_spec hf hβ).1 hlt
  rw [deriv_kOpt hf hβ] at this
  have h2 : β * (1 / β) < β * deriv f (kn P f β σ) := mul_lt_mul_of_pos_left this hβ
  rw [mul_one_div_cancel hβ.ne'] at h2
  linarith

/-- Nosal and Rocheteau (2011), p. 258 ("if `f(k*) ≥ c(q*)` ... `k^n = k*`", and conversely
"if instead `f(k*) < c(q*)` ... `k^n > k*`"): for `σ > 0`, `k^n = k*` iff `f(k*) ≥ c(q*)`. -/
theorem kn_eq_kstar_iff (hS : P.Smooth) (hf : StorageTech f) {β σ : ℝ} (hβ : 0 < β)
    (hσ : 0 < σ) : kn P f β σ = kOpt f β ↔ P.c P.qstar ≤ f (kOpt f β) := by
  have hks := (kOpt_spec hf hβ).1
  constructor
  · intro h
    have h1 := kn_1011 (P := P) hS hf hβ hσ.le
    rw [h, lhs_kstar hf hβ] at h1
    have hL : liqReturn P (f (kOpt f β)) = 0 := by
      rcases mul_eq_zero.mp h1.symm with h' | h'
      · exact absurd h' hσ.ne'
      · exact h'
    by_contra hlt
    push Not at hlt
    have := (liqReturn_pos_iff hS (hf.pos hks)).mpr hlt
    linarith
  · intro hle
    have hL : liqReturn P (f (kOpt f β)) = 0 := by
      rcases (liqReturn_nonneg hS (hf.pos hks)).lt_or_eq with h | h
      · exact absurd ((liqReturn_pos_iff hS (hf.pos hks)).mp h) (not_lt.mpr hle)
      · exact h.symm
    refine ((eq_kn_iff hS hf hβ hσ.le hks).mp ?_).symm
    rw [lhs_kstar hf hβ, hL, mul_zero]

/-- Nosal and Rocheteau (2011), p. 259 ("buyers will overaccumulate capital, i.e., `k^n > k*`"):
for `σ > 0`, `k* < k^n` iff `f(k*) < c(q*)`. -/
theorem kstar_lt_kn_iff (hS : P.Smooth) (hf : StorageTech f) {β σ : ℝ} (hβ : 0 < β)
    (hσ : 0 < σ) : kOpt f β < kn P f β σ ↔ f (kOpt f β) < P.c P.qstar := by
  rw [lt_iff_le_and_ne, ← not_le, ← kn_eq_kstar_iff hS hf hβ hσ]
  constructor
  · rintro ⟨-, h⟩; exact fun h' => h h'.symm
  · intro h; exact ⟨kstar_le_kn hS hf hβ hσ.le, fun h' => h h'.symm⟩

/-! ### Figure 10.2 -/

/-- Nosal and Rocheteau (2011), (10.11) p. 258: the left side `1/(βf'(k)) − 1`. -/
noncomputable def lhs1011 (f : ℝ → ℝ) (β k : ℝ) : ℝ := 1 / (β * deriv f k) - 1

/-- Nosal and Rocheteau (2011), (10.11) p. 258: the right side `σ[u'(q)/c'(q) − 1]⁺`,
`q = c⁻¹(f(k))`. -/
noncomputable def rhs1011 (P : DMPrefs) (f : ℝ → ℝ) (σ k : ℝ) : ℝ := σ * liqReturn P (f k)

/-- Nosal and Rocheteau (2011), p. 258 ("The left side of (10.11) is increasing in `k`"). -/
theorem lhs1011_strictMonoOn (hf : StorageTech f) {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (lhs1011 f β) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have hd := hf.deriv_strictAntiOn hx hy hxy
  have hpy := mul_pos hβ (hf.deriv_pos y hy)
  unfold lhs1011
  have : 1 / (β * deriv f x) < 1 / (β * deriv f y) :=
    one_div_lt_one_div_of_lt hpy (mul_lt_mul_of_pos_left hd hβ)
  linarith

/-- Nosal and Rocheteau (2011), p. 258 ("from `−1`, when `k = 0`"): the left side of (10.11)
tends to `−1` as `k → 0⁺`. -/
theorem tendsto_lhs1011_zero (hf : StorageTech f) {β : ℝ} (hβ : 0 < β) :
    Tendsto (lhs1011 f β) (𝓝[>] 0) (𝓝 (-1)) := by
  have h1 := (tendsto_inv_atTop_zero.comp (hf.inada_zero.const_mul_atTop hβ)).sub_const 1
  simp only [zero_sub] at h1
  refine h1.congr fun k => ?_
  simp [lhs1011, one_div]

/-- Nosal and Rocheteau (2011), p. 258 ("to infinity, when `k = ∞`"): the left side of (10.11)
tends to `∞` as `k → ∞`. -/
theorem tendsto_lhs1011_top (hf : StorageTech f) {β : ℝ} (hβ : 0 < β) :
    Tendsto (lhs1011 f β) atTop atTop := by
  have h0 : Tendsto (fun k => β * deriv f k) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hf.inada_top.const_mul β, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact mul_pos hβ (hf.deriv_pos k hk)
  refine (tendsto_atTop_add_const_right _ (-1) (tendsto_inv_nhdsGT_zero.comp h0)).congr
    fun k => ?_
  simp [lhs1011, one_div, sub_eq_add_neg]

/-- Nosal and Rocheteau (2011), p. 258 ("is equal to zero when `k = k*`"). -/
theorem lhs1011_kstar (hf : StorageTech f) {β : ℝ} (hβ : 0 < β) :
    lhs1011 f β (kOpt f β) = 0 :=
  lhs_kstar hf hβ

/-- Nosal and Rocheteau (2011), p. 258 ("the right side is decreasing in `k`"): for `σ ≥ 0` the
right side of (10.11) is nonincreasing on `(0, ∞)`. -/
theorem rhs1011_antitoneOn (hS : P.Smooth) (hf : StorageTech f) {σ : ℝ} (hσ : 0 ≤ σ) :
    AntitoneOn (rhs1011 P f σ) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have := liqReturn_antitoneOn hS (P := P) (hf.pos hx) (hf.pos hy)
    (hf.strictMonoOn.monotoneOn (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hy.le) hxy)
  exact mul_le_mul_of_nonneg_left this hσ

/-- Nosal and Rocheteau (2011), p. 258 ("to `0`, when `f(k) ≥ c(q*)`"): for `σ > 0`, `k > 0`, the
right side of (10.11) vanishes iff `f(k) ≥ c(q*)`. -/
theorem rhs1011_eq_zero_iff (hS : P.Smooth) (hf : StorageTech f) {σ k : ℝ} (hσ : 0 < σ)
    (hk : 0 < k) : rhs1011 P f σ k = 0 ↔ P.c P.qstar ≤ f k := by
  unfold rhs1011
  rw [mul_eq_zero, or_iff_right hσ.ne', ← not_lt, ← liqReturn_pos_iff hS (hf.pos hk)]
  have := liqReturn_nonneg hS (P := P) (hf.pos hk)
  constructor
  · intro h h'; linarith
  · intro h; exact le_antisymm (not_lt.mp h) this

/-- Nosal and Rocheteau (2011), p. 258 ("the right side is decreasing in `k` from infinity, when
`k = 0`"): for `σ > 0` the right side of (10.11) tends to `∞` as `k → 0⁺`. -/
theorem tendsto_rhs1011_zero (hS : P.Smooth) (hf : StorageTech f) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (rhs1011 P f σ) (𝓝[>] 0) atTop := by
  have hf0 : Tendsto f (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := (hf.continuousOn 0 (Set.mem_Ici.mpr le_rfl)).tendsto
      rw [hf.map_zero] at h
      exact h.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
      exact hf.pos hk
  have hq := (tendsto_ratio_atTop (P := P) hS).comp (P.tendsto_cinv_nhdsGT.comp hf0)
  have hev : ∀ᶠ k in 𝓝[>] 0, f k < P.c P.qstar :=
    hf0.eventually (nhdsWithin_le_nhds (gt_mem_nhds (P.c_pos P.qstar_pos)))
  refine ((tendsto_atTop_add_const_right _ (-1) hq).const_mul_atTop hσ).congr' ?_
  filter_upwards [hev, self_mem_nhdsWithin] with k hk (hk0 : 0 < k)
  simp only [Function.comp_apply, rhs1011, liqReturn, tq_of_lt hk, sub_eq_add_neg]

/-! ### Monetary equilibrium, (10.12)–(10.17) -/

/-- Nosal and Rocheteau (2011), (10.15)–(10.16) p. 261 (necessity; (10.9)–(10.10) at `i = r`):
under `DMPrefs.Smooth`, `β > 0`, `σ ≥ 0`, if `(z, k) ≥ 0` solves (10.14) then `k > 0`,
`−i + σ(u'(q)/c'(q) − 1) ≤ 0` with equality if `z > 0`, and (10.16) holds with equality,
`1/(βf'(k)) − 1 = σ(u'(q)/c'(q) − 1)`, `q = q(z + f(k))`. -/
theorem foc_of_isMaxOn_1014 (hS : P.Smooth) (hf : StorageTech f) {β σ i z k : ℝ} (hβ : 0 < β)
    (hσ : 0 ≤ σ) (hz : 0 ≤ z) (hk : 0 ≤ k)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj1014 P f β σ i p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} (z, k)) :
    0 < k ∧ σ * liqReturn P (z + f k) ≤ i ∧ (0 < z → σ * liqReturn P (z + f k) = i) ∧
      1 / (β * deriv f k) - 1 = σ * liqReturn P (z + f k) := by
  have hm := isMaxOn_iff.mp hmax
  have hSm := (tioliSurplus_shape P).monotoneOn_Ici
  have hk0 : 0 < k := by
    rcases hk.lt_or_eq with h | h
    · exact h
    exfalso
    obtain ⟨y, hy, hlt⟩ := hf.exists_lt_mul hβ
    have h1 := hm (z, y) ⟨hz, hy.le⟩
    simp only [obj1014] at h1
    rw [← h, hf.map_zero, add_zero] at h1
    have h2 := hSm (Set.mem_Ici.mpr hz) (Set.mem_Ici.mpr (by linarith [hf.nonneg hy.le]))
      (by linarith [hf.nonneg hy.le] : z ≤ z + f y)
    have h3 : (y - β * f y) / β < 0 := div_neg_of_neg_of_pos (by linarith) hβ
    simp only [mul_zero, sub_zero, zero_div] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hσ]
  have hΩ : 0 < z + f k := by linarith [hf.pos hk0]
  have hSd := hasDerivAt_tioliSurplus hS hΩ
  set L := liqReturn P (z + f k) with hL
  -- the capital condition (10.16)
  have hfk := hf.hasDerivAt hk0
  have hc := hSd.comp k ((hasDerivAt_const k z).add hfk)
  have hg' := ((hasDerivAt_const k (-(i * z))).sub (((hasDerivAt_id k).sub
      (hfk.const_mul β)).div_const β)).add (hc.const_mul σ)
  have hg : HasDerivAt (fun k' => obj1014 P f β σ i z k')
      (0 - (1 - β * deriv f k) / β + σ * (L * (0 + deriv f k))) k := hg'
  have hgmax : IsMaxOn (fun k' => obj1014 P f β σ i z k') (Set.Ici 0) k :=
    isMaxOn_iff.mpr fun y (hy : 0 ≤ y) => hm (z, y) ⟨hz, hy⟩
  have h0 := (hgmax.isLocalMax (Ici_mem_nhds hk0)).hasDerivAt_eq_zero hg
  have hF := hf.deriv_pos k hk0
  have h16 : 1 / (β * deriv f k) - 1 = σ * L := by
    have e1 : (1 - β * deriv f k) / β = σ * (L * deriv f k) := by linarith
    rw [div_eq_iff hβ.ne'] at e1
    rw [div_sub_one (mul_pos hβ hF).ne', div_eq_iff (mul_pos hβ hF).ne']
    linear_combination e1
  -- the money condition (10.15)
  have hred : IsMaxOn (reduced i σ fun z' => tioliSurplus P (z' + f k)) (Set.Ici 0) z := by
    refine isMaxOn_iff.mpr fun y (hy : 0 ≤ y) => ?_
    have h1 := hm (y, k) ⟨hy, hk⟩
    simp only [obj1014] at h1
    simp only [reduced]
    linarith
  have hd : HasDerivAt (fun z' => tioliSurplus P (z' + f k)) L z := by
    have := hSd.comp z ((hasDerivAt_id z).add_const (f k))
    rw [mul_one] at this
    exact this
  refine ⟨hk0, mul_rightDeriv_le_of_isMaxOn hz hred hd.hasDerivWithinAt, fun hz0 => ?_, h16⟩
  exact le_antisymm (mul_rightDeriv_le_of_isMaxOn hz hred hd.hasDerivWithinAt)
    (le_mul_leftDeriv_of_isMaxOn hz0 hred hd.hasDerivWithinAt)

/-- Nosal and Rocheteau (2011), (10.15)–(10.16) p. 261 (sufficiency; "first-order conditions"):
under `DMPrefs.Smooth`, `β > 0`, `σ ≥ 0`, if `z ≥ 0`, `k > 0`, `σL ≤ i` with equality when
`z > 0`, and `1/(βf'(k)) − 1 = σL` (`L` the liquidity return at `z + f(k)`), then `(z, k)`
solves (10.14). -/
theorem isMaxOn_1014_of_foc (hS : P.Smooth) (hf : StorageTech f) {β σ i z k : ℝ} (hβ : 0 < β)
    (hσ : 0 ≤ σ) (hz : 0 ≤ z) (hk : 0 < k) (h15 : σ * liqReturn P (z + f k) ≤ i)
    (h15' : 0 < z → σ * liqReturn P (z + f k) = i)
    (h16 : 1 / (β * deriv f k) - 1 = σ * liqReturn P (z + f k)) :
    IsMaxOn (fun p : ℝ × ℝ => obj1014 P f β σ i p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} (z, k) := by
  have hΩ : 0 < z + f k := by linarith [hf.pos hk]
  set L := liqReturn P (z + f k) with hL
  have hL0 : 0 ≤ L := liqReturn_nonneg hS hΩ
  have hF := hf.deriv_pos k hk
  have hcs : (i - σ * L) * z = 0 := by
    rcases hz.lt_or_eq with h | h
    · rw [h15' h, sub_self, zero_mul]
    · rw [← h, mul_zero]
  have h16' : (1 + σ * L) * deriv f k = 1 / β := by
    rw [sub_eq_iff_eq_add, div_eq_iff (mul_pos hβ hF).ne'] at h16
    field_simp
    linear_combination -h16
  refine isMaxOn_iff.mpr fun p hp => ?_
  obtain ⟨hz', hk'⟩ := hp
  have hΩ' : 0 ≤ p.1 + f p.2 := by linarith [hf.nonneg hk']
  have t1 := concave_le_tangent (tioliSurplus_shape P).concaveOn_Ici hΩ.le hΩ'
    (hasDerivAt_tioliSurplus hS hΩ)
  have t2 := concave_le_tangent hf.strictConcaveOn.concaveOn hk.le hk' (hf.hasDerivAt hk)
  have hpos : 0 ≤ 1 + σ * L := by positivity
  have e1 : ∀ x : ℝ, (x - β * f x) / β = x / β - f x := fun x => by field_simp
  have h3 : (1 + σ * L) * (deriv f k * (p.2 - k)) = p.2 / β - k / β := by
    rw [← mul_assoc, h16']; ring
  simp only [obj1014, e1]
  nlinarith [mul_le_mul_of_nonneg_left t1 hσ, mul_le_mul_of_nonneg_left t2 hpos,
    mul_nonneg (sub_nonneg.mpr h15) hz']

/-- Nosal and Rocheteau (2011), (10.17) p. 261: `f'(k^m) = γ⁻¹` makes the right side of (10.16)
`1/(βf'(k^m)) − 1 = (γ − β)/β = i`. -/
theorem lhs_km (hf : StorageTech f) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    1 / (β * deriv f (kOpt f γ)) - 1 = (γ - β) / β := by
  rw [deriv_kOpt hf hγ]; field_simp

/-- Nosal and Rocheteau (2011), pp. 259–261 (monetary equilibrium): under `DMPrefs.Smooth`,
`0 < β < γ`, `σ > 0`, `i = (γ − β)/β`, a portfolio `(z, k)` with valued money `z > 0` and `k ≥ 0`
solves (10.14) iff `k = k^m` (`f'(k^m) = γ⁻¹`, (10.17)) and `z + f(k^m) = c(q)` with `q` the root of
`u'(q)/c'(q) = 1 + i/σ`. -/
theorem isMaxOn_monetary_iff (hS : P.Smooth) (hf : StorageTech f) {β σ γ z k : ℝ} (hβ : 0 < β)
    (hβγ : β < γ) (hσ : 0 < σ) (hz : 0 < z) (hk : 0 ≤ k) :
    IsMaxOn (fun p : ℝ × ℝ => obj1014 P f β σ ((γ - β) / β) p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
        (z, k) ↔ k = kOpt f γ ∧ z + f k = P.c (qD P σ ((γ - β) / β)) := by
  have hγ : 0 < γ := hβ.trans hβγ
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  constructor
  · intro hmax
    obtain ⟨hk0, -, h15', h16⟩ := foc_of_isMaxOn_1014 hS hf hβ hσ.le hz.le hk hmax
    have h15 := h15' hz
    have hΩ : 0 < z + f k := by linarith [hf.pos hk0]
    refine ⟨?_, ?_⟩
    · refine (eq_kOpt_iff hf hγ hk0).mp ?_
      rw [h15] at h16
      have hF := hf.deriv_pos k hk0
      rw [sub_eq_iff_eq_add, div_eq_iff (mul_pos hβ hF).ne'] at h16
      field_simp at h16 ⊢
      linarith
    · have hLpos : 0 < liqReturn P (z + f k) := by
        by_contra h
        have : liqReturn P (z + f k) = 0 :=
          le_antisymm (not_lt.mp h) (liqReturn_nonneg hS hΩ)
        rw [this, mul_zero] at h15
        linarith
      have hlt := (liqReturn_pos_iff hS hΩ).mp hLpos
      have hr : ratio P (P.cinv (z + f k)) = 1 + (γ - β) / β / σ := by
        rw [liqReturn, tq_of_lt hlt] at h15
        field_simp at h15 ⊢
        linarith
      have := (eq_qD_iff hS hσ hi (P.cinv_pos hΩ)).mp hr
      rw [← this, P.c_cinv hΩ.le]
  · rintro ⟨rfl, he⟩
    have hk0 := (kOpt_spec hf hγ).1
    have hΩ : 0 < z + f (kOpt f γ) := by linarith [hf.pos hk0]
    have hL : σ * liqReturn P (z + f (kOpt f γ)) = (γ - β) / β := by
      rw [he, liqReturn, tq_c_qD hS hσ hi, ratio_qD hS hσ hi]
      field_simp
      ring
    exact isMaxOn_1014_of_foc hS hf hβ hσ.le hz.le hk0 hL.le (fun _ => hL)
      (by rw [hL, lhs_km hf hβ hγ])

/-- Nosal and Rocheteau (2011), (10.12) p. 259 (with `r` replaced by `i`, p. 262): the condition
`u'(c⁻¹(f(k^m)))/c'(c⁻¹(f(k^m))) > 1 + i/σ`. -/
def Cond1012 (P : DMPrefs) (f : ℝ → ℝ) (β σ γ : ℝ) : Prop :=
  1 + (γ - β) / β / σ < ratio P (P.cinv (f (kOpt f γ)))

/-- Nosal and Rocheteau (2011), (10.12) p. 259 and p. 262 ("A monetary equilibrium exists if
`φ_t M_t = c(q) − f(k^m) > 0` or, equivalently, if equation (10.12) holds"): under
`DMPrefs.Smooth`, `0 < β < γ`, `σ > 0`, (10.14) has a solution with valued money iff (10.12). -/
theorem exists_monetary_iff_1012 (hS : P.Smooth) (hf : StorageTech f) {β σ γ : ℝ} (hβ : 0 < β)
    (hβγ : β < γ) (hσ : 0 < σ) :
    (∃ z k, 0 < z ∧ 0 ≤ k ∧ IsMaxOn (fun p : ℝ × ℝ => obj1014 P f β σ ((γ - β) / β) p.1 p.2)
        {p | 0 ≤ p.1 ∧ 0 ≤ p.2} (z, k)) ↔ Cond1012 P f β σ γ := by
  have hγ : 0 < γ := hβ.trans hβγ
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  have hk0 := (kOpt_spec hf hγ).1
  have hfk := hf.pos hk0
  have hq := qD_mem hS hσ hi
  have key : f (kOpt f γ) < P.c (qD P σ ((γ - β) / β)) ↔ Cond1012 P f β σ γ := by
    unfold Cond1012
    rw [← ratio_qD hS hσ hi]
    constructor
    · intro h
      have hlt : P.cinv (f (kOpt f γ)) < qD P σ ((γ - β) / β) :=
        (P.cinv_lt_iff hfk.le hq.1.1.le).mpr h
      exact ratio_strictAntiOn hS (P.cinv_pos hfk) hq.1.1 hlt
    · intro h
      by_contra hle
      push Not at hle
      have h1 : qD P σ ((γ - β) / β) ≤ P.cinv (f (kOpt f γ)) := by
        rw [← P.cinv_c hq.1.1.le]
        exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg hq.1.1.le))
          (Set.mem_Ici.mpr hfk.le) hle
      have := (ratio_strictAntiOn hS).antitoneOn hq.1.1 (P.cinv_pos hfk) h1
      linarith
  rw [← key]
  constructor
  · rintro ⟨z, k, hz, hk, hmax⟩
    obtain ⟨rfl, he⟩ := (isMaxOn_monetary_iff hS hf hβ hβγ hσ hz hk).mp hmax
    linarith
  · intro h
    refine ⟨P.c (qD P σ ((γ - β) / β)) - f (kOpt f γ), kOpt f γ, by linarith, hk0.le, ?_⟩
    exact (isMaxOn_monetary_iff hS hf hβ hβγ hσ (by linarith) hk0.le).mpr ⟨rfl, by ring⟩

/-- Nosal and Rocheteau (2011), (10.12)–(10.13) p. 259: (10.12) is equivalent to (10.13),
`σ[u'(q)/c'(q) − 1] > 1/(βf'(k^m)) − 1` at `q = c⁻¹(f(k^m))` (with `i = (γ − β)/β`). -/
theorem iff_1012_1013 (hf : StorageTech f) {β σ γ : ℝ} (hβ : 0 < β) (hβγ : β < γ)
    (hσ : 0 < σ) :
    Cond1012 P f β σ γ ↔
      1 / (β * deriv f (kOpt f γ)) - 1 < σ * (ratio P (P.cinv (f (kOpt f γ))) - 1) := by
  rw [lhs_km hf hβ (hβ.trans hβγ), Cond1012]
  constructor
  · intro h
    have := mul_lt_mul_of_pos_left h hσ
    rw [mul_add, mul_one, mul_div_cancel₀ _ hσ.ne'] at this
    linarith
  · intro h
    have h' : (γ - β) / β / σ < ratio P (P.cinv (f (kOpt f γ))) - 1 := by
      rw [div_lt_iff₀ hσ]; linarith
    linarith

/-- Nosal and Rocheteau (2011), p. 259–260 ("A comparison of (10.13) with (10.11) reveals that the
capital stock in a monetary equilibrium, `k^m`, is less than that in a nonmonetary equilibrium,
`k^n`") and p. 262 ("this requires that `k^n` be greater than `k^m`"): (10.12) iff `k^m < k^n`. -/
theorem iff_1012_kn (hS : P.Smooth) (hf : StorageTech f) {β σ γ : ℝ} (hβ : 0 < β)
    (hβγ : β < γ) (hσ : 0 < σ) : Cond1012 P f β σ γ ↔ kOpt f γ < kn P f β σ := by
  have hγ : 0 < γ := hβ.trans hβγ
  have hi : 0 < (γ - β) / β := div_pos (by linarith) hβ
  have hm := (kOpt_spec hf hγ).1
  have hn := (kn_spec (P := P) hf hβ hσ.le).1
  -- `H(k) = σL(f(k)) − lhs(k)` is strictly decreasing and vanishes at `k^n`
  have hH : StrictAntiOn (fun k => rhs1011 P f σ k - lhs1011 f β k) (Set.Ioi 0) := by
    intro x hx y hy hxy
    have := rhs1011_antitoneOn hS hf hσ.le hx hy hxy.le
    have := lhs1011_strictMonoOn hf hβ hx hy hxy
    simp only
    linarith
  have hHn : rhs1011 P f σ (kn P f β σ) - lhs1011 f β (kn P f β σ) = 0 := by
    rw [rhs1011, lhs1011, kn_1011 hS hf hβ hσ.le, sub_self]
  rw [iff_1012_1013 hf hβ hβγ hσ]
  have hlm : lhs1011 f β (kOpt f γ) = (γ - β) / β := lhs_km hf hβ hγ
  constructor
  · intro h
    have hLpos : 0 < ratio P (P.cinv (f (kOpt f γ))) - 1 := by
      rw [lhs_km hf hβ hγ] at h
      by_contra h'
      push Not at h'
      nlinarith [mul_le_mul_of_nonneg_left h' hσ.le]
    have hlt : f (kOpt f γ) < P.c P.qstar := by
      by_contra hle
      push Not at hle
      have hq : P.qstar ≤ P.cinv (f (kOpt f γ)) :=
        not_lt.mp fun h' => absurd ((P.cinv_lt_iff (hf.pos hm).le P.qstar_pos.le).mp h')
          (not_lt.mpr hle)
      linarith [ratio_le_one hS hq]
    have hHm : 0 < rhs1011 P f σ (kOpt f γ) - lhs1011 f β (kOpt f γ) := by
      rw [rhs1011, lhs1011, liqReturn, tq_of_lt hlt]
      unfold lhs1011 at hlm
      linarith
    by_contra hle
    push Not at hle
    have := hH.antitoneOn hn hm hle
    linarith
  · intro hlt
    have := hH hm hn hlt
    beta_reduce at this
    rw [hHn] at this
    have hLpos : 0 < liqReturn P (f (kOpt f γ)) := by
      unfold rhs1011 at this
      rw [hlm] at this
      by_contra h'
      push Not at h'
      nlinarith [mul_le_mul_of_nonneg_left h' hσ.le]
    have hlt' := (liqReturn_pos_iff hS (hf.pos hm)).mp hLpos
    unfold rhs1011 lhs1011 at this
    rw [liqReturn, tq_of_lt hlt'] at this
    linarith

/-- Nosal and Rocheteau (2011), p. 260 ("if condition (10.12) ... holds, then the (gross) rate of
return of capital at the nonmonetary equilibrium is less than one"; with inflation, less than
the return `γ⁻¹` of money): (10.12) implies `f'(k^n) < γ⁻¹`. -/
theorem deriv_kn_lt (hS : P.Smooth) (hf : StorageTech f) {β σ γ : ℝ} (hβ : 0 < β)
    (hβγ : β < γ) (hσ : 0 < σ) (h : Cond1012 P f β σ γ) : deriv f (kn P f β σ) < γ⁻¹ := by
  have hγ : 0 < γ := hβ.trans hβγ
  have hlt := (iff_1012_kn hS hf hβ hβγ hσ).mp h
  have := hf.deriv_strictAntiOn (kOpt_spec hf hγ).1 (kn_spec (P := P) hf hβ hσ.le).1 hlt
  rwa [deriv_kOpt hf hγ, one_div] at this

/-- Nosal and Rocheteau (2011), p. 260 ("A necessary condition for a monetary equilibrium is that
... `k^n` is greater than ... `k*`"): (10.12) implies `k* < k^n`. -/
theorem kstar_lt_kn_of_1012 (hS : P.Smooth) (hf : StorageTech f) {β σ γ : ℝ} (hβ : 0 < β)
    (hβγ : β < γ) (hσ : 0 < σ) (h : Cond1012 P f β σ γ) : kOpt f β < kn P f β σ :=
  (kOpt_strictMonoOn hf hβ (hβ.trans hβγ) hβγ).trans ((iff_1012_kn hS hf hβ hβγ hσ).mp h)

/-! ### Tobin effect and the Friedman rule -/

/-- Nosal and Rocheteau (2011), (10.17) p. 261 (Tobin effect): `k^m(γ) = kOpt f γ` is strictly
increasing in `γ`. -/
theorem km_strictMonoOn (hf : StorageTech f) : StrictMonoOn (fun γ => kOpt f γ) (Set.Ioi 0) :=
  kOpt_strictMonoOn hf

/-- Nosal and Rocheteau (2011), p. 261 ("Monetary policy can also affect the level of output"):
`q^m(γ)`, the root of `u'/c' = 1 + i/σ` with `i = (γ − β)/β`, is strictly decreasing in `γ > β`. -/
theorem qm_strictAntiOn (hS : P.Smooth) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    StrictAntiOn (fun γ => qD P σ ((γ - β) / β)) (Set.Ioi β) := by
  intro γ₁ (h₁ : β < γ₁) γ₂ (h₂ : β < γ₂) hlt
  exact qD_strictAntiOn hS hσ (div_pos (by linarith) hβ) (div_pos (by linarith) hβ)
    (div_lt_div_of_pos_right (by linarith) hβ)

/-- Nosal and Rocheteau (2011), p. 262 ("As `γ` approaches `β`, `k^m` tends to `k*`"). -/
theorem tendsto_km (hf : StorageTech f) {β : ℝ} (hβ : 0 < β) :
    Tendsto (kOpt f) (𝓝[>] β) (𝓝 (kOpt f β)) :=
  (kOpt_continuousAt hf hβ).tendsto.mono_left nhdsWithin_le_nhds

/-- Nosal and Rocheteau (2011), p. 260 ("when `β` approaches one, `k*` tends to `k^m`"). -/
theorem tendsto_kstar_one (hf : StorageTech f) :
    Tendsto (kOpt f) (𝓝[<] 1) (𝓝 (kOpt f 1)) :=
  (kOpt_continuousAt hf one_pos).tendsto.mono_left nhdsWithin_le_nhds

/-- Nosal and Rocheteau (2011), p. 262 ("at the Friedman rule, `q^m = q*`"): `q^m(γ) → q*` as
`γ → β⁺`. -/
theorem tendsto_qm (hS : P.Smooth) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    Tendsto (fun γ => qD P σ ((γ - β) / β)) (𝓝[>] β) (𝓝 P.qstar) := by
  have h : Tendsto (fun γ => (γ - β) / β) (𝓝[>] β) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun γ => (γ - β) / β) (𝓝 β) (𝓝 ((β - β) / β)) :=
        ((continuous_id.sub continuous_const).div_const β).tendsto β
      rw [sub_self, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with γ (hγ : β < γ)
      exact div_pos (by linarith) hβ
  exact (tendsto_qD hS hσ).comp h

/-- Nosal and Rocheteau (2011), p. 262 ("at the Friedman rule, `q^m = q*` and `k^m = k*`"),
sufficiency: at `γ = β` (`i = 0`), any `z ≥ 0` with `z + f(k*) ≥ c(q*)` together with `k = k*`
solves (10.14), and the buyer trades `q*`. -/
theorem friedman_isMaxOn (hS : P.Smooth) (hf : StorageTech f) {β σ z : ℝ} (hβ : 0 < β)
    (hσ : 0 ≤ σ) (hz : 0 ≤ z) (hsat : P.c P.qstar ≤ z + f (kOpt f β)) :
    IsMaxOn (fun p : ℝ × ℝ => obj1014 P f β σ 0 p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
        (z, kOpt f β) ∧ tq P (z + f (kOpt f β)) = P.qstar := by
  have hk0 := (kOpt_spec hf hβ).1
  have hΩ : 0 < z + f (kOpt f β) := by linarith [hf.pos hk0]
  have hL : liqReturn P (z + f (kOpt f β)) = 0 := by
    rw [liqReturn, tq_of_le hsat, ratio_qstar hS, sub_self]
  refine ⟨isMaxOn_1014_of_foc hS hf hβ hσ hz hk0 (by rw [hL, mul_zero]) (fun _ => by
    rw [hL, mul_zero]) (by rw [hL, mul_zero, lhs_kstar hf hβ]), tq_of_le hsat⟩

/-- Nosal and Rocheteau (2011), p. 262, necessity: at `γ = β` (`i = 0`), with `σ > 0`, every
solution `(z, k) ≥ 0` of (10.14) has `k = k*` and trades `q = q*`. -/
theorem friedman_foc (hS : P.Smooth) (hf : StorageTech f) {β σ z k : ℝ} (hβ : 0 < β)
    (hσ : 0 < σ) (hz : 0 ≤ z) (hk : 0 ≤ k)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj1014 P f β σ 0 p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
      (z, k)) : k = kOpt f β ∧ tq P (z + f k) = P.qstar := by
  obtain ⟨hk0, h15, -, h16⟩ := foc_of_isMaxOn_1014 hS hf hβ hσ.le hz hk hmax
  have hΩ : 0 < z + f k := by linarith [hf.pos hk0]
  have hL : liqReturn P (z + f k) = 0 := by
    have := liqReturn_nonneg hS hΩ
    have h' : liqReturn P (z + f k) ≤ 0 := by
      by_contra h''; push Not at h''; nlinarith [mul_pos hσ h'']
    linarith
  have hsat : P.c P.qstar ≤ z + f k := by
    by_contra h'
    push Not at h'
    have := (liqReturn_pos_iff hS hΩ).mpr h'
    linarith
  refine ⟨(eq_kOpt_iff hf hβ hk0).mp ?_, tq_of_le hsat⟩
  rw [hL, mul_zero] at h16
  have hF := hf.deriv_pos k hk0
  rw [sub_eq_zero, div_eq_one_iff_eq (mul_pos hβ hF).ne'] at h16
  field_simp
  linarith

/-- Nosal and Rocheteau (2011), p. 262 ("society's welfare is at a maximum if ... the Friedman
rule ... is implemented"): `(q*, k*)` maximises `σ[u(q) − c(q)] + (−k + βf(k))` over
`q, k ≥ 0`. -/
theorem planner_isMaxOn (hf : StorageTech f) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) :
    IsMaxOn (fun p : ℝ × ℝ => σ * P.surplus p.1 + (-p.2 + β * f p.2)) {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
      (P.qstar, kOpt f β) := by
  refine isMaxOn_iff.mpr fun p hp => ?_
  have h1 : P.surplus p.1 ≤ P.surplus P.qstar := P.qstar_isMaxOn (Set.mem_Ici.mpr hp.1)
  have h2 := (isMaxOn_iff.mp (kOpt_spec hf hβ).2) p.2 (Set.mem_Ici.mpr hp.2)
  simp only at h2 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 hσ]

/-! ### Instance `f(k) = 2√k` -/

/-- Nosal and Rocheteau (2011), p. 257, instance: `f(k) = 2√k` has `f'(k) = 1/√k` for `k > 0`. -/
theorem hasDerivAt_sqrtTech {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun k => 2 * Real.sqrt k) (1 / Real.sqrt k) k := by
  have h := (Real.hasDerivAt_sqrt hk.ne').const_mul 2
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  convert h using 1
  field_simp

/-- Nosal and Rocheteau (2011), p. 257, instance (non-vacuity of `StorageTech`): `f(k) = 2√k`
satisfies every assumption. -/
theorem sqrtTech : StorageTech fun k => 2 * Real.sqrt k where
  map_zero := by simp
  continuousOn := (continuous_const.mul Real.continuous_sqrt).continuousOn
  strictConcaveOn := strictConcaveOn_const_mul two_pos Real.strictConcaveOn_sqrt
  differentiableAt k hk := (hasDerivAt_sqrtTech hk).differentiableAt
  deriv_pos k hk := by
    rw [(hasDerivAt_sqrtTech hk).deriv]; exact one_div_pos.mpr (Real.sqrt_pos.mpr hk)
  inada_zero := by
    refine (tendsto_inv_nhdsGT_zero.comp tendsto_sqrt_nhdsGT).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    rw [(hasDerivAt_sqrtTech hk).deriv, one_div]; rfl
  inada_top := by
    refine (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [(hasDerivAt_sqrtTech hk).deriv, one_div]; rfl

/-- Nosal and Rocheteau (2011), p. 257 and (10.17), instance `f = 2√k`: `kOpt f a = a²`, so
`k* = β²` and `k^m = γ²`. -/
theorem sqrt_kOpt {a : ℝ} (ha : 0 < a) : kOpt (fun k => 2 * Real.sqrt k) a = a ^ 2 := by
  refine ((eq_kOpt_iff sqrtTech ha (by positivity)).mp ?_).symm
  rw [(hasDerivAt_sqrtTech (by positivity)).deriv, Real.sqrt_sq ha.le]

/-- Nosal and Rocheteau (2011), pp. 259–262, instance (non-vacuity of the monetary equilibrium):
with `u = 2√q`, `c = q`, `f = 2√k`, `β = 1/4`, `γ = 3/10` (`i = 1/5`), `σ = 1`: `q^m = 25/36`,
`k^m = 9/100`, and the portfolio `z = φM = 17/180`, `k = 9/100` solves (10.14); (10.12) holds. -/
theorem sqrt_monetary_instance :
    IsMaxOn (fun p : ℝ × ℝ => obj1014 sqrtLinear (fun k => 2 * Real.sqrt k) (1 / 4) 1
        ((3 / 10 - 1 / 4) / (1 / 4)) p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} (17 / 180, 9 / 100) ∧
      Cond1012 sqrtLinear (fun k => 2 * Real.sqrt k) (1 / 4) 1 (3 / 10) := by
  have hi : ((3 : ℝ) / 10 - 1 / 4) / (1 / 4) = 1 / 5 := by norm_num
  have hq : qD sqrtLinear 1 ((3 / 10 - 1 / 4) / (1 / 4)) = 25 / 36 := by
    rw [hi, sqrtLinear_qD one_pos (by norm_num)]; norm_num
  have hk : kOpt (fun k => 2 * Real.sqrt k) (3 / 10) = 9 / 100 := by
    rw [sqrt_kOpt (by norm_num)]; norm_num
  have hs : Real.sqrt (9 / 100) = 3 / 10 := by
    rw [show (9 / 100 : ℝ) = (3 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmax := (isMaxOn_monetary_iff (P := sqrtLinear) sqrtLinear_smooth sqrtTech
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 10) one_pos
    (by norm_num : (0 : ℝ) < 17 / 180) (by norm_num : (0 : ℝ) ≤ 9 / 100)).mpr
    ⟨hk.symm, by rw [hq, hs]; change (17 / 180 : ℝ) + 2 * (3 / 10) = 25 / 36; norm_num⟩
  refine ⟨hmax, (exists_monetary_iff_1012 sqrtLinear_smooth sqrtTech (by norm_num)
    (by norm_num) one_pos).mp ⟨_, _, by norm_num, by norm_num, hmax⟩⟩

end NosalRocheteau.CompetingMedia.ConcaveStorage
