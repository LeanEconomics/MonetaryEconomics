/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.TakeItOrLeaveIt
import NREnvironment.Examples
import Mathlib.Topology.Order.Compact

/-!
# The money-demand problem

Nosal and Rocheteau (2011), Chapter 4, Section 4.1, pp. 66–68, eqs. (4.13)–(4.14), and the
general form (4.30)–(4.31), p. 81, reused in Ch 6 (6.6)–(6.8) with `1 + i = (1 + r)γ`.

The buyer chooses real balances `z ≥ 0` to maximise `−i z + σ S(z)` (`demandObj`), where `S` is
the buyer's surplus of a trading protocol and `i` the nominal rate, `1 + i = φ_t/(β φ_{t+1})`
in Ch 4 ((4.13) divided by `β φ_{t+1}`) and `1 + i = γ/β` in Ch 6. For a generic `S`:
* `i < 0`: no solution (`not_exists_isMaxOn_of_neg`);
* `i = 0`: the solutions are exactly `z ≥ z̄` (`isMaxOn_zero_iff`);
* `i > 0`: a unique solution (`existsUnique_isMaxOn`), interior, `0 < z < z̄` (`zD_mem`),
  characterised by the first-order condition `σ S'(z) = i` (`zD_foc`, `zD_eq_of_hasDerivAt`).
The money-demand function `z(i)` (`zD`) is strictly decreasing in `i` (`zD_strictAntiOn`, via the
exchange argument `le_of_isMaxOn_of_lt`, valid for any `S`), strictly increasing in `σ`
(`zD_strictMonoOn_sigma`), tends to `z̄` as `i → 0⁺` (`tendsto_zD`), and has the inverse
`i(z) = σ S'(z)` (`iD`, `zD_iD`, `iD_zD`).

For take-it-or-leave-it offers `S(z) = u(c⁻¹(z)) − z` below `c(q*)`, and the first-order condition
is (4.14), `u'(q)/c'(q) = 1 + i/σ` with `q = c⁻¹(z)` (`ratio_qD`): `q(i)` (`qD`) is the unique
positive root (`eq_qD_iff`), lies in `(0, q*)`, is strictly decreasing in `i`, strictly
increasing in `σ`, tends to `q*` as `i → 0⁺` (`tendsto_qD`), and `i(q) = σ(u'(q)/c'(q) − 1)` is
its inverse (`iq`). Only `DMPrefs.Smooth` is used, so `u = 2√q`, `c = q` is an instance:
there `q(i) = (σ/(σ + i))²` (`sqrtLinear_qD`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.MoneyDemand

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66, and (4.31), p. 81: the objective of the
money-demand problem, `−i z + σ S(z)`. -/
def demandObj (S : ℝ → ℝ) (σ i z : ℝ) : ℝ := -i * z + σ * S z

variable {S : ℝ → ℝ} {zbar σ i : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 1, p. 66: if `i < 0` (`φ_t/φ_{t+1} < β`) the
money-demand problem has no solution, for any nonnegative surplus `S`. -/
theorem not_exists_isMaxOn_of_neg (hS : ∀ z, 0 ≤ z → 0 ≤ S z) (hσ : 0 ≤ σ) (hi : i < 0) :
    ¬ ∃ z, IsMaxOn (demandObj S σ i) (Set.Ici 0) z := by
  rintro ⟨z, hz⟩
  set w := max 0 (demandObj S σ i z / (-i)) + 1 with hwdef
  have hw : 0 ≤ w := by positivity
  have h1 : demandObj S σ i w ≤ demandObj S σ i z := hz (Set.mem_Ici.mpr hw)
  have h2 : -i * w ≤ demandObj S σ i w := by
    unfold demandObj
    have := mul_nonneg hσ (hS w hw)
    linarith
  have h3 : demandObj S σ i z < -i * w := by
    have : demandObj S σ i z / (-i) < w :=
      lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    rwa [div_lt_iff₀ (neg_pos.mpr hi), mul_comm] at this
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 66: under `DemandShape` with `S` strictly increasing on
`[0, z̄]`, `S(z) ≤ S(z̄)` for all `z ≥ 0`. -/
theorem le_zbar_value (h : DemandShape S zbar) (hm : StrictMonoOn S (Set.Icc 0 zbar)) {z : ℝ}
    (hz : 0 ≤ z) : S z ≤ S zbar := by
  rw [h.eq_min z]
  exact hm.monotoneOn ⟨le_min hz h.zbar_pos.le, min_le_right _ _⟩
    ⟨h.zbar_pos.le, le_rfl⟩ (min_le_right _ _)

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 2, p. 67: if `i = 0` (`φ_t/φ_{t+1} = β`) the
solutions of the money-demand problem are exactly the real balances `z ≥ z̄`. -/
theorem isMaxOn_zero_iff (h : DemandShape S zbar) (hm : StrictMonoOn S (Set.Icc 0 zbar))
    (hσ : 0 < σ) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj S σ 0) (Set.Ici 0) z ↔ zbar ≤ z := by
  have hzb := h.zbar_pos
  constructor
  · intro hmax
    by_contra hlt
    have hlt' : z < zbar := not_le.mp hlt
    have h1 : demandObj S σ 0 zbar ≤ demandObj S σ 0 z := hmax (Set.mem_Ici.mpr hzb.le)
    have h2 := hm ⟨hz, hlt'.le⟩ ⟨hzb.le, le_rfl⟩ hlt'
    unfold demandObj at h1
    nlinarith
  · intro hle y (hy : 0 ≤ y)
    change demandObj S σ 0 y ≤ demandObj S σ 0 z
    unfold demandObj
    rw [h.eq_of_le z hle]
    have := le_zbar_value h hm hy
    nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 3, p. 67: if `i > 0`, real balances above
`z̄` are strictly worse than `z̄`. -/
theorem demandObj_lt_of_gt (h : DemandShape S zbar) (hi : 0 < i) {z : ℝ} (hz : zbar < z) :
    demandObj S σ i z < demandObj S σ i zbar := by
  unfold demandObj
  rw [h.eq_of_le z hz.le]
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), p. 66: for `σ > 0` the objective is strictly concave
on `[0, z̄]`. -/
theorem demandObj_strictConcaveOn (h : DemandShape S zbar) (hσ : 0 < σ) :
    StrictConcaveOn ℝ (Set.Icc 0 zbar) (demandObj S σ i) := by
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have := h.strictConcaveOn.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul, demandObj] at this ⊢
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 3, p. 67: if `i > 0` the money-demand problem
has a solution, and it lies in `[0, z̄]`. -/
theorem exists_isMaxOn (h : DemandShape S zbar) (hi : 0 < i) :
    ∃ z ∈ Set.Icc 0 zbar, IsMaxOn (demandObj S σ i) (Set.Ici 0) z := by
  have hcont : ContinuousOn (demandObj S σ i) (Set.Icc 0 zbar) :=
    (continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul h.continuousOn)
  obtain ⟨z, hz, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr h.zbar_pos.le) hcont
  refine ⟨z, hz, fun y (hy : 0 ≤ y) => ?_⟩
  change demandObj S σ i y ≤ demandObj S σ i z
  rcases le_or_gt y zbar with hyz | hyz
  · exact hmax ⟨hy, hyz⟩
  · exact (demandObj_lt_of_gt h hi hyz).le.trans (hmax ⟨h.zbar_pos.le, le_rfl⟩)

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 3, p. 67: if `i > 0` every solution is at most
`z̄`. -/
theorem le_zbar_of_isMaxOn (h : DemandShape S zbar) (hi : 0 < i) {z : ℝ}
    (hz : IsMaxOn (demandObj S σ i) (Set.Ici 0) z) : z ≤ zbar := by
  by_contra hlt
  have h1 : demandObj S σ i zbar ≤ demandObj S σ i z := hz (Set.mem_Ici.mpr h.zbar_pos.le)
  exact absurd h1 (not_le.mpr (demandObj_lt_of_gt h hi (not_le.mp hlt)))

/-- Nosal and Rocheteau (2011), Ch 4, (4.13)–(4.14), p. 67: by the Inada condition, if `i > 0`
and `σ > 0` every solution is strictly positive: money is valued. -/
theorem pos_of_isMaxOn (h : DemandShape S zbar) (hσ : 0 < σ) {z : ℝ}
    (hz : IsMaxOn (demandObj S σ i) (Set.Ici 0) z) (hz0 : 0 ≤ z) : 0 < z := by
  rcases hz0.lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  obtain ⟨y, hy1, hy2⟩ :=
    ((h.inada.eventually_gt_atTop (i / σ)).and self_mem_nhdsWithin).exists
  have hy : (0 : ℝ) < y := hy2
  have h1 : demandObj S σ i y ≤ demandObj S σ i z := hz (Set.mem_Ici.mpr hy.le)
  rw [← heq] at h1
  unfold demandObj at h1
  rw [h.map_zero, mul_zero, mul_zero, add_zero] at h1
  have h2 : i / σ * y < S y := (lt_div_iff₀ hy).mp hy1
  have h3 : σ * (i / σ * y) < σ * S y := mul_lt_mul_of_pos_left h2 hσ
  rw [show σ * (i / σ * y) = i * y by field_simp] at h3
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.13)–(4.14), p. 67: with a nonpositive left derivative of
`S` at `z̄` (`DemandSmooth`), if `i > 0` and `σ > 0` every solution is strictly below `z̄`:
buyers do not carry enough money to buy `q*`. -/
theorem lt_zbar_of_isMaxOn (h : DemandShape S zbar) (hd : DemandSmooth S zbar) (hσ : 0 < σ)
    (hi : 0 < i) {z : ℝ} (hz : IsMaxOn (demandObj S σ i) (Set.Ici 0) z) : z < zbar := by
  rcases (le_zbar_of_isMaxOn h hi hz).lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  subst heq
  obtain ⟨s, hs, hder⟩ := hd.leftDeriv_nonpos
  have hF : HasDerivWithinAt (demandObj S σ i) (-i * 1 + σ * s) (Set.Iio z) z :=
    ((hasDerivWithinAt_id z (Set.Iio z)).const_mul (-i)).add (hder.const_mul σ)
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (show z ∉ Set.Iio z from lt_irrefl z)).mp hF
  have hge : 0 ≤ -i * 1 + σ * s := by
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT h.zbar_pos] with y hy
    rw [slope_def_field]
    have h1 : demandObj S σ i y ≤ demandObj S σ i z := hz (Set.mem_Ici.mpr hy.1.le)
    exact div_nonneg_of_nonpos (by linarith) (by linarith [hy.2])
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 3, p. 67: if `i > 0` and `σ > 0` the
money-demand problem has at most one solution (strict concavity on `[0, z̄]`). -/
theorem isMaxOn_unique (h : DemandShape S zbar) (hσ : 0 < σ) (hi : 0 < i) {z₁ z₂ : ℝ}
    (h₁ : IsMaxOn (demandObj S σ i) (Set.Ici 0) z₁) (h₂ : IsMaxOn (demandObj S σ i) (Set.Ici 0) z₂)
    (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) : z₁ = z₂ :=
  (demandObj_strictConcaveOn h hσ).eq_of_isMaxOn (h₁.on_subset Set.Icc_subset_Ici_self)
    (h₂.on_subset Set.Icc_subset_Ici_self) ⟨hz₁, le_zbar_of_isMaxOn h hi h₁⟩
    ⟨hz₂, le_zbar_of_isMaxOn h hi h₂⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 3, p. 67: if `i > 0` and `σ > 0` the
money-demand problem has a unique solution. -/
theorem existsUnique_isMaxOn (h : DemandShape S zbar) (hσ : 0 < σ) (hi : 0 < i) :
    ∃! z, 0 ≤ z ∧ IsMaxOn (demandObj S σ i) (Set.Ici 0) z := by
  obtain ⟨z, hz, hmax⟩ := exists_isMaxOn (σ := σ) h hi
  exact ⟨z, ⟨hz.1, hmax⟩, fun y hy => isMaxOn_unique h hσ hi hy.2 hmax hy.1 hz.1⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: the first-order condition `σ S'(z) = i` at an
interior solution `0 < z < z̄`. -/
theorem foc_of_isMaxOn (hd : DemandSmooth S zbar) {z : ℝ}
    (hz : IsMaxOn (demandObj S σ i) (Set.Ici 0) z) (hz0 : 0 < z) (hz1 : z < zbar) :
    σ * deriv S z = i := by
  have hF : HasDerivAt (demandObj S σ i) (-i * 1 + σ * deriv S z) z :=
    ((hasDerivAt_id z).const_mul (-i)).add
      ((hd.differentiableAt z hz0 hz1).hasDerivAt.const_mul σ)
  have := (hz.isLocalMax (Ici_mem_nhds hz0)).hasDerivAt_eq_zero hF
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: the first-order condition is sufficient: if
`0 < z < z̄`, `S'(z) = s` and `σ s = i > 0`, then `z` solves the money-demand problem. -/
theorem isMaxOn_of_hasDerivAt (h : DemandShape S zbar) (hσ : 0 < σ) (hi : 0 < i) {z s : ℝ}
    (hz0 : 0 < z) (hz1 : z < zbar) (hd : HasDerivAt S s z) (hfoc : σ * s = i) :
    IsMaxOn (demandObj S σ i) (Set.Ici 0) z := by
  have hF : HasDerivAt (demandObj S σ i) 0 z := by
    have := ((hasDerivAt_id z).const_mul (-i)).add (hd.const_mul σ)
    rw [hfoc, mul_one, neg_add_cancel] at this
    exact this
  have hconc := (demandObj_strictConcaveOn (i := i) h hσ).concaveOn
  have hzmem : z ∈ Set.Icc 0 zbar := ⟨hz0.le, hz1.le⟩
  have hin : ∀ y ∈ Set.Icc 0 zbar, demandObj S σ i y ≤ demandObj S σ i z := by
    intro y hy
    rcases lt_trichotomy y z with hlt | heq | hgt
    · have hs := hconc.le_slope_of_hasDerivAt hy hzmem hlt hF
      rw [slope_def_field] at hs
      have := (le_div_iff₀ (sub_pos.mpr hlt)).mp hs
      linarith
    · rw [heq]
    · have hs := hconc.slope_le_of_hasDerivAt hzmem hy hgt hF
      rw [slope_def_field] at hs
      have := (div_le_iff₀ (sub_pos.mpr hgt)).mp hs
      linarith
  intro y (hy : 0 ≤ y)
  change demandObj S σ i y ≤ demandObj S σ i z
  rcases le_or_gt y zbar with hyz | hyz
  · exact hin y ⟨hy, hyz⟩
  · exact (demandObj_lt_of_gt h hi hyz).le.trans (hin zbar ⟨h.zbar_pos.le, le_rfl⟩)

/-- Nosal and Rocheteau (2011), Ch 8, (8.20)–(8.21), and Ch 4, Fig. 4.3, p. 68 (monotone
comparative statics, for any `S`): if `z` solves the money-demand problem at rate `i` and `z'`
at rate `i' > i`, then `z' ≤ z`. -/
theorem le_of_isMaxOn_of_lt {i' z z' : ℝ} (hii : i < i')
    (hz : IsMaxOn (demandObj S σ i) (Set.Ici 0) z) (hz' : IsMaxOn (demandObj S σ i') (Set.Ici 0) z')
    (hz0 : 0 ≤ z) (hz0' : 0 ≤ z') : z' ≤ z := by
  have h1 : demandObj S σ i z' ≤ demandObj S σ i z := hz (Set.mem_Ici.mpr hz0')
  have h2 : demandObj S σ i' z ≤ demandObj S σ i' z' := hz' (Set.mem_Ici.mpr hz0)
  unfold demandObj at h1 h2
  nlinarith

open Classical in
/-- Nosal and Rocheteau (2011), Ch 4, p. 68, and Ch 6 (6.7): the money-demand function `z(i)`,
the solution of `max_{z ≥ 0} {−i z + σ S(z)}` (junk value `0` when there is none). -/
noncomputable def zD (S : ℝ → ℝ) (σ i : ℝ) : ℝ :=
  if h : ∃ z, 0 ≤ z ∧ IsMaxOn (demandObj S σ i) (Set.Ici 0) z then h.choose else 0

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 3, p. 67: for `i > 0`, `z(i)` solves the
money-demand problem. -/
theorem zD_spec (h : DemandShape S zbar) (hi : 0 < i) :
    0 ≤ zD S σ i ∧ IsMaxOn (demandObj S σ i) (Set.Ici 0) (zD S σ i) := by
  have hex : ∃ z, 0 ≤ z ∧ IsMaxOn (demandObj S σ i) (Set.Ici 0) z := by
    obtain ⟨z, hz, hmax⟩ := exists_isMaxOn (σ := σ) h hi
    exact ⟨z, hz.1, hmax⟩
  simp only [zD, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: for `i > 0` and `σ > 0`, `0 < z(i) < z̄`. -/
theorem zD_mem (h : DemandShape S zbar) (hd : DemandSmooth S zbar) (hσ : 0 < σ) (hi : 0 < i) :
    zD S σ i ∈ Set.Ioo 0 zbar :=
  ⟨pos_of_isMaxOn h hσ (zD_spec h hi).2 (zD_spec h hi).1,
    lt_zbar_of_isMaxOn h hd hσ hi (zD_spec h hi).2⟩

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: `z(i)` satisfies the first-order condition
`σ S'(z(i)) = i`. -/
theorem zD_foc (h : DemandShape S zbar) (hd : DemandSmooth S zbar) (hσ : 0 < σ) (hi : 0 < i) :
    σ * deriv S (zD S σ i) = i :=
  foc_of_isMaxOn hd (zD_spec h hi).2 (zD_mem h hd hσ hi).1 (zD_mem h hd hσ hi).2

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: any `z ∈ (0, z̄)` with `σ S'(z) = i > 0` is
`z(i)`. -/
theorem zD_eq_of_hasDerivAt (h : DemandShape S zbar) (hσ : 0 < σ) (hi : 0 < i) {z s : ℝ}
    (hz0 : 0 < z) (hz1 : z < zbar) (hd : HasDerivAt S s z) (hfoc : σ * s = i) : zD S σ i = z :=
  isMaxOn_unique h hσ hi (zD_spec h hi).2 (isMaxOn_of_hasDerivAt h hσ hi hz0 hz1 hd hfoc)
    (zD_spec h hi).1 hz0.le

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.3, p. 68: the money-demand function is strictly
decreasing in the nominal rate `i > 0`. -/
theorem zD_strictAntiOn (h : DemandShape S zbar) (hd : DemandSmooth S zbar) (hσ : 0 < σ) :
    StrictAntiOn (zD S σ) (Set.Ioi 0) := by
  intro i (hi : 0 < i) i' (hi' : 0 < i') hii
  have hle := le_of_isMaxOn_of_lt hii (zD_spec (σ := σ) h hi).2 (zD_spec (σ := σ) h hi').2
    (zD_spec (σ := σ) h hi).1 (zD_spec (σ := σ) h hi').1
  refine lt_of_le_of_ne hle (fun heq => ?_)
  have h1 := zD_foc h hd hσ hi
  have h2 := zD_foc h hd hσ hi'
  rw [heq] at h2
  linarith

/-- Nosal and Rocheteau (2011), Ch 6, Section 6.8 (and Ch 4, (4.14)): the inverse money-demand
function `i(z) = σ S'(z)`. -/
noncomputable def iD (S : ℝ → ℝ) (σ z : ℝ) : ℝ := σ * deriv S z

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: `i(z(i)) = i`. -/
theorem iD_zD (h : DemandShape S zbar) (hd : DemandSmooth S zbar) (hσ : 0 < σ) (hi : 0 < i) :
    iD S σ (zD S σ i) = i :=
  zD_foc h hd hσ hi

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: `z(i(z)) = z` for `0 < z < z̄` with
`i(z) > 0`. -/
theorem zD_iD (h : DemandShape S zbar) (hd : DemandSmooth S zbar) (hσ : 0 < σ) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < zbar) (hpos : 0 < iD S σ z) : zD S σ (iD S σ z) = z :=
  zD_eq_of_hasDerivAt h hσ hpos hz0 hz1 (hd.differentiableAt z hz0 hz1).hasDerivAt rfl

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: if `S` is strictly increasing on `[0, z̄]`,
then `i(z) > 0` for every `0 < z < z̄`. -/
theorem iD_pos (h : DemandShape S zbar) (hd : DemandSmooth S zbar)
    (hm : StrictMonoOn S (Set.Icc 0 zbar)) (hσ : 0 < σ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < zbar) :
    0 < iD S σ z :=
  mul_pos hσ (h.deriv_pos hm hz0 hz1 (hd.differentiableAt z hz0 hz1).hasDerivAt)

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, and Ch 6 (6.8): if `S` is strictly increasing on
`[0, z̄]`, then `z(i) → z̄` as `i → 0⁺`. -/
theorem tendsto_zD (h : DemandShape S zbar) (hd : DemandSmooth S zbar)
    (hm : StrictMonoOn S (Set.Icc 0 zbar)) (hσ : 0 < σ) :
    Tendsto (zD S σ) (𝓝[>] 0) (𝓝 zbar) := by
  have hzb := h.zbar_pos
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · set z' := (max a 0 + zbar) / 2 with hz'
    have hm0 : max a 0 < zbar := max_lt ha hzb
    have hz'0 : 0 < z' := by have := le_max_right a 0; rw [hz']; linarith
    have hz'1 : z' < zbar := by rw [hz']; linarith
    have ha' : a < z' := by have := le_max_left a 0; rw [hz']; linarith
    have hip := iD_pos h hd hm hσ hz'0 hz'1
    filter_upwards [Ioo_mem_nhdsGT hip] with j hj
    have := (zD_strictAntiOn h hd hσ).antitoneOn (Set.mem_Ioi.mpr hj.1)
      (Set.mem_Ioi.mpr hip) hj.2.le
    rw [zD_iD h hd hσ hz'0 hz'1 hip] at this
    linarith
  · filter_upwards [self_mem_nhdsWithin] with j (hj : 0 < j)
    exact (zD_mem h hd hσ hj).2.trans ha

/-- Nosal and Rocheteau (2011), Ch 4, p. 70: `S'` is strictly decreasing on `(0, z̄)`. -/
theorem deriv_strictAntiOn (h : DemandShape S zbar) (hd : DemandSmooth S zbar) :
    StrictAntiOn (deriv S) (Set.Ioo 0 zbar) :=
  (h.strictConcaveOn.subset Set.Ioo_subset_Icc_self (convex_Ioo 0 zbar)).strictAntiOn_deriv
    (fun x hx => hd.differentiableAt x hx.1 hx.2)

/-- Nosal and Rocheteau (2011), Ch 4, p. 70 (`∂q^ss/∂σ > 0`): for `i > 0`, real balances `z(i)`
are strictly increasing in the matching probability `σ`. -/
theorem zD_strictMonoOn_sigma (h : DemandShape S zbar) (hd : DemandSmooth S zbar) (hi : 0 < i) :
    StrictMonoOn (fun σ => zD S σ i) (Set.Ioi 0) := by
  intro σ (hσ : 0 < σ) σ' (hσ' : 0 < σ') hss
  have h1 := zD_foc h hd hσ hi
  have h2 := zD_foc h hd hσ' hi
  have m1 := zD_mem h hd hσ hi
  have m2 := zD_mem h hd hσ' hi
  simp only
  by_contra hle
  have hle' : zD S σ' i ≤ zD S σ i := not_lt.mp hle
  have hder : deriv S (zD S σ i) ≤ deriv S (zD S σ' i) :=
    (deriv_strictAntiOn h hd).antitoneOn m2 m1 hle'
  have hpos : 0 < deriv S (zD S σ' i) := by
    by_contra hneg
    have : σ' * deriv S (zD S σ' i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hσ'.le (not_lt.mp hneg)
    linarith
  have : σ * deriv S (zD S σ i) < σ' * deriv S (zD S σ' i) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hder hσ.le) (mul_lt_mul_of_pos_right hss hpos)
  linarith

/-! ### Take-it-or-leave-it: the first-order condition (4.14) -/

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: the ratio `u'(q)/c'(q)`. -/
noncomputable def ratio (P : DMPrefs) (q : ℝ) : ℝ := deriv P.u q / deriv P.c q

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: the take-it-or-leave-it quantity
`q(i) = c⁻¹(z(i))` demanded at nominal rate `i`. -/
noncomputable def qD (P : DMPrefs) (σ i : ℝ) : ℝ := P.cinv (zD (tS P) σ i)

/-- Nosal and Rocheteau (2011), Ch 6, Section 6.8 (Ch 4 (4.14) inverted): the nominal rate at
which `q` is demanded, `i(q) = σ (u'(q)/c'(q) − 1)`. -/
noncomputable def iq (P : DMPrefs) (σ q : ℝ) : ℝ := σ * (ratio P q - 1)

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), Ch 4, p. 70: under `DMPrefs.Smooth`, `u'/c'` is strictly
decreasing on `(0, ∞)`. -/
theorem ratio_strictAntiOn (hS : P.Smooth) : StrictAntiOn (ratio P) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have hu : deriv P.u y < deriv P.u x :=
    (P.u_strictConcaveOn.subset (Set.Ioi_subset_Ici_self) (convex_Ioi 0)).strictAntiOn_deriv
      (fun q hq => hS.u_differentiableAt q hq) hx hy hxy
  have hc : deriv P.c x ≤ deriv P.c y := hS.deriv_c_mono hx hxy.le
  have hcx := hS.deriv_c_pos hx
  unfold ratio
  calc deriv P.u y / deriv P.c y ≤ deriv P.u y / deriv P.c x :=
        div_le_div_of_nonneg_left (hS.deriv_u_pos hy).le hcx hc
    _ < deriv P.u x / deriv P.c x := div_lt_div_of_pos_right hu hcx

/-- Nosal and Rocheteau (2011), Ch 4, p. 68 ((4.16), the bracket vanishes): under
`DMPrefs.Smooth`, `u'(q)/c'(q) ≤ 1` for `q ≥ q*`. -/
theorem ratio_le_one (hS : P.Smooth) {q : ℝ} (hq : P.qstar ≤ q) : ratio P q ≤ 1 := by
  have hq0 := P.qstar_pos.trans_le hq
  have hu : deriv P.u q ≤ deriv P.u P.qstar :=
    (P.u_strictConcaveOn.concaveOn.subset (Set.Ioi_subset_Ici_self) (convex_Ioi 0)).antitoneOn_deriv
      (fun q hq => hS.u_differentiableAt q hq) P.qstar_pos hq0 hq
  have hc := hS.deriv_c_mono P.qstar_pos hq
  rw [ratio, div_le_one (hS.deriv_c_pos hq0)]
  rw [hS.deriv_u_qstar] at hu
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 70, Fig. 4.4: under `DMPrefs.Smooth`,
`u'(q)/c'(q) > 1` for `0 < q < q*`. -/
theorem one_lt_ratio (hS : P.Smooth) {q : ℝ} (hq0 : 0 < q) (hq : q < P.qstar) : 1 < ratio P q := by
  have hz0 := P.c_pos hq0
  have hz1 : P.c q < P.c P.qstar :=
    P.c_strictMonoOn (Set.mem_Ici.mpr hq0.le) (Set.mem_Ici.mpr P.qstar_pos.le) hq
  have hd := hasDerivAt_tS hS hz0 hz1
  rw [P.cinv_c hq0.le] at hd
  have := tS_demandShape.deriv_pos tS_strictMonoOn hz0 hz1 hd
  unfold ratio
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: for take-it-or-leave-it offers,
`σ S'(z) = σ (u'(c⁻¹(z))/c'(c⁻¹(z)) − 1)` for `0 < z < c(q*)`. -/
theorem iD_tS (hS : P.Smooth) {z : ℝ} (hz0 : 0 < z) (hz1 : z < P.c P.qstar) :
    iD (tS P) σ z = iq P σ (P.cinv z) := by
  rw [iD, iq, ratio, (hasDerivAt_tS hS hz0 hz1).deriv]

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: for `i, σ > 0`, `0 < q(i) < q*` and
`c(q(i)) = z(i)`. -/
theorem qD_mem (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) :
    qD P σ i ∈ Set.Ioo 0 P.qstar ∧ P.c (qD P σ i) = zD (tS P) σ i := by
  have hm := zD_mem (σ := σ) tS_demandShape (tS_demandSmooth hS) hσ hi
  refine ⟨⟨P.cinv_pos hm.1, ?_⟩, P.c_cinv hm.1.le⟩
  exact (P.cinv_lt_iff hm.1.le P.qstar_pos.le).mpr hm.2

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: the first-order condition of the buyer under
take-it-or-leave-it offers, `u'(q)/c'(q) = 1 + i/σ` at `q = q(i)`. -/
theorem ratio_qD (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) : ratio P (qD P σ i) = 1 + i / σ := by
  have hm := zD_mem (σ := σ) tS_demandShape (tS_demandSmooth hS) hσ hi
  have hf := zD_foc (σ := σ) tS_demandShape (tS_demandSmooth hS) hσ hi
  have := iD_tS (σ := σ) hS hm.1 hm.2
  rw [iD, hf, iq] at this
  unfold qD
  field_simp
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.14), p. 67: `q(i)` is the unique positive solution of
`u'(q)/c'(q) = 1 + i/σ`. -/
theorem eq_qD_iff (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) {q : ℝ} (hq0 : 0 < q) :
    ratio P q = 1 + i / σ ↔ q = qD P σ i := by
  constructor
  · intro hr
    have hq : q < P.qstar := by
      by_contra hle
      have := ratio_le_one hS (not_lt.mp hle)
      have : 0 < i / σ := div_pos hi hσ
      linarith
    have hz0 := P.c_pos hq0
    have hz1 : P.c q < P.c P.qstar :=
      P.c_strictMonoOn (Set.mem_Ici.mpr hq0.le) (Set.mem_Ici.mpr P.qstar_pos.le) hq
    have hd := hasDerivAt_tS hS hz0 hz1
    rw [P.cinv_c hq0.le] at hd
    have hfoc : σ * (deriv P.u q / deriv P.c q - 1) = i := by
      rw [show deriv P.u q / deriv P.c q = ratio P q from rfl, hr]
      field_simp
      ring
    have := zD_eq_of_hasDerivAt tS_demandShape hσ hi hz0 hz1 hd hfoc
    unfold qD
    rw [this, P.cinv_c hq0.le]
  · rintro rfl
    exact ratio_qD hS hσ hi

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.4, p. 70, and Ch 6 (6.8): `q(i)` is strictly
decreasing in `i > 0`. -/
theorem qD_strictAntiOn (hS : P.Smooth) (hσ : 0 < σ) : StrictAntiOn (qD P σ) (Set.Ioi 0) := by
  intro i (hi : 0 < i) j (hj : 0 < j) hij
  have hmi := zD_mem (σ := σ) tS_demandShape (tS_demandSmooth hS) hσ hi
  have hmj := zD_mem (σ := σ) tS_demandShape (tS_demandSmooth hS) hσ hj
  exact P.cinv_strictMonoOn (Set.mem_Ici.mpr hmj.1.le) (Set.mem_Ici.mpr hmi.1.le)
    (zD_strictAntiOn tS_demandShape (tS_demandSmooth hS) hσ hi hj hij)

/-- Nosal and Rocheteau (2011), Ch 4, p. 70 (`∂q/∂σ > 0`): for `i > 0`, `q(i)` is strictly
increasing in `σ`. -/
theorem qD_strictMonoOn_sigma (hS : P.Smooth) (hi : 0 < i) :
    StrictMonoOn (fun σ => qD P σ i) (Set.Ioi 0) := by
  intro σ (hσ : 0 < σ) σ' (hσ' : 0 < σ') hss
  have hm := zD_mem (σ := σ) tS_demandShape (tS_demandSmooth hS) hσ hi
  have hm' := zD_mem (σ := σ') tS_demandShape (tS_demandSmooth hS) hσ' hi
  exact P.cinv_strictMonoOn (Set.mem_Ici.mpr hm.1.le) (Set.mem_Ici.mpr hm'.1.le)
    (zD_strictMonoOn_sigma tS_demandShape (tS_demandSmooth hS) hi hσ hσ' hss)

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, and Ch 6 (6.8): `q(i) → q*` as `i → 0⁺`. -/
theorem tendsto_qD (hS : P.Smooth) (hσ : 0 < σ) : Tendsto (qD P σ) (𝓝[>] 0) (𝓝 P.qstar) := by
  have h := tendsto_zD (σ := σ) tS_demandShape (tS_demandSmooth hS) tS_strictMonoOn hσ
  have hc := (P.cinv_continuousAt (zbar_pos P)).tendsto
  rw [P.cinv_c P.qstar_pos.le] at hc
  exact hc.comp h

/-- Nosal and Rocheteau (2011), Ch 6, Section 6.8 (Ch 4 (4.14) inverted): `i(q(i)) = i`. -/
theorem iq_qD (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) : iq P σ (qD P σ i) = i := by
  rw [iq, ratio_qD hS hσ hi]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 6, Section 6.8 (Ch 4 (4.14) inverted): for `0 < q < q*`,
`i(q) > 0` and `q(i(q)) = q`. -/
theorem qD_iq (hS : P.Smooth) (hσ : 0 < σ) {q : ℝ} (hq0 : 0 < q) (hq : q < P.qstar) :
    0 < iq P σ q ∧ qD P σ (iq P σ q) = q := by
  have hpos : 0 < iq P σ q := mul_pos hσ (by linarith [one_lt_ratio hS hq0 hq])
  refine ⟨hpos, ((eq_qD_iff hS hσ hpos hq0).mp ?_).symm⟩
  rw [iq]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 1, p. 66, take-it-or-leave-it: no solution
when `i < 0`. -/
theorem tioli_not_exists_of_neg (hσ : 0 ≤ σ) (hi : i < 0) :
    ¬ ∃ z, IsMaxOn (demandObj (tS P) σ i) (Set.Ici 0) z :=
  not_exists_isMaxOn_of_neg (fun _ hz => (tioli P).Sb_nonneg hz) hσ hi

/-- Nosal and Rocheteau (2011), Ch 4, (4.13), case 2, p. 67, take-it-or-leave-it: when `i = 0`
the solutions are exactly `z ≥ c(q*)`. -/
theorem tioli_isMaxOn_zero_iff (hσ : 0 < σ) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj (tS P) σ 0) (Set.Ici 0) z ↔ P.c P.qstar ≤ z :=
  isMaxOn_zero_iff tS_demandShape tS_strictMonoOn hσ hz

/-- Nosal and Rocheteau (2011), Ch 4, (4.13)–(4.14), case 3, p. 67, take-it-or-leave-it: when
`i > 0` the solutions are exactly `z = c(q(i))`. -/
theorem tioli_isMaxOn_iff (hS : P.Smooth) (hσ : 0 < σ) (hi : 0 < i) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj (tS P) σ i) (Set.Ici 0) z ↔ z = P.c (qD P σ i) := by
  rw [(qD_mem hS hσ hi).2]
  constructor
  · intro hmax
    exact isMaxOn_unique tS_demandShape hσ hi hmax (zD_spec tS_demandShape hi).2 hz
      (zD_spec tS_demandShape hi).1
  · rintro rfl
    exact (zD_spec tS_demandShape hi).2

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, example `u = 2√q`, `c = q` (with `q* = 1`): the
money-demand quantity is `q(i) = (σ/(σ + i))²`. -/
theorem sqrtLinear_qD (hσ : 0 < σ) (hi : 0 < i) :
    qD Examples.sqrtLinear σ i = (σ / (σ + i)) ^ 2 := by
  have hq0 : 0 < (σ / (σ + i)) ^ 2 := by positivity
  refine ((eq_qD_iff Examples.sqrtLinear_smooth hσ hi hq0).mp ?_).symm
  have hs : Real.sqrt ((σ / (σ + i)) ^ 2) = σ / (σ + i) :=
    Real.sqrt_sq (div_pos hσ (by linarith)).le
  have hu : HasDerivAt Examples.sqrtLinear.u (2 * (1 / (2 * Real.sqrt ((σ / (σ + i)) ^ 2))))
      ((σ / (σ + i)) ^ 2) :=
    HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt hq0.ne')
  have hc : HasDerivAt Examples.sqrtLinear.c 1 ((σ / (σ + i)) ^ 2) := hasDerivAt_id _
  rw [ratio, hu.deriv, hc.deriv, hs]
  field_simp

end NosalRocheteau.MoneyInEquilibrium.MoneyDemand
