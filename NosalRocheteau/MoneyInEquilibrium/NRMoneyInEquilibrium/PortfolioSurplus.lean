/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# The surplus function and the aggregate-liquidity problem of the portfolio lemma

Nosal and Rocheteau (2011), the shared money core used in Chapter 4 (money demand (4.13)–(4.14)),
Chapter 6 (interest on currency, (6.9)–(6.18), pp. 133–135), Chapter 10 (problems (10.4),
(10.8), (10.14), (10.20), (10.33), (10.38), pp. 255–273) and Chapter 11 (problems (11.5),
(11.12), (11.30)–(11.32), pp. 288–302).

Every portfolio problem of those chapters has the form `max_{x ≥ 0} −Σ c_k x_k + σ S(Σ g_k x_k)`
with a DM surplus `S` of the liquid wealth `Ω = Σ g_k x_k`. This module is the one-dimensional
part: the shape `SurplusShape` of `S` (strictly concave and nondecreasing on `[0, Ω*]`, constant
on `[Ω*, ∞)`, as the take-it-or-leave-it surplus `S(Ω) = u(c⁻¹(min Ω c(q*))) − min Ω c(q*)` of
p. 255 or the proportional surplus of (11.37)–(11.40)), and the reduced problem
`max_{Ω ≥ 0} −ρΩ + σ S(Ω)` (`reduced`) in which `ρ` is the lowest cost of liquidity.

Main results: concavity, monotonicity and continuity of a `SurplusShape` on `[0, ∞)`; the
super-gradient (KKT) form `ρ ∈ σ ∂S(Ω)` of optimality, and its one-sided-derivative and
differentiable forms (`σ S'(Ω) = ρ`, the book's "FOC holds at equality"), with no
differentiability needed for the statements of existence and uniqueness; existence for `ρ ≥ 0`
and nonexistence for `ρ < 0`; uniqueness for `ρ > 0`; the optimal aggregate lies in `[0, Ω*]`
and, when `S` has zero left derivative at `Ω*` (TIOLI, `u'(q*) = c'(q*)`), strictly below `Ω*`
unless `ρ = 0`; with `ρ = 0` the optimal set is exactly `[Ω*, ∞)` (the Friedman rule); the optimal
aggregate is antitone in `ρ` and monotone in `σ`.
-/

namespace NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus

open Filter Topology

variable (S : ℝ → ℝ) (Ωs : ℝ)

/-- Nosal and Rocheteau (2011), p. 255 (take-it-or-leave-it surplus `u[q(Ω)] − c[q(Ω)]` with
`q(Ω) = min(q*, c⁻¹(Ω))`) and pp. 306–307 ((11.37)–(11.40), proportional bargaining): the shape
of the buyer's DM surplus as a function of liquid wealth `Ω`. It is strictly concave and
nondecreasing on `[0, Ω*]`, continuous there, and constant from the satiation point `Ω* > 0`
on (`Ω* = c(q*)` under take-it-or-leave-it). -/
structure SurplusShape : Prop where
  sat_pos : 0 < Ωs
  strictConcaveOn : StrictConcaveOn ℝ (Set.Icc 0 Ωs) S
  monotoneOn : MonotoneOn S (Set.Icc 0 Ωs)
  continuousOn : ContinuousOn S (Set.Icc 0 Ωs)
  const : ∀ Ω, Ωs ≤ Ω → S Ω = S Ωs

variable {S Ωs}

namespace SurplusShape

/-- Nosal and Rocheteau (2011), p. 255: on `[0, ∞)` the surplus depends on `Ω` only through the
liquid wealth actually spent, `min Ω Ω*` (`q(Ω) = min(q*, c⁻¹(Ω))`). -/
theorem eq_min (h : SurplusShape S Ωs) {Ω : ℝ} : S Ω = S (min Ω Ωs) := by
  rcases le_total Ω Ωs with hle | hle
  · rw [min_eq_left hle]
  · rw [min_eq_right hle, h.const Ω hle]

/-- Nosal and Rocheteau (2011), p. 255: `min Ω Ω*` lies in `[0, Ω*]` for `Ω ≥ 0`. -/
theorem min_mem_Icc (h : SurplusShape S Ωs) {Ω : ℝ} (hΩ : 0 ≤ Ω) : min Ω Ωs ∈ Set.Icc 0 Ωs :=
  ⟨le_min hΩ h.sat_pos.le, min_le_right _ _⟩

/-- Nosal and Rocheteau (2011), p. 255: the surplus is nondecreasing on `[0, ∞)` (more liquid
wealth never hurts the buyer under TIOLI). -/
theorem monotoneOn_Ici (h : SurplusShape S Ωs) : MonotoneOn S (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rw [h.eq_min (Ω := x), h.eq_min (Ω := y)]
  exact h.monotoneOn (h.min_mem_Icc hx) (h.min_mem_Icc hy) (min_le_min_right _ hxy)

/-- Nosal and Rocheteau (2011), p. 255: the satiated surplus `S(Ω*)` is the largest value of the
surplus on `[0, ∞)`. -/
theorem le_sat (h : SurplusShape S Ωs) {Ω : ℝ} (hΩ : 0 ≤ Ω) : S Ω ≤ S Ωs := by
  rw [h.eq_min (Ω := Ω)]
  exact h.monotoneOn (h.min_mem_Icc hΩ) ⟨h.sat_pos.le, le_rfl⟩ (min_le_right _ _)

/-- Nosal and Rocheteau (2011), p. 255 and p. 307: the surplus is strictly increasing below the
satiation point (strict concavity plus monotonicity). -/
theorem strictMonoOn (h : SurplusShape S Ωs) : StrictMonoOn S (Set.Icc 0 Ωs) := by
  intro x hx y hy hxy
  rcases (h.monotoneOn hx hy hxy.le).lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ Set.Icc 0 Ωs := by
    simp only [smul_eq_mul]
    constructor <;> nlinarith [hx.1, hy.2]
  have hc := h.strictConcaveOn.2 hx hy hxy.ne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmy : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ≤ y := by
    simp only [smul_eq_mul]; linarith
  have := h.monotoneOn hm hy hmy
  simp only [smul_eq_mul] at hc this
  rw [heq] at hc
  linarith

/-- Nosal and Rocheteau (2011), p. 255 and pp. 306–307: the surplus is concave on `[0, ∞)`
(concave nondecreasing on `[0, Ω*]` composed with the concave `min · Ω*`). -/
theorem concaveOn_Ici (h : SurplusShape S Ωs) : ConcaveOn ℝ (Set.Ici 0) S := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hxy : 0 ≤ a * x + b * y := by positivity
  have hmx := h.min_mem_Icc hx
  have hmy := h.min_mem_Icc hy
  have hcomb : a * min x Ωs + b * min y Ωs ∈ Set.Icc 0 Ωs := by
    constructor
    · have := hmx.1; have := hmy.1; positivity
    · have h1 := mul_le_mul_of_nonneg_left hmx.2 ha
      have h2 := mul_le_mul_of_nonneg_left hmy.2 hb
      have h3 : a * Ωs + b * Ωs = Ωs := by rw [← add_mul, hab, one_mul]
      linarith
  have hle : a * min x Ωs + b * min y Ωs ≤ min (a * x + b * y) Ωs := by
    refine le_min ?_ hcomb.2
    have h1 := mul_le_mul_of_nonneg_left (min_le_left x Ωs) ha
    have h2 := mul_le_mul_of_nonneg_left (min_le_left y Ωs) hb
    linarith
  have hconc := h.strictConcaveOn.concaveOn.2 hmx hmy ha hb hab
  simp only [smul_eq_mul] at hconc
  have hmono := h.monotoneOn hcomb (h.min_mem_Icc hxy) hle
  rw [h.eq_min (Ω := x), h.eq_min (Ω := y), h.eq_min (Ω := a * x + b * y)]
  linarith

/-- Nosal and Rocheteau (2011), p. 255: the surplus is continuous on `[0, ∞)`. -/
theorem continuousOn_Ici (h : SurplusShape S Ωs) : ContinuousOn S (Set.Ici 0) := by
  have hc : ContinuousOn (fun Ω => S (min Ω Ωs)) (Set.Ici 0) :=
    h.continuousOn.comp (continuous_id.min continuous_const).continuousOn
      (fun _ hΩ => h.min_mem_Icc hΩ)
  exact hc.congr fun Ω _ => h.eq_min

/-- Nosal and Rocheteau (2011), p. 255 and (11.37)–(11.40), pp. 306–307: the take-it-or-leave-it
and proportional constructions. If `h` is strictly concave, nondecreasing and continuous on
`[0, Ω*]`, then `Ω ↦ h(min Ω Ω*)` has the `SurplusShape`. -/
theorem of_comp_min {h : ℝ → ℝ} (hpos : 0 < Ωs) (hc : StrictConcaveOn ℝ (Set.Icc 0 Ωs) h)
    (hm : MonotoneOn h (Set.Icc 0 Ωs)) (hcont : ContinuousOn h (Set.Icc 0 Ωs)) :
    SurplusShape (fun Ω => h (min Ω Ωs)) Ωs where
  sat_pos := hpos
  strictConcaveOn := hc.congr fun Ω hΩ => by simp only [min_eq_left hΩ.2]
  monotoneOn := hm.congr fun Ω hΩ => by simp only [min_eq_left hΩ.2]
  continuousOn := hcont.congr fun Ω hΩ => by simp only [min_eq_left hΩ.2]
  const Ω hΩ := by simp only [min_eq_right hΩ, min_self]

end SurplusShape

/-- Nosal and Rocheteau (2011), (4.13) p. 69, (10.4) p. 255, (10.20) p. 264, (11.31) p. 302:
the reduced objective `−ρΩ + σ S(Ω)` of the buyer who acquires liquid wealth `Ω` at the lowest
available cost `ρ` per unit of liquidity. -/
def reduced (ρ σ : ℝ) (S : ℝ → ℝ) (Ω : ℝ) : ℝ := -(ρ * Ω) + σ * S Ω

/-- Nosal and Rocheteau (2011), (10.5)–(10.6) p. 255 in super-gradient form (no
differentiability): `Ω` maximises `−ρΩ + σS(Ω)` on `[0, ∞)` iff `ρ ∈ σ ∂S(Ω)`, i.e. the line of
slope `ρ` through `(Ω, σS(Ω))` lies above `σS` on `[0, ∞)`. -/
theorem isMaxOn_reduced_iff_supergradient {ρ σ Ω : ℝ} :
    IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω ↔
      ∀ Ω' : ℝ, 0 ≤ Ω' → σ * S Ω' ≤ σ * S Ω + ρ * (Ω' - Ω) := by
  rw [isMaxOn_iff]
  constructor
  · intro h Ω' hΩ'
    have := h Ω' hΩ'
    simp only [reduced] at this
    linarith
  · intro h Ω' hΩ'
    have := h Ω' hΩ'
    simp only [reduced]
    linarith

/-- Nosal and Rocheteau (2011), (10.5)–(10.6) p. 255, necessity at the right: if `Ω ≥ 0`
maximises `−ρΩ + σS(Ω)` on `[0, ∞)` and `S` has right derivative `dR` at `Ω`, then
`σ dR ≤ ρ` (the "`≤ 0`" half of the Kuhn–Tucker condition). -/
theorem mul_rightDeriv_le_of_isMaxOn {ρ σ Ω dR : ℝ} (hΩ : 0 ≤ Ω)
    (hmax : IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω) (hR : HasDerivWithinAt S dR (Set.Ioi Ω) Ω) :
    σ * dR ≤ ρ := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hR).const_mul σ
  have hset : Set.Ioi Ω \ {Ω} = Set.Ioi Ω := by
    ext y; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, h.ne'⟩
  rw [hset] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : Ω < y)
  have hm := (isMaxOn_iff.mp hmax) y (Set.mem_Ici.mpr (hΩ.trans hy.le))
  simp only [reduced] at hm
  rw [slope_def_field]
  have hpos : 0 < y - Ω := sub_pos.mpr hy
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  linarith

/-- Nosal and Rocheteau (2011), (10.5)–(10.6) p. 255, necessity at the left: if `Ω > 0`
maximises `−ρΩ + σS(Ω)` on `[0, ∞)` and `S` has left derivative `dL` at `Ω`, then
`ρ ≤ σ dL` (the "`= 0` if held" half of the Kuhn–Tucker condition). -/
theorem le_mul_leftDeriv_of_isMaxOn {ρ σ Ω dL : ℝ} (hΩ : 0 < Ω)
    (hmax : IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω) (hL : HasDerivWithinAt S dL (Set.Iio Ω) Ω) :
    ρ ≤ σ * dL := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hL).const_mul σ
  have hset : Set.Iio Ω \ {Ω} = Set.Iio Ω := by
    ext y; simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, h.ne⟩
  rw [hset] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT hΩ] with y (hy : y < Ω) hy0
  have hm := (isMaxOn_iff.mp hmax) y (Set.mem_Ici.mpr hy0.1.le)
  simp only [reduced] at hm
  rw [slope_def_field]
  have hneg : y - Ω < 0 := sub_neg.mpr hy
  rw [← mul_div_assoc, le_div_iff_of_neg hneg]
  linarith

/-- Nosal and Rocheteau (2011), (10.5)–(10.6) p. 255, sufficiency at an interior point: for a
concave `S` and `σ ≥ 0`, one-sided derivatives with `σ dR ≤ ρ ≤ σ dL` at `Ω > 0` make `Ω`
optimal (`ρ ∈ σ[dR, dL] = σ ∂S(Ω)`). -/
theorem isMaxOn_reduced_of_oneSided {ρ σ Ω dR dL : ℝ} (hS : ConcaveOn ℝ (Set.Ici 0) S)
    (hσ : 0 ≤ σ) (hΩ : 0 ≤ Ω) (hR : HasDerivWithinAt S dR (Set.Ioi Ω) Ω)
    (hL : 0 < Ω → HasDerivWithinAt S dL (Set.Iio Ω) Ω) (hdR : σ * dR ≤ ρ)
    (hdL : 0 < Ω → ρ ≤ σ * dL) : IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω := by
  rw [isMaxOn_reduced_iff_supergradient]
  intro y hy
  rcases lt_trichotomy y Ω with hlt | heq | hgt
  · have hΩp : 0 < Ω := lt_of_le_of_lt hy hlt
    have hsl := hS.le_slope_of_hasDerivWithinAt_Iio (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hΩ)
      hlt (hL hΩp)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hsl
    have h1 := mul_le_mul_of_nonneg_left hsl hσ
    have h2 := mul_le_mul_of_nonneg_right (hdL hΩp) (sub_pos.mpr hlt).le
    nlinarith
  · rw [heq]; simp
  · have hsl := hS.slope_le_of_hasDerivWithinAt_Ioi (Set.mem_Ici.mpr hΩ) (Set.mem_Ici.mpr hy)
      hgt hR
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hsl
    have h1 := mul_le_mul_of_nonneg_left hsl hσ
    have h2 := mul_le_mul_of_nonneg_right hdR (sub_pos.mpr hgt).le
    nlinarith

/-- Nosal and Rocheteau (2011), (10.5)–(10.6) p. 255 (Kuhn–Tucker conditions, "necessary and
sufficient"): for concave `S`, `σ ≥ 0` and `Ω > 0` with one-sided derivatives `dR`, `dL`,
`Ω` is optimal iff `σ dR ≤ ρ ≤ σ dL`. -/
theorem isMaxOn_reduced_iff_oneSided {ρ σ Ω dR dL : ℝ} (hS : ConcaveOn ℝ (Set.Ici 0) S)
    (hσ : 0 ≤ σ) (hΩ : 0 < Ω) (hR : HasDerivWithinAt S dR (Set.Ioi Ω) Ω)
    (hL : HasDerivWithinAt S dL (Set.Iio Ω) Ω) :
    IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω ↔ σ * dR ≤ ρ ∧ ρ ≤ σ * dL :=
  ⟨fun h => ⟨mul_rightDeriv_le_of_isMaxOn hΩ.le h hR, le_mul_leftDeriv_of_isMaxOn hΩ h hL⟩,
    fun h => isMaxOn_reduced_of_oneSided hS hσ hΩ.le hR (fun _ => hL) h.1 (fun _ => h.2)⟩

/-- Nosal and Rocheteau (2011), (10.5) p. 255 at a corner: for concave `S` and `σ ≥ 0`, holding
no liquidity (`Ω = 0`) is optimal iff `σ dR ≤ ρ`, `dR` the right derivative at `0`. -/
theorem isMaxOn_reduced_zero_iff {ρ σ dR : ℝ} (hS : ConcaveOn ℝ (Set.Ici 0) S) (hσ : 0 ≤ σ)
    (hR : HasDerivWithinAt S dR (Set.Ioi 0) 0) :
    IsMaxOn (reduced ρ σ S) (Set.Ici 0) 0 ↔ σ * dR ≤ ρ :=
  ⟨fun h => mul_rightDeriv_le_of_isMaxOn le_rfl h hR,
    fun h => isMaxOn_reduced_of_oneSided (dL := 0) hS hσ le_rfl hR
      (fun h0 => absurd h0 (lt_irrefl 0)) h (fun h0 => absurd h0 (lt_irrefl 0))⟩

/-- Nosal and Rocheteau (2011), (4.14) p. 69, (10.7) p. 256, (10.36) p. 272: where `S` is
differentiable at an interior `Ω > 0` (`S'(Ω) = u'/c' − 1` under TIOLI), for concave `S` and
`σ ≥ 0`, `Ω` is optimal iff `σ S'(Ω) = ρ`. -/
theorem isMaxOn_reduced_iff_deriv {ρ σ Ω D : ℝ} (hS : ConcaveOn ℝ (Set.Ici 0) S) (hσ : 0 ≤ σ)
    (hΩ : 0 < Ω) (hD : HasDerivAt S D Ω) :
    IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω ↔ σ * D = ρ := by
  rw [isMaxOn_reduced_iff_oneSided hS hσ hΩ hD.hasDerivWithinAt hD.hasDerivWithinAt]
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h1 h2
  · intro h; exact ⟨h.le, h.ge⟩

/-- Nosal and Rocheteau (2011), (10.4) p. 255: for a `SurplusShape` and `ρ ≥ 0` the reduced
problem has a solution, in `[0, Ω*]` (any `σ`). -/
theorem exists_isMaxOn_reduced (h : SurplusShape S Ωs) {ρ σ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ Ω ∈ Set.Icc 0 Ωs, IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω := by
  have hcont : ContinuousOn (reduced ρ σ S) (Set.Icc 0 Ωs) :=
    ((continuous_const.mul continuous_id).neg.continuousOn).add
      (continuousOn_const.mul h.continuousOn)
  obtain ⟨Ω, hΩ, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr h.sat_pos.le) hcont
  refine ⟨Ω, hΩ, isMaxOn_iff.mpr fun y (hy : 0 ≤ y) => ?_⟩
  rcases le_total y Ωs with hle | hle
  · exact (isMaxOn_iff.mp hmax) y ⟨hy, hle⟩
  · have h1 := (isMaxOn_iff.mp hmax) Ωs ⟨h.sat_pos.le, le_rfl⟩
    refine le_trans ?_ h1
    simp only [reduced, h.const y hle]
    nlinarith

/-- Nosal and Rocheteau (2011), p. 255 ("the liquidity return is zero once `q = q*`"): with a
positive cost of liquidity `ρ > 0`, no optimal aggregate exceeds the satiation point `Ω*`. -/
theorem le_sat_of_isMaxOn (h : SurplusShape S Ωs) {ρ σ Ω : ℝ} (hρ : 0 < ρ)
    (hmax : IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω) : Ω ≤ Ωs := by
  by_contra hlt
  push Not at hlt
  have h1 := (isMaxOn_iff.mp hmax) Ωs (Set.mem_Ici.mpr h.sat_pos.le)
  simp only [reduced, h.const Ω hlt.le] at h1
  nlinarith

/-- Nosal and Rocheteau (2011), (10.7) p. 256, (10.21) p. 264, (10.36) p. 272: for a
`SurplusShape`, `σ > 0` and `ρ > 0`, the optimal aggregate liquidity is unique (strict concavity
below `Ω*`). -/
theorem isMaxOn_reduced_unique (h : SurplusShape S Ωs) {ρ σ Ω₁ Ω₂ : ℝ} (hρ : 0 < ρ)
    (hσ : 0 < σ) (hΩ₁ : 0 ≤ Ω₁) (hΩ₂ : 0 ≤ Ω₂) (h₁ : IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω₁)
    (h₂ : IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω₂) : Ω₁ = Ω₂ := by
  by_contra hne
  have m₁ : Ω₁ ∈ Set.Icc 0 Ωs := ⟨hΩ₁, le_sat_of_isMaxOn h hρ h₁⟩
  have m₂ : Ω₂ ∈ Set.Icc 0 Ωs := ⟨hΩ₂, le_sat_of_isMaxOn h hρ h₂⟩
  have hc := h.strictConcaveOn.2 m₁ m₂ hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have hmid : 0 ≤ 1 / 2 * Ω₁ + 1 / 2 * Ω₂ := by positivity
  have a1 := (isMaxOn_iff.mp h₁) _ (Set.mem_Ici.mpr hmid)
  have a2 := (isMaxOn_iff.mp h₁) Ω₂ (Set.mem_Ici.mpr hΩ₂)
  have a3 := (isMaxOn_iff.mp h₂) Ω₁ (Set.mem_Ici.mpr hΩ₁)
  simp only [reduced] at a1 a2 a3
  nlinarith [mul_lt_mul_of_pos_left hc hσ]

/-- Nosal and Rocheteau (2011), (10.7) p. 256 and (4.14) p. 69: existence and uniqueness of the
optimal aggregate liquidity for `ρ > 0`, `σ > 0`. -/
theorem existsUnique_isMaxOn_reduced (h : SurplusShape S Ωs) {ρ σ : ℝ} (hρ : 0 < ρ)
    (hσ : 0 < σ) : ∃! Ω, 0 ≤ Ω ∧ IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω := by
  obtain ⟨Ω, hΩ, hmax⟩ := exists_isMaxOn_reduced (σ := σ) h hρ.le
  exact ⟨Ω, ⟨hΩ.1, hmax⟩, fun Ω' hΩ' => isMaxOn_reduced_unique h hρ hσ hΩ'.1 hΩ.1 hΩ'.2 hmax⟩

/-- Nosal and Rocheteau (2011), p. 132 (Friedman rule `i = 0`) and p. 255 (zero liquidity
return at `q*`): with zero cost of liquidity and `σ > 0`, an aggregate `Ω ≥ 0` is optimal iff it
reaches satiation, `Ω ≥ Ω*`. -/
theorem isMaxOn_reduced_zero_cost_iff (h : SurplusShape S Ωs) {σ Ω : ℝ} (hσ : 0 < σ)
    (hΩ : 0 ≤ Ω) : IsMaxOn (reduced 0 σ S) (Set.Ici 0) Ω ↔ Ωs ≤ Ω := by
  constructor
  · intro hmax
    by_contra hlt
    push Not at hlt
    have h1 := (isMaxOn_iff.mp hmax) Ωs (Set.mem_Ici.mpr h.sat_pos.le)
    have h2 := h.strictMonoOn ⟨hΩ, hlt.le⟩ ⟨h.sat_pos.le, le_rfl⟩ hlt
    simp only [reduced, zero_mul, neg_zero, zero_add] at h1
    nlinarith
  · intro hle
    refine isMaxOn_iff.mpr fun y (hy : 0 ≤ y) => ?_
    simp only [reduced, zero_mul, neg_zero, zero_add, h.const Ω hle]
    exact mul_le_mul_of_nonneg_left (h.le_sat hy) hσ.le

/-- Nosal and Rocheteau (2011), p. 256 (`βR > 1`: "the buyer's problem has no solution"):
with a negative cost of liquidity, `σ ≥ 0` and `S` nondecreasing, the reduced problem has no
solution. -/
theorem not_isMaxOn_reduced_of_neg {ρ σ Ω : ℝ} (hS : MonotoneOn S (Set.Ici 0)) (hσ : 0 ≤ σ)
    (hρ : ρ < 0) (hΩ : 0 ≤ Ω) : ¬ IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω := by
  intro hmax
  have h1 := (isMaxOn_iff.mp hmax) (Ω + 1) (Set.mem_Ici.mpr (by linarith))
  have h2 := hS (Set.mem_Ici.mpr hΩ) (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ Ω + 1))
    (by linarith : Ω ≤ Ω + 1)
  simp only [reduced] at h1
  nlinarith [mul_le_mul_of_nonneg_left h2 hσ]

/-- Nosal and Rocheteau (2011), pp. 69–70 (`q` decreasing in `i`), p. 261 (Tobin effect), p. 302
(`ℓ'(i) < 0`): the optimal aggregate liquidity is antitone in the cost `ρ`. Revealed
preference; no assumption on `S`. -/
theorem le_of_isMaxOn_of_lt {ρ₁ ρ₂ σ Ω₁ Ω₂ : ℝ} (hρ : ρ₁ < ρ₂) (hΩ₁ : 0 ≤ Ω₁) (hΩ₂ : 0 ≤ Ω₂)
    (h₁ : IsMaxOn (reduced ρ₁ σ S) (Set.Ici 0) Ω₁) (h₂ : IsMaxOn (reduced ρ₂ σ S) (Set.Ici 0) Ω₂) :
    Ω₂ ≤ Ω₁ := by
  have a1 := (isMaxOn_iff.mp h₁) Ω₂ (Set.mem_Ici.mpr hΩ₂)
  have a2 := (isMaxOn_iff.mp h₂) Ω₁ (Set.mem_Ici.mpr hΩ₁)
  simp only [reduced] at a1 a2
  nlinarith

/-- Nosal and Rocheteau (2011), p. 302 (`ℓ(i)` decreasing in `i`): any selection `ρ ↦ Ω(ρ)` of
optimal aggregates is antitone. -/
theorem antitoneOn_of_isMaxOn {σ : ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ∀ ρ ∈ s, 0 ≤ f ρ ∧ IsMaxOn (reduced ρ σ S) (Set.Ici 0) (f ρ)) : AntitoneOn f s := by
  intro ρ₁ h₁ ρ₂ h₂ hle
  rcases hle.lt_or_eq with hlt | heq
  · exact le_of_isMaxOn_of_lt hlt (hf ρ₁ h₁).1 (hf ρ₂ h₂).1 (hf ρ₁ h₁).2 (hf ρ₂ h₂).2
  · rw [heq]

/-- Nosal and Rocheteau (2011), (11.8) p. 290 (`∂p/∂σ > 0` through more liquidity demand) and
(4.14): for `ρ > 0` and `0 ≤ σ₁ < σ₂` an optimal aggregate at `σ₁` is at most one at `σ₂`
(revealed preference; no assumption on `S`). -/
theorem le_of_isMaxOn_of_sigma_lt {ρ σ₁ σ₂ Ω₁ Ω₂ : ℝ} (hρ : 0 < ρ) (hσ₁ : 0 ≤ σ₁)
    (hσ : σ₁ < σ₂) (hΩ₁ : 0 ≤ Ω₁) (hΩ₂ : 0 ≤ Ω₂) (h₁ : IsMaxOn (reduced ρ σ₁ S) (Set.Ici 0) Ω₁)
    (h₂ : IsMaxOn (reduced ρ σ₂ S) (Set.Ici 0) Ω₂) : Ω₁ ≤ Ω₂ := by
  have a1 := (isMaxOn_iff.mp h₁) Ω₂ (Set.mem_Ici.mpr hΩ₂)
  have a2 := (isMaxOn_iff.mp h₂) Ω₁ (Set.mem_Ici.mpr hΩ₁)
  simp only [reduced] at a1 a2
  have hB : S Ω₁ ≤ S Ω₂ := by
    by_contra hB
    push Not at hB
    nlinarith [mul_lt_mul_of_pos_left (sub_pos.mpr hB) (sub_pos.mpr hσ)]
  by_contra hlt
  push Not at hlt
  nlinarith [mul_lt_mul_of_pos_left (sub_pos.mpr hlt) hρ, mul_nonneg hσ₁ (sub_nonneg.mpr hB)]

/-- Nosal and Rocheteau (2011), p. 255 ("when `q = q*`, the liquidity return for both assets is
zero"), (6.18) p. 135 and (10.7): if `S` has zero left derivative at `Ω*` (TIOLI:
`u'(q*)/c'(q*) − 1 = 0`) and `ρ > 0`, every optimal aggregate is strictly below `Ω*`. -/
theorem lt_sat_of_isMaxOn (h : SurplusShape S Ωs) (hL : HasDerivWithinAt S 0 (Set.Iio Ωs) Ωs)
    {ρ σ Ω : ℝ} (hρ : 0 < ρ) (hmax : IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ω) : Ω < Ωs := by
  rcases (le_sat_of_isMaxOn h hρ hmax).lt_or_eq with hlt | heq
  · exact hlt
  · subst heq
    have := le_mul_leftDeriv_of_isMaxOn h.sat_pos hmax hL
    linarith

/-- Nosal and Rocheteau (2011), (6.18) p. 135 (`q = q*` iff `γ = β(1 + i_m)`) and p. 132
(Friedman rule): if `S` has zero left derivative at `Ω*`, `σ > 0` and `ρ ≥ 0`, the satiation
point `Ω*` is optimal iff the cost of liquidity is zero. -/
theorem isMaxOn_reduced_sat_iff (h : SurplusShape S Ωs)
    (hL : HasDerivWithinAt S 0 (Set.Iio Ωs) Ωs) {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 < σ) :
    IsMaxOn (reduced ρ σ S) (Set.Ici 0) Ωs ↔ ρ = 0 := by
  constructor
  · intro hmax
    rcases hρ.lt_or_eq with hlt | heq
    · exact absurd (lt_sat_of_isMaxOn h hL hlt hmax) (lt_irrefl _)
    · exact heq.symm
  · rintro rfl
    exact (isMaxOn_reduced_zero_cost_iff h hσ h.sat_pos.le).mpr le_rfl

end NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
