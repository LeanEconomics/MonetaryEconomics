import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Preferences in the decentralised market

Nosal and Rocheteau (2011), Chapter 1, Section 1.1 "Benchmark Model", pp. 14–18: the DM
utility `u` of buyers and the DM cost `c` of sellers, eqs. (1.1)–(1.2), and the standing
assumption (A) of p. 16.

The book assumes `u' > 0`, `u'' < 0`, `u(0) = c(0) = c'(0) = 0`, `u'(0) = +∞`, `c' > 0`,
`c'' > 0` and `c(q̄) = u(q̄)` for some `q̄ > 0`. We state these derivative-free on `Set.Ici 0`:
`u` strictly increasing and strictly concave, `c` strictly increasing and convex, both
continuous, `u(q)/q → ∞` as `q → 0⁺` (the secant form of `u'(0) = ∞`), and a positive crossing.
Strict convexity of `c` and `c'(0) = 0` are not needed by any result of this module; they are
the separate mixin `DMPrefs.BookCost`, so that the book's frequent example `c(q) = q` (which has
`c'' = 0` and `c'(0) = 1`) is an instance. Differentiability is the mixin `DMPrefs.Smooth`.

Main results: the efficient quantity `q*` exists, is unique and lies in `(0, q̄)` (p. 17), and
satisfies `u'(q*) = c'(q*)` under smoothness (p. 17); `q̄` is the unique positive crossing;
`c/u` is strictly increasing; for every `k > 0` some `q > 0` has `c(q) < k u(q)`; the root
`q̂(k)` of `c = k u`; the inverse `c⁻¹` on `Set.Ici 0`, its concavity, and strict concavity of
`u ∘ c⁻¹` with its Inada limit (used in Ch 3 (3.20), (3.26) and Ch 4). The CM utility `v` with
`v'(x*) = 1` (p. 16) is `CMUtility`.
-/

namespace NosalRocheteau.Environment.Prefs

open Filter Topology

/-- Nosal and Rocheteau (2011), p. 16 (secant form used for assumption (A)): a convex `f` on
`Set.Ici 0` with `f 0 = 0` has a nondecreasing secant slope from the origin. -/
theorem convex_div_le_div {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (h0 : f 0 = 0)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : f x / x ≤ f y / y := by
  have hy : 0 < y := hx.trans_le hxy
  have ha : (0 : ℝ) ≤ 1 - x / y := by rw [sub_nonneg, div_le_one hy]; exact hxy
  have key := hf.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy.le) ha
    (by positivity : (0 : ℝ) ≤ x / y) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, h0] at key
  rw [div_mul_cancel₀ x hy.ne'] at key
  calc f x / x ≤ (x / y * f y) / x := div_le_div_of_nonneg_right key hx.le
    _ = f y / y := by field_simp

/-- Nosal and Rocheteau (2011), p. 16 (secant form used for assumption (A)): a strictly concave
`f` on `Set.Ici 0` with `f 0 = 0` has a strictly decreasing secant slope from the origin. -/
theorem strictConcave_div_lt_div {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Set.Ici 0) f)
    (h0 : f 0 = 0) {x y : ℝ} (hx : 0 < x) (hxy : x < y) : f y / y < f x / x := by
  have hy : 0 < y := hx.trans hxy
  have ha : (0 : ℝ) < 1 - x / y := by rw [sub_pos, div_lt_one hy]; exact hxy
  have key := hf.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy.le) hy.ne ha
    (by positivity : (0 : ℝ) < x / y) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, h0] at key
  rw [div_mul_cancel₀ x hy.ne'] at key
  calc f y / y = (x / y * f y) / x := by field_simp
    _ < f x / x := div_lt_div_of_pos_right key hx

/-- Nosal and Rocheteau (2011), p. 17 (used for `q*`): a strictly concave function on a convex
set takes at any point other than a maximiser a strictly smaller value. -/
theorem lt_of_isMaxOn_strictConcave {g : ℝ → ℝ} {s : Set ℝ} (hg : StrictConcaveOn ℝ s g)
    {m x : ℝ} (hmax : IsMaxOn g s m) (hm : m ∈ s) (hx : x ∈ s) (hxm : x ≠ m) : g x < g m := by
  have hle : g x ≤ g m := hmax hx
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    have key := hg.2 hx hm hxm (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have hz : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • m ∈ s :=
      hg.1 hx hm (by norm_num) (by norm_num) (by norm_num)
    have hzm : g ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • m) ≤ g m := hmax hz
    simp only [smul_eq_mul] at key hzm
    rw [h] at key
    linarith

/-- Nosal and Rocheteau (2011), p. 17, Figure 1.2: a strictly concave function on a convex set
with a maximiser `m` is strictly increasing on the part of the set to the left of `m`. -/
theorem strictMonoOn_of_isMaxOn_strictConcave {g : ℝ → ℝ} {s : Set ℝ}
    (hg : StrictConcaveOn ℝ s g) {m : ℝ} (hmax : IsMaxOn g s m) (hm : m ∈ s) :
    StrictMonoOn g {x | x ∈ s ∧ x ≤ m} := by
  intro x hx y hy hxy
  rcases hy.2.lt_or_eq with hym | hym
  · have hxm : x < m := hxy.trans hym
    have hd : 0 < m - x := sub_pos.mpr hxm
    have ha : 0 < (m - y) / (m - x) := div_pos (sub_pos.mpr hym) hd
    have hb : 0 < (y - x) / (m - x) := div_pos (sub_pos.mpr hxy) hd
    have hab : (m - y) / (m - x) + (y - x) / (m - x) = 1 := by field_simp; ring
    have key := hg.2 hx.1 hm hxm.ne ha hb hab
    have hpt : ((m - y) / (m - x)) • x + ((y - x) / (m - x)) • m = y := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [hpt] at key
    have hlt : g x < g m := lt_of_isMaxOn_strictConcave hg hmax hm hx.1 hxm.ne
    have ha' : (m - y) / (m - x) = 1 - (y - x) / (m - x) := by linarith [hab]
    simp only [smul_eq_mul] at key
    rw [ha'] at key
    nlinarith [mul_pos hb (sub_pos.mpr hlt)]
  · rw [hym]
    exact lt_of_isMaxOn_strictConcave hg hmax hm hx.1 (hym ▸ hxy).ne

/-- Nosal and Rocheteau (2011), p. 17, Figure 1.2: a strictly concave function on a convex set
with a maximiser `m` is strictly decreasing on the part of the set to the right of `m`. -/
theorem strictAntiOn_of_isMaxOn_strictConcave {g : ℝ → ℝ} {s : Set ℝ}
    (hg : StrictConcaveOn ℝ s g) {m : ℝ} (hmax : IsMaxOn g s m) (hm : m ∈ s) :
    StrictAntiOn g {x | x ∈ s ∧ m ≤ x} := by
  intro x hx y hy hxy
  rcases hx.2.lt_or_eq with hmx | hmx
  · have hmy : m < y := hmx.trans hxy
    have hd : 0 < y - m := sub_pos.mpr hmy
    have ha : 0 < (y - x) / (y - m) := div_pos (sub_pos.mpr hxy) hd
    have hb : 0 < (x - m) / (y - m) := div_pos (sub_pos.mpr hmx) hd
    have hab : (y - x) / (y - m) + (x - m) / (y - m) = 1 := by field_simp; ring
    have key := hg.2 hm hy.1 hmy.ne ha hb hab
    have hpt : ((y - x) / (y - m)) • m + ((x - m) / (y - m)) • y = x := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [hpt] at key
    have hlt : g y < g m := lt_of_isMaxOn_strictConcave hg hmax hm hy.1 hmy.ne'
    have hb' : (x - m) / (y - m) = 1 - (y - x) / (y - m) := by linarith [hab]
    simp only [smul_eq_mul] at key
    rw [hb'] at key
    nlinarith [mul_pos ha (sub_pos.mpr hlt)]
  · rw [← hmx]
    exact lt_of_isMaxOn_strictConcave hg hmax hm hy.1 (hmx ▸ hxy).ne'

/-- Nosal and Rocheteau (2011), p. 16, eqs. (1.1)–(1.2) and assumption (A): DM utility `u` of a
buyer and DM disutility (cost) `c` of a seller, with `u(0) = c(0) = 0`, `u` strictly increasing
and strictly concave, `c` strictly increasing and convex, both continuous on `Set.Ici 0`, the
secant form `u(q)/q → ∞` of `u'(0) = +∞`, and a crossing `c(q̄) = u(q̄)` at some `q̄ > 0`. -/
structure DMPrefs where
  u : ℝ → ℝ
  c : ℝ → ℝ
  u_zero : u 0 = 0
  c_zero : c 0 = 0
  u_strictMonoOn : StrictMonoOn u (Set.Ici 0)
  u_strictConcaveOn : StrictConcaveOn ℝ (Set.Ici 0) u
  c_strictMonoOn : StrictMonoOn c (Set.Ici 0)
  c_convexOn : ConvexOn ℝ (Set.Ici 0) c
  u_continuousOn : ContinuousOn u (Set.Ici 0)
  c_continuousOn : ContinuousOn c (Set.Ici 0)
  u_inada : Tendsto (fun q => u q / q) (𝓝[>] 0) atTop
  exists_crossing : ∃ q, 0 < q ∧ c q = u q

namespace DMPrefs

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), p. 16: `u(q) > 0` for `q > 0` (so the book's "utility bounded
below" is automatic: `u ≥ 0` on `Set.Ici 0`). -/
theorem u_pos {q : ℝ} (hq : 0 < q) : 0 < P.u q := by
  have := P.u_strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hq.le) hq
  rwa [P.u_zero] at this

/-- Nosal and Rocheteau (2011), p. 16: the buyer's DM utility is bounded below by `0` on
`Set.Ici 0`; the book's separate boundedness assumption is redundant. -/
theorem u_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ P.u q := by
  rcases hq.lt_or_eq with h | h
  · exact (P.u_pos h).le
  · rw [← h, P.u_zero]

/-- Nosal and Rocheteau (2011), p. 16: `c(q) > 0` for `q > 0`. -/
theorem c_pos {q : ℝ} (hq : 0 < q) : 0 < P.c q := by
  have := P.c_strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hq.le) hq
  rwa [P.c_zero] at this

/-- Nosal and Rocheteau (2011), p. 16: `c(q) ≥ 0` for `q ≥ 0`. -/
theorem c_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ P.c q := by
  rcases hq.lt_or_eq with h | h
  · exact (P.c_pos h).le
  · rw [← h, P.c_zero]

/-- Nosal and Rocheteau (2011), p. 17: the match surplus `u(q) − c(q)`. -/
def surplus (q : ℝ) : ℝ := P.u q - P.c q

/-- Nosal and Rocheteau (2011), p. 17: the match surplus is strictly concave on `Set.Ici 0`. -/
theorem surplus_strictConcaveOn : StrictConcaveOn ℝ (Set.Ici 0) P.surplus :=
  P.u_strictConcaveOn.sub_convexOn P.c_convexOn

/-- Nosal and Rocheteau (2011), p. 17: the match surplus is continuous on `Set.Ici 0`. -/
theorem surplus_continuousOn : ContinuousOn P.surplus (Set.Ici 0) :=
  P.u_continuousOn.sub P.c_continuousOn

/-- Nosal and Rocheteau (2011), p. 17: no surplus without trade. -/
theorem surplus_zero : P.surplus 0 = 0 := by simp [surplus, P.u_zero, P.c_zero]

/-- Nosal and Rocheteau (2011), p. 16: the crossing quantity `q̄ > 0` with `c(q̄) = u(q̄)`. -/
noncomputable def qbar : ℝ := P.exists_crossing.choose

/-- Nosal and Rocheteau (2011), p. 16: `q̄ > 0`. -/
theorem qbar_pos : 0 < P.qbar := P.exists_crossing.choose_spec.1

/-- Nosal and Rocheteau (2011), p. 16: `c(q̄) = u(q̄)`. -/
theorem c_qbar : P.c P.qbar = P.u P.qbar := P.exists_crossing.choose_spec.2

/-- Nosal and Rocheteau (2011), p. 16: the surplus vanishes at `q̄`. -/
theorem surplus_qbar : P.surplus P.qbar = 0 := by simp [surplus, P.c_qbar]

/-- Nosal and Rocheteau (2011), p. 17, Figure 1.2: the surplus is positive on `(0, q̄)`. -/
theorem surplus_pos {q : ℝ} (hq : 0 < q) (hqb : q < P.qbar) : 0 < P.surplus q := by
  have hb := P.qbar_pos
  have ha : (0 : ℝ) < 1 - q / P.qbar := by rw [sub_pos, div_lt_one hb]; exact hqb
  have key := P.surplus_strictConcaveOn.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hb.le) hb.ne ha
    (by positivity : (0 : ℝ) < q / P.qbar) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, P.surplus_zero, P.surplus_qbar] at key
  rwa [div_mul_cancel₀ q hb.ne'] at key

/-- Nosal and Rocheteau (2011), p. 17, Figure 1.2: the surplus is negative beyond `q̄`. -/
theorem surplus_neg {q : ℝ} (hqb : P.qbar < q) : P.surplus q < 0 := by
  have hb := P.qbar_pos
  have hq : 0 < q := hb.trans hqb
  have ha : (0 : ℝ) < 1 - P.qbar / q := by rw [sub_pos, div_lt_one hq]; exact hqb
  have key := P.surplus_strictConcaveOn.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hq.le) hq.ne ha
    (by positivity : (0 : ℝ) < P.qbar / q) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, P.surplus_zero] at key
  rw [div_mul_cancel₀ P.qbar hq.ne', P.surplus_qbar] at key
  have : 0 < P.qbar / q := by positivity
  nlinarith

/-- Nosal and Rocheteau (2011), p. 16: `q̄` is the unique positive crossing of `u` and `c`. -/
theorem qbar_unique {q : ℝ} (hq : 0 < q) (hcu : P.c q = P.u q) : q = P.qbar := by
  have hs : P.surplus q = 0 := by simp [surplus, hcu]
  rcases lt_trichotomy q P.qbar with h | h | h
  · exact absurd hs (P.surplus_pos hq h).ne'
  · exact h
  · exact absurd hs (P.surplus_neg h).ne

/-- Nosal and Rocheteau (2011), p. 16: existence and uniqueness of the crossing `q̄ > 0`. -/
theorem qbar_existsUnique : ∃! q, 0 < q ∧ P.c q = P.u q :=
  ⟨P.qbar, ⟨P.qbar_pos, P.c_qbar⟩, fun _ h => P.qbar_unique h.1 h.2⟩

/-- Nosal and Rocheteau (2011), p. 17, Figure 1.2: for `q > 0`, `c(q) < u(q)` iff `q < q̄`. -/
theorem c_lt_u_iff {q : ℝ} (hq : 0 < q) : P.c q < P.u q ↔ q < P.qbar := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with h' | h'
    · have := P.surplus_neg h'
      simp only [surplus] at this
      linarith
    · rw [← h', P.c_qbar] at h
      exact lt_irrefl _ h
  · intro h
    have := P.surplus_pos hq h
    simp only [surplus] at this
    linarith

/-- Nosal and Rocheteau (2011), p. 17: the surplus `u − c` has a maximiser on `Set.Ici 0`, and
every such maximiser lies in `(0, q̄)`. -/
theorem exists_isMaxOn_surplus :
    ∃ q, 0 < q ∧ q < P.qbar ∧ IsMaxOn P.surplus (Set.Ici 0) q := by
  have hb := P.qbar_pos
  obtain ⟨x, hx, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P.qbar)).exists_isMaxOn
    ⟨0, Set.left_mem_Icc.mpr hb.le⟩
    (P.surplus_continuousOn.mono (fun y hy => Set.mem_Ici.mpr hy.1))
  have hhalf : 0 < P.surplus (P.qbar / 2) := P.surplus_pos (by positivity) (by linarith)
  have hge : P.surplus (P.qbar / 2) ≤ P.surplus x :=
    hmax (Set.mem_Icc.mpr ⟨by positivity, by linarith⟩)
  have hxpos : 0 < x := by
    rcases hx.1.lt_or_eq with h | h
    · exact h
    · rw [← h, P.surplus_zero] at hge; linarith
  have hxlt : x < P.qbar := by
    rcases hx.2.lt_or_eq with h | h
    · exact h
    · rw [h, P.surplus_qbar] at hge; linarith
  refine ⟨x, hxpos, hxlt, fun y (hy : 0 ≤ y) => ?_⟩
  by_cases hyb : y ≤ P.qbar
  · exact hmax ⟨hy, hyb⟩
  · push Not at hyb
    have := P.surplus_neg hyb
    change P.surplus y ≤ P.surplus x
    linarith

/-- Nosal and Rocheteau (2011), p. 17: the efficient quantity `q*`, the maximiser of the match
surplus `u(q) − c(q)`. -/
noncomputable def qstar : ℝ := P.exists_isMaxOn_surplus.choose

/-- Nosal and Rocheteau (2011), p. 17: `q* > 0`. -/
theorem qstar_pos : 0 < P.qstar := P.exists_isMaxOn_surplus.choose_spec.1

/-- Nosal and Rocheteau (2011), p. 17, Figure 1.2: `q* < q̄`. -/
theorem qstar_lt_qbar : P.qstar < P.qbar := P.exists_isMaxOn_surplus.choose_spec.2.1

/-- Nosal and Rocheteau (2011), p. 17: `q*` maximises the match surplus on `Set.Ici 0`. -/
theorem qstar_isMaxOn : IsMaxOn P.surplus (Set.Ici 0) P.qstar :=
  P.exists_isMaxOn_surplus.choose_spec.2.2

/-- Nosal and Rocheteau (2011), p. 17: every `q ≥ 0` other than `q*` gives a strictly smaller
surplus. -/
theorem surplus_lt_qstar {q : ℝ} (hq : 0 ≤ q) (hne : q ≠ P.qstar) :
    P.surplus q < P.surplus P.qstar :=
  lt_of_isMaxOn_strictConcave P.surplus_strictConcaveOn P.qstar_isMaxOn
    (Set.mem_Ici.mpr P.qstar_pos.le) hq hne

/-- Nosal and Rocheteau (2011), p. 17: the maximiser of the surplus on `Set.Ici 0` is unique. -/
theorem qstar_unique {q : ℝ} (hq : 0 ≤ q) (hmax : IsMaxOn P.surplus (Set.Ici 0) q) :
    q = P.qstar := by
  by_contra hne
  have h1 := P.surplus_lt_qstar hq hne
  have h2 : P.surplus P.qstar ≤ P.surplus q := hmax (Set.mem_Ici.mpr P.qstar_pos.le)
  linarith

/-- Nosal and Rocheteau (2011), p. 17: existence and uniqueness of the efficient quantity. -/
theorem qstar_existsUnique : ∃! q, 0 ≤ q ∧ IsMaxOn P.surplus (Set.Ici 0) q :=
  ⟨P.qstar, ⟨P.qstar_pos.le, P.qstar_isMaxOn⟩, fun _ h => P.qstar_unique h.1 h.2⟩

/-- Nosal and Rocheteau (2011), p. 17: the efficient surplus is positive. -/
theorem surplus_qstar_pos : 0 < P.surplus P.qstar :=
  P.surplus_pos P.qstar_pos P.qstar_lt_qbar

/-- Nosal and Rocheteau (2011), p. 17, Figure 1.2: the surplus is strictly increasing on
`[0, q*]`. -/
theorem surplus_strictMonoOn : StrictMonoOn P.surplus (Set.Icc 0 P.qstar) := by
  have h := strictMonoOn_of_isMaxOn_strictConcave P.surplus_strictConcaveOn P.qstar_isMaxOn
    (Set.mem_Ici.mpr P.qstar_pos.le)
  intro x hx y hy hxy
  exact h ⟨Set.mem_Ici.mpr hx.1, hx.2⟩ ⟨Set.mem_Ici.mpr hy.1, hy.2⟩ hxy

/-- Nosal and Rocheteau (2011), p. 17, Figure 1.2: the surplus is strictly decreasing on
`[q*, ∞)`. -/
theorem surplus_strictAntiOn : StrictAntiOn P.surplus (Set.Ici P.qstar) := by
  have h := strictAntiOn_of_isMaxOn_strictConcave P.surplus_strictConcaveOn P.qstar_isMaxOn
    (Set.mem_Ici.mpr P.qstar_pos.le)
  intro x hx y hy hxy
  exact h ⟨Set.mem_Ici.mpr (P.qstar_pos.le.trans hx), hx⟩
    ⟨Set.mem_Ici.mpr (P.qstar_pos.le.trans hy), hy⟩ hxy

/-- Nosal and Rocheteau (2011), p. 16 (secant form): `c(q)/q` is nondecreasing on `(0, ∞)`. -/
theorem c_div_le_div {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : P.c x / x ≤ P.c y / y :=
  convex_div_le_div P.c_convexOn P.c_zero hx hxy

/-- Nosal and Rocheteau (2011), p. 16 (secant form): `u(q)/q` is strictly decreasing on
`(0, ∞)`. -/
theorem u_div_lt_div {x y : ℝ} (hx : 0 < x) (hxy : x < y) : P.u y / y < P.u x / x :=
  strictConcave_div_lt_div P.u_strictConcaveOn P.u_zero hx hxy

/-- Nosal and Rocheteau (2011), used in Ch 2 (2.24), Ch 3 (3.8), Ch 5 (5.14), Ch 6 (6.25): the
ratio `c(q)/u(q)` is strictly increasing on `(0, ∞)`. -/
theorem c_div_u_strictMonoOn : StrictMonoOn (fun q => P.c q / P.u q) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have h1 := P.c_div_le_div hx hxy.le
  have h2 := P.u_div_lt_div hx hxy
  have hux := P.u_pos hx
  have huy := P.u_pos hy
  have hcy := P.c_pos hy
  rw [div_le_div_iff₀ hx hy] at h1
  rw [div_lt_div_iff₀ hy hx] at h2
  change P.c x / P.u x < P.c y / P.u y
  rw [div_lt_div_iff₀ hux huy]
  have h3 : P.c x * y * P.u y ≤ P.c y * x * P.u y := mul_le_mul_of_nonneg_right h1 huy.le
  have h4 : P.c y * (P.u y * x) < P.c y * (P.u x * y) := mul_lt_mul_of_pos_left h2 hcy
  have h5 : P.c x * P.u y * y < P.c y * P.u x * y := by nlinarith
  exact lt_of_mul_lt_mul_right h5 hy.le

/-- Nosal and Rocheteau (2011), p. 16: the ratio `c(q)/u(q)` is continuous on `(0, ∞)`. -/
theorem c_div_u_continuousOn : ContinuousOn (fun q => P.c q / P.u q) (Set.Ioi 0) :=
  (P.c_continuousOn.mono Set.Ioi_subset_Ici_self).div
    (P.u_continuousOn.mono Set.Ioi_subset_Ici_self) (fun _ hq => (P.u_pos hq).ne')

/-- Nosal and Rocheteau (2011), used in Ch 2–3 (essentiality): for every `k > 0`, `c(q) < k u(q)`
for all small `q > 0` (from `u'(0) = ∞`). -/
theorem eventually_c_lt_mul_u {k : ℝ} (hk : 0 < k) :
    ∀ᶠ q in 𝓝[>] 0, P.c q < k * P.u q := by
  have ht : Tendsto (fun q => k * (P.u q / q)) (𝓝[>] 0) atTop := P.u_inada.const_mul_atTop hk
  filter_upwards [ht.eventually_gt_atTop (P.c 1), Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)]
    with q hq hq1
  have hq0 : 0 < q := hq1.1
  have hc : P.c q / q ≤ P.c 1 / 1 := P.c_div_le_div hq0 hq1.2.le
  rw [div_one] at hc
  have : P.c q / q < k * P.u q / q := by rw [mul_div_assoc]; linarith
  exact (div_lt_div_iff_of_pos_right hq0).mp this

/-- Nosal and Rocheteau (2011), used in Ch 2–3: for every `k > 0` there is `q > 0` with
`c(q) < k u(q)`. -/
theorem exists_c_lt_mul_u {k : ℝ} (hk : 0 < k) : ∃ q, 0 < q ∧ P.c q < k * P.u q := by
  obtain ⟨q, hq, hq0⟩ := ((P.eventually_c_lt_mul_u hk).and self_mem_nhdsWithin).exists
  exact ⟨q, hq0, hq⟩

/-- Nosal and Rocheteau (2011), p. 16: for `q > 0`, `c(q) = k u(q)` iff `c(q)/u(q) = k`. -/
theorem c_eq_mul_u_iff {q k : ℝ} (hq : 0 < q) : P.c q = k * P.u q ↔ P.c q / P.u q = k := by
  rw [div_eq_iff (P.u_pos hq).ne']

/-- Nosal and Rocheteau (2011), p. 16: for `q > 0`, `c(q) ≤ k u(q)` iff `c(q)/u(q) ≤ k`. -/
theorem c_le_mul_u_iff {q k : ℝ} (hq : 0 < q) : P.c q ≤ k * P.u q ↔ P.c q / P.u q ≤ k := by
  rw [div_le_iff₀ (P.u_pos hq)]

/-- Nosal and Rocheteau (2011), p. 16: for `q > 0`, `c(q) < k u(q)` iff `c(q)/u(q) < k`. -/
theorem c_lt_mul_u_iff {q k : ℝ} (hq : 0 < q) : P.c q < k * P.u q ↔ P.c q / P.u q < k := by
  rw [div_lt_iff₀ (P.u_pos hq)]

/-- Nosal and Rocheteau (2011), used in Ch 2 (2.24)–(2.47) and Ch 3 (3.8): for `k > 0`, the
equation `c(q) = k u(q)` has a positive root iff `k u(q) ≤ c(q)` for some `q > 0`. -/
theorem exists_root_iff {k : ℝ} (hk : 0 < k) :
    (∃ q, 0 < q ∧ P.c q = k * P.u q) ↔ ∃ q, 0 < q ∧ k * P.u q ≤ P.c q := by
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq, h.ge⟩
  · rintro ⟨q1, hq1, h1⟩
    obtain ⟨q0, hq0, h0⟩ := P.exists_c_lt_mul_u hk
    rw [P.c_lt_mul_u_iff hq0] at h0
    have h1' : k ≤ P.c q1 / P.u q1 := by rwa [le_div_iff₀ (P.u_pos hq1)]
    have hlt : q0 < q1 := by
      by_contra hle
      push Not at hle
      have := P.c_div_u_strictMonoOn.monotoneOn (Set.mem_Ioi.mpr hq1) (Set.mem_Ioi.mpr hq0) hle
      linarith
    have hcont : ContinuousOn (fun q => P.c q / P.u q) (Set.Icc q0 q1) :=
      P.c_div_u_continuousOn.mono (fun x hx => Set.mem_Ioi.mpr (hq0.trans_le hx.1))
    obtain ⟨q, hq, hqk⟩ := intermediate_value_Icc hlt.le hcont ⟨h0.le, h1'⟩
    have hqpos : 0 < q := hq0.trans_le hq.1
    exact ⟨q, hqpos, (P.c_eq_mul_u_iff hqpos).mpr hqk⟩

/-- Nosal and Rocheteau (2011), used in Ch 2–3: for `k ∈ (0, 1]` the equation `c(q) = k u(q)` has
a positive root. -/
theorem exists_root_of_le_one {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    ∃ q, 0 < q ∧ P.c q = k * P.u q := by
  rw [P.exists_root_iff hk]
  refine ⟨P.qbar, P.qbar_pos, ?_⟩
  rw [P.c_qbar]
  have := P.u_pos P.qbar_pos
  nlinarith

/-- Nosal and Rocheteau (2011), used in Ch 2–3: a positive root of `c(q) = k u(q)` is unique. -/
theorem root_unique {k q₁ q₂ : ℝ} (h₁ : 0 < q₁) (h₂ : 0 < q₂) (e₁ : P.c q₁ = k * P.u q₁)
    (e₂ : P.c q₂ = k * P.u q₂) : q₁ = q₂ := by
  rw [P.c_eq_mul_u_iff h₁] at e₁
  rw [P.c_eq_mul_u_iff h₂] at e₂
  exact P.c_div_u_strictMonoOn.injOn (Set.mem_Ioi.mpr h₁) (Set.mem_Ioi.mpr h₂) (e₁.trans e₂.symm)

/-- Nosal and Rocheteau (2011), Ch 2 p. 36 and Ch 3 p. 59: `q̂(k)`, the unique positive root of
`c(q) = k u(q)` when one exists (and `0` otherwise). -/
noncomputable def qhat (k : ℝ) : ℝ := by
  classical exact if h : ∃ q, 0 < q ∧ P.c q = k * P.u q then h.choose else 0

/-- Nosal and Rocheteau (2011), Ch 2 p. 36: when a positive root exists, `q̂(k) > 0` and
`c(q̂(k)) = k u(q̂(k))`. -/
theorem qhat_spec {k : ℝ} (h : ∃ q, 0 < q ∧ P.c q = k * P.u q) :
    0 < P.qhat k ∧ P.c (P.qhat k) = k * P.u (P.qhat k) := by
  unfold qhat
  split_ifs
  exact h.choose_spec

/-- Nosal and Rocheteau (2011), Ch 2 p. 36: `q̂(k)` is the only positive root. -/
theorem eq_qhat {k q : ℝ} (hq : 0 < q) (e : P.c q = k * P.u q) : q = P.qhat k :=
  P.root_unique hq (P.qhat_spec ⟨q, hq, e⟩).1 e (P.qhat_spec ⟨q, hq, e⟩).2

/-- Nosal and Rocheteau (2011), p. 16: `q̂(1) = q̄`. -/
theorem qhat_one : P.qhat 1 = P.qbar :=
  (P.eq_qhat P.qbar_pos (by rw [one_mul, P.c_qbar])).symm

/-- Nosal and Rocheteau (2011), Ch 2 p. 36: for `q > 0` with a root at `k > 0`,
`c(q) ≤ k u(q)` iff `q ≤ q̂(k)`. -/
theorem c_le_mul_u_iff_le_qhat {k q : ℝ} (hq : 0 < q) (h : ∃ q, 0 < q ∧ P.c q = k * P.u q) :
    P.c q ≤ k * P.u q ↔ q ≤ P.qhat k := by
  obtain ⟨hpos, he⟩ := P.qhat_spec h
  rw [P.c_le_mul_u_iff hq]
  rw [P.c_eq_mul_u_iff hpos] at he
  conv_lhs => rw [← he]
  exact P.c_div_u_strictMonoOn.le_iff_le (Set.mem_Ioi.mpr hq) (Set.mem_Ioi.mpr hpos)

/-- Nosal and Rocheteau (2011), Ch 2 p. 36: for `q > 0` with a root at `k > 0`,
`c(q) < k u(q)` iff `q < q̂(k)`. -/
theorem c_lt_mul_u_iff_lt_qhat {k q : ℝ} (hq : 0 < q) (h : ∃ q, 0 < q ∧ P.c q = k * P.u q) :
    P.c q < k * P.u q ↔ q < P.qhat k := by
  obtain ⟨hpos, he⟩ := P.qhat_spec h
  rw [P.c_lt_mul_u_iff hq]
  rw [P.c_eq_mul_u_iff hpos] at he
  conv_lhs => rw [← he]
  exact P.c_div_u_strictMonoOn.lt_iff_lt (Set.mem_Ioi.mpr hq) (Set.mem_Ioi.mpr hpos)

/-- Nosal and Rocheteau (2011), Ch 2 (2.24) and Ch 3 (3.8): when a root exists, the quantities
`q ≥ 0` with `c(q) ≤ k u(q)` form the interval `[0, q̂(k)]`. -/
theorem setOf_c_le_mul_u {k : ℝ} (h : ∃ q, 0 < q ∧ P.c q = k * P.u q) :
    {q | 0 ≤ q ∧ P.c q ≤ k * P.u q} = Set.Icc 0 (P.qhat k) := by
  ext q
  simp only [Set.mem_Icc]
  constructor
  · rintro ⟨hq, hle⟩
    rcases hq.lt_or_eq with hq' | hq'
    · exact ⟨hq, (P.c_le_mul_u_iff_le_qhat hq' h).mp hle⟩
    · exact ⟨hq, hq' ▸ (P.qhat_spec h).1.le⟩
  · rintro ⟨hq, hle⟩
    refine ⟨hq, ?_⟩
    rcases hq.lt_or_eq with hq' | hq'
    · exact (P.c_le_mul_u_iff_le_qhat hq' h).mpr hle
    · rw [← hq', P.c_zero, P.u_zero, mul_zero]

/-- Nosal and Rocheteau (2011), Ch 2 p. 38 (q_e increasing in `σ`, decreasing in `r`): `q̂` is
strictly increasing in `k` (the root at the smaller `k` exists whenever the larger one does). -/
theorem qhat_strictMono {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk : k₁ < k₂)
    (h₂ : ∃ q, 0 < q ∧ P.c q = k₂ * P.u q) :
    (∃ q, 0 < q ∧ P.c q = k₁ * P.u q) ∧ P.qhat k₁ < P.qhat k₂ := by
  obtain ⟨hpos₂, he₂⟩ := P.qhat_spec h₂
  have h₁ : ∃ q, 0 < q ∧ P.c q = k₁ * P.u q := by
    rw [P.exists_root_iff hk₁]
    refine ⟨P.qhat k₂, hpos₂, ?_⟩
    rw [he₂]
    have := P.u_pos hpos₂
    nlinarith
  refine ⟨h₁, ?_⟩
  obtain ⟨hpos₁, he₁⟩ := P.qhat_spec h₁
  have : P.c (P.qhat k₁) < k₂ * P.u (P.qhat k₁) := by
    rw [he₁]
    have := P.u_pos hpos₁
    nlinarith
  exact (P.c_lt_mul_u_iff_lt_qhat hpos₁ h₂).mp this

/-- Nosal and Rocheteau (2011), Ch 2 p. 36: `q̂(k) ≤ q̄` for `k ∈ (0, 1]`. -/
theorem qhat_le_qbar {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) : P.qhat k ≤ P.qbar := by
  rcases hk1.lt_or_eq with h | h
  · exact (P.qhat_strictMono hk h ⟨P.qbar, P.qbar_pos, by rw [one_mul, P.c_qbar]⟩).2.le.trans
      P.qhat_one.le
  · rw [h, P.qhat_one]

/-- Nosal and Rocheteau (2011), Ch 2 (2.25) and Ch 3 (3.29): when a root exists at `k > 0`,
`q* ≤ q̂(k)` iff `c(q*) ≤ k u(q*)`. -/
theorem qstar_le_qhat_iff {k : ℝ} (h : ∃ q, 0 < q ∧ P.c q = k * P.u q) :
    P.qstar ≤ P.qhat k ↔ P.c P.qstar ≤ k * P.u P.qstar :=
  (P.c_le_mul_u_iff_le_qhat P.qstar_pos h).symm

/-- Nosal and Rocheteau (2011), used in Ch 2–3: if `c(q) = k u(q)` has no positive root (`k > 0`)
then `c(q) < k u(q)` for every `q > 0`. -/
theorem c_lt_mul_u_of_not_exists {k : ℝ} (hk : 0 < k) (h : ¬∃ q, 0 < q ∧ P.c q = k * P.u q)
    {q : ℝ} (hq : 0 < q) : P.c q < k * P.u q := by
  by_contra hle
  push Not at hle
  exact h ((P.exists_root_iff hk).mpr ⟨q, hq, hle⟩)

/-- Nosal and Rocheteau (2011), p. 16 (`c' > 0`, `c'' > 0`): `c` is unbounded on `Set.Ici 0`. -/
theorem exists_le_c {y : ℝ} : ∃ q, 0 ≤ q ∧ y ≤ P.c q := by
  have hc1 := P.c_pos (by norm_num : (0 : ℝ) < 1)
  refine ⟨max 1 (y / P.c 1), le_trans zero_le_one (le_max_left _ _), ?_⟩
  set q := max 1 (y / P.c 1) with hqdef
  have hq1 : 1 ≤ q := le_max_left _ _
  have h := P.c_div_le_div (by norm_num : (0 : ℝ) < 1) hq1
  rw [div_one, le_div_iff₀ (by linarith)] at h
  have hy : y / P.c 1 ≤ q := le_max_right _ _
  have : y ≤ P.c 1 * q := by rwa [div_le_iff₀ hc1, mul_comm] at hy
  linarith

/-- Nosal and Rocheteau (2011), p. 16: `c` maps `Set.Ici 0` onto `Set.Ici 0`. -/
theorem exists_c_eq {y : ℝ} (hy : 0 ≤ y) : ∃ q, 0 ≤ q ∧ P.c q = y := by
  obtain ⟨q, hq, hyq⟩ := P.exists_le_c (y := y)
  have hcont : ContinuousOn P.c (Set.Icc 0 q) := P.c_continuousOn.mono (fun x hx => hx.1)
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hq hcont ⟨by rw [P.c_zero]; exact hy, hyq⟩
  exact ⟨x, hx.1, hxy⟩

/-- Nosal and Rocheteau (2011), Ch 3 (3.20) and Ch 4: the inverse `c⁻¹` of the cost function on
`Set.Ici 0` (set to `0` off `Set.Ici 0`). -/
noncomputable def cinv (y : ℝ) : ℝ := by
  classical exact if h : ∃ q, 0 ≤ q ∧ P.c q = y then h.choose else 0

/-- Nosal and Rocheteau (2011), Ch 3 (3.20): `c⁻¹(y) ≥ 0`. -/
theorem cinv_nonneg (y : ℝ) : 0 ≤ P.cinv y := by
  unfold cinv
  split_ifs with h
  · exact h.choose_spec.1
  · exact le_rfl

/-- Nosal and Rocheteau (2011), Ch 3 (3.20): `c(c⁻¹(y)) = y` for `y ≥ 0`. -/
theorem c_cinv {y : ℝ} (hy : 0 ≤ y) : P.c (P.cinv y) = y := by
  have h := P.exists_c_eq hy
  unfold cinv
  split_ifs
  exact h.choose_spec.2

/-- Nosal and Rocheteau (2011), Ch 3 (3.20): `c⁻¹(c(q)) = q` for `q ≥ 0`. -/
theorem cinv_c {q : ℝ} (hq : 0 ≤ q) : P.cinv (P.c q) = q :=
  P.c_strictMonoOn.injOn (Set.mem_Ici.mpr (P.cinv_nonneg _)) (Set.mem_Ici.mpr hq)
    (P.c_cinv (P.c_nonneg hq))

/-- Nosal and Rocheteau (2011), Ch 3 (3.20): `c⁻¹(0) = 0`. -/
theorem cinv_zero : P.cinv 0 = 0 := by
  have := P.cinv_c (le_refl 0)
  rwa [P.c_zero] at this

/-- Nosal and Rocheteau (2011), Ch 3 (3.20): for `y, q ≥ 0`, `c⁻¹(y) < q` iff `y < c(q)`. -/
theorem cinv_lt_iff {y q : ℝ} (hy : 0 ≤ y) (hq : 0 ≤ q) : P.cinv y < q ↔ y < P.c q := by
  conv_rhs => rw [← P.c_cinv hy]
  exact (P.c_strictMonoOn.lt_iff_lt (Set.mem_Ici.mpr (P.cinv_nonneg y)) (Set.mem_Ici.mpr hq)).symm

/-- Nosal and Rocheteau (2011), Ch 3 (3.20): for `y, q ≥ 0`, `q < c⁻¹(y)` iff `c(q) < y`. -/
theorem lt_cinv_iff {y q : ℝ} (hy : 0 ≤ y) (hq : 0 ≤ q) : q < P.cinv y ↔ P.c q < y := by
  conv_rhs => rw [← P.c_cinv hy]
  exact (P.c_strictMonoOn.lt_iff_lt (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr (P.cinv_nonneg y))).symm

/-- Nosal and Rocheteau (2011), Ch 3 (3.20): `c⁻¹` is strictly increasing on `Set.Ici 0`. -/
theorem cinv_strictMonoOn : StrictMonoOn P.cinv (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rw [P.lt_cinv_iff hy (P.cinv_nonneg x), P.c_cinv hx]
  exact hxy

/-- Nosal and Rocheteau (2011), Ch 3 (3.20): `c⁻¹(y) > 0` for `y > 0`. -/
theorem cinv_pos {y : ℝ} (hy : 0 < y) : 0 < P.cinv y := by
  have := P.cinv_strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy.le) hy
  rwa [P.cinv_zero] at this

/-- Nosal and Rocheteau (2011), Ch 3 (3.26): `c⁻¹` is concave on `Set.Ici 0` (`c` convex). -/
theorem cinv_concaveOn : ConcaveOn ℝ (Set.Ici 0) P.cinv := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hz : 0 ≤ a * x + b * y := by positivity
  have hq : 0 ≤ a * P.cinv x + b * P.cinv y := by
    have := P.cinv_nonneg x; have := P.cinv_nonneg y; positivity
  have hconv := P.c_convexOn.2 (Set.mem_Ici.mpr (P.cinv_nonneg x))
    (Set.mem_Ici.mpr (P.cinv_nonneg y)) ha hb hab
  simp only [smul_eq_mul, P.c_cinv hx, P.c_cinv hy] at hconv
  by_contra hlt
  push Not at hlt
  have := (P.cinv_lt_iff hz hq).mp hlt
  linarith

/-- Nosal and Rocheteau (2011), Ch 3 (3.26) and Ch 4: `u ∘ c⁻¹` is strictly concave on
`Set.Ici 0`. -/
theorem u_cinv_strictConcaveOn : StrictConcaveOn ℝ (Set.Ici 0) (fun y => P.u (P.cinv y)) := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy a b ha hb hab => ?_⟩
  have hne : P.cinv x ≠ P.cinv y := by
    intro h
    apply hxy
    rw [← P.c_cinv hx, ← P.c_cinv hy, h]
  have hu := P.u_strictConcaveOn.2 (Set.mem_Ici.mpr (P.cinv_nonneg x))
    (Set.mem_Ici.mpr (P.cinv_nonneg y)) hne ha hb hab
  have hc := P.cinv_concaveOn.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) ha.le hb.le hab
  have hq : 0 ≤ a • P.cinv x + b • P.cinv y := by
    have := P.cinv_nonneg x; have := P.cinv_nonneg y; simp only [smul_eq_mul]; positivity
  have hmono := P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq)
    (Set.mem_Ici.mpr (P.cinv_nonneg (a • x + b • y))) hc
  exact hu.trans_le hmono

/-- Nosal and Rocheteau (2011), Ch 3 (3.26): `u ∘ c⁻¹` is strictly increasing on `Set.Ici 0`. -/
theorem u_cinv_strictMonoOn : StrictMonoOn (fun y => P.u (P.cinv y)) (Set.Ici 0) :=
  fun _ hx _ hy hxy => P.u_strictMonoOn (Set.mem_Ici.mpr (P.cinv_nonneg _))
    (Set.mem_Ici.mpr (P.cinv_nonneg _)) (P.cinv_strictMonoOn hx hy hxy)

/-- Nosal and Rocheteau (2011), Ch 4: `c⁻¹` is continuous at every `y > 0`. -/
theorem cinv_continuousAt {y : ℝ} (hy : 0 < y) : ContinuousAt P.cinv y := by
  refine continuousAt_of_monotoneOn_of_image_mem_nhds
    (P.cinv_strictMonoOn.monotoneOn.mono Set.Ioi_subset_Ici_self) (Ioi_mem_nhds hy) ?_
  have himg : P.cinv '' Set.Ioi 0 = Set.Ioi 0 := by
    ext q
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact P.cinv_pos hz
    · intro hq
      exact ⟨P.c q, P.c_pos hq, P.cinv_c hq.le⟩
  rw [himg]
  exact Ioi_mem_nhds (P.cinv_pos hy)

/-- Nosal and Rocheteau (2011), Ch 4: `c⁻¹(y) → 0⁺` as `y → 0⁺`. -/
theorem tendsto_cinv_nhdsGT : Tendsto P.cinv (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · exact Eventually.of_forall (fun y => ha.trans_le (P.cinv_nonneg y))
    · filter_upwards [Ioo_mem_nhdsGT (P.c_pos hb)] with y hy
      exact (P.cinv_lt_iff hy.1.le hb.le).mpr hy.2
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact P.cinv_pos hy

/-- Nosal and Rocheteau (2011), Ch 4: `c⁻¹` is continuous on `Set.Ici 0`. -/
theorem cinv_continuousOn : ContinuousOn P.cinv (Set.Ici 0) := by
  intro y (hy : 0 ≤ y)
  rcases hy.lt_or_eq with h | h
  · exact (P.cinv_continuousAt h).continuousWithinAt
  · subst h
    change Tendsto P.cinv (𝓝[≥] 0) (𝓝 (P.cinv 0))
    rw [P.cinv_zero]
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · exact Eventually.of_forall (fun y => ha.trans_le (P.cinv_nonneg y))
    · filter_upwards [Ico_mem_nhdsGE (P.c_pos hb)] with y hy
      exact (P.cinv_lt_iff hy.1 hb.le).mpr hy.2

/-- Nosal and Rocheteau (2011), Ch 4 (`u'(0)/c'(0) = ∞`): `u(q)/c(q) → ∞` as `q → 0⁺`. -/
theorem tendsto_u_div_c : Tendsto (fun q => P.u q / P.c q) (𝓝[>] 0) atTop := by
  have hc1 := P.c_pos (by norm_num : (0 : ℝ) < 1)
  refine tendsto_atTop_mono' _ ?_ (P.u_inada.atTop_div_const hc1)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with q hq
  have hq0 : 0 < q := hq.1
  have hc : P.c q / q ≤ P.c 1 / 1 := P.c_div_le_div hq0 hq.2.le
  rw [div_one] at hc
  have hcq := P.c_pos hq0
  have huq := P.u_pos hq0
  have heq : P.u q / P.c q = (P.u q / q) / (P.c q / q) := by field_simp
  rw [heq]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hc

/-- Nosal and Rocheteau (2011), Ch 4 (Inada condition for `u ∘ c⁻¹`): the secant slope
`u(c⁻¹(y))/y` tends to `∞` as `y → 0⁺`. -/
theorem tendsto_u_cinv_div : Tendsto (fun y => P.u (P.cinv y) / y) (𝓝[>] 0) atTop := by
  have h := P.tendsto_u_div_c.comp P.tendsto_cinv_nhdsGT
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  simp only [Function.comp_apply, P.c_cinv hy.le]

/-- Nosal and Rocheteau (2011), p. 16 and p. 17: differentiability of `u` and `c` on `(0, ∞)`
and the derivative form `u'(0⁺) = +∞` of the Inada condition (the `DMPrefs.Smooth` mixin). -/
structure Smooth where
  u_differentiableAt : ∀ q, 0 < q → DifferentiableAt ℝ P.u q
  c_differentiableAt : ∀ q, 0 < q → DifferentiableAt ℝ P.c q
  deriv_u_tendsto : Tendsto (deriv P.u) (𝓝[>] 0) atTop

/-- Nosal and Rocheteau (2011), p. 16: the book's assumption that `c` is strictly convex
(`c'' > 0`) and has `c'(0) = 0`, in secant form (the `DMPrefs.BookCost` mixin). -/
structure BookCost where
  c_strictConvexOn : StrictConvexOn ℝ (Set.Ici 0) P.c
  c_slope_tendsto : Tendsto (fun q => P.c q / q) (𝓝[>] 0) (𝓝 0)

variable {P}

/-- Nosal and Rocheteau (2011), p. 17: under `DMPrefs.Smooth`, the efficient quantity satisfies the
first-order condition `u'(q*) = c'(q*)`. -/
theorem Smooth.deriv_u_qstar (hS : P.Smooth) : deriv P.u P.qstar = deriv P.c P.qstar := by
  have hloc : IsLocalMax P.surplus P.qstar :=
    P.qstar_isMaxOn.isLocalMax (Ici_mem_nhds P.qstar_pos)
  have h0 := hloc.deriv_eq_zero
  have hd : deriv P.surplus P.qstar = deriv P.u P.qstar - deriv P.c P.qstar :=
    deriv_sub (hS.u_differentiableAt _ P.qstar_pos) (hS.c_differentiableAt _ P.qstar_pos)
  linarith

/-- Nosal and Rocheteau (2011), p. 17: under `DMPrefs.Smooth`, the first-order condition
characterises `q*`: for `q > 0`, `u'(q) = c'(q)` iff `q = q*` (the surplus is concave). -/
theorem Smooth.deriv_eq_iff (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    deriv P.u q = deriv P.c q ↔ q = P.qstar := by
  constructor
  · intro hfoc
    have hd : HasDerivAt P.surplus 0 q := by
      have := (hS.u_differentiableAt q hq).hasDerivAt.sub (hS.c_differentiableAt q hq).hasDerivAt
      rw [hfoc, sub_self] at this
      exact this
    refine P.qstar_unique hq.le (fun y (hy : 0 ≤ y) => ?_)
    change P.surplus y ≤ P.surplus q
    have hconc := P.surplus_strictConcaveOn.concaveOn
    rcases lt_trichotomy y q with h | h | h
    · have hs := hconc.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hq.le) h hd
      rw [slope_def_field] at hs
      have := (le_div_iff₀ (sub_pos.mpr h)).mp hs
      linarith
    · rw [h]
    · have hs := hconc.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hq.le) (Set.mem_Ici.mpr hy) h hd
      rw [slope_def_field] at hs
      have := (div_le_iff₀ (sub_pos.mpr h)).mp hs
      linarith
  · rintro rfl
    exact hS.deriv_u_qstar

/-- Nosal and Rocheteau (2011), p. 16: under `DMPrefs.Smooth`, `u'(q) > 0` for `q > 0`. -/
theorem Smooth.deriv_u_pos (hS : P.Smooth) {q : ℝ} (hq : 0 < q) : 0 < deriv P.u q := by
  have hs := P.u_strictConcaveOn.concaveOn.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hq.le)
    (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ q + 1)) (by linarith)
    (hS.u_differentiableAt q hq).hasDerivAt
  rw [slope_def_field] at hs
  have hlt := P.u_strictMonoOn (Set.mem_Ici.mpr hq.le)
    (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ q + 1)) (by linarith : q < q + 1)
  have : 0 < (P.u (q + 1) - P.u q) / (q + 1 - q) := div_pos (by linarith) (by linarith)
  linarith

/-- Nosal and Rocheteau (2011), p. 16: under `DMPrefs.Smooth`, `c'(q) ≥ c(q)/q > 0` for `q > 0`. -/
theorem Smooth.deriv_c_pos (hS : P.Smooth) {q : ℝ} (hq : 0 < q) : 0 < deriv P.c q := by
  have hs := P.c_convexOn.slope_le_of_hasDerivAt (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hq.le) hq (hS.c_differentiableAt q hq).hasDerivAt
  rw [slope_def_field, P.c_zero, sub_zero, sub_zero] at hs
  exact (div_pos (P.c_pos hq) hq).trans_le hs

/-- Nosal and Rocheteau (2011), p. 16: under `DMPrefs.Smooth`, `c'` is nondecreasing on `(0, ∞)`. -/
theorem Smooth.deriv_c_mono (hS : P.Smooth) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    deriv P.c x ≤ deriv P.c y := by
  rcases hxy.lt_or_eq with h | h
  · have hy : 0 < y := hx.trans h
    have h1 := P.c_convexOn.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hx.le)
      (Set.mem_Ici.mpr hy.le) h (hS.c_differentiableAt x hx).hasDerivAt
    have h2 := P.c_convexOn.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hx.le)
      (Set.mem_Ici.mpr hy.le) h (hS.c_differentiableAt y hy).hasDerivAt
    exact h1.trans h2
  · rw [h]

/-- Nosal and Rocheteau (2011), Ch 4: under `DMPrefs.Smooth`, `c⁻¹` has derivative `1/c'(c⁻¹(y))` at
every `y > 0`. -/
theorem Smooth.hasDerivAt_cinv (hS : P.Smooth) {y : ℝ} (hy : 0 < y) :
    HasDerivAt P.cinv (deriv P.c (P.cinv y))⁻¹ y := by
  have hq := P.cinv_pos hy
  refine HasDerivAt.of_local_left_inverse (P.cinv_continuousAt hy)
    (hS.c_differentiableAt _ hq).hasDerivAt (hS.deriv_c_pos hq).ne' ?_
  filter_upwards [Ioi_mem_nhds hy] with z (hz : 0 < z)
  exact P.c_cinv hz.le

/-- Nosal and Rocheteau (2011), Ch 3 (3.26) and Ch 4: under `DMPrefs.Smooth`, `(u ∘ c⁻¹)'(y) =
u'(c⁻¹(y))/c'(c⁻¹(y))` for `y > 0`. -/
theorem Smooth.hasDerivAt_u_cinv (hS : P.Smooth) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z => P.u (P.cinv z)) (deriv P.u (P.cinv y) / deriv P.c (P.cinv y)) y := by
  have h := (hS.u_differentiableAt _ (P.cinv_pos hy)).hasDerivAt.comp y (hS.hasDerivAt_cinv hy)
  rw [div_eq_mul_inv]
  exact h

/-- Nosal and Rocheteau (2011), Ch 4 (Inada condition for `u ∘ c⁻¹`): under `DMPrefs.Smooth`,
`(u ∘ c⁻¹)'(y) → ∞` as `y → 0⁺`. -/
theorem Smooth.tendsto_deriv_u_cinv (hS : P.Smooth) :
    Tendsto (deriv (fun z => P.u (P.cinv z))) (𝓝[>] 0) atTop := by
  have hc1 := hS.deriv_c_pos (by norm_num : (0 : ℝ) < 1)
  have hG : Tendsto (fun q => deriv P.u q / deriv P.c q) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ (hS.deriv_u_tendsto.atTop_div_const hc1)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1),
      hS.deriv_u_tendsto.eventually_gt_atTop 0] with q hq hu
    exact div_le_div_of_nonneg_left hu.le (hS.deriv_c_pos hq.1)
      (hS.deriv_c_mono hq.1 hq.2.le)
  refine (hG.comp P.tendsto_cinv_nhdsGT).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  exact (hS.hasDerivAt_u_cinv hy).deriv.symm

/-- Nosal and Rocheteau (2011), p. 16: the derivative form of the Inada condition implies the
secant form used in `DMPrefs`: if `f` is concave on `Set.Ici 0`, `f 0 = 0`, differentiable on
`(0, ∞)` and `f'(q) → ∞` as `q → 0⁺`, then `f(q)/q → ∞`. -/
theorem secant_tendsto_of_deriv_tendsto {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (h0 : f 0 = 0) (hd : ∀ q, 0 < q → DifferentiableAt ℝ f q)
    (ht : Tendsto (deriv f) (𝓝[>] 0) atTop) : Tendsto (fun q => f q / q) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
  have hs := hf.le_slope_of_hasDerivAt (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hq.le) hq
    (hd q hq).hasDerivAt
  rwa [slope_def_field, h0, sub_zero, sub_zero] at hs

/-- Nosal and Rocheteau (2011), p. 16: under `DMPrefs.BookCost`, `c(q)/q` is strictly increasing on
`(0, ∞)`. -/
theorem BookCost.c_div_lt_div (hB : P.BookCost) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    P.c x / x < P.c y / y := by
  have h := strictConcave_div_lt_div hB.c_strictConvexOn.neg (by simp [P.c_zero]) hx hxy
  simp only [Pi.neg_apply, neg_div] at h
  linarith

/-- Nosal and Rocheteau (2011), p. 16 and Ch 3 (3.26): under `DMPrefs.BookCost`, `c⁻¹` is strictly
concave on `Set.Ici 0`. -/
theorem BookCost.cinv_strictConcaveOn (hB : P.BookCost) :
    StrictConcaveOn ℝ (Set.Ici 0) P.cinv := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hne : P.cinv x ≠ P.cinv y := by
    intro h
    apply hxy
    rw [← P.c_cinv hx, ← P.c_cinv hy, h]
  have hz : 0 ≤ a * x + b * y := by positivity
  have hq : 0 ≤ a * P.cinv x + b * P.cinv y := by
    have := P.cinv_nonneg x; have := P.cinv_nonneg y; positivity
  have hconv := hB.c_strictConvexOn.2 (Set.mem_Ici.mpr (P.cinv_nonneg x))
    (Set.mem_Ici.mpr (P.cinv_nonneg y)) hne ha hb hab
  simp only [smul_eq_mul, P.c_cinv hx, P.c_cinv hy] at hconv
  rw [P.lt_cinv_iff hz hq]
  exact hconv

end DMPrefs

/-- Nosal and Rocheteau (2011), p. 16: a CM utility of consumption `v`, concave on `Set.Ici 0`,
with a consumption level `x* > 0` at which `v'(x*) = 1`. -/
structure CMUtility where
  v : ℝ → ℝ
  xstar : ℝ
  xstar_pos : 0 < xstar
  v_concaveOn : ConcaveOn ℝ (Set.Ici 0) v
  hasDerivAt_xstar : HasDerivAt v 1 xstar

/-- Nosal and Rocheteau (2011), p. 16: with CM utility `v(x) − y` and linear technology, the
consumption `x*` with `v'(x*) = 1` maximises `v(x) − x` over `x ≥ 0`. -/
theorem CMUtility.isMaxOn_xstar (V : CMUtility) :
    IsMaxOn (fun x => V.v x - x) (Set.Ici 0) V.xstar := by
  have hconc : ConcaveOn ℝ (Set.Ici 0) (fun x => V.v x - x) :=
    V.v_concaveOn.sub (convexOn_id (convex_Ici 0))
  have hd : HasDerivAt (fun x => V.v x - x) 0 V.xstar := by
    have := V.hasDerivAt_xstar.sub (hasDerivAt_id' V.xstar)
    rwa [sub_self] at this
  intro y (hy : 0 ≤ y)
  change V.v y - y ≤ V.v V.xstar - V.xstar
  have hx := V.xstar_pos
  rcases lt_trichotomy y V.xstar with h | h | h
  · have hs := hconc.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hx.le) h hd
    rw [slope_def_field] at hs
    have := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    linarith
  · rw [h]
  · have hs := hconc.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hy) h hd
    rw [slope_def_field] at hs
    have := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    linarith

/-- Nosal and Rocheteau (2011), p. 16: if `v` is strictly concave, `x*` is the unique maximiser of
`v(x) − x` over `x ≥ 0`. -/
theorem CMUtility.xstar_unique (V : CMUtility) (hv : StrictConcaveOn ℝ (Set.Ici 0) V.v) {x : ℝ}
    (hx : 0 ≤ x) (hmax : IsMaxOn (fun x => V.v x - x) (Set.Ici 0) x) : x = V.xstar := by
  by_contra hne
  have hs : StrictConcaveOn ℝ (Set.Ici 0) (fun x => V.v x - x) :=
    hv.sub_convexOn (convexOn_id (convex_Ici 0))
  have h1 := lt_of_isMaxOn_strictConcave hs V.isMaxOn_xstar (Set.mem_Ici.mpr V.xstar_pos.le)
    (Set.mem_Ici.mpr hx) hne
  have h2 : V.v V.xstar - V.xstar ≤ V.v x - x := hmax (Set.mem_Ici.mpr V.xstar_pos.le)
  linarith

/-- Nosal and Rocheteau (2011), p. 16: with `v(x) = x` (the book's choice) every consumption
level is optimal: `v(x) − x = 0` for all `x`, "no gain from producing the general good for
oneself". -/
theorem linear_cm_utility_indifferent (x : ℝ) : (fun z : ℝ => z) x - x = 0 := sub_self x

end NosalRocheteau.Environment.Prefs

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The book's functional forms as instances of the preferences

Nosal and Rocheteau (2011), Ch 1 p. 16 (the example DM utility) and the functional forms used
throughout the book (`u(q) = 2√q`, `c(q) = q` in Ch 9; `u(q) = q^(1−a)/(1−a)`,
`c(q) = q^(1+b)/(1+b)` in Ch 4, 6, 10–11). Each is a proved instance of `DMPrefs` (non-vacuity),
of the `DMPrefs.Smooth` mixin and, when `b > 0`, of the `DMPrefs.BookCost` mixin; the efficient
quantities are computed (`q* = 1` in both families, `q̄ = 4` for `2√q` and `q`).

Printed error (p. 16): the example `u(q) = (q + b)^(1−a) − b^(1−a)` lacks the factor `1/(1 − a)`:
for `a = 2`, `b = 1` it is decreasing (`printed_not_strictMono`). With the factor
(`correctedU`) it is increasing, but for `b > 0` its slope at `0` is finite, contradicting the
book's own `u'(0) = +∞` (`corrected_not_inada_a2`, `corrected_not_inada_half`); with `b = 0` and
`a ∈ (0, 1)` it is the power utility of `powerPrefs`. Also `c(q) = q` violates the book's `c'' > 0`
and `c'(0) = 0` (`sqrtLinear_not_slope_zero`), which is why those two are a separate mixin.
-/

namespace NosalRocheteau.Environment.Examples

open Filter Topology NosalRocheteau.Environment.Prefs

/-- Nosal and Rocheteau (2011), p. 16 (scaling of functional forms): a positive multiple of a
strictly concave function is strictly concave. -/
theorem strictConcaveOn_const_mul {s : Set ℝ} {f : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hf : StrictConcaveOn ℝ s f) : StrictConcaveOn ℝ s (fun x => k * f x) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have := hf.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at this ⊢
  nlinarith

/-- Nosal and Rocheteau (2011), p. 16 (scaling of functional forms): a positive multiple of a
convex function is convex. -/
theorem convexOn_const_mul {s : Set ℝ} {f : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hf : ConvexOn ℝ s f) : ConvexOn ℝ s (fun x => k * f x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  have := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at this ⊢
  nlinarith

/-- Nosal and Rocheteau (2011), p. 16 (scaling of functional forms): a positive multiple of a
strictly convex function is strictly convex. -/
theorem strictConvexOn_const_mul {s : Set ℝ} {f : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hf : StrictConvexOn ℝ s f) : StrictConvexOn ℝ s (fun x => k * f x) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have := hf.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at this ⊢
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 9 and passim: `√q → 0⁺` as `q → 0⁺`. -/
theorem tendsto_sqrt_nhdsGT : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact Real.sqrt_pos.mpr hx

/-- Nosal and Rocheteau (2011), Ch 9 (and Ch 4–11 examples): `u(q) = 2√q`, `c(q) = q` satisfy
assumption (A) of p. 16 in the form of `DMPrefs`. -/
noncomputable def sqrtLinear : DMPrefs where
  u q := 2 * Real.sqrt q
  c q := q
  u_zero := by simp
  c_zero := rfl
  u_strictMonoOn := by
    intro x (hx : 0 ≤ x) y _ hxy
    have := Real.sqrt_lt_sqrt hx hxy
    simp only
    linarith
  u_strictConcaveOn := strictConcaveOn_const_mul two_pos Real.strictConcaveOn_sqrt
  c_strictMonoOn := fun _ _ _ _ h => h
  c_convexOn := convexOn_id (convex_Ici 0)
  u_continuousOn := (continuous_const.mul Real.continuous_sqrt).continuousOn
  c_continuousOn := continuousOn_id
  u_inada := by
    have h := (tendsto_inv_nhdsGT_zero.comp tendsto_sqrt_nhdsGT).const_mul_atTop two_pos
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    have hs := Real.sqrt_pos.mpr hq
    have hqq := Real.mul_self_sqrt hq.le
    simp only [Function.comp_apply]
    field_simp
    linarith
  exists_crossing := ⟨4, by norm_num, by
    change (4 : ℝ) = 2 * Real.sqrt 4
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num⟩

/-- Nosal and Rocheteau (2011), Ch 9: with `u = 2√q` and `c = q`, `q* = 1`. -/
theorem sqrtLinear_qstar : sqrtLinear.qstar = 1 := by
  refine (sqrtLinear.qstar_unique zero_le_one (fun q (hq : 0 ≤ q) => ?_)).symm
  change 2 * Real.sqrt q - q ≤ 2 * Real.sqrt 1 - 1
  rw [Real.sqrt_one]
  have hqq := Real.sq_sqrt hq
  nlinarith [sq_nonneg (Real.sqrt q - 1)]

/-- Nosal and Rocheteau (2011), p. 16: with `u = 2√q` and `c = q`, `q̄ = 4`. -/
theorem sqrtLinear_qbar : sqrtLinear.qbar = 4 := by
  refine (sqrtLinear.qbar_unique (by norm_num) ?_).symm
  change (4 : ℝ) = 2 * Real.sqrt 4
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Nosal and Rocheteau (2011), p. 16–17: `u = 2√q`, `c = q` satisfy the `DMPrefs.Smooth` mixin
(`u'(q) = 1/√q → ∞`). -/
theorem sqrtLinear_smooth : sqrtLinear.Smooth where
  u_differentiableAt q hq :=
    (HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt hq.ne')).differentiableAt
  c_differentiableAt _ _ := differentiableAt_id
  deriv_u_tendsto := by
    have h := tendsto_inv_nhdsGT_zero.comp tendsto_sqrt_nhdsGT
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    have hd := HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt hq.ne')
    have hd' : HasDerivAt sqrtLinear.u (2 * (1 / (2 * Real.sqrt q))) q := hd
    rw [hd'.deriv]
    have hs := (Real.sqrt_pos.mpr hq).ne'
    simp only [Function.comp_apply]
    field_simp

/-- Nosal and Rocheteau (2011), p. 16: `c(q) = q` violates the book's `c'(0) = 0` (and `c'' > 0`):
its secant slope `c(q)/q` does not tend to `0`, so `c = q` is not a `DMPrefs.BookCost` instance. -/
theorem sqrtLinear_not_slope_zero :
    ¬ Tendsto (fun q => sqrtLinear.c q / q) (𝓝[>] 0) (𝓝 0) := by
  intro h
  have h1 : Tendsto (fun q => sqrtLinear.c q / q) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    change 1 = q / q
    rw [div_self hq.ne']
  have := tendsto_nhds_unique h1 h
  norm_num at this

/-- Nosal and Rocheteau (2011), Ch 4, 6, 10–11: `u(q) = q^(1−a)/(1−a)` with `a ∈ (0, 1)` and
`c(q) = q^(1+b)/(1+b)` with `b ≥ 0` satisfy assumption (A) as `DMPrefs`
(`b = 0` gives `c(q) = q`). -/
noncomputable def powerPrefs (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b) : DMPrefs where
  u q := (1 - a)⁻¹ * q ^ (1 - a)
  c q := (1 + b)⁻¹ * q ^ (1 + b)
  u_zero := by simp [Real.zero_rpow (by linarith : (1 - a) ≠ 0)]
  c_zero := by simp [Real.zero_rpow (by linarith : (1 + b) ≠ 0)]
  u_strictMonoOn := by
    intro x (hx : 0 ≤ x) y _ hxy
    have := Real.rpow_lt_rpow hx hxy (by linarith : (0 : ℝ) < 1 - a)
    have hk : 0 < (1 - a)⁻¹ := inv_pos.mpr (by linarith)
    exact mul_lt_mul_of_pos_left this hk
  u_strictConcaveOn := strictConcaveOn_const_mul (inv_pos.mpr (by linarith))
    (Real.strictConcaveOn_rpow (by linarith) (by linarith))
  c_strictMonoOn := by
    intro x (hx : 0 ≤ x) y _ hxy
    have := Real.rpow_lt_rpow hx hxy (by linarith : (0 : ℝ) < 1 + b)
    have hk : 0 < (1 + b)⁻¹ := inv_pos.mpr (by linarith)
    exact mul_lt_mul_of_pos_left this hk
  c_convexOn := convexOn_const_mul (inv_pos.mpr (by linarith)) (convexOn_rpow (by linarith))
  u_continuousOn :=
    (continuous_const.mul (Real.continuous_rpow_const (by linarith))).continuousOn
  c_continuousOn :=
    (continuous_const.mul (Real.continuous_rpow_const (by linarith))).continuousOn
  u_inada := by
    have h := (tendsto_rpow_neg_nhdsGT_zero (by linarith : -a < 0)).const_mul_atTop
      (inv_pos.mpr (by linarith : (0 : ℝ) < 1 - a))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    have := Real.rpow_sub_one hq.ne' (1 - a)
    rw [show (1 - a) - 1 = -a by ring] at this
    rw [this, mul_div_assoc]
  exists_crossing := by
    have hab : 0 < a + b := by linarith
    have hr : 0 < (1 + b) / (1 - a) := div_pos (by linarith) (by linarith)
    set qb := ((1 + b) / (1 - a)) ^ (a + b)⁻¹ with hqb
    have hqb0 : 0 < qb := Real.rpow_pos_of_pos hr _
    refine ⟨qb, hqb0, ?_⟩
    have hpow : qb ^ (a + b) = (1 + b) / (1 - a) := Real.rpow_inv_rpow hr.le hab.ne'
    have hsplit : qb ^ (1 + b) = qb ^ (1 - a) * qb ^ (a + b) := by
      rw [← Real.rpow_add hqb0]; ring_nf
    change (1 + b)⁻¹ * qb ^ (1 + b) = (1 - a)⁻¹ * qb ^ (1 - a)
    rw [hsplit, hpow]
    have h1 : (1 : ℝ) - a ≠ 0 := by linarith
    have h2 : (1 : ℝ) + b ≠ 0 := by linarith
    field_simp

/-- Nosal and Rocheteau (2011), Ch 4 (power utility): `u(q) = q^(1−a)/(1−a)` has derivative
`q^(−a)` at every `q > 0`. -/
theorem powerPrefs_hasDerivAt_u {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b) {q : ℝ}
    (hq : 0 < q) : HasDerivAt (powerPrefs a b ha0 ha1 hb).u (q ^ (-a)) q := by
  have h := HasDerivAt.const_mul (1 - a)⁻¹
    (Real.hasDerivAt_rpow_const (p := 1 - a) (Or.inl hq.ne'))
  have h1 : (1 : ℝ) - a ≠ 0 := by linarith
  have h' : HasDerivAt (powerPrefs a b ha0 ha1 hb).u
      ((1 - a)⁻¹ * ((1 - a) * q ^ (1 - a - 1))) q := h
  convert h' using 1
  rw [show (1 - a) - 1 = -a by ring]
  field_simp

/-- Nosal and Rocheteau (2011), Ch 4 (power cost): `c(q) = q^(1+b)/(1+b)` has derivative `q^b`
at every `q > 0`. -/
theorem powerPrefs_hasDerivAt_c {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b) {q : ℝ}
    (hq : 0 < q) : HasDerivAt (powerPrefs a b ha0 ha1 hb).c (q ^ b) q := by
  have h := HasDerivAt.const_mul (1 + b)⁻¹
    (Real.hasDerivAt_rpow_const (p := 1 + b) (Or.inl hq.ne'))
  have h1 : (1 : ℝ) + b ≠ 0 := by linarith
  have h' : HasDerivAt (powerPrefs a b ha0 ha1 hb).c
      ((1 + b)⁻¹ * ((1 + b) * q ^ (1 + b - 1))) q := h
  convert h' using 1
  rw [show (1 + b) - 1 = b by ring]
  field_simp

/-- Nosal and Rocheteau (2011), p. 16–17: the power family satisfies the `DMPrefs.Smooth` mixin
(`u'(q) = q^(−a) → ∞`). -/
theorem powerPrefs_smooth (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b) :
    (powerPrefs a b ha0 ha1 hb).Smooth where
  u_differentiableAt _ hq := (powerPrefs_hasDerivAt_u ha0 ha1 hb hq).differentiableAt
  c_differentiableAt _ hq := (powerPrefs_hasDerivAt_c ha0 ha1 hb hq).differentiableAt
  deriv_u_tendsto := by
    refine (tendsto_rpow_neg_nhdsGT_zero (by linarith : -a < 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    exact (powerPrefs_hasDerivAt_u ha0 ha1 hb hq).deriv.symm

/-- Nosal and Rocheteau (2011), p. 17: for the power family, `u'(1) = c'(1) = 1`, so `q* = 1`. -/
theorem powerPrefs_qstar {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b) :
    (powerPrefs a b ha0 ha1 hb).qstar = 1 := by
  refine (((powerPrefs_smooth a b ha0 ha1 hb).deriv_eq_iff one_pos).mp ?_).symm
  rw [(powerPrefs_hasDerivAt_u ha0 ha1 hb one_pos).deriv,
    (powerPrefs_hasDerivAt_c ha0 ha1 hb one_pos).deriv, Real.one_rpow, Real.one_rpow]

/-- Nosal and Rocheteau (2011), p. 16: for `b > 0` the power cost satisfies the book's `c'' > 0`
and `c'(0) = 0` (the `DMPrefs.BookCost` mixin). -/
theorem powerPrefs_bookCost (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) :
    (powerPrefs a b ha0 ha1 hb.le).BookCost where
  c_strictConvexOn := strictConvexOn_const_mul (inv_pos.mpr (by linarith))
    (strictConvexOn_rpow (by linarith))
  c_slope_tendsto := by
    have hc : Tendsto (fun q : ℝ => (1 + b)⁻¹ * q ^ b) (𝓝 0) (𝓝 ((1 + b)⁻¹ * 0 ^ b)) :=
      ((continuous_const.mul (Real.continuous_rpow_const hb.le)).tendsto 0)
    rw [Real.zero_rpow hb.ne', mul_zero] at hc
    refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    have := Real.rpow_sub_one hq.ne' (1 + b)
    rw [show (1 + b) - 1 = b by ring] at this
    change (1 + b)⁻¹ * q ^ b = (1 + b)⁻¹ * q ^ (1 + b) / q
    rw [this, mul_div_assoc]

/-- Nosal and Rocheteau (2011), p. 16: a CM utility instance, `v(x) = 2√x` with `x* = 1`
(`v'(1) = 1`). -/
noncomputable def sqrtCM : CMUtility where
  v x := 2 * Real.sqrt x
  xstar := 1
  xstar_pos := one_pos
  v_concaveOn := (strictConcaveOn_const_mul two_pos Real.strictConcaveOn_sqrt).concaveOn
  hasDerivAt_xstar := by
    have h := HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0))
    rw [Real.sqrt_one] at h
    convert h using 1
    norm_num

/-- Nosal and Rocheteau (2011), p. 16, the example DM utility as printed:
`u(q) = (q + b)^(1−a) − b^(1−a)`. -/
noncomputable def printedU (a b q : ℝ) : ℝ := (q + b) ^ (1 - a) - b ^ (1 - a)

/-- Nosal and Rocheteau (2011), p. 16, the example DM utility with the missing normalisation:
`u(q) = [(q + b)^(1−a) − b^(1−a)]/(1 − a)`. -/
noncomputable def correctedU (a b q : ℝ) : ℝ := ((q + b) ^ (1 - a) - b ^ (1 - a)) / (1 - a)

/-- Nosal and Rocheteau (2011), p. 16 (printed error): for `a = 2`, `b = 1` the printed utility
`(q + 1)^(−1) − 1` has `u(1) = −1/2 < 0 = u(0)`: it is decreasing, not increasing. -/
theorem printed_not_strictMono :
    printedU 2 1 1 = -1 / 2 ∧ ¬ StrictMonoOn (printedU 2 1) (Set.Ici 0) := by
  have h1 : printedU 2 1 1 = -1 / 2 := by
    unfold printedU
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    norm_num
  refine ⟨h1, fun hm => ?_⟩
  have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_lt_one
  rw [h1] at this
  unfold printedU at this
  simp at this
  linarith

/-- Nosal and Rocheteau (2011), p. 16 (corrected form): for `a = 2`, `b = 1` the normalised
utility is `q/(q + 1)` on `ℝ₊`. -/
theorem correctedU_two_one {q : ℝ} (hq : 0 ≤ q) : correctedU 2 1 q = q / (q + 1) := by
  unfold correctedU
  have hq1 : q + 1 ≠ 0 := by linarith
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 16 (corrected form): with the factor `1/(1 − a)` the example
is strictly increasing for `a = 2`, `b = 1`. -/
theorem corrected_strictMono_a2 : StrictMonoOn (correctedU 2 1) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rw [correctedU_two_one hx, correctedU_two_one hy, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 16 (printed error, `b > 0`): for `a = 2`, `b = 1` the
corrected utility has `u(q)/q = 1/(q + 1) ≤ 1`, so `u'(0) = +∞` fails. -/
theorem corrected_not_inada_a2 :
    ¬ Tendsto (fun q => correctedU 2 1 q / q) (𝓝[>] 0) atTop := by
  intro h
  have hb : ∀ᶠ q in 𝓝[>] (0 : ℝ), correctedU 2 1 q / q ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    rw [correctedU_two_one hq.le, div_div, div_le_one (by positivity)]
    nlinarith
  obtain ⟨q, h1, h2⟩ := ((h.eventually_gt_atTop 1).and hb).exists
  linarith

/-- Nosal and Rocheteau (2011), p. 16 (printed error, `b > 0` even with `a ∈ (0, 1)`): for
`a = 1/2`, `b = 1` the corrected utility `2(√(q + 1) − 1)` has `u(q)/q ≤ 1`, so `u'(0) = +∞`
fails: "b > 0 but small" contradicts the book's own assumption. -/
theorem corrected_not_inada_half :
    ¬ Tendsto (fun q => correctedU (1 / 2) 1 q / q) (𝓝[>] 0) atTop := by
  intro h
  have hb : ∀ᶠ q in 𝓝[>] (0 : ℝ), correctedU (1 / 2) 1 q / q ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    unfold correctedU
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.one_rpow, ← Real.sqrt_eq_rpow,
      div_le_one hq]
    have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ q + 1)
    nlinarith [sq_nonneg (Real.sqrt (q + 1) - 1)]
  obtain ⟨q, h1, h2⟩ := ((h.eventually_gt_atTop 1).and hb).exists
  linarith

/-- Nosal and Rocheteau (2011), p. 16–17: with `b = 0` the corrected example is the power utility
`q^(1−a)/(1−a)` of `powerPrefs` (which satisfies all of (A) for `a ∈ (0, 1)`). -/
theorem correctedU_b_zero {a : ℝ} (ha1 : a < 1) (q : ℝ) :
    correctedU a 0 q = (1 - a)⁻¹ * q ^ (1 - a) := by
  unfold correctedU
  rw [Real.zero_rpow (by linarith : (1 - a) ≠ 0), add_zero, sub_zero, div_eq_inv_mul]

end NosalRocheteau.Environment.Examples

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Time, discounting and matching

Nosal and Rocheteau (2011), Chapter 1, Section 1.1, pp. 14–15: discrete time, discount factor
`β ∈ (0, 1)` between the night and the next day, `r = β⁻¹ − 1`, and the matching probability
`σ ∈ (0, 1]` in the DM.

Also the algebra reused by later chapters: the factor `σ/(r + σ)` of the incentive-feasible
sets of Ch 2 (2.24) and Ch 3 (3.7)–(3.8), with its range and comparative statics; the
equivalence of the one-shot-deviation inequality `y ≤ β σ (s − y)/(1 − β)` with
`y ≤ σ s/(r + σ)`; stationary values `V = s + βV`, unique among bounded solutions of the
recursion `V_t = s + β V_{t+1}`; and the 2×2 partnership system of Ch 2 (2.31)–(2.32) with its
determinant and closed forms (2.50)–(2.53).
-/

namespace NosalRocheteau.Environment.Env

open Filter Topology

/-- Nosal and Rocheteau (2011), pp. 14–15: the discount factor `β ∈ (0, 1)` and the DM matching
probability `σ ∈ (0, 1]`. -/
structure EnvParams where
  beta : ℝ
  sigma : ℝ
  beta_pos : 0 < beta
  beta_lt_one : beta < 1
  sigma_pos : 0 < sigma
  sigma_le_one : sigma ≤ 1

/-- Nosal and Rocheteau (2011), p. 15: the rate of time preference `r = β⁻¹ − 1` as a function
of `β`. -/
noncomputable def rate (β : ℝ) : ℝ := β⁻¹ - 1

/-- Nosal and Rocheteau (2011), p. 15: `r > 0` for `β ∈ (0, 1)`. -/
theorem rate_pos {β : ℝ} (h0 : 0 < β) (h1 : β < 1) : 0 < rate β := by
  unfold rate
  rw [sub_pos]
  exact one_lt_inv_iff₀.mpr ⟨h0, h1⟩

/-- Nosal and Rocheteau (2011), p. 15: `β = 1/(1 + r)`. -/
theorem beta_eq_inv {β : ℝ} (h0 : 0 < β) : β = 1 / (1 + rate β) := by
  unfold rate
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 15: `β/(1 − β) = 1/r`. -/
theorem beta_div_one_sub {β : ℝ} (h0 : 0 < β) (h1 : β < 1) : β / (1 - β) = 1 / rate β := by
  unfold rate
  have : (1 : ℝ) - β ≠ 0 := by linarith
  field_simp

/-- Nosal and Rocheteau (2011), p. 15: `(1 − β)/β = r`. -/
theorem one_sub_div_beta {β : ℝ} (h0 : 0 < β) : (1 - β) / β = rate β := by
  unfold rate
  field_simp

/-- Nosal and Rocheteau (2011), Ch 2 (2.24) and Ch 3 (3.7): `0 < σ/(r + σ)`. -/
theorem sigma_div_pos {r σ : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ) : 0 < σ / (r + σ) := by positivity

/-- Nosal and Rocheteau (2011), Ch 2 (2.24) and Ch 3 (3.7): `σ/(r + σ) < 1` when `r > 0`. -/
theorem sigma_div_lt_one {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) : σ / (r + σ) < 1 := by
  rw [div_lt_one (by linarith)]
  linarith

/-- Nosal and Rocheteau (2011), Ch 2 p. 35: `σ/(r + σ)` is strictly increasing in `σ > 0`
(`r > 0`). -/
theorem sigma_div_strictMonoOn {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun σ => σ / (r + σ)) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  simp only
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 2 p. 35: `σ/(r + σ)` is strictly decreasing in `r ≥ 0`
(`σ > 0`). -/
theorem sigma_div_strictAntiOn {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (fun r => σ / (r + σ)) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  simp only
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 2 p. 35 (patient limit): `σ/(r + σ) → 1` as `r → 0⁺`. -/
theorem tendsto_sigma_div {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun r => σ / (r + σ)) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun r => σ / (r + σ)) (𝓝 0) (𝓝 (σ / (0 + σ))) :=
    tendsto_const_nhds.div (tendsto_id.add tendsto_const_nhds) (by linarith)
  rw [zero_add, div_self hσ.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- Nosal and Rocheteau (2011), Ch 2 (2.24) and Ch 3 (3.7): in terms of `β`,
`σ/(r + σ) = βσ/(1 − β + βσ)`. -/
theorem sigma_div_eq_beta {β σ : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    σ / (rate β + σ) = β * σ / (1 - β + β * σ) := by
  unfold rate
  have : 0 < 1 - β + β * σ := by nlinarith
  field_simp

/-- Nosal and Rocheteau (2011), Ch 2 (2.21)–(2.24) and Ch 3 (3.5)–(3.7): the one-shot-deviation
constraint `y ≤ β V` with the stationary value `V = σ (s − y)/(1 − β)` is equivalent to
`y ≤ σ/(r + σ) · s`. -/
theorem le_beta_value_iff {β σ s y : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    y ≤ β * (σ * (s - y) / (1 - β)) ↔ y ≤ σ / (rate β + σ) * s := by
  rw [sigma_div_eq_beta h0 h1 hσ]
  have hb : 0 < 1 - β := by linarith
  have hd : 0 < 1 - β + β * σ := by nlinarith
  rw [mul_div_assoc', le_div_iff₀ hb, div_mul_eq_mul_div, le_div_iff₀ hd]
  constructor <;> intro h <;> nlinarith

/-- Nosal and Rocheteau (2011), Ch 2 (2.1)–(2.2), Ch 3 (3.1)–(3.2): a stationary value satisfies
`V = s + βV` iff `V = s/(1 − β)`. -/
theorem stationary_value_iff {β s V : ℝ} (h1 : β < 1) : V = s + β * V ↔ V = s / (1 - β) := by
  have hb : (1 : ℝ) - β ≠ 0 := by linarith
  rw [eq_div_iff hb]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), Ch 2 (2.1)–(2.2): the constant sequence `s/(1 − β)` solves the
recursion `V_t = s + β V_{t+1}`. -/
theorem const_solves_recursion {β s : ℝ} (h1 : β < 1) (t : ℕ) :
    (fun _ : ℕ => s / (1 - β)) t = s + β * (fun _ : ℕ => s / (1 - β)) (t + 1) :=
  (stationary_value_iff h1).mpr rfl

/-- Nosal and Rocheteau (2011), Ch 2 (2.1)–(2.2) and Ch 3 (3.1)–(3.2): the stationary value is
the unique bounded solution of `V_t = s + β V_{t+1}` for `β ∈ [0, 1)`. -/
theorem bounded_recursion_eq {β s : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (V : ℕ → ℝ)
    (hrec : ∀ t, V t = s + β * V (t + 1)) (hbdd : ∃ B, ∀ t, |V t| ≤ B) (t : ℕ) :
    V t = s / (1 - β) := by
  obtain ⟨B, hB⟩ := hbdd
  set D : ℕ → ℝ := fun t => V t - s / (1 - β) with hD
  have hb : (1 : ℝ) - β ≠ 0 := by linarith
  have hstep : ∀ t, D t = β * D (t + 1) := by
    intro t
    simp only [hD]
    rw [hrec t]
    field_simp
    ring
  have hpow : ∀ n t, D t = β ^ n * D (t + n) := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [ih t, hstep (t + n), pow_succ, ← add_assoc]
      ring
  set K := B + |s / (1 - β)|
  have hDb : ∀ t, |D t| ≤ K := fun t => by
    simp only [hD]
    exact (abs_sub _ _).trans (by linarith [hB t])
  have hle : ∀ n : ℕ, |D t| ≤ β ^ n * K := by
    intro n
    rw [hpow n t, abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
    exact mul_le_mul_of_nonneg_left (hDb _) (pow_nonneg h0 n)
  have hlim : Tendsto (fun n : ℕ => β ^ n * K) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const K
    rwa [zero_mul] at this
  have hzero : |D t| ≤ 0 := ge_of_tendsto' hlim hle
  have : D t = 0 := abs_nonpos_iff.mp hzero
  simp only [hD] at this
  linarith

/-- Nosal and Rocheteau (2011), Ch 2 appendix p. 46: the determinant of the partnership system
(2.31)–(2.32), `Δ = [1 − (1 − λ)β][1 − (1 − σ)β] − σλβ = (1 − β)[1 − (1 − σ)(1 − λ)β]`. -/
theorem partnership_det (β σ l : ℝ) :
    Matrix.det !![1 - (1 - l) * β, -(l * β); -σ, 1 - (1 - σ) * β] =
      (1 - β) * (1 - (1 - σ) * (1 - l) * β) := by
  rw [Matrix.det_fin_two_of]
  ring

/-- Nosal and Rocheteau (2011), Ch 2 appendix p. 46: `Δ ∈ (0, 1)` for `β ∈ (0, 1)` and
`σ, λ ∈ [0, 1]`; the positivity half. -/
theorem partnership_det_pos {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : 0 < (1 - β) * (1 - (1 - σ) * (1 - l) * β) := by
  have hm : 0 ≤ (1 - σ) * (1 - l) := mul_nonneg (by linarith) (by linarith)
  have hm1 : (1 - σ) * (1 - l) ≤ 1 := by nlinarith
  have : (1 - σ) * (1 - l) * β < 1 := by nlinarith
  exact mul_pos (by linarith) (by linarith)

/-- Nosal and Rocheteau (2011), Ch 2 appendix p. 46: `Δ ∈ (0, 1)`; the upper half. -/
theorem partnership_det_lt_one {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : (1 - β) * (1 - (1 - σ) * (1 - l) * β) < 1 := by
  have hp := partnership_det_pos h0 h1 hσ0 hσ1 hl0 hl1
  have hm : 0 ≤ (1 - σ) * (1 - l) * β := by
    have := mul_nonneg (sub_nonneg.mpr hσ1) (sub_nonneg.mpr hl1); positivity
  have : 0 < 1 - (1 - σ) * (1 - l) * β := by
    by_contra h
    push Not at h
    nlinarith
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 2 (2.31)–(2.34) and appendix (2.50)–(2.53): the partnership
system `V_e = s + λβV_u + (1 − λ)βV_e`, `V_u = σV_e + (1 − σ)βV_u` holds iff
`V_e = [1 − (1 − σ)β] s/Δ` and `V_u = σ s/Δ`, `Δ = (1 − β)[1 − (1 − σ)(1 − λ)β]` (for buyers
`s = u(q) − y`, for sellers `s = −c(q) + y`). -/
theorem partnership_values_iff {β σ l s Ve Vu : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (Ve = s + l * β * Vu + (1 - l) * β * Ve ∧ Vu = σ * Ve + (1 - σ) * β * Vu) ↔
      (Ve = (1 - (1 - σ) * β) * s / ((1 - β) * (1 - (1 - σ) * (1 - l) * β)) ∧
        Vu = σ * s / ((1 - β) * (1 - (1 - σ) * (1 - l) * β))) := by
  have hD := (partnership_det_pos h0 h1 hσ0 hσ1 hl0 hl1).ne'
  constructor
  · rintro ⟨e1, e2⟩
    constructor
    · rw [eq_div_iff hD]
      linear_combination (1 - (1 - σ) * β) * e1 + l * β * e2
    · rw [eq_div_iff hD]
      linear_combination σ * e1 + (1 - (1 - l) * β) * e2
  · rintro ⟨e1, e2⟩
    have f1 : Ve * ((1 - β) * (1 - (1 - σ) * (1 - l) * β)) = (1 - (1 - σ) * β) * s := by
      rw [e1, div_mul_cancel₀ _ hD]
    have f2 : Vu * ((1 - β) * (1 - (1 - σ) * (1 - l) * β)) = σ * s := by
      rw [e2, div_mul_cancel₀ _ hD]
    constructor
    · apply mul_right_cancel₀ hD
      linear_combination (1 - (1 - l) * β) * f1 - l * β * f2
    · apply mul_right_cancel₀ hD
      linear_combination (1 - (1 - σ) * β) * f2 - σ * f1

namespace EnvParams

variable (E : EnvParams)

/-- Nosal and Rocheteau (2011), p. 15: the rate of time preference `r = β⁻¹ − 1` of an
environment. -/
noncomputable def r : ℝ := rate E.beta

/-- Nosal and Rocheteau (2011), p. 15: `r > 0`. -/
theorem r_pos : 0 < E.r := rate_pos E.beta_pos E.beta_lt_one

/-- Nosal and Rocheteau (2011), Ch 2 (2.24) and Ch 3 (3.8): the factor `σ/(r + σ)` of the
incentive-feasible sets. -/
noncomputable def kPR : ℝ := E.sigma / (E.r + E.sigma)

/-- Nosal and Rocheteau (2011), Ch 2 (2.24) and Ch 3 (3.8): `σ/(r + σ) ∈ (0, 1)`. -/
theorem kPR_mem_Ioo : E.kPR ∈ Set.Ioo 0 1 :=
  ⟨sigma_div_pos E.r_pos.le E.sigma_pos, sigma_div_lt_one E.r_pos E.sigma_pos⟩

end EnvParams

end NosalRocheteau.Environment.Env

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Incentive-feasible allocation sets

Nosal and Rocheteau (2011): the sets `{(q, y) ∈ ℝ²₊ : c(q) ≤ y ≤ k u(q)}` that recur as the
incentive-feasible sets `A^C` (Ch 2 (2.5), `k = 1`), `A^PR` (Ch 2 (2.24), `k = σ/(r + σ)`),
`A^R` (Ch 2 (2.46), `k = β(1 − λ)(1 − σ)`) and `A^M` (Ch 3 (3.8), `k = σ/(r + σ)`), built on the
preferences of Chapter 1, p. 16. General facts: monotone in `k`; contain an allocation with
`q = q*` iff `c(q*) ≤ k u(q*)`; strictly larger than autarky `{(0, 0)}` iff `k > 0`; contain
allocations strictly preferred to autarky by both parties when `0 < k ≤ 1`.
-/

namespace NosalRocheteau.Environment.Allocations

open NosalRocheteau.Environment.Prefs

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), Ch 2 (2.5), (2.24), (2.46) and Ch 3 (3.8): the allocation set
`{(q, y) : q ≥ 0, c(q) ≤ y ≤ k u(q)}`. -/
def allocSet (k : ℝ) : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ P.c x.1 ≤ x.2 ∧ x.2 ≤ k * P.u x.1}

/-- Nosal and Rocheteau (2011), Ch 2 p. 35 (comparative statics of `A^PR`): the allocation set
is monotone in `k ≥ 0`. -/
theorem allocSet_mono {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) : allocSet P k₁ ⊆ allocSet P k₂ := by
  rintro ⟨q, y⟩ ⟨hq, hc, hu⟩
  exact ⟨hq, hc, hu.trans (mul_le_mul_of_nonneg_right hk (P.u_nonneg hq))⟩

/-- Nosal and Rocheteau (2011), Ch 2 p. 23 and Ch 3 p. 51: autarky `(0, 0)` is always in the
allocation set. -/
theorem zero_mem_allocSet (k : ℝ) : ((0 : ℝ), (0 : ℝ)) ∈ allocSet P k := by
  refine ⟨le_rfl, ?_, ?_⟩ <;> simp [P.c_zero, P.u_zero]

/-- Nosal and Rocheteau (2011), Ch 2 (2.25), (2.47) and Ch 3 (3.29): the set contains an
allocation with `q = q*` iff `c(q*) ≤ k u(q*)`. -/
theorem exists_qstar_mem_iff (k : ℝ) :
    (∃ y, (P.qstar, y) ∈ allocSet P k) ↔ P.c P.qstar ≤ k * P.u P.qstar := by
  constructor
  · rintro ⟨y, _, hc, hu⟩
    exact hc.trans hu
  · intro h
    exact ⟨P.c P.qstar, P.qstar_pos.le, le_rfl, h⟩

/-- Nosal and Rocheteau (2011), Ch 2 p. 25: with `k = 1` (`A^C`), `{q*} × [c(q*), u(q*)]` is
contained in the allocation set. -/
theorem qstar_mem_allocSet_one {y : ℝ} (h1 : P.c P.qstar ≤ y) (h2 : y ≤ P.u P.qstar) :
    (P.qstar, y) ∈ allocSet P 1 :=
  ⟨P.qstar_pos.le, h1, by rwa [one_mul]⟩

/-- Nosal and Rocheteau (2011), Ch 2 p. 42 and Ch 3 p. 51: for `k ≤ 0` the allocation set is
autarky `{(0, 0)}`. -/
theorem allocSet_eq_singleton {k : ℝ} (hk : k ≤ 0) : allocSet P k = {((0 : ℝ), (0 : ℝ))} := by
  ext ⟨q, y⟩
  simp only [Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hq, hc, hu⟩
    have h1 : k * P.u q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk (P.u_nonneg hq)
    have hy : y = 0 := le_antisymm (hu.trans h1) ((P.c_nonneg hq).trans hc)
    have hcq : P.c q ≤ 0 := hy ▸ hc
    have hq0 : q = 0 := by
      by_contra hne
      exact absurd hcq (not_le.mpr (P.c_pos (lt_of_le_of_ne hq (Ne.symm hne))))
    exact ⟨hq0, hy⟩
  · rintro ⟨rfl, rfl⟩
    exact zero_mem_allocSet P k

/-- Nosal and Rocheteau (2011), Ch 3 p. 51 ("money is essential"): the allocation set strictly
contains autarky iff `k > 0`. -/
theorem singleton_ssubset_allocSet_iff (k : ℝ) :
    {((0 : ℝ), (0 : ℝ))} ⊂ allocSet P k ↔ 0 < k := by
  constructor
  · intro h
    by_contra hk
    push Not at hk
    rw [allocSet_eq_singleton P hk] at h
    exact h.ne rfl
  · intro hk
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.singleton_subset_iff.mpr (zero_mem_allocSet P k),
      fun h => ?_⟩
    obtain ⟨q, hq, hlt⟩ := P.exists_c_lt_mul_u hk
    have hmem : (q, P.c q) ∈ allocSet P k := ⟨hq.le, le_rfl, hlt.le⟩
    rw [← h] at hmem
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    exact hq.ne' hmem.1

/-- Nosal and Rocheteau (2011), Ch 3 p. 51: for `0 < k ≤ 1` the allocation set contains an
allocation that both the buyer (`u(q) − y > 0`) and the seller (`y − c(q) > 0`) strictly prefer
to autarky. -/
theorem exists_pareto_improving {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    ∃ x ∈ allocSet P k, 0 < P.u x.1 - x.2 ∧ 0 < x.2 - P.c x.1 := by
  obtain ⟨q, hq, hlt⟩ := P.exists_c_lt_mul_u hk
  have hu := P.u_pos hq
  refine ⟨(q, (P.c q + k * P.u q) / 2), ⟨hq.le, by simp only; linarith, by simp only; linarith⟩,
    ?_, ?_⟩
  · simp only
    nlinarith
  · simp only
    linarith

/-- Nosal and Rocheteau (2011), Ch 2 (2.24) and Ch 3 (3.8): when `c = k u` has a positive root,
the quantities supported by the allocation set are exactly `[0, q̂(k)]`. -/
theorem fst_image_allocSet {k : ℝ} (h : ∃ q, 0 < q ∧ P.c q = k * P.u q) :
    Prod.fst '' allocSet P k = Set.Icc 0 (P.qhat k) := by
  rw [← P.setOf_c_le_mul_u h]
  ext q
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨q', y⟩, ⟨hq, hc, hu⟩, rfl⟩
    exact ⟨hq, hc.trans hu⟩
  · rintro ⟨hq, hle⟩
    exact ⟨(q, P.c q), ⟨hq, le_rfl, hle⟩, rfl⟩

end NosalRocheteau.Environment.Allocations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The linear CM value function

Nosal and Rocheteau (2011), Ch 1 p. 15–17 (quasi-linear CM preferences `x − y`, "no wealth
effects") and the lemma used in almost every chapter: Ch 3 (3.9)–(3.12), pp. 53–54, and Ch 4
(4.1)–(4.4), pp. 62–63. An agent enters the CM with holdings `a`, chooses next holdings `a' ∈ H`,
consumption `x` and work `y` subject to `x + ω(a') = y + ω(a)`, where `ω` values holdings at CM
prices (`ω(m) = φ m` for money, `ω(a) = Σ_j φ_j a_j` for several assets, Ch 10–11), and gets
`x − y + β V(a')`. Then `W(a) = ω(a) + sup_{a' ∈ H} [−ω(a') + β V(a')]`: the CM value is affine in
wealth, and the set of optimal `a'` does not depend on `a`.

The book takes `x, y` unrestricted (Ch 3) while Ch 1 p. 15 says `x, y ∈ ℝ₊`. With linear
utility the sign restriction is harmless: the value sets coincide (`cmValuesNonneg_eq`). What the
book silently assumes is that work is not bounded above: with `0 ≤ y ≤ ȳ` the value is affine
only where the optimal `a'` is affordable, `ω(a*) − ω(a) ≤ ȳ` (`cmValuesLab`, `Wlab_eq`), and
`Wlab_not_affine` is a counterexample when this interiority fails. The book's suprema over `ℕ`
(Ch 3) and `ℝ₊` (Ch 4) are attained when `φ > 0` and `V` is bounded above (continuous for `ℝ₊`).
-/

namespace NosalRocheteau.Environment.CentralMarket

open Filter

variable {α : Type*}

/-- Nosal and Rocheteau (2011), Ch 3 (3.9)–(3.10) and Ch 4 (4.1)–(4.2): the set of CM payoffs
`x − y + β V(a')` over `a' ∈ H` and `x, y ∈ ℝ` with `x + ω(a') = y + ω(a)`. -/
def cmValues (H : Set α) (ω : α → ℝ) (β : ℝ) (V : α → ℝ) (a : α) : Set ℝ :=
  {w | ∃ a' ∈ H, ∃ x y : ℝ, x + ω a' = y + ω a ∧ w = x - y + β * V a'}

/-- Nosal and Rocheteau (2011), Ch 3 (3.9) and Ch 4 (4.1): the CM value function
`W(a) = sup (x − y + β V(a'))`. -/
noncomputable def W (H : Set α) (ω : α → ℝ) (β : ℝ) (V : α → ℝ) (a : α) : ℝ :=
  sSup (cmValues H ω β V a)

/-- Nosal and Rocheteau (2011), Ch 3 (3.11) and Ch 4 (4.3): the continuation objective
`−ω(a') + β V(a')` of the CM portfolio choice. -/
def contObj (ω : α → ℝ) (β : ℝ) (V : α → ℝ) (a' : α) : ℝ := -ω a' + β * V a'

/-- Nosal and Rocheteau (2011), Ch 3 (3.11) and Ch 4 (4.3): substituting the budget identity, the
CM payoffs are `ω(a) + [−ω(a') + β V(a')]`, `a' ∈ H`. -/
theorem cmValues_eq (H : Set α) (ω : α → ℝ) (β : ℝ) (V : α → ℝ) (a : α) :
    cmValues H ω β V a = (fun w => ω a + w) '' (contObj ω β V '' H) := by
  ext w
  simp only [cmValues, contObj, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨a', ha', x, y, hb, rfl⟩
    exact ⟨-ω a' + β * V a', ⟨a', ha', rfl⟩, by linarith⟩
  · rintro ⟨_, ⟨a', ha', rfl⟩, rfl⟩
    exact ⟨a', ha', ω a - ω a', 0, by ring, by ring⟩

/-- Nosal and Rocheteau (2011), Ch 3 (3.11) and Ch 4 (4.3): if the continuation objective is
bounded above on a nonempty `H`, then `W(a) = ω(a) + sup_{a' ∈ H} [−ω(a') + β V(a')]`. -/
theorem W_eq {H : Set α} {ω : α → ℝ} {β : ℝ} {V : α → ℝ} (hne : H.Nonempty)
    (hb : BddAbove (contObj ω β V '' H)) (a : α) :
    W H ω β V a = ω a + sSup (contObj ω β V '' H) := by
  have hS : (contObj ω β V '' H).Nonempty := hne.image _
  have hlub := isLUB_csSup hS hb
  have himg : IsLUB ((fun w => ω a + w) '' (contObj ω β V '' H))
      (ω a + sSup (contObj ω β V '' H)) := by
    constructor
    · rintro _ ⟨w, hw, rfl⟩
      change ω a + w ≤ _
      linarith [hlub.1 hw]
    · intro b hbup
      have : sSup (contObj ω β V '' H) ≤ b - ω a :=
        hlub.2 (fun w hw => by have := hbup ⟨w, hw, rfl⟩; simp only at this; linarith)
      linarith
  unfold W
  rw [cmValues_eq]
  exact himg.csSup_eq (hS.image _)

/-- Nosal and Rocheteau (2011), Ch 3 (3.11)–(3.12) and Ch 4 (4.3)–(4.4): the CM value function is
affine in wealth, `W(a) = ω(a) − ω(b) + W(b)` for all holdings `a, b`. -/
theorem W_affine {H : Set α} {ω : α → ℝ} {β : ℝ} {V : α → ℝ} (hne : H.Nonempty)
    (hb : BddAbove (contObj ω β V '' H)) (a b : α) :
    W H ω β V a = ω a - ω b + W H ω β V b := by
  rw [W_eq hne hb a, W_eq hne hb b]
  ring

/-- Nosal and Rocheteau (2011), Ch 3 (3.11), Ch 4 (4.3): money holdings in `H ⊆ ℝ` at CM price
`φ`: `W(m) = φ m + W(0)`. -/
theorem W_money_linear {H : Set ℝ} {φ β : ℝ} {V : ℝ → ℝ} (hne : H.Nonempty)
    (hb : BddAbove (contObj (fun m => φ * m) β V '' H)) (m : ℝ) :
    W H (fun m => φ * m) β V m = φ * m + W H (fun m => φ * m) β V 0 := by
  rw [W_affine hne hb m 0]
  ring

/-- Nosal and Rocheteau (2011), Ch 10–11 (several assets with prices `φ_j`): with
`ω(a) = Σ_j φ_j a_j`, `W(a) = Σ_j φ_j a_j + W(0)`. -/
theorem W_assets_linear {ι : Type*} [Fintype ι] {H : Set (ι → ℝ)} {φ : ι → ℝ} {β : ℝ}
    {V : (ι → ℝ) → ℝ} (hne : H.Nonempty)
    (hb : BddAbove (contObj (fun a => ∑ j, φ j * a j) β V '' H)) (a : ι → ℝ) :
    W H (fun a => ∑ j, φ j * a j) β V a =
      (∑ j, φ j * a j) + W H (fun a => ∑ j, φ j * a j) β V 0 := by
  rw [W_affine hne hb a 0]
  simp

/-- Nosal and Rocheteau (2011), Ch 3 p. 53 and Ch 4 p. 63: the holdings `a' ∈ H` chosen optimally
in the CM by an agent entering with `a` (those attaining `W(a)`). -/
def cmArgmax (H : Set α) (ω : α → ℝ) (β : ℝ) (V : α → ℝ) (a : α) : Set α :=
  {a' | a' ∈ H ∧ ∃ x y : ℝ, x + ω a' = y + ω a ∧ x - y + β * V a' = W H ω β V a}

/-- Nosal and Rocheteau (2011), Ch 3 p. 53 and Ch 4 p. 63: the optimal CM holdings are the
maximisers over `H` of `−ω(a') + β V(a')`, whatever the holdings `a` brought into the CM. -/
theorem cmArgmax_eq {H : Set α} {ω : α → ℝ} {β : ℝ} {V : α → ℝ} (hne : H.Nonempty)
    (hb : BddAbove (contObj ω β V '' H)) (a : α) :
    cmArgmax H ω β V a = {a' | a' ∈ H ∧ IsMaxOn (contObj ω β V) H a'} := by
  ext a'
  simp only [cmArgmax, Set.mem_ofPred_eq, W_eq hne hb a]
  constructor
  · rintro ⟨ha', x, y, hbud, hval⟩
    refine ⟨ha', fun b hb' => ?_⟩
    have hg : contObj ω β V a' = sSup (contObj ω β V '' H) := by
      simp only [contObj]; linarith
    change contObj ω β V b ≤ contObj ω β V a'
    rw [hg]
    exact le_csSup hb ⟨b, hb', rfl⟩
  · rintro ⟨ha', hmax⟩
    have hg : sSup (contObj ω β V '' H) = contObj ω β V a' :=
      IsGreatest.csSup_eq ⟨⟨a', ha', rfl⟩, by rintro _ ⟨b, hb', rfl⟩; exact hmax hb'⟩
    refine ⟨ha', ω a - ω a', 0, by ring, ?_⟩
    rw [hg]
    simp only [contObj]
    ring

/-- Nosal and Rocheteau (2011), Ch 3 p. 53 and Ch 4 p. 63 ("the choice of `m'` is independent of
`m`"): the optimal CM holdings are the same for all holdings brought into the CM, so the
distribution of holdings is degenerate after every CM. -/
theorem cmArgmax_indep {H : Set α} {ω : α → ℝ} {β : ℝ} {V : α → ℝ} (hne : H.Nonempty)
    (hb : BddAbove (contObj ω β V '' H)) (a b : α) :
    cmArgmax H ω β V a = cmArgmax H ω β V b := by
  rw [cmArgmax_eq hne hb a, cmArgmax_eq hne hb b]

/-- Nosal and Rocheteau (2011), Ch 3 and Ch 4: with nonnegative holdings valued at
`ω(a') ≥ 0`, `β ≥ 0` and `V ≤ B` on `H`, the continuation objective is bounded above. -/
theorem bddAbove_contObj {H : Set α} {ω : α → ℝ} {β B : ℝ} {V : α → ℝ} (hβ : 0 ≤ β)
    (hω : ∀ a ∈ H, 0 ≤ ω a) (hV : ∀ a ∈ H, V a ≤ B) : BddAbove (contObj ω β V '' H) := by
  refine ⟨β * B, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  simp only [contObj]
  have := mul_le_mul_of_nonneg_left (hV a ha) hβ
  linarith [hω a ha]

/-- Nosal and Rocheteau (2011), Ch 3 (3.11) (indivisible money, `m' ∈ ℕ`): if `φ > 0`, `β ≥ 0`
and `V` is bounded above on `ℕ`, the CM choice `max_{m' ∈ ℕ} [−φ m' + β V(m')]` is attained. -/
theorem exists_isMaxOn_nat {φ β B : ℝ} {V : ℝ → ℝ} (hφ : 0 < φ) (hβ : 0 ≤ β)
    (hV : ∀ n : ℕ, V n ≤ B) :
    ∃ n : ℕ, IsMaxOn (contObj (fun m => φ * m) β V) (Set.range (Nat.cast : ℕ → ℝ)) n := by
  set g := contObj (fun m => φ * m) β V with hg
  set N : ℕ := ⌈(β * B - g 0) / φ⌉₊
  obtain ⟨n0, -, hn0⟩ := Finset.exists_max_image (Finset.range (N + 1)) (fun n : ℕ => g n)
    ⟨0, by simp⟩
  refine ⟨n0, ?_⟩
  rintro _ ⟨n, rfl⟩
  change g n ≤ g n0
  by_cases hn : n < N + 1
  · exact hn0 n (Finset.mem_range.mpr hn)
  · push Not at hn
    have h0 : g 0 ≤ g n0 := by
      have := hn0 0 (Finset.mem_range.mpr (Nat.succ_pos N))
      simpa using this
    have hN : (β * B - g 0) / φ ≤ N := Nat.le_ceil _
    have hNn : (N : ℝ) < n := by exact_mod_cast Nat.lt_of_succ_le hn
    have hlt : β * B - g 0 < φ * n := by
      have := (div_le_iff₀ hφ).mp hN
      nlinarith
    have hgn : g n ≤ -(φ * n) + β * B := by
      simp only [hg, contObj]
      have := mul_le_mul_of_nonneg_left (hV n) hβ
      linarith
    linarith

/-- Nosal and Rocheteau (2011), Ch 4 (4.3) (divisible money, `m' ≥ 0`): if `φ > 0`, `β ≥ 0`,
`V ≤ B` and `V` is continuous on `ℝ₊`, the CM choice `max_{m' ≥ 0} [−φ m' + β V(m')]` is
attained. -/
theorem exists_isMaxOn_Ici {φ β B : ℝ} {V : ℝ → ℝ} (hφ : 0 < φ) (hβ : 0 ≤ β)
    (hV : ∀ m, 0 ≤ m → V m ≤ B) (hcont : ContinuousOn V (Set.Ici 0)) :
    ∃ m, 0 ≤ m ∧ IsMaxOn (contObj (fun m => φ * m) β V) (Set.Ici 0) m := by
  set g := contObj (fun m => φ * m) β V with hg
  set N : ℝ := max 0 ((β * B - g 0) / φ)
  have hgc : ContinuousOn g (Set.Icc 0 N) := by
    have : ContinuousOn V (Set.Icc 0 N) := hcont.mono (fun x hx => hx.1)
    exact ((continuousOn_const.mul continuousOn_id).neg).add (continuousOn_const.mul this)
  obtain ⟨m, hm, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := N)).exists_isMaxOn
    ⟨0, Set.left_mem_Icc.mpr (le_max_left _ _)⟩ hgc
  refine ⟨m, hm.1, fun x (hx : 0 ≤ x) => ?_⟩
  change g x ≤ g m
  by_cases hxN : x ≤ N
  · exact hmax ⟨hx, hxN⟩
  · push Not at hxN
    have h0 : g 0 ≤ g m := hmax ⟨le_rfl, le_max_left _ _⟩
    have hN : (β * B - g 0) / φ < x := (le_max_right _ _).trans_lt hxN
    have hlt : β * B - g 0 < φ * x := by
      rw [div_lt_iff₀ hφ] at hN; linarith
    have hgx : g x ≤ -(φ * x) + β * B := by
      simp only [hg, contObj]
      have := mul_le_mul_of_nonneg_left (hV x hx) hβ
      linarith
    linarith

/-- Nosal and Rocheteau (2011), p. 15 (`x, y ∈ ℝ₊`): the CM payoffs when consumption and work are
restricted to be nonnegative. -/
def cmValuesNonneg (H : Set α) (ω : α → ℝ) (β : ℝ) (V : α → ℝ) (a : α) : Set ℝ :=
  {w | ∃ a' ∈ H, ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + ω a' = y + ω a ∧ w = x - y + β * V a'}

/-- Nosal and Rocheteau (2011), p. 15 vs Ch 3 (3.9): with linear CM utility the nonnegativity of
`x` and `y` does not restrict the CM payoffs: the two value sets coincide. -/
theorem cmValuesNonneg_eq (H : Set α) (ω : α → ℝ) (β : ℝ) (V : α → ℝ) (a : α) :
    cmValuesNonneg H ω β V a = cmValues H ω β V a := by
  ext w
  simp only [cmValuesNonneg, cmValues, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a', ha', x, y, -, -, hb, hw⟩
    exact ⟨a', ha', x, y, hb, hw⟩
  · rintro ⟨a', ha', x, y, hb, rfl⟩
    refine ⟨a', ha', max (x - y) 0, max (y - x) 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
    · rcases le_total 0 (x - y) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; linarith
      · rw [max_eq_right h, max_eq_left (by linarith)]; linarith
    · rcases le_total 0 (x - y) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- Nosal and Rocheteau (2011), p. 15 with a bound on work: the CM payoffs when `x ≥ 0` and
`0 ≤ y ≤ ȳ`. -/
def cmValuesLab (H : Set α) (ω : α → ℝ) (β ybar : ℝ) (V : α → ℝ) (a : α) : Set ℝ :=
  {w | ∃ a' ∈ H, ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ y ≤ ybar ∧ x + ω a' = y + ω a ∧
    w = x - y + β * V a'}

/-- Nosal and Rocheteau (2011), p. 15 with a bound on work: the CM value sup of the payoffs
with `x ≥ 0`, `0 ≤ y ≤ ȳ`. -/
noncomputable def Wlab (H : Set α) (ω : α → ℝ) (β ybar : ℝ) (V : α → ℝ) (a : α) : ℝ :=
  sSup (cmValuesLab H ω β ybar V a)

/-- Nosal and Rocheteau (2011), Ch 3 (3.11) under bounded work: with `ȳ ≥ 0`, holdings `a'` are
affordable from `a` iff `ω(a') − ω(a) ≤ ȳ`, and then pay `ω(a) + [−ω(a') + β V(a')]`. -/
theorem cmValuesLab_eq (H : Set α) (ω : α → ℝ) (β : ℝ) {ybar : ℝ} (hy : 0 ≤ ybar)
    (V : α → ℝ) (a : α) :
    cmValuesLab H ω β ybar V a =
      (fun w => ω a + w) '' (contObj ω β V '' {a' | a' ∈ H ∧ ω a' - ω a ≤ ybar}) := by
  ext w
  simp only [cmValuesLab, contObj, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨a', ha', x, y, hx, -, hyb, hb, rfl⟩
    exact ⟨-ω a' + β * V a', ⟨a', ⟨ha', by linarith⟩, rfl⟩, by linarith⟩
  · rintro ⟨_, ⟨a', ⟨ha', hle⟩, rfl⟩, rfl⟩
    refine ⟨a', ha', max (ω a - ω a') 0, max (ω a' - ω a) 0, le_max_right _ _, le_max_right _ _,
      max_le hle hy, ?_, ?_⟩
    · rcases le_total 0 (ω a - ω a') with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rcases le_total 0 (ω a - ω a') with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- Nosal and Rocheteau (2011), Ch 3 (3.11) under bounded work (the interiority the book
assumes): if `a*` is affordable from `a` (`ω(a*) − ω(a) ≤ ȳ`) and maximises `−ω(a') + βV(a')`
among the holdings affordable from `a`, then `W(a) = ω(a) − ω(a*) + β V(a*)`. -/
theorem Wlab_eq {H : Set α} {ω : α → ℝ} {β ybar : ℝ} {V : α → ℝ} (hy : 0 ≤ ybar) {a astar : α}
    (hs : astar ∈ H) (haff : ω astar - ω a ≤ ybar)
    (hmax : ∀ b ∈ H, ω b - ω a ≤ ybar → contObj ω β V b ≤ contObj ω β V astar) :
    Wlab H ω β ybar V a = ω a + contObj ω β V astar := by
  unfold Wlab
  rw [cmValuesLab_eq H ω β hy V a]
  refine IsGreatest.csSup_eq ⟨⟨_, ⟨astar, ⟨hs, haff⟩, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨b, ⟨hb, hbaff⟩, rfl⟩, rfl⟩
  have := hmax b hb hbaff
  simp only
  linarith

/-- Nosal and Rocheteau (2011), Ch 3 (3.11): when the optimal holdings are affordable from every
`a` (interiority), the bounded-work value is affine, `W(a) = ω(a) + max_{a' ∈ H} [−ω(a') + βV(a')]`
as in the book. -/
theorem Wlab_eq_of_interior {H : Set α} {ω : α → ℝ} {β ybar : ℝ} {V : α → ℝ} (hy : 0 ≤ ybar)
    {a astar : α} (hs : astar ∈ H) (hmax : IsMaxOn (contObj ω β V) H astar)
    (haff : ω astar - ω a ≤ ybar) :
    Wlab H ω β ybar V a = ω a + contObj ω β V astar :=
  Wlab_eq hy hs haff (fun _ hb _ => hmax hb)

/-- Nosal and Rocheteau (2011), Ch 3 (3.11) (counterexample when interiority fails): with
`H = {0, 1}`, `φ = 1`, `β V(m') = 10 m'` and work bounded by `ȳ = 1/2`, `W(0) = 0` and
`W(1) = 10 ≠ φ · 1 + W(0)`: the CM value is not affine. -/
theorem Wlab_not_affine :
    Wlab ({0, 1} : Set ℝ) (fun m => 1 * m) 1 (1 / 2) (fun m => 10 * m) 0 = 0 ∧
      Wlab ({0, 1} : Set ℝ) (fun m => 1 * m) 1 (1 / 2) (fun m => 10 * m) 1 = 10 ∧
      Wlab ({0, 1} : Set ℝ) (fun m => 1 * m) 1 (1 / 2) (fun m => 10 * m) 1 ≠
        1 * 1 + Wlab ({0, 1} : Set ℝ) (fun m => 1 * m) 1 (1 / 2) (fun m => 10 * m) 0 := by
  have h0 : Wlab ({0, 1} : Set ℝ) (fun m => 1 * m) 1 (1 / 2) (fun m => 10 * m) 0 = 0 := by
    rw [Wlab_eq (astar := 0) (by norm_num) (by simp) (by norm_num)]
    · simp [contObj]
    · intro b hb hbaff
      rcases hb with rfl | rfl
      · exact le_rfl
      · norm_num at hbaff
  have h1 : Wlab ({0, 1} : Set ℝ) (fun m => 1 * m) 1 (1 / 2) (fun m => 10 * m) 1 = 10 := by
    rw [Wlab_eq (astar := 1) (by norm_num) (by simp) (by norm_num)]
    · simp [contObj]
    · intro b hb _
      rcases hb with rfl | rfl <;> simp [contObj]
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1]
  norm_num

end NosalRocheteau.Environment.CentralMarket

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# DM value functions given the terms of trade

Nosal and Rocheteau (2011), Ch 1 p. 15 (a buyer meets a seller with probability `σ`), used from
Ch 3 (3.19)–(3.23), pp. 55–56, and Ch 4 (4.5)–(4.10) on. Given any trading mechanism that assigns
to a buyer with money `m` the terms of trade `(q(m), d(m))` (output and payment in money), the
buyer's DM value is `V^b(m) = σ [u(q(m)) + W^b(m − d(m))] + (1 − σ) W^b(m)`; with the linear CM
value `W(m) = φ m + W(0)` (`CentralMarket.W_money_linear`) this is
`σ [u(q(m)) − φ d(m)] + φ m + W(0)` (Ch 3 (3.20)). The seller's value against a buyer offering
`(q, d)` is analogous (Ch 3 (3.21)–(3.23)). The bargaining constraints simplify the same way
(Ch 3 (3.13)–(3.17)).
-/

namespace NosalRocheteau.Environment.DecentralMarket

/-- Nosal and Rocheteau (2011), Ch 3 (3.19) and Ch 4 (4.5): the buyer's DM value given terms of
trade `q, d : ℝ → ℝ` (functions of the buyer's money holdings). -/
def Vb (σ : ℝ) (u W q d : ℝ → ℝ) (m : ℝ) : ℝ := σ * (u (q m) + W (m - d m)) + (1 - σ) * W m

/-- Nosal and Rocheteau (2011), Ch 3 (3.20) and Ch 4 (4.6): with a linear CM value function
`W(m) = φ m + W(0)`, `V^b(m) = σ [u(q(m)) − φ d(m)] + φ m + W(0)`. -/
theorem Vb_linear {σ φ : ℝ} {u W q d : ℝ → ℝ} (hW : ∀ m, W m = φ * m + W 0) (m : ℝ) :
    Vb σ u W q d m = σ * (u (q m) - φ * d m) + φ * m + W 0 := by
  unfold Vb
  rw [hW (m - d m), hW m]
  ring

/-- Nosal and Rocheteau (2011), Ch 3 (3.21) and Ch 4 (4.7): the seller's DM value with money
`m` when matched (probability `σ`) with a buyer whose terms of trade are `(q, d)`. -/
def Vs (σ : ℝ) (c Ws : ℝ → ℝ) (q d m : ℝ) : ℝ := σ * (-c q + Ws (m + d)) + (1 - σ) * Ws m

/-- Nosal and Rocheteau (2011), Ch 3 (3.22)–(3.23) and Ch 4 (4.8): with a linear CM value
`W^s(m) = φ m + W^s(0)`, `V^s(m) = σ [−c(q) + φ d] + φ m + W^s(0)`. -/
theorem Vs_linear {σ φ : ℝ} {c Ws : ℝ → ℝ} (hW : ∀ m, Ws m = φ * m + Ws 0) (q d m : ℝ) :
    Vs σ c Ws q d m = σ * (-c q + φ * d) + φ * m + Ws 0 := by
  unfold Vs
  rw [hW (m + d), hW m]
  ring

/-- Nosal and Rocheteau (2011), Ch 3 (3.14) ⇔ (3.17): with a linear seller CM value, the
seller's participation constraint `−c(q) + W^s(m_s + d) ≥ W^s(m_s)` is `φ d ≥ c(q)`,
independent of the seller's holdings. -/
theorem seller_pc_iff {φ : ℝ} {c Ws : ℝ → ℝ} (hW : ∀ m, Ws m = φ * m + Ws 0) (q d ms : ℝ) :
    Ws ms ≤ -c q + Ws (ms + d) ↔ c q ≤ φ * d := by
  rw [hW (ms + d), hW ms]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), Ch 3 (3.13) ⇔ (3.16): with a linear buyer CM value, the buyer's
bargaining objective `u(q) + W^b(m_b − d)` equals `u(q) − φ d + W^b(m_b)`, so its maximisers
do not depend on `W^b(m_b)`. -/
theorem buyer_objective_eq {φ : ℝ} {u W : ℝ → ℝ} (hW : ∀ m, W m = φ * m + W 0) (q d mb : ℝ) :
    u q + W (mb - d) = (u q - φ * d) + W mb := by
  rw [hW (mb - d), hW mb]
  ring

/-- Nosal and Rocheteau (2011), Ch 3 (3.19)–(3.20): the gain from DM trade is the buyer's
match surplus weighted by `σ`: `V^b(m) − W^b(m) = σ [u(q(m)) − φ d(m)]`. -/
theorem Vb_sub_W {σ φ : ℝ} {u W q d : ℝ → ℝ} (hW : ∀ m, W m = φ * m + W 0) (m : ℝ) :
    Vb σ u W q d m - W m = σ * (u (q m) - φ * d m) := by
  rw [Vb_linear hW m, hW m]
  ring

end NosalRocheteau.Environment.DecentralMarket

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Bilateral bargaining with transferable utility

Nosal and Rocheteau (2011), Ch 1 pp. 17–18 (linear CM utility makes the bargaining problem one
with transferable utility), Ch 2 (2.6)–(2.8), p. 26, and its appendix (2.48)–(2.49), p. 45; the
buyer take-it-or-leave-it offer of Ch 2 (2.26)–(2.28) and Ch 3 (3.16)–(3.18) without a liquidity
constraint; the proportional (Kalai) solution used from Ch 4 on. A buyer and a seller bargain over
output `q ≥ 0` and a transfer `y` of general good; the participation constraints are
`u(q) − y ≥ 0` and `y − c(q) ≥ 0`.

Main results: for every `θ ∈ [0, 1]` the generalised Nash product `(u(q) − y)^θ (y − c(q))^(1−θ)`
has the unique maximiser `q = q*`, `y = (1 − θ) u(q*) + θ c(q*)` (Ch 2 p. 26). The book's appendix
derives this from logarithmic first-order conditions, which require `θ ∈ (0, 1)` and an interior
solution; the proof here is a surplus-splitting argument (weighted AM–GM) valid on all of
`[0, 1]`, including `θ = 0, 1` and the corners where the product vanishes. The buyer's
take-it-or-leave-it offer is `θ = 1`; the proportional solution gives the same allocation. The
liquidity-constrained versions belong to Chapter 4.
-/

namespace NosalRocheteau.Environment.Bargaining

open NosalRocheteau.Environment.Prefs

/-- Nosal and Rocheteau (2011), Ch 2 appendix p. 45: the constant `θ^θ (1 − θ)^(1−θ)` of the
maximised Nash product per unit of surplus. -/
noncomputable def nashConst (θ : ℝ) : ℝ := θ ^ θ * (1 - θ) ^ (1 - θ)

/-- Nosal and Rocheteau (2011), Ch 2 appendix p. 45: `θ^θ (1 − θ)^(1−θ) > 0` for `θ ∈ [0, 1]`. -/
theorem nashConst_pos {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : 0 < nashConst θ := by
  unfold nashConst
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · exact mul_pos (Real.rpow_pos_of_pos h0 _) (Real.rpow_pos_of_pos (by linarith) _)
    · subst h1; simp
  · subst h0; simp

/-- Nosal and Rocheteau (2011), Ch 2 p. 26 and appendix p. 45 (surplus splitting): for
`θ ∈ [0, 1]` and `0 ≤ s ≤ S`, `s^θ (S − s)^(1−θ) ≤ θ^θ (1 − θ)^(1−θ) S`, with equality iff
`s = θ S`. -/
theorem split_le_and_eq_iff {θ s S : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hs : 0 ≤ s) (hsS : s ≤ S) :
    s ^ θ * (S - s) ^ (1 - θ) ≤ nashConst θ * S ∧
      (s ^ θ * (S - s) ^ (1 - θ) = nashConst θ * S ↔ s = θ * S) := by
  rcases h0.lt_or_eq with h0' | h0'
  · rcases h1.lt_or_eq with h1' | h1'
    · have hθ1 : 0 < 1 - θ := by linarith
      have hp1 : 0 ≤ s / θ := div_nonneg hs h0
      have hp2 : 0 ≤ (S - s) / (1 - θ) := div_nonneg (by linarith) hθ1.le
      have hL : s ^ θ * (S - s) ^ (1 - θ) =
          nashConst θ * ((s / θ) ^ θ * ((S - s) / (1 - θ)) ^ (1 - θ)) := by
        calc s ^ θ * (S - s) ^ (1 - θ)
            = (θ * (s / θ)) ^ θ * ((1 - θ) * ((S - s) / (1 - θ))) ^ (1 - θ) := by
              rw [mul_div_cancel₀ s h0'.ne', mul_div_cancel₀ (S - s) hθ1.ne']
          _ = nashConst θ * ((s / θ) ^ θ * ((S - s) / (1 - θ)) ^ (1 - θ)) := by
              rw [Real.mul_rpow h0 hp1, Real.mul_rpow hθ1.le hp2]
              unfold nashConst
              ring
      have hA : θ * (s / θ) + (1 - θ) * ((S - s) / (1 - θ)) = S := by
        rw [mul_div_cancel₀ s h0'.ne', mul_div_cancel₀ (S - s) hθ1.ne']
        ring
      have hamgm := Real.geom_mean_le_arith_mean2_weighted h0 hθ1.le hp1 hp2 (by ring)
      rw [hA] at hamgm
      have hK := nashConst_pos h0 h1
      refine ⟨?_, ?_⟩
      · rw [hL]
        exact mul_le_mul_of_nonneg_left hamgm hK.le
      · rw [hL]
        constructor
        · intro h
          have h' : (s / θ) ^ θ * ((S - s) / (1 - θ)) ^ (1 - θ) = S :=
            mul_left_cancel₀ hK.ne' h
          have heq := (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos h0' hθ1 hp1 hp2
            (by ring)).mp (h'.trans hA.symm)
          rw [div_eq_div_iff h0'.ne' hθ1.ne'] at heq
          linarith
        · intro h
          have heq : s / θ = (S - s) / (1 - θ) := by
            rw [div_eq_div_iff h0'.ne' hθ1.ne', h]
            ring
          have h' := (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos h0' hθ1 hp1 hp2
            (by ring)).mpr heq
          rw [h', hA]
    · subst h1'
      simp only [sub_self, Real.rpow_zero, Real.rpow_one, mul_one, nashConst, one_mul]
      refine ⟨hsS, ?_⟩
      simp
  · subst h0'
    simp only [sub_zero, Real.rpow_zero, Real.rpow_one, one_mul, nashConst, zero_mul]
    refine ⟨by linarith, ?_⟩
    constructor <;> intro h <;> linarith

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), Ch 2 (2.6): the generalised Nash product
`(u(q) − y)^θ (y − c(q))^(1−θ)` with buyer's bargaining power `θ`. -/
noncomputable def nashProduct (θ q y : ℝ) : ℝ := (P.u q - y) ^ θ * (y - P.c q) ^ (1 - θ)

/-- Nosal and Rocheteau (2011), Ch 2 (2.7)–(2.8): the participation constraints
`u(q) − y ≥ 0`, `y − c(q) ≥ 0`, with `q ≥ 0`. -/
def IRFeasible (q y : ℝ) : Prop := 0 ≤ q ∧ y ≤ P.u q ∧ P.c q ≤ y

/-- Nosal and Rocheteau (2011), Ch 2 p. 26: the Nash payment `(1 − θ) u(q*) + θ c(q*)`. -/
noncomputable def nashPayment (θ : ℝ) : ℝ := (1 - θ) * P.u P.qstar + θ * P.c P.qstar

/-- Nosal and Rocheteau (2011), Ch 2 p. 26: the Nash payment is `u(q*) − θ (u(q*) − c(q*))`. -/
theorem nashPayment_eq (θ : ℝ) : nashPayment P θ = P.u P.qstar - θ * P.surplus P.qstar := by
  unfold nashPayment DMPrefs.surplus
  ring

/-- Nosal and Rocheteau (2011), Ch 2 p. 26: for `θ ∈ [0, 1]`, `(q*, (1 − θ)u(q*) + θc(q*))`
satisfies both participation constraints. -/
theorem nashPayment_feasible {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    IRFeasible P P.qstar (nashPayment P θ) := by
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  refine ⟨P.qstar_pos.le, ?_, ?_⟩ <;> unfold nashPayment <;> nlinarith

/-- Nosal and Rocheteau (2011), Ch 2 (2.6): the Nash product written as a split of the match
surplus `S = u(q) − c(q)`, with buyer share `s = u(q) − y`. -/
theorem nashProduct_eq_split (θ q y : ℝ) :
    nashProduct P θ q y = (P.u q - y) ^ θ * (P.surplus q - (P.u q - y)) ^ (1 - θ) := by
  unfold nashProduct DMPrefs.surplus
  congr 2
  ring

/-- Nosal and Rocheteau (2011), Ch 2 (2.6): the Nash product at the Nash solution equals
`θ^θ (1 − θ)^(1−θ) (u(q*) − c(q*))`. -/
theorem nashProduct_solution {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    nashProduct P θ P.qstar (nashPayment P θ) = nashConst θ * P.surplus P.qstar := by
  have hS := P.surplus_qstar_pos
  rw [nashProduct_eq_split]
  have hs : P.u P.qstar - nashPayment P θ = θ * P.surplus P.qstar := by
    rw [nashPayment_eq]; ring
  rw [hs]
  exact ((split_le_and_eq_iff h0 h1 (by positivity) (by nlinarith)).2).mpr rfl

/-- Nosal and Rocheteau (2011), Ch 2 (2.6)–(2.8), p. 26: for `θ ∈ [0, 1]`, the Nash solution
`(q*, (1 − θ)u(q*) + θc(q*))` maximises the Nash product over the participation set. -/
theorem nashProduct_le {θ q y : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hf : IRFeasible P q y) :
    nashProduct P θ q y ≤ nashProduct P θ P.qstar (nashPayment P θ) := by
  obtain ⟨hq, hyu, hcy⟩ := hf
  rw [nashProduct_solution P h0 h1, nashProduct_eq_split]
  have hs0 : 0 ≤ P.u q - y := by linarith
  have hsS : P.u q - y ≤ P.surplus q := by unfold DMPrefs.surplus; linarith
  have hle := (split_le_and_eq_iff h0 h1 hs0 hsS).1
  have hSq : P.surplus q ≤ P.surplus P.qstar := P.qstar_isMaxOn (Set.mem_Ici.mpr hq)
  exact hle.trans (mul_le_mul_of_nonneg_left hSq (nashConst_pos h0 h1).le)

/-- Nosal and Rocheteau (2011), Ch 2 (2.6)–(2.8), p. 26: uniqueness: a participation-feasible
`(q, y)` attains the maximal Nash product iff `q = q*` and `y = (1 − θ)u(q*) + θc(q*)`, for every
`θ ∈ [0, 1]` (including `θ = 0, 1` not covered by the appendix's log first-order conditions). -/
theorem nashProduct_eq_max_iff {θ q y : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hf : IRFeasible P q y) :
    nashProduct P θ q y = nashProduct P θ P.qstar (nashPayment P θ) ↔
      q = P.qstar ∧ y = nashPayment P θ := by
  constructor
  · intro h
    obtain ⟨hq, hyu, hcy⟩ := hf
    rw [nashProduct_solution P h0 h1, nashProduct_eq_split] at h
    have hs0 : 0 ≤ P.u q - y := by linarith
    have hsS : P.u q - y ≤ P.surplus q := by unfold DMPrefs.surplus; linarith
    have hsplit := split_le_and_eq_iff h0 h1 hs0 hsS
    have hK := nashConst_pos h0 h1
    have hSq : P.surplus q ≤ P.surplus P.qstar := P.qstar_isMaxOn (Set.mem_Ici.mpr hq)
    have hSeq : P.surplus q = P.surplus P.qstar := by
      by_contra hne
      have hlt : P.surplus q < P.surplus P.qstar := lt_of_le_of_ne hSq hne
      have := mul_lt_mul_of_pos_left hlt hK
      linarith [hsplit.1]
    have hqq : q = P.qstar := by
      by_contra hne
      exact absurd hSeq (P.surplus_lt_qstar hq hne).ne
    refine ⟨hqq, ?_⟩
    rw [← hSeq] at h
    have hs := hsplit.2.mp h
    rw [hqq] at hs
    rw [nashPayment_eq]
    linarith
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Nosal and Rocheteau (2011), Ch 2 (2.6)–(2.8), p. 26: existence and uniqueness of the
generalised Nash solution for every `θ ∈ [0, 1]`. -/
theorem nash_existsUnique {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∃! x : ℝ × ℝ, IRFeasible P x.1 x.2 ∧
      ∀ x' : ℝ × ℝ, IRFeasible P x'.1 x'.2 →
        nashProduct P θ x'.1 x'.2 ≤ nashProduct P θ x.1 x.2 := by
  refine ⟨(P.qstar, nashPayment P θ), ⟨nashPayment_feasible P h0 h1,
    fun x' hx' => nashProduct_le P h0 h1 hx'⟩, ?_⟩
  rintro ⟨q, y⟩ ⟨hf, hmax⟩
  have hle := hmax (P.qstar, nashPayment P θ) (nashPayment_feasible P h0 h1)
  have hge := nashProduct_le P h0 h1 hf
  obtain ⟨hq, hy⟩ := (nashProduct_eq_max_iff P h0 h1 hf).mp (le_antisymm hge hle)
  simp only [Prod.mk.injEq]
  exact ⟨hq, hy⟩

/-- Nosal and Rocheteau (2011), Ch 2 p. 26: the Nash payment is strictly decreasing in the
buyer's bargaining power `θ`. -/
theorem nashPayment_strictAnti : StrictAnti (nashPayment P) := by
  intro a b hab
  rw [nashPayment_eq, nashPayment_eq]
  have := P.surplus_qstar_pos
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 2 p. 26: as `θ` ranges over `[0, 1]` the Nash payments are
exactly `[c(q*), u(q*)]`. -/
theorem nashPayment_image :
    nashPayment P '' Set.Icc 0 1 = Set.Icc (P.c P.qstar) (P.u P.qstar) := by
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    unfold nashPayment
    constructor <;> nlinarith
  · rintro ⟨hc, hu⟩
    refine ⟨(P.u P.qstar - y) / (P.u P.qstar - P.c P.qstar),
      ⟨div_nonneg (by linarith) hS.le, (div_le_one hS).mpr (by linarith)⟩, ?_⟩
    unfold nashPayment
    field_simp
    ring

/-- Nosal and Rocheteau (2011), Ch 2 (2.26)–(2.28) and Ch 3 (3.16)–(3.18) without a liquidity
constraint: a buyer's take-it-or-leave-it offer `(q, y)` with `q ≥ 0` and `y ≥ c(q)` gives the
buyer at most `u(q*) − c(q*)`. -/
theorem tioli_le {q y : ℝ} (hq : 0 ≤ q) (hc : P.c q ≤ y) :
    P.u q - y ≤ P.u P.qstar - P.c P.qstar := by
  have h : P.surplus q ≤ P.surplus P.qstar := P.qstar_isMaxOn (Set.mem_Ici.mpr hq)
  unfold DMPrefs.surplus at h
  linarith

/-- Nosal and Rocheteau (2011), Ch 2 (2.26)–(2.28) and Ch 3 (3.16)–(3.18): the buyer's
take-it-or-leave-it offer is unique: `q = q*`, `y = c(q*)`, the Nash solution with `θ = 1`. -/
theorem tioli_eq_iff {q y : ℝ} (hq : 0 ≤ q) (hc : P.c q ≤ y) :
    P.u q - y = P.u P.qstar - P.c P.qstar ↔ q = P.qstar ∧ y = P.c P.qstar := by
  constructor
  · intro h
    have hqq : q = P.qstar := by
      by_contra hne
      have := P.surplus_lt_qstar hq hne
      unfold DMPrefs.surplus at this
      linarith
    subst hqq
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Nosal and Rocheteau (2011), Ch 2 p. 36: the take-it-or-leave-it payment is the Nash payment
at `θ = 1`. -/
theorem nashPayment_one : nashPayment P 1 = P.c P.qstar := by
  unfold nashPayment
  ring

/-- Nosal and Rocheteau (2011), Ch 4 (proportional bargaining): the split constraint
`(1 − θ)(u(q) − y) = θ (y − c(q))`. -/
def propConstraint (θ q y : ℝ) : Prop := (1 - θ) * (P.u q - y) = θ * (y - P.c q)

/-- Nosal and Rocheteau (2011), Ch 4 (proportional bargaining): the split constraint holds iff
`y = (1 − θ) u(q) + θ c(q)`; then the buyer's surplus is `θ (u(q) − c(q))`. -/
theorem propConstraint_iff (θ q y : ℝ) :
    propConstraint P θ q y ↔ y = (1 - θ) * P.u q + θ * P.c q := by
  unfold propConstraint
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), Ch 4 (proportional bargaining): under the split constraint the
buyer gets the share `θ` of the match surplus. -/
theorem propConstraint_buyer_surplus {θ q y : ℝ} (h : propConstraint P θ q y) :
    P.u q - y = θ * P.surplus q := by
  rw [propConstraint_iff] at h
  rw [h]
  unfold DMPrefs.surplus
  ring

/-- Nosal and Rocheteau (2011), Ch 4 (proportional bargaining, no liquidity constraint): for
`θ ∈ (0, 1]`, `(q, y)` maximises the buyer's surplus subject to the split constraint iff
`q = q*` and `y = (1 − θ)u(q*) + θc(q*)`: the same allocation as Nash bargaining. -/
theorem proportional_iff {θ q y : ℝ} (hθ : 0 < θ) :
    (0 ≤ q ∧ propConstraint P θ q y ∧
      ∀ q' y', 0 ≤ q' → propConstraint P θ q' y' → P.u q' - y' ≤ P.u q - y) ↔
      q = P.qstar ∧ y = nashPayment P θ := by
  constructor
  · rintro ⟨hq, hc, hmax⟩
    have hn : propConstraint P θ P.qstar (nashPayment P θ) :=
      (propConstraint_iff P θ _ _).mpr rfl
    have h1 := hmax P.qstar (nashPayment P θ) P.qstar_pos.le hn
    rw [propConstraint_buyer_surplus P hn, propConstraint_buyer_surplus P hc] at h1
    have h2 : P.surplus P.qstar ≤ P.surplus q := le_of_mul_le_mul_left h1 hθ
    have hqq : q = P.qstar := by
      by_contra hne
      have := P.surplus_lt_qstar hq hne
      linarith
    subst hqq
    exact ⟨rfl, (propConstraint_iff P θ _ _).mp hc⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨P.qstar_pos.le, (propConstraint_iff P θ _ _).mpr rfl, fun q' y' hq' hc' => ?_⟩
    have hn : propConstraint P θ P.qstar (nashPayment P θ) :=
      (propConstraint_iff P θ _ _).mpr rfl
    rw [propConstraint_buyer_surplus P hc', propConstraint_buyer_surplus P hn]
    exact mul_le_mul_of_nonneg_left (P.qstar_isMaxOn (Set.mem_Ici.mpr hq')) hθ.le

end NosalRocheteau.Environment.Bargaining

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Concave objectives on the natural numbers

Nosal and Rocheteau (2011), Ch 3 (3.25)–(3.28), pp. 56–58 (indivisible money: the buyer's
objective `g(m) = −rφ m + σ [u ∘ c⁻¹(φ m) − φ m]` is maximised over `m ∈ ℕ`) and Ch 5 (indivisible
money and lotteries). A discretely concave `g : ℕ → ℝ` (nonincreasing increments) with
`g(n) ≥ g(n ± 1)` is maximised at `n` over all of `ℕ`; this justifies the book's definition of a
stationary equilibrium by the two inequalities (3.27)–(3.28) only. If `g = G` on `ℕ` for `G`
strictly concave on `ℝ₊` with real maximiser `m*`, every integer maximiser lies in
`{⌊m*⌋, ⌊m*⌋ + 1}` (p. 57, "at most two integer solutions") and one of these two is a maximiser.
-/

namespace NosalRocheteau.Environment.DiscreteConcave

open NosalRocheteau.Environment.Prefs

/-- Nosal and Rocheteau (2011), Ch 3 p. 57: `g : ℕ → ℝ` is discretely concave when its
increments `g(n + 1) − g(n)` are nonincreasing. -/
def DiscConcave (g : ℕ → ℝ) : Prop := ∀ n : ℕ, g (n + 2) - g (n + 1) ≤ g (n + 1) - g n

/-- Nosal and Rocheteau (2011), Ch 3 p. 57: the increments of a discretely concave function are
antitone. -/
theorem incr_antitone {g : ℕ → ℝ} (hg : DiscConcave g) {m n : ℕ} (hmn : m ≤ n) :
    g (n + 1) - g n ≤ g (m + 1) - g m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (hg n).trans ih

/-- Nosal and Rocheteau (2011), Ch 3 (3.27)–(3.28): a discretely concave `g` with
`g(n + 1) ≤ g(n)` and, when `n ≥ 1`, `g(n − 1) ≤ g(n)` is maximised at `n` over all of `ℕ`. -/
theorem le_of_local_max {g : ℕ → ℝ} (hg : DiscConcave g) {n : ℕ} (hup : g (n + 1) ≤ g n)
    (hdown : ∀ k, n = k + 1 → g k ≤ g n) (m : ℕ) : g m ≤ g n := by
  rcases le_total n m with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have hinc := incr_antitone hg (Nat.le_add_right n d)
      have : g (n + (d + 1)) ≤ g (n + d) := by
        rw [← add_assoc]
        linarith
      exact this.trans (ih (Nat.le_add_right n d))
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : m = 0 := Nat.le_zero.mp h
      rw [this]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hk := hdown k rfl
      have key : ∀ d i, i + d = k + 1 → g i ≤ g (k + 1) := by
        intro d
        induction d with
        | zero => intro i hi; rw [← hi]; simp
        | succ d ih =>
          intro i hi
          have hik : i ≤ k := by omega
          have hinc := incr_antitone hg hik
          have h1 : g i ≤ g (i + 1) := by linarith
          exact h1.trans (ih (i + 1) (by omega))
      exact key (k + 1 - m) m (by omega)

/-- Nosal and Rocheteau (2011), Ch 3 (3.27)–(3.28): for discretely concave `g`, `n` maximises
`g` over `ℕ` iff `g(n + 1) ≤ g(n)` and `g(n − 1) ≤ g(n)` (the latter when `n ≥ 1`). -/
theorem isMax_iff {g : ℕ → ℝ} (hg : DiscConcave g) (n : ℕ) :
    (∀ m, g m ≤ g n) ↔ g (n + 1) ≤ g n ∧ ∀ k, n = k + 1 → g k ≤ g n :=
  ⟨fun h => ⟨h (n + 1), fun k _ => h k⟩, fun h => le_of_local_max hg h.1 h.2⟩

/-- Nosal and Rocheteau (2011), Ch 3 p. 57: the restriction to `ℕ` of a concave function on
`ℝ₊` is discretely concave. -/
theorem discConcave_of_concaveOn {G : ℝ → ℝ} (hG : ConcaveOn ℝ (Set.Ici 0) G) :
    DiscConcave (fun n : ℕ => G n) := by
  intro n
  have h := hG.2 (Set.mem_Ici.mpr (Nat.cast_nonneg n)) (Set.mem_Ici.mpr (Nat.cast_nonneg (n + 2)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have hpt : (1 / 2 : ℝ) * (n : ℝ) + 1 / 2 * ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hpt] at h
  simp only
  linarith

/-- Nosal and Rocheteau (2011), Ch 3 p. 57 ("at most two integer solutions"): if `G` is strictly
concave on `ℝ₊` with maximiser `m* ≥ 0`, any maximiser `n` of `G` over `ℕ` is `⌊m*⌋` or
`⌊m*⌋ + 1`. -/
theorem nat_maximiser_mem {G : ℝ → ℝ} (hG : StrictConcaveOn ℝ (Set.Ici 0) G) {mstar : ℝ}
    (hm : 0 ≤ mstar) (hmax : IsMaxOn G (Set.Ici 0) mstar) {n : ℕ}
    (hn : ∀ k : ℕ, G k ≤ G n) : n = ⌊mstar⌋₊ ∨ n = ⌊mstar⌋₊ + 1 := by
  have hmono := strictMonoOn_of_isMaxOn_strictConcave hG hmax (Set.mem_Ici.mpr hm)
  have hanti := strictAntiOn_of_isMaxOn_strictConcave hG hmax (Set.mem_Ici.mpr hm)
  have h1 : mstar < n + 1 := by
    by_contra hle
    push Not at hle
    have := hmono ⟨Set.mem_Ici.mpr (Nat.cast_nonneg n), by linarith⟩
      ⟨Set.mem_Ici.mpr (by positivity), hle⟩ (by linarith : (n : ℝ) < n + 1)
    have h' := hn (n + 1)
    push_cast at h'
    linarith
  have h2 : (n : ℝ) < mstar + 1 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]; push_cast; linarith
    · by_contra hle
      push Not at hle
      have hk : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub h0]; push_cast; ring
      have ha : ((n - 1 : ℕ) : ℝ) ∈ {x | x ∈ Set.Ici 0 ∧ mstar ≤ x} :=
        ⟨Set.mem_Ici.mpr (by rw [hk]; linarith), by rw [hk]; linarith⟩
      have := hanti ha ⟨Set.mem_Ici.mpr (Nat.cast_nonneg n), by linarith⟩
        (by rw [hk]; linarith)
      have h' := hn (n - 1)
      linarith
  have hf1 : ⌊mstar⌋₊ ≤ n := by
    have : ⌊mstar⌋₊ < n + 1 := by
      rw [Nat.floor_lt hm]; push_cast; exact h1
    omega
  have hf2 : n ≤ ⌊mstar⌋₊ + 1 := by
    have hlt := Nat.lt_floor_add_one mstar
    have : (n : ℝ) < ((⌊mstar⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_lt.mp this
    omega
  omega

/-- Nosal and Rocheteau (2011), Ch 3 p. 57: if `G` is strictly concave on `ℝ₊` with maximiser
`m* ≥ 0`, then `⌊m*⌋` or `⌊m*⌋ + 1` maximises `G` over `ℕ`. -/
theorem exists_nat_maximiser {G : ℝ → ℝ} (hG : StrictConcaveOn ℝ (Set.Ici 0) G) {mstar : ℝ}
    (hm : 0 ≤ mstar) (hmax : IsMaxOn G (Set.Ici 0) mstar) :
    ∃ n : ℕ, (n = ⌊mstar⌋₊ ∨ n = ⌊mstar⌋₊ + 1) ∧ ∀ k : ℕ, G k ≤ G n := by
  have hmono := strictMonoOn_of_isMaxOn_strictConcave hG hmax (Set.mem_Ici.mpr hm)
  have hanti := strictAntiOn_of_isMaxOn_strictConcave hG hmax (Set.mem_Ici.mpr hm)
  set f := ⌊mstar⌋₊ with hf
  have hfle : (f : ℝ) ≤ mstar := Nat.floor_le hm
  have hflt : mstar < (f : ℝ) + 1 := Nat.lt_floor_add_one mstar
  have hbound : ∀ k : ℕ, G k ≤ max (G f) (G (f + 1 : ℕ)) := by
    intro k
    rcases lt_trichotomy k f with hk | hk | hk
    · have hkr : (k : ℝ) < f := Nat.cast_lt.mpr hk
      have := hmono ⟨Set.mem_Ici.mpr (Nat.cast_nonneg k), by linarith⟩
        ⟨Set.mem_Ici.mpr (Nat.cast_nonneg f), hfle⟩ hkr
      exact this.le.trans (le_max_left _ _)
    · rw [hk]; exact le_max_left _ _
    · rcases (Nat.succ_le_of_lt hk).lt_or_eq with hk' | hk'
      · have hkr : ((f + 1 : ℕ) : ℝ) < k := Nat.cast_lt.mpr hk'
        have hf1 : mstar ≤ ((f + 1 : ℕ) : ℝ) := by push_cast; linarith
        have := hanti ⟨Set.mem_Ici.mpr (Nat.cast_nonneg _), hf1⟩
          ⟨Set.mem_Ici.mpr (Nat.cast_nonneg k), hf1.trans hkr.le⟩ hkr
        exact this.le.trans (le_max_right _ _)
      · rw [← hk']; exact le_max_right _ _
  rcases le_total (G f) (G (f + 1 : ℕ)) with h | h
  · refine ⟨f + 1, Or.inr rfl, fun k => (hbound k).trans ?_⟩
    rw [max_eq_right h]
  · refine ⟨f, Or.inl rfl, fun k => (hbound k).trans ?_⟩
    rw [max_eq_left h]

end NosalRocheteau.Environment.DiscreteConcave

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The firm reinterpretation of the DM cost

Nosal and Rocheteau (2011), Ch 1 Section 1.1, p. 18: sellers reinterpreted as firms that invest
`k` units of the general good to obtain one unit of an intermediate good, which produces the DM
good one-for-one or the CM good by `f(x)`; the opportunity cost of producing `q` in the DM is
`c(q) = f(1) − f(1 − q)`, `q ∈ [0, 1]`, and free entry is `−k + β f(1) = 0`.

The book states only `f(0) = 0`, `f'(0) = +∞`, `f'(1) = 0`. Under these alone `c` need not be
increasing, positive or convex (`counterexample_not_monotone`). With `f` strictly increasing and
strictly concave on `[0, 1]` (`FirmTech`), `c(0) = 0`, `c` is strictly increasing and strictly
convex on `[0, 1]` and `c'(0) = f'(1) = 0`, as the benchmark assumes (on `[0, 1]` only).
-/

namespace NosalRocheteau.Environment.Firm

open Filter Topology

/-- Nosal and Rocheteau (2011), p. 18: the firm's technology `f` for the CM good, with the
hypotheses needed: `f(0) = 0`, `f` strictly increasing and strictly concave on `[0, 1]`,
`f'(1) = 0` and `f'(0⁺) = +∞`. -/
structure FirmTech where
  f : ℝ → ℝ
  f_zero : f 0 = 0
  f_strictMonoOn : StrictMonoOn f (Set.Icc 0 1)
  f_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc 0 1) f
  hasDerivAt_one : HasDerivAt f 0 1
  deriv_tendsto : Tendsto (deriv f) (𝓝[>] 0) atTop

/-- Nosal and Rocheteau (2011), p. 18: the opportunity cost `c(q) = f(1) − f(1 − q)` of producing
`q` units of the DM good. -/
def firmCost (f : ℝ → ℝ) (q : ℝ) : ℝ := f 1 - f (1 - q)

/-- Nosal and Rocheteau (2011), p. 18: free entry `−k + β f(1) = 0` iff `k = β f(1)`. -/
theorem zero_profit_iff (k β f1 : ℝ) : -k + β * f1 = 0 ↔ k = β * f1 := by
  constructor <;> intro h <;> linarith

namespace FirmTech

variable (F : FirmTech)

/-- Nosal and Rocheteau (2011), p. 18: `c(0) = 0`. -/
theorem firmCost_zero : firmCost F.f 0 = 0 := by simp [firmCost]

/-- Nosal and Rocheteau (2011), p. 18 (`c' > 0`): `c` is strictly increasing on `[0, 1]`. -/
theorem firmCost_strictMonoOn : StrictMonoOn (firmCost F.f) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have := F.f_strictMonoOn (⟨by linarith [hy.2], by linarith [hy.1]⟩ : 1 - y ∈ Set.Icc (0 : ℝ) 1)
    (⟨by linarith [hx.2], by linarith [hx.1]⟩ : 1 - x ∈ Set.Icc (0 : ℝ) 1) (by linarith)
  unfold firmCost
  linarith

/-- Nosal and Rocheteau (2011), p. 18 (`c'' > 0`): `c` is strictly convex on `[0, 1]`. -/
theorem firmCost_strictConvexOn : StrictConvexOn ℝ (Set.Icc 0 1) (firmCost F.f) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hx' : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hne : 1 - x ≠ 1 - y := fun h => hxy (by linarith)
  have key := F.f_strictConcaveOn.2 hx' hy' hne ha hb hab
  simp only [smul_eq_mul] at key ⊢
  have hpt : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    rw [← sub_eq_zero]; linear_combination hab
  rw [hpt] at key
  unfold firmCost
  linear_combination key - (F.f 1) * hab

/-- Nosal and Rocheteau (2011), p. 18 (`c'(0) = f'(1) = 0`): `c` has derivative `0` at `0`. -/
theorem firmCost_hasDerivAt_zero : HasDerivAt (firmCost F.f) 0 0 := by
  have h : HasDerivAt (fun q => F.f (1 - q)) (-0) 0 := by
    have := F.hasDerivAt_one
    rw [← sub_zero (1 : ℝ)] at this
    exact HasDerivAt.comp_const_sub 1 0 this
  have := HasDerivAt.sub (hasDerivAt_const (0 : ℝ) (F.f 1)) h
  simp only [neg_zero, sub_zero] at this
  exact this

/-- Nosal and Rocheteau (2011), p. 18: `c(q) > 0` for `q ∈ (0, 1]`. -/
theorem firmCost_pos {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) : 0 < firmCost F.f q := by
  have := F.firmCost_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨hq.le, hq1⟩ hq
  rwa [F.firmCost_zero] at this

end FirmTech

/-- Nosal and Rocheteau (2011), p. 18: an instance, `f(x) = 2√x − x`, satisfying every
hypothesis of `FirmTech` (`f'(x) = 1/√x − 1`, so `f'(1) = 0` and `f'(0⁺) = ∞`). -/
noncomputable def sqrtFirm : FirmTech where
  f x := 2 * Real.sqrt x - x
  f_zero := by simp
  f_strictMonoOn := by
    intro x hx y hy hxy
    have ha := Real.sqrt_nonneg x
    have hab : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx.1 hxy
    have hb1 : Real.sqrt y ≤ 1 := Real.sqrt_le_one.mpr hy.2
    have hxx := Real.sq_sqrt hx.1
    have hyy := Real.sq_sqrt hy.1
    simp only
    nlinarith
  f_strictConcaveOn := by
    have h2 : StrictConcaveOn ℝ (Set.Ici 0) (fun x => 2 * Real.sqrt x) := by
      refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
      have := Real.strictConcaveOn_sqrt.2 hx hy hxy ha hb hab
      simp only [smul_eq_mul] at this ⊢
      linarith
    exact (h2.sub_convexOn (convexOn_id (convex_Ici 0))).subset Set.Icc_subset_Ici_self
      (convex_Icc 0 1)
  hasDerivAt_one := by
    have h := HasDerivAt.sub (HasDerivAt.const_mul 2
      (Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0))) (hasDerivAt_id' 1)
    simp only [Real.sqrt_one] at h
    convert h using 1
    norm_num
  deriv_tendsto := by
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        (fun x => (Real.sqrt x)⁻¹ - 1) x = deriv (fun x => 2 * Real.sqrt x - x) x := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have h := HasDerivAt.sub (HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt hx.ne'))
        (hasDerivAt_id' x)
      have h' : HasDerivAt (fun x => 2 * Real.sqrt x - x) (2 * (1 / (2 * Real.sqrt x)) - 1) x := h
      rw [h'.deriv]
      have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      field_simp
    refine Tendsto.congr' hev ?_
    have hsq : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := Real.continuous_sqrt.tendsto 0
        rw [Real.sqrt_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        exact Real.sqrt_pos.mpr hx
    exact (tendsto_inv_nhdsGT_zero.comp hsq).atTop_add tendsto_const_nhds

/-- Nosal and Rocheteau (2011), p. 18, the counterexample function `f(x) = √x − 9x/2 + 2x²`. -/
noncomputable def badF (x : ℝ) : ℝ := Real.sqrt x - 9 / 2 * x + 2 * x ^ 2

/-- Nosal and Rocheteau (2011), p. 18 (printed hypotheses insufficient): `f(x) = √x − 9x/2 + 2x²`
satisfies the book's stated `f(0) = 0`, `f'(1) = 0` and `f'(0⁺) = +∞`, but its cost
`c(q) = f(1) − f(1 − q)` has `c(3/4) = −1 < 0 = c(0)`: `c` is neither increasing nor
nonnegative on `[0, 1]`, so the cost assumptions fail without monotonicity and concavity of `f`. -/
theorem counterexample_not_monotone :
    badF 0 = 0 ∧ HasDerivAt badF 0 1 ∧ Tendsto (deriv badF) (𝓝[>] 0) atTop ∧
      firmCost badF (3 / 4) = -1 ∧ ¬ StrictMonoOn (firmCost badF) (Set.Icc 0 1) := by
  have hc : firmCost badF (3 / 4) = -1 := by
    unfold firmCost badF
    have h14 : Real.sqrt (1 - 3 / 4) = 1 / 2 := by
      rw [show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h14, Real.sqrt_one]
    norm_num
  refine ⟨by simp [badF], ?_, ?_, hc, ?_⟩
  · have h := HasDerivAt.add (HasDerivAt.sub (Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0))
      (HasDerivAt.const_mul (9 / 2) (hasDerivAt_id' (1 : ℝ))))
      (HasDerivAt.const_mul 2 (hasDerivAt_pow 2 (1 : ℝ)))
    simp only [Real.sqrt_one] at h
    have h' : HasDerivAt badF (1 / (2 * 1) - 9 / 2 * 1 + 2 * (↑2 * 1 ^ (2 - 1))) 1 := h
    convert h' using 1
    norm_num
  · have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        (fun x => (2 * Real.sqrt x)⁻¹ + (4 * x - 9 / 2)) x = deriv badF x := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have h := HasDerivAt.add (HasDerivAt.sub (Real.hasDerivAt_sqrt hx.ne')
        (HasDerivAt.const_mul (9 / 2) (hasDerivAt_id' x)))
        (HasDerivAt.const_mul 2 (hasDerivAt_pow 2 x))
      have h' : HasDerivAt badF (1 / (2 * Real.sqrt x) - 9 / 2 * 1 + 2 * (↑2 * x ^ (2 - 1))) x :=
        h
      rw [h'.deriv]
      push_cast
      ring
    refine Tendsto.congr' hev ?_
    have hsq : Tendsto (fun x => 2 * Real.sqrt x) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (Real.continuous_sqrt.tendsto 0).const_mul 2
        rw [Real.sqrt_zero, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        exact (mul_pos two_pos (Real.sqrt_pos.mpr hx) : _)
    have hlin : Tendsto (fun x : ℝ => 4 * x - 9 / 2) (𝓝[>] 0) (𝓝 (4 * 0 - 9 / 2)) :=
      (((continuous_const.mul continuous_id).sub continuous_const).tendsto 0).mono_left
        nhdsWithin_le_nhds
    exact (tendsto_inv_nhdsGT_zero.comp hsq).atTop_add hlin
  · intro hmono
    have h := hmono ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (0 : ℝ) < 3 / 4)
    rw [hc] at h
    simp [firmCost] at h
    linarith

end NosalRocheteau.Environment.Firm

set_option linter.style.longLine false
#print axioms NosalRocheteau.Environment.Prefs.convex_div_le_div
#print axioms NosalRocheteau.Environment.Prefs.strictConcave_div_lt_div
#print axioms NosalRocheteau.Environment.Prefs.lt_of_isMaxOn_strictConcave
#print axioms NosalRocheteau.Environment.Prefs.strictMonoOn_of_isMaxOn_strictConcave
#print axioms NosalRocheteau.Environment.Prefs.strictAntiOn_of_isMaxOn_strictConcave
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.mk
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.u
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.u_zero
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_zero
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.u_strictMonoOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.u_strictConcaveOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_strictMonoOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_convexOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.u_continuousOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_continuousOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.u_inada
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.exists_crossing
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.u_pos
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.u_nonneg
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_pos
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_nonneg
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.surplus
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.surplus_strictConcaveOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.surplus_continuousOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.surplus_zero
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.qbar
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.qbar_pos
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_qbar
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.surplus_qbar
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.surplus_pos
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.surplus_neg
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.qbar_unique
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.qbar_existsUnique
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_lt_u_iff
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.exists_isMaxOn_surplus
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.qstar
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.qstar_pos
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.qstar_lt_qbar
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.qstar_isMaxOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.surplus_lt_qstar
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.qstar_unique
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.qstar_existsUnique
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.surplus_qstar_pos
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.surplus_strictMonoOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.surplus_strictAntiOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_div_le_div
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.u_div_lt_div
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_div_u_strictMonoOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_div_u_continuousOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.eventually_c_lt_mul_u
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.exists_c_lt_mul_u
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_eq_mul_u_iff
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_le_mul_u_iff
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_lt_mul_u_iff
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.exists_root_iff
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.exists_root_of_le_one
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.root_unique
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.qhat
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.qhat_spec
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.eq_qhat
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.qhat_one
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_le_mul_u_iff_le_qhat
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_lt_mul_u_iff_lt_qhat
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.setOf_c_le_mul_u
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.qhat_strictMono
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.qhat_le_qbar
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.qstar_le_qhat_iff
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_lt_mul_u_of_not_exists
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.exists_le_c
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.exists_c_eq
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.cinv
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.cinv_nonneg
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.c_cinv
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.cinv_c
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.cinv_zero
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.cinv_lt_iff
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.lt_cinv_iff
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.cinv_strictMonoOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.cinv_pos
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.cinv_concaveOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.u_cinv_strictConcaveOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.u_cinv_strictMonoOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.cinv_continuousAt
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.tendsto_cinv_nhdsGT
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.cinv_continuousOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.tendsto_u_div_c
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.tendsto_u_cinv_div
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.Smooth
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.Smooth.mk
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.Smooth.u_differentiableAt
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.Smooth.c_differentiableAt
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.Smooth.deriv_u_tendsto
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.BookCost
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.BookCost.mk
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.BookCost.c_strictConvexOn
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.BookCost.c_slope_tendsto
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.Smooth.deriv_u_qstar
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.Smooth.deriv_eq_iff
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.Smooth.deriv_u_pos
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.Smooth.deriv_c_pos
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.Smooth.deriv_c_mono
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.Smooth.hasDerivAt_cinv
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.Smooth.hasDerivAt_u_cinv
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.Smooth.tendsto_deriv_u_cinv
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.secant_tendsto_of_deriv_tendsto
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.BookCost.c_div_lt_div
#print axioms NosalRocheteau.Environment.Prefs.DMPrefs.BookCost.cinv_strictConcaveOn
#print axioms NosalRocheteau.Environment.Prefs.CMUtility
#print axioms NosalRocheteau.Environment.Prefs.CMUtility.mk
#print axioms NosalRocheteau.Environment.Prefs.CMUtility.v
#print axioms NosalRocheteau.Environment.Prefs.CMUtility.xstar
#print axioms NosalRocheteau.Environment.Prefs.CMUtility.xstar_pos
#print axioms NosalRocheteau.Environment.Prefs.CMUtility.v_concaveOn
#print axioms NosalRocheteau.Environment.Prefs.CMUtility.hasDerivAt_xstar
#print axioms NosalRocheteau.Environment.Prefs.CMUtility.isMaxOn_xstar
#print axioms NosalRocheteau.Environment.Prefs.CMUtility.xstar_unique
#print axioms NosalRocheteau.Environment.Prefs.linear_cm_utility_indifferent
#print axioms NosalRocheteau.Environment.Examples.strictConcaveOn_const_mul
#print axioms NosalRocheteau.Environment.Examples.convexOn_const_mul
#print axioms NosalRocheteau.Environment.Examples.strictConvexOn_const_mul
#print axioms NosalRocheteau.Environment.Examples.tendsto_sqrt_nhdsGT
#print axioms NosalRocheteau.Environment.Examples.sqrtLinear
#print axioms NosalRocheteau.Environment.Examples.sqrtLinear_qstar
#print axioms NosalRocheteau.Environment.Examples.sqrtLinear_qbar
#print axioms NosalRocheteau.Environment.Examples.sqrtLinear_smooth
#print axioms NosalRocheteau.Environment.Examples.sqrtLinear_not_slope_zero
#print axioms NosalRocheteau.Environment.Examples.powerPrefs
#print axioms NosalRocheteau.Environment.Examples.powerPrefs_hasDerivAt_u
#print axioms NosalRocheteau.Environment.Examples.powerPrefs_hasDerivAt_c
#print axioms NosalRocheteau.Environment.Examples.powerPrefs_smooth
#print axioms NosalRocheteau.Environment.Examples.powerPrefs_qstar
#print axioms NosalRocheteau.Environment.Examples.powerPrefs_bookCost
#print axioms NosalRocheteau.Environment.Examples.sqrtCM
#print axioms NosalRocheteau.Environment.Examples.printedU
#print axioms NosalRocheteau.Environment.Examples.correctedU
#print axioms NosalRocheteau.Environment.Examples.printed_not_strictMono
#print axioms NosalRocheteau.Environment.Examples.correctedU_two_one
#print axioms NosalRocheteau.Environment.Examples.corrected_strictMono_a2
#print axioms NosalRocheteau.Environment.Examples.corrected_not_inada_a2
#print axioms NosalRocheteau.Environment.Examples.corrected_not_inada_half
#print axioms NosalRocheteau.Environment.Examples.correctedU_b_zero
#print axioms NosalRocheteau.Environment.Env.EnvParams
#print axioms NosalRocheteau.Environment.Env.EnvParams.mk
#print axioms NosalRocheteau.Environment.Env.EnvParams.beta
#print axioms NosalRocheteau.Environment.Env.EnvParams.sigma
#print axioms NosalRocheteau.Environment.Env.EnvParams.beta_pos
#print axioms NosalRocheteau.Environment.Env.EnvParams.beta_lt_one
#print axioms NosalRocheteau.Environment.Env.EnvParams.sigma_pos
#print axioms NosalRocheteau.Environment.Env.EnvParams.sigma_le_one
#print axioms NosalRocheteau.Environment.Env.rate
#print axioms NosalRocheteau.Environment.Env.rate_pos
#print axioms NosalRocheteau.Environment.Env.beta_eq_inv
#print axioms NosalRocheteau.Environment.Env.beta_div_one_sub
#print axioms NosalRocheteau.Environment.Env.one_sub_div_beta
#print axioms NosalRocheteau.Environment.Env.sigma_div_pos
#print axioms NosalRocheteau.Environment.Env.sigma_div_lt_one
#print axioms NosalRocheteau.Environment.Env.sigma_div_strictMonoOn
#print axioms NosalRocheteau.Environment.Env.sigma_div_strictAntiOn
#print axioms NosalRocheteau.Environment.Env.tendsto_sigma_div
#print axioms NosalRocheteau.Environment.Env.sigma_div_eq_beta
#print axioms NosalRocheteau.Environment.Env.le_beta_value_iff
#print axioms NosalRocheteau.Environment.Env.stationary_value_iff
#print axioms NosalRocheteau.Environment.Env.const_solves_recursion
#print axioms NosalRocheteau.Environment.Env.bounded_recursion_eq
#print axioms NosalRocheteau.Environment.Env.partnership_det
#print axioms NosalRocheteau.Environment.Env.partnership_det_pos
#print axioms NosalRocheteau.Environment.Env.partnership_det_lt_one
#print axioms NosalRocheteau.Environment.Env.partnership_values_iff
#print axioms NosalRocheteau.Environment.Env.EnvParams.r
#print axioms NosalRocheteau.Environment.Env.EnvParams.r_pos
#print axioms NosalRocheteau.Environment.Env.EnvParams.kPR
#print axioms NosalRocheteau.Environment.Env.EnvParams.kPR_mem_Ioo
#print axioms NosalRocheteau.Environment.Allocations.allocSet
#print axioms NosalRocheteau.Environment.Allocations.allocSet_mono
#print axioms NosalRocheteau.Environment.Allocations.zero_mem_allocSet
#print axioms NosalRocheteau.Environment.Allocations.exists_qstar_mem_iff
#print axioms NosalRocheteau.Environment.Allocations.qstar_mem_allocSet_one
#print axioms NosalRocheteau.Environment.Allocations.allocSet_eq_singleton
#print axioms NosalRocheteau.Environment.Allocations.singleton_ssubset_allocSet_iff
#print axioms NosalRocheteau.Environment.Allocations.exists_pareto_improving
#print axioms NosalRocheteau.Environment.Allocations.fst_image_allocSet
#print axioms NosalRocheteau.Environment.CentralMarket.cmValues
#print axioms NosalRocheteau.Environment.CentralMarket.W
#print axioms NosalRocheteau.Environment.CentralMarket.contObj
#print axioms NosalRocheteau.Environment.CentralMarket.cmValues_eq
#print axioms NosalRocheteau.Environment.CentralMarket.W_eq
#print axioms NosalRocheteau.Environment.CentralMarket.W_affine
#print axioms NosalRocheteau.Environment.CentralMarket.W_money_linear
#print axioms NosalRocheteau.Environment.CentralMarket.W_assets_linear
#print axioms NosalRocheteau.Environment.CentralMarket.cmArgmax
#print axioms NosalRocheteau.Environment.CentralMarket.cmArgmax_eq
#print axioms NosalRocheteau.Environment.CentralMarket.cmArgmax_indep
#print axioms NosalRocheteau.Environment.CentralMarket.bddAbove_contObj
#print axioms NosalRocheteau.Environment.CentralMarket.exists_isMaxOn_nat
#print axioms NosalRocheteau.Environment.CentralMarket.exists_isMaxOn_Ici
#print axioms NosalRocheteau.Environment.CentralMarket.cmValuesNonneg
#print axioms NosalRocheteau.Environment.CentralMarket.cmValuesNonneg_eq
#print axioms NosalRocheteau.Environment.CentralMarket.cmValuesLab
#print axioms NosalRocheteau.Environment.CentralMarket.Wlab
#print axioms NosalRocheteau.Environment.CentralMarket.cmValuesLab_eq
#print axioms NosalRocheteau.Environment.CentralMarket.Wlab_eq
#print axioms NosalRocheteau.Environment.CentralMarket.Wlab_eq_of_interior
#print axioms NosalRocheteau.Environment.CentralMarket.Wlab_not_affine
#print axioms NosalRocheteau.Environment.DecentralMarket.Vb
#print axioms NosalRocheteau.Environment.DecentralMarket.Vb_linear
#print axioms NosalRocheteau.Environment.DecentralMarket.Vs
#print axioms NosalRocheteau.Environment.DecentralMarket.Vs_linear
#print axioms NosalRocheteau.Environment.DecentralMarket.seller_pc_iff
#print axioms NosalRocheteau.Environment.DecentralMarket.buyer_objective_eq
#print axioms NosalRocheteau.Environment.DecentralMarket.Vb_sub_W
#print axioms NosalRocheteau.Environment.Bargaining.nashConst
#print axioms NosalRocheteau.Environment.Bargaining.nashConst_pos
#print axioms NosalRocheteau.Environment.Bargaining.split_le_and_eq_iff
#print axioms NosalRocheteau.Environment.Bargaining.nashProduct
#print axioms NosalRocheteau.Environment.Bargaining.IRFeasible
#print axioms NosalRocheteau.Environment.Bargaining.nashPayment
#print axioms NosalRocheteau.Environment.Bargaining.nashPayment_eq
#print axioms NosalRocheteau.Environment.Bargaining.nashPayment_feasible
#print axioms NosalRocheteau.Environment.Bargaining.nashProduct_eq_split
#print axioms NosalRocheteau.Environment.Bargaining.nashProduct_solution
#print axioms NosalRocheteau.Environment.Bargaining.nashProduct_le
#print axioms NosalRocheteau.Environment.Bargaining.nashProduct_eq_max_iff
#print axioms NosalRocheteau.Environment.Bargaining.nash_existsUnique
#print axioms NosalRocheteau.Environment.Bargaining.nashPayment_strictAnti
#print axioms NosalRocheteau.Environment.Bargaining.nashPayment_image
#print axioms NosalRocheteau.Environment.Bargaining.tioli_le
#print axioms NosalRocheteau.Environment.Bargaining.tioli_eq_iff
#print axioms NosalRocheteau.Environment.Bargaining.nashPayment_one
#print axioms NosalRocheteau.Environment.Bargaining.propConstraint
#print axioms NosalRocheteau.Environment.Bargaining.propConstraint_iff
#print axioms NosalRocheteau.Environment.Bargaining.propConstraint_buyer_surplus
#print axioms NosalRocheteau.Environment.Bargaining.proportional_iff
#print axioms NosalRocheteau.Environment.DiscreteConcave.DiscConcave
#print axioms NosalRocheteau.Environment.DiscreteConcave.incr_antitone
#print axioms NosalRocheteau.Environment.DiscreteConcave.le_of_local_max
#print axioms NosalRocheteau.Environment.DiscreteConcave.isMax_iff
#print axioms NosalRocheteau.Environment.DiscreteConcave.discConcave_of_concaveOn
#print axioms NosalRocheteau.Environment.DiscreteConcave.nat_maximiser_mem
#print axioms NosalRocheteau.Environment.DiscreteConcave.exists_nat_maximiser
#print axioms NosalRocheteau.Environment.Firm.FirmTech
#print axioms NosalRocheteau.Environment.Firm.FirmTech.mk
#print axioms NosalRocheteau.Environment.Firm.FirmTech.f
#print axioms NosalRocheteau.Environment.Firm.FirmTech.f_zero
#print axioms NosalRocheteau.Environment.Firm.FirmTech.f_strictMonoOn
#print axioms NosalRocheteau.Environment.Firm.FirmTech.f_strictConcaveOn
#print axioms NosalRocheteau.Environment.Firm.FirmTech.hasDerivAt_one
#print axioms NosalRocheteau.Environment.Firm.FirmTech.deriv_tendsto
#print axioms NosalRocheteau.Environment.Firm.firmCost
#print axioms NosalRocheteau.Environment.Firm.zero_profit_iff
#print axioms NosalRocheteau.Environment.Firm.FirmTech.firmCost_zero
#print axioms NosalRocheteau.Environment.Firm.FirmTech.firmCost_strictMonoOn
#print axioms NosalRocheteau.Environment.Firm.FirmTech.firmCost_strictConvexOn
#print axioms NosalRocheteau.Environment.Firm.FirmTech.firmCost_hasDerivAt_zero
#print axioms NosalRocheteau.Environment.Firm.FirmTech.firmCost_pos
#print axioms NosalRocheteau.Environment.Firm.sqrtFirm
#print axioms NosalRocheteau.Environment.Firm.badF
#print axioms NosalRocheteau.Environment.Firm.counterexample_not_monotone
