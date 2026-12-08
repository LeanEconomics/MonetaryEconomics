/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Order.Filter.AtTopBot.Field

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
