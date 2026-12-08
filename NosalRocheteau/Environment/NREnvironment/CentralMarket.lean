/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Semiring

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
