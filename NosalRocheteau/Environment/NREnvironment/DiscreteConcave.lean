/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NREnvironment.Prefs
import Mathlib.Algebra.Order.Floor.Semiring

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
