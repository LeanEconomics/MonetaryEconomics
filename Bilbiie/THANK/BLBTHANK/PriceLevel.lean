/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BLBTHANK.CatchTwentyTwo

/-!
# Wicksellian price-level targeting in THANK

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 4, "Virtuous Policies in HANK: Wicksellian
Price-Level Targeting Rule", pp. 27–28, and footnote 11. With
`c_t = δE_t c_{t+1} - a[i_t - (E_t p_{t+1} - p_t)]`, `p_t - p_{t-1} = κc_t` and
`i_t = φ_p p_t + u_t` (the book has `u = 0`), the price level obeys the second-order equation
`E_t p_{t+1} - (1 + v₀⁻¹(1 + aφ_pκ)) p_t + v₀⁻¹ p_{t-1} = v₀⁻¹κa u_t`, `v₀ = δ + κa`, with the
predetermined `p_{t-1}`. Its characteristic polynomial `P(x) = x² - Tx + D` has `P(0) = v₀⁻¹ > 0`
and `P(1) = -v₀⁻¹aφ_pκ < 0`, so one root lies in `(0, 1)` and the other above one: the
equilibrium is determinate for **every** `φ_p > 0` (and every `v₀ > 0`), not only for
`φ_p > 1` as the book says.

Indexing: `p 0` is the given initial price level (the book's `p_{-1}` at the first date) and the
price level of date `t` is `p (t+1)`, known at `t` (`E_t p_{t+1} = p_{t+1}` in our indexing).
Determinacy is proved directly for any `ExpectationSystem`: with roots `μ₁ ∈ (0,1)` and
`μ₂ > 1`, the quasi-difference `w_t = p_{t+1} - μ₁p_t` solves the forward equation
`w_t = μ₂⁻¹E_t w_{t+1} - μ₂⁻¹f_t`, whose bounded solution is unique (`forward_unique` of the
Cochrane project), and `p` is then recovered backward from `p 0`.

## Main results

* `pl_second_order`, `pl_second_order_div` (p. 28): the second-order equation in prices.
* `pl_char_values` (p. 28): `P(0) = v₀⁻¹ > 0` and `P(1) = -v₀⁻¹aφ_pκ < 0`.
* `pl_roots`: `P(0) > 0 > P(1)` gives real roots `0 < μ₁ < 1 < μ₂`.
* `pl_unique`, `pl_exists`, `pl_determinate`: with such roots the equation has exactly one
  bounded adapted solution from every initial price level.
* `pl_plt_determinate` (p. 28, strengthened): determinacy for every `φ_p > 0` (`a, κ, v₀ > 0`).
* `pl_peg_indeterminate` (p. 28): under a peg (`φ_p = 0`) with `v₀ > 1` there are two bounded
  solutions from the same initial price level.
* `pl_rank` (fn 11, p. 28): RANK is `s = 1`, `λ = 0`, with `v₀ = 1 + κσ` (the Ch 2 `fg_v0`).
* `pl_quasi_difference`, `pl_fg_response`, `pl_fg_decay` (p. 28): the effect on `p_t` (given
  `p_{t-1}`) of a rule shock announced for `t+T` is `μ₂⁻¹(μ₂⁻¹)ᵀ` times its size, which falls
  with the horizon: no forward-guidance puzzle.

## Departures

* p. 28: "With `v₀ ≥ 1`, `φ_p > 1` is sufficient": determinacy holds for every `φ_p > 0` and
  every `v₀ > 0` (`pl_plt_determinate`).
* The forward-guidance claim is formalised for the quasi-difference `p_t - μ₁p_{t-1}`, i.e. the
  response of the price level (and of `κc_t = p_t - p_{t-1}`) with `p_{t-1}` given.
-/

namespace Bilbiie.THANK

open Cochrane.KeynesianStickyPrices Bilbiie.TANK

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- Bilbiie, Ch 4, p. 28: from `c_t = δE_t c_{t+1} - a[i_t - (E_t p_{t+1} - p_t)]`,
`p_t - p_{t-1} = κc_t` and `i_t = φ_p p_t + u_t` (indices shifted, see the module docstring),
`v₀E_t p_{t+1} - (1 + v₀ + aφ_pκ) p_t + p_{t-1} = κa u_t` with `v₀ = δ + κa`. -/
theorem pl_second_order {δ a κ φ : ℝ} {c i u p : ℕ → Ω → ℝ}
    (hadp : ∀ t, 𝔼.E t (p (t + 1)) = p (t + 1))
    (heu : ∀ t, c t = δ • 𝔼.E t (c (t + 1)) - a • (i t - (𝔼.E t (p (t + 2)) - p (t + 1))))
    (hpc : ∀ t, p (t + 1) - p t = κ • c t) (hrule : ∀ t, i t = φ • p (t + 1) + u t) (t : ℕ) :
    (δ + κ * a) • 𝔼.E t (p (t + 2)) - (1 + (δ + κ * a) + a * φ * κ) • p (t + 1) + p t =
      (κ * a) • u t := by
  have hEc : 𝔼.E t (p (t + 2)) - p (t + 1) = κ • 𝔼.E t (c (t + 1)) := by
    have h := hpc (t + 1)
    rw [← map_smul, ← h, map_sub, hadp t]
  have e := heu t
  rw [hrule t] at e
  funext ω
  have e1 := congrFun e ω
  have e2 := congrFun (hpc t) ω
  have e3 := congrFun hEc ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3 ⊢
  linear_combination (-κ) * e1 - e2 + δ * e3

/-- Bilbiie, Ch 4, p. 28: dividing by `v₀ ≠ 0`, the book's form
`E_t p_{t+1} - (1 + v₀⁻¹(1 + aφ_pκ)) p_t + v₀⁻¹ p_{t-1} = v₀⁻¹κa u_t`. -/
theorem pl_second_order_div {v a κ φ : ℝ} (hv : v ≠ 0) {u p : ℕ → Ω → ℝ} {t : ℕ}
    (h : v • 𝔼.E t (p (t + 2)) - (1 + v + a * φ * κ) • p (t + 1) + p t = (κ * a) • u t) :
    𝔼.E t (p (t + 2)) - (1 + v⁻¹ * (1 + a * φ * κ)) • p (t + 1) + v⁻¹ • p t =
      (v⁻¹ * (κ * a)) • u t := by
  have hi : v⁻¹ * v = 1 := inv_mul_cancel₀ hv
  funext ω
  have e := congrFun h ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
  linear_combination v⁻¹ * e - (𝔼.E t (p (t + 2)) ω - p (t + 1) ω) * hi

/-- Bilbiie, Ch 4, p. 28: the characteristic polynomial `x² - Tx + D`, `T = 1 + v₀⁻¹(1 + aφ_pκ)`,
`D = v₀⁻¹`, is positive at `0` and negative at `1`: `P(1) = -v₀⁻¹aφ_pκ` (for `v₀ > 0`,
`aφ_pκ > 0`). -/
theorem pl_char_values {v a φ κ : ℝ} (hv : 0 < v) (haφκ : 0 < a * φ * κ) :
    0 < v⁻¹ ∧ 1 - (1 + v⁻¹ * (1 + a * φ * κ)) + v⁻¹ = -(v⁻¹ * (a * φ * κ)) ∧
      1 - (1 + v⁻¹ * (1 + a * φ * κ)) + v⁻¹ < 0 := by
  have hi : 0 < v⁻¹ := inv_pos.mpr hv
  have e : 1 - (1 + v⁻¹ * (1 + a * φ * κ)) + v⁻¹ = -(v⁻¹ * (a * φ * κ)) := by ring
  refine ⟨hi, e, ?_⟩
  rw [e]
  exact neg_neg_of_pos (mul_pos hi haφκ)

/-- Bilbiie, Ch 4, p. 28: if `x² - Tx + D` is positive at `0` and negative at `1`, its roots are
real with `0 < μ₁ < 1 < μ₂` (`μ₁ + μ₂ = T`, `μ₁μ₂ = D`). -/
theorem pl_roots {T D : ℝ} (hD : 0 < D) (h1 : 1 - T + D < 0) :
    ∃ μ1 μ2 : ℝ, 0 < μ1 ∧ μ1 < 1 ∧ 1 < μ2 ∧ μ1 + μ2 = T ∧ μ1 * μ2 = D := by
  have hT : 1 + D < T := by linarith
  have hT0 : 0 ≤ 1 + D := by linarith
  have hdisc : 0 < T ^ 2 - 4 * D := by
    nlinarith [sq_nonneg (1 - D), mul_self_lt_mul_self hT0 hT]
  set r := Real.sqrt (T ^ 2 - 4 * D) with hr
  have hr2 : r ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hdisc.le
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨(T - r) / 2, (T + r) / 2, ?_, ?_, ?_, by ring, by linear_combination (-1 / 4) * hr2⟩
  · have : r < T := by nlinarith
    linarith
  · by_contra hc
    have h2 : r ≤ T - 2 := by linarith
    nlinarith [mul_self_le_mul_self hr0 h2]
  · by_contra hc
    have h2 : r ≤ 2 - T := by linarith
    nlinarith [mul_self_le_mul_self hr0 h2]

/-- Bilbiie, Ch 4, p. 28: uniqueness. If `μ₁ + μ₂ = T`, `μ₁μ₂ = D` and `μ₂ > 1`, two bounded
adapted solutions of `E_t p_{t+2} - T p_{t+1} + D p_t = f_t` with the same initial value
coincide. -/
theorem pl_unique {T D μ1 μ2 : ℝ} (hsum : μ1 + μ2 = T) (hprod : μ1 * μ2 = D) (hμ2 : 1 < μ2)
    {f p q : ℕ → Ω → ℝ}
    (hp : ∀ t, 𝔼.E t (p (t + 2)) - T • p (t + 1) + D • p t = f t)
    (hq : ∀ t, 𝔼.E t (q (t + 2)) - T • q (t + 1) + D • q t = f t)
    (hpa : ∀ t, 𝔼.E t (p (t + 1)) = p (t + 1)) (hqa : ∀ t, 𝔼.E t (q (t + 1)) = q (t + 1))
    (hpb : BoundedProc p) (hqb : BoundedProc q) (h0 : p 0 = q 0) : p = q := by
  subst hsum hprod
  set d : ℕ → Ω → ℝ := fun t => p t - q t with hd
  have hdrec : ∀ t, 𝔼.E t (d (t + 2)) - (μ1 + μ2) • d (t + 1) + (μ1 * μ2) • d t = 0 := by
    intro t
    simp only [hd, map_sub]
    funext ω
    have e1 := congrFun (hp t) ω
    have e2 := congrFun (hq t) ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 ⊢
    linear_combination e1 - e2
  have hda : ∀ t, 𝔼.E t (d (t + 1)) = d (t + 1) := by
    intro t
    simp only [hd, map_sub, hpa t, hqa t]
  set w : ℕ → Ω → ℝ := fun t => d (t + 1) - μ1 • d t with hw
  have hμ0 : μ2 ≠ 0 := by linarith
  have hinv : μ2⁻¹ * μ2 = 1 := inv_mul_cancel₀ hμ0
  have hwrec : ∀ t, w t = μ2⁻¹ • 𝔼.E t (w (t + 1)) + (0 : ℕ → Ω → ℝ) t := by
    intro t
    have hw1 : w (t + 1) = d (t + 2) - μ1 • d (t + 1) := rfl
    rw [hw1, map_sub, map_smul, hda t]
    funext ω
    have e1 := congrFun (hdrec t) ω
    simp only [hw, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      at e1 ⊢
    linear_combination (-(d (t + 1) ω - μ1 * d t ω)) * hinv - μ2⁻¹ * e1
  have hzero : ∀ t, (0 : ℕ → Ω → ℝ) t = μ2⁻¹ • 𝔼.E t ((0 : ℕ → Ω → ℝ) (t + 1)) +
      (0 : ℕ → Ω → ℝ) t := by
    intro t
    simp
  have habs : |μ2⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_lt_one_of_one_lt₀ hμ2
  obtain ⟨Mp, hMp⟩ := hpb
  obtain ⟨Mq, hMq⟩ := hqb
  have hwb : BoundedProc w := by
    refine ⟨(1 + |μ1|) * (Mp + Mq), fun t ω => ?_⟩
    have hd' : ∀ s, |d s ω| ≤ Mp + Mq := fun s => by
      simp only [hd]
      exact (abs_sub _ _).trans (add_le_add (hMp s ω) (hMq s ω))
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc |d (t + 1) ω - μ1 * d t ω| ≤ |d (t + 1) ω| + |μ1| * |d t ω| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ (Mp + Mq) + |μ1| * (Mp + Mq) := by
          gcongr
          · exact hd' (t + 1)
          · exact hd' t
      _ = (1 + |μ1|) * (Mp + Mq) := by ring
  have hw0 : w = 0 := 𝔼.forward_unique habs hwrec hzero hwb ⟨0, fun _ _ => by simp⟩
  have hd0 : ∀ t, d t = 0 := by
    intro t
    induction t with
    | zero => simp [hd, h0]
    | succ n ih =>
      have e := congrFun hw0 n
      simp only [hw, Pi.zero_apply, ih, smul_zero, sub_zero] at e
      exact e
  funext t ω
  have := congrFun (hd0 t) ω
  simp only [hd, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
  exact this

/-- Bilbiie, Ch 4, p. 28: existence. If `μ₁² - Tμ₁ + D = 0` with `|μ₁| ≤ 1`, then from a bounded
initial price level `p₀` known at date `0`, `p_t = μ₁ᵗ p₀` is a bounded adapted solution of the
homogeneous equation. -/
theorem pl_exists {T D μ1 : ℝ} (hroot : μ1 ^ 2 - T * μ1 + D = 0) (hμ1 : |μ1| ≤ 1)
    {p0 : Ω → ℝ} (hp0 : 𝔼.E 0 p0 = p0) {M : ℝ} (hM : ∀ ω, |p0 ω| ≤ M) :
    let p : ℕ → Ω → ℝ := fun t => μ1 ^ t • p0
    BoundedProc p ∧ (∀ t, 𝔼.E t (p (t + 1)) = p (t + 1)) ∧ p 0 = p0 ∧
      ∀ t, 𝔼.E t (p (t + 2)) - T • p (t + 1) + D • p t = 0 := by
  intro p
  have hE : ∀ t, 𝔼.E t p0 = p0 := fun t => by
    rw [← hp0, 𝔼.known (Nat.zero_le t)]
  refine ⟨⟨M, fun t ω => ?_⟩, fun t => ?_, by simp [p], fun t => ?_⟩
  · simp only [p, Pi.smul_apply, smul_eq_mul, abs_mul, abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hμ1)).trans (hM ω)
  · simp only [p, map_smul, hE]
  · simp only [p, map_smul, hE]
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination μ1 ^ t * p0 ω * hroot

/-- Bilbiie, Ch 4, p. 28: determinacy. If `P(x) = x² - Tx + D` has `P(0) = D > 0` and
`P(1) < 0`, then from every bounded initial price level `p₀` known at date `0` the homogeneous
equation has exactly one bounded adapted solution. -/
theorem pl_determinate {T D : ℝ} (hD : 0 < D) (h1 : 1 - T + D < 0) {p0 : Ω → ℝ}
    (hp0 : 𝔼.E 0 p0 = p0) {M : ℝ} (hM : ∀ ω, |p0 ω| ≤ M) :
    ∃! p : ℕ → Ω → ℝ, BoundedProc p ∧ (∀ t, 𝔼.E t (p (t + 1)) = p (t + 1)) ∧ p 0 = p0 ∧
      ∀ t, 𝔼.E t (p (t + 2)) - T • p (t + 1) + D • p t = 0 := by
  obtain ⟨μ1, μ2, h0, h1', h2, hs, hp⟩ := pl_roots hD h1
  have hroot : μ1 ^ 2 - T * μ1 + D = 0 := by rw [← hs, ← hp]; ring
  have hab : |μ1| ≤ 1 := by rw [abs_of_pos h0]; exact h1'.le
  refine ⟨_, pl_exists 𝔼 hroot hab hp0 hM, ?_⟩
  rintro q ⟨hqb, hqa, hq0, hq⟩
  obtain ⟨hpb, hpa, hp0', hpr⟩ := pl_exists 𝔼 hroot hab hp0 hM
  exact pl_unique 𝔼 hs hp h2 hq hpr hqa hpa hqb hpb (hq0.trans hp0'.symm)

/-- Bilbiie, Ch 4, p. 28 (strengthened): under Wicksellian price-level targeting the THANK
equilibrium is determinate for **every** `φ_p > 0` (with `a, κ > 0` and `v₀ > 0`; the book
states `φ_p > 1` for `v₀ ≥ 1`), including compounding `δ > 1` and the region where a Taylor rule
needs a large response. -/
theorem pl_plt_determinate {v a φ κ : ℝ} (hv : 0 < v) (ha : 0 < a) (hφ : 0 < φ) (hκ : 0 < κ)
    {p0 : Ω → ℝ} (hp0 : 𝔼.E 0 p0 = p0) {M : ℝ} (hM : ∀ ω, |p0 ω| ≤ M) :
    ∃! p : ℕ → Ω → ℝ, BoundedProc p ∧ (∀ t, 𝔼.E t (p (t + 1)) = p (t + 1)) ∧ p 0 = p0 ∧
      ∀ t, 𝔼.E t (p (t + 2)) - (1 + v⁻¹ * (1 + a * φ * κ)) • p (t + 1) + v⁻¹ • p t = 0 := by
  obtain ⟨hD, -, h1⟩ := pl_char_values hv (mul_pos (mul_pos ha hφ) hκ)
  exact pl_determinate 𝔼 hD h1 hp0 hM

/-- Bilbiie, Ch 4, p. 28: under a peg (`φ_p = 0`) with `v₀ > 1` the equation is indeterminate:
`p ≡ 0` and `p_t = 1 - v₀^{-t}` are two different bounded adapted solutions from `p₀ = 0`. -/
theorem pl_peg_indeterminate [Nonempty Ω] {v a κ : ℝ} (hv : 1 < v) :
    ∃ p q : ℕ → Ω → ℝ, p ≠ q ∧ p 0 = q 0 ∧ BoundedProc p ∧ BoundedProc q ∧
      (∀ t, 𝔼.E t (p (t + 1)) = p (t + 1)) ∧ (∀ t, 𝔼.E t (q (t + 1)) = q (t + 1)) ∧
      (∀ t, 𝔼.E t (p (t + 2)) - (1 + v⁻¹ * (1 + a * 0 * κ)) • p (t + 1) + v⁻¹ • p t = 0) ∧
      ∀ t, 𝔼.E t (q (t + 2)) - (1 + v⁻¹ * (1 + a * 0 * κ)) • q (t + 1) + v⁻¹ • q t = 0 := by
  have hx0 : 0 < v⁻¹ := inv_pos.mpr (by linarith)
  have hx1 : v⁻¹ < 1 := inv_lt_one_of_one_lt₀ hv
  refine ⟨0, fun t _ => 1 - v⁻¹ ^ t, ?_, by funext ω; simp, ⟨0, fun _ _ => by simp⟩,
    ⟨2, fun t _ => ?_⟩, fun t => by funext ω; simp, fun t => by rw [𝔼.const],
    fun t => by funext ω; simp, fun t => ?_⟩
  · intro h
    obtain ⟨ω⟩ := ‹Nonempty Ω›
    have := congrFun (congrFun h 1) ω
    simp only [Pi.zero_apply, pow_one] at this
    linarith
  · have h0 : 0 ≤ v⁻¹ ^ t := pow_nonneg hx0.le t
    have h1 : v⁻¹ ^ t ≤ 1 := pow_le_one₀ hx0.le hx1.le
    rw [abs_le]
    constructor <;> linarith
  · rw [𝔼.const]
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring

/-- Bilbiie, Ch 4, fn 11, p. 28: RANK (no risk `s = 1`, no hand-to-mouth `λ = 0`) has
`v₀ = 1 + κσ`, the Ch 2 peg coefficient, which is positive for `κσ ≥ 0`, so price-level
targeting is determinate there too (`pl_plt_determinate`). -/
theorem pl_rank (σ χ κ : ℝ) : v0 1 σ 0 χ κ = RANKCross.fg_v0 κ σ := by
  simp [v0, delta, eulerCoef, RANKCross.fg_v0]

/-- Bilbiie, Ch 4, p. 28: the quasi-difference `w_t = p_{t+1} - μ₁p_t` of a solution of
`E_t p_{t+2} - T p_{t+1} + D p_t = f_t` (roots `μ₁, μ₂`, `μ₂ ≠ 0`) solves the forward equation
`w_t = μ₂⁻¹E_t w_{t+1} - μ₂⁻¹f_t`. -/
theorem pl_quasi_difference {T D μ1 μ2 : ℝ} (hsum : μ1 + μ2 = T) (hprod : μ1 * μ2 = D)
    (hμ0 : μ2 ≠ 0) {f p : ℕ → Ω → ℝ}
    (hp : ∀ t, 𝔼.E t (p (t + 2)) - T • p (t + 1) + D • p t = f t)
    (hpa : ∀ t, 𝔼.E t (p (t + 1)) = p (t + 1)) (t : ℕ) :
    p (t + 1) - μ1 • p t =
      μ2⁻¹ • 𝔼.E t (p (t + 2) - μ1 • p (t + 1)) - μ2⁻¹ • f t := by
  subst hsum hprod
  have hinv : μ2⁻¹ * μ2 = 1 := inv_mul_cancel₀ hμ0
  rw [map_sub, map_smul, hpa t]
  funext ω
  have e1 := congrFun (hp t) ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 ⊢
  linear_combination (-(p (t + 1) ω - μ1 * p t ω)) * hinv - μ2⁻¹ * e1

/-- Bilbiie, Ch 4, p. 28: forward guidance under price-level targeting. For two solutions whose
forcings differ by `ε` at `t+T` only (horizon `N > T`, same terminal expectation of the
quasi-difference), the quasi-difference `p_{t+1} - μ₁p_t` (the date-`t` price level given the
predetermined one) moves by `μ₂⁻¹(μ₂⁻¹)ᵀε` (Ch 2 `fg_response`). -/
theorem pl_fg_response {T D μ1 μ2 ε : ℝ} (hsum : μ1 + μ2 = T) (hprod : μ1 * μ2 = D)
    (hμ0 : μ2 ≠ 0) {f f' p p' : ℕ → Ω → ℝ} (hf : 𝔼.Adapted f) (hf' : 𝔼.Adapted f')
    (hp : ∀ t, 𝔼.E t (p (t + 2)) - T • p (t + 1) + D • p t = f t)
    (hp' : ∀ t, 𝔼.E t (p' (t + 2)) - T • p' (t + 1) + D • p' t = f' t)
    (hpa : ∀ t, 𝔼.E t (p (t + 1)) = p (t + 1)) (hpa' : ∀ t, 𝔼.E t (p' (t + 1)) = p' (t + 1))
    {t Th N : ℕ} (hTN : Th < N)
    (hcut : ∀ j < N, f' (t + j) = f (t + j) - fun _ => if j = Th then ε else 0)
    (hterm : 𝔼.E t (p' (t + N + 1) - μ1 • p' (t + N)) = 𝔼.E t (p (t + N + 1) - μ1 • p (t + N))) :
    (p' (t + 1) - μ1 • p' t) - (p (t + 1) - μ1 • p t) = fun _ => μ2⁻¹ * μ2⁻¹ ^ Th * ε :=
  RANKCross.fg_response 𝔼 (c := fun s => p (s + 1) - μ1 • p s)
    (c' := fun s => p' (s + 1) - μ1 • p' s) hf hf'
    (fun s => pl_quasi_difference 𝔼 hsum hprod hμ0 hp hpa s)
    (fun s => pl_quasi_difference 𝔼 hsum hprod hμ0 hp' hpa' s) hTN hcut hterm

/-- Bilbiie, Ch 4, p. 28: with `μ₂ > 1` the response `μ₂⁻¹(μ₂⁻¹)ᵀε` (`ε > 0`) strictly falls
with the horizon `T`: price-level targeting avoids the forward-guidance puzzle. -/
theorem pl_fg_decay {μ2 ε : ℝ} (hμ2 : 1 < μ2) (hε : 0 < ε) :
    StrictAnti (fun T : ℕ => μ2⁻¹ * μ2⁻¹ ^ T * ε) :=
  (cz_strictAnti_iff (inv_pos.mpr (by linarith)) hε).mpr
    ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hμ2⟩

end Bilbiie.THANK
