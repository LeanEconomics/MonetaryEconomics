/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.Proportional

/-!
# Trading frictions and the Friedman rule

Nosal and Rocheteau (2011), Chapter 6 "The Optimum Quantity of Money", Section 6.6,
pp. 144–150, equations (6.30)–(6.41).

Agents choose to be buyers (measure `n`) or sellers (`1 − n`); a buyer meets a seller with
probability `1 − n`, a seller a buyer with probability `n`, so there are `n (1 − n)` matches.
The terms of trade are a payment function `z(q)` (the real balances needed to buy `q`).
Indifference between the two roles is (6.34), equivalently (6.35)
`n = [u(q) − (1 + i) z(q)] / [u(q) − c(q)]` (`indiff_iff_635`, `wb_eq_ws_iff_634`); for given
`q` the measure of buyers falls with `i` (`nOf_strictAnti`). At the Friedman rule `i = 0` the
equilibrium is unique when `u − z` is strictly concave (`isEqm_unique_fr`), with
`u'(q) = z'(q)` at an interior solution (`foc_fr`).

Near `i = 0`, along an equilibrium path `q(i)` that is differentiable at `0` and satisfies the
first-order condition of (6.36) for all `i` near `0`, the derivatives are (6.37), (6.38) and
(6.41) (`hasDerivAt_q_637`, `hasDerivAt_n_638`, `hasDerivAt_W_641`), stated as genuine
`HasDerivAt` facts. If the protocol delivers `q*` at the Friedman rule (`u'(q*) = c'(q*)`), then
`dn/di = −z(q*)/(u(q*) − c(q*)) < 0` and `dW/di = (2n − 1) z(q*)`, so a deviation from the
Friedman rule raises welfare iff `n > 1/2` (`hasDerivAt_n_eff`, `hasDerivAt_W_eff`,
`deviation_optimal_iff`, `eventually_W_gt_of_half_lt`).

The Hosios condition: the matching function `bs/(b + s)` has elasticity `s/(b + s)` with respect
to `b` (`matching_elasticity`), which is `1 − n`, and (6.39)/(6.40) hold iff `n = 1/2`
(`hosios_iff_half`, `cond639_iff_half`); `n(1 − n)` is maximised exactly at `n = 1/2`.

Proportional bargaining (`z = θ c + (1 − θ) u`): `n = θ − i z/(u − c)` (`nOf_prop`), so `n < θ`
for `i > 0`; if `θ < 1/2` the Friedman rule is globally optimal, with no derivatives
(`prop_fr_optimal`); if `θ ∈ (1/2, 1)` welfare rises for small `i > 0`
(`prop_deviation_optimal`). The hypotheses of the derivative theorems hold for the instance
`u = 2q − q²`, `c = 0`, `z = θ c + (1 − θ) u`, where the path is `q(i) = 1`
(`toy_prop_deviation`).
-/

namespace NosalRocheteau.OptimumQuantity.TradingFrictions

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Proportional

/-! ## (6.32)–(6.35): the composition of buyers and sellers -/

/-- Nosal and Rocheteau (2011), p. 146, (6.35): the measure of buyers making agents indifferent
between the two roles, `n = [u(q) − (1 + i) z(q)] / [u(q) − c(q)]`. -/
noncomputable def nOf (u c z : ℝ → ℝ) (i q : ℝ) : ℝ := (u q - (1 + i) * z q) / (u q - c q)

/-- Nosal and Rocheteau (2011), pp. 145–146, (6.32)–(6.33): the CM values of a buyer and a seller
differ only by `β [−i z(q) + (1 − n)(u(q) − z(q))]` versus `β n [z(q) − c(q)]`, so
`W^b(z) = W^s(z)` iff (6.34) `n [z(q) − c(q)] = (1 − n)[u(q) − z(q)] − i z(q)`. -/
theorem wb_eq_ws_iff_634 (u c z : ℝ → ℝ) {β : ℝ} (hβ : 0 < β) (T x X i q n : ℝ) :
    T + x + β * (-i * z q + (1 - n) * (u q - z q)) + β * X =
        T + x + β * (n * (z q - c q)) + β * X ↔
      n * (z q - c q) = (1 - n) * (u q - z q) - i * z q := by
  constructor
  · intro h
    have h' : β * (-i * z q + (1 - n) * (u q - z q)) = β * (n * (z q - c q)) := by linarith
    have := mul_left_cancel₀ hβ.ne' h'
    linarith
  · intro h
    rw [h]
    ring

/-- Nosal and Rocheteau (2011), p. 146, (6.34) ⇔ (6.35): when `u(q) ≠ c(q)`, the indifference
condition holds iff `n = [u(q) − (1 + i) z(q)] / [u(q) − c(q)]`. -/
theorem indiff_iff_635 (u c z : ℝ → ℝ) {i q n : ℝ} (hD : u q - c q ≠ 0) :
    n * (z q - c q) = (1 - n) * (u q - z q) - i * z q ↔ n = nOf u c z i q := by
  unfold nOf
  rw [eq_div_iff hD]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 146: for given `q` (with `z(q) > 0`, `u(q) > c(q)`) an
increase in `i` reduces the measure of buyers. -/
theorem nOf_strictAnti (u c z : ℝ → ℝ) {q : ℝ} (hz : 0 < z q) (hD : c q < u q) :
    StrictAnti (fun i => nOf u c z i q) := by
  intro i j hij
  unfold nOf
  apply div_lt_div_of_pos_right _ (by linarith)
  nlinarith

/-- Nosal and Rocheteau (2011), p. 147: at the Friedman rule the measure of buyers is the
buyer's share of the match surplus, `n = [u(q) − z(q)] / [u(q) − c(q)]`. -/
theorem nOf_zero (u c z : ℝ → ℝ) (q : ℝ) : nOf u c z 0 q = (u q - z q) / (u q - c q) := by
  unfold nOf
  ring_nf

/-- Nosal and Rocheteau (2011), p. 146: a steady-state monetary equilibrium at rate `i` is a pair
`(q, n)` with `q ∈ (0, q*]` solving (6.36) `max_{q ∈ [0, q*]} {−i z(q) + (1 − n)[u(q) − z(q)]}`
and `n ∈ (0, 1)` satisfying (6.35). -/
def IsEqm (u c z : ℝ → ℝ) (qs i q n : ℝ) : Prop :=
  0 < q ∧ q ≤ qs ∧ IsMaxOn (fun x => -i * z x + (1 - n) * (u x - z x)) (Set.Icc 0 qs) q ∧
    0 < n ∧ n < 1 ∧ n = nOf u c z i q

/-- Nosal and Rocheteau (2011), p. 146: at the Friedman rule, `q` solves (6.36) iff it maximises
`u − z` on `[0, q*]` (the matching probability `1 − n > 0` does not matter). -/
theorem isMaxOn_fr_iff (u z : ℝ → ℝ) {qs q n : ℝ} (hn : n < 1) :
    IsMaxOn (fun x => -0 * z x + (1 - n) * (u x - z x)) (Set.Icc 0 qs) q ↔
      IsMaxOn (fun x => u x - z x) (Set.Icc 0 qs) q := by
  simp only [isMaxOn_iff, neg_zero, zero_mul, zero_add]
  have h1 : 0 < 1 - n := by linarith
  constructor
  · intro h x hx
    exact le_of_mul_le_mul_left (h x hx) h1
  · intro h x hx
    exact mul_le_mul_of_nonneg_left (h x hx) h1.le

/-- Nosal and Rocheteau (2011), p. 146: if `u − z` is strictly concave on `[0, q*]`, the
equilibrium at the Friedman rule is unique: `q` is the maximiser of `u − z` and `n` is then
given by (6.35). -/
theorem isEqm_unique_fr {u c z : ℝ → ℝ} {qs q₁ n₁ q₂ n₂ : ℝ}
    (hconc : StrictConcaveOn ℝ (Set.Icc 0 qs) (fun x => u x - z x))
    (h₁ : IsEqm u c z qs 0 q₁ n₁) (h₂ : IsEqm u c z qs 0 q₂ n₂) : q₁ = q₂ ∧ n₁ = n₂ := by
  obtain ⟨hp₁, hl₁, hm₁, _, hn₁, he₁⟩ := h₁
  obtain ⟨hp₂, hl₂, hm₂, _, hn₂, he₂⟩ := h₂
  rw [isMaxOn_fr_iff u z hn₁] at hm₁
  rw [isMaxOn_fr_iff u z hn₂] at hm₂
  have hx₁ : q₁ ∈ Set.Icc 0 qs := ⟨hp₁.le, hl₁⟩
  have hx₂ : q₂ ∈ Set.Icc 0 qs := ⟨hp₂.le, hl₂⟩
  have hq : q₁ = q₂ := by
    by_contra hne
    have hlt := hconc.2 hx₁ hx₂ hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have hmem : (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂ ∈ Set.Icc 0 qs :=
      hconc.1 hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
    have e1 := hm₁ hx₂
    have e2 := hm₂ hx₁
    have e3 := hm₁ hmem
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at e1 e2 e3 hlt
    linarith
  exact ⟨hq, by rw [he₁, he₂, hq]⟩

/-- Nosal and Rocheteau (2011), p. 146: at an interior solution of (6.36) at the Friedman rule,
with `u` and `z` differentiable, the first-order condition `u'(q) = z'(q)` holds. -/
theorem foc_fr {u c z : ℝ → ℝ} {qs q n : ℝ} (h : IsEqm u c z qs 0 q n) (hlt : q < qs)
    (hu : DifferentiableAt ℝ u q) (hz : DifferentiableAt ℝ z q) : deriv u q = deriv z q := by
  obtain ⟨hp, _, hm, _, hn, _⟩ := h
  rw [isMaxOn_fr_iff u z hn] at hm
  have hloc : IsLocalMax (fun x => u x - z x) q :=
    hm.isLocalMax (Icc_mem_nhds hp hlt)
  have hd := (hu.hasDerivAt.sub hz.hasDerivAt)
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-! ## (6.37), (6.38), (6.41): derivatives at the Friedman rule -/

/-- Nosal and Rocheteau (2011), p. 146, (6.36): the first-order condition of the buyer's
problem, `−i z'(q) + (1 − n)[u'(q) − z'(q)] = 0`, with `n = n(i, q)` from (6.35). -/
noncomputable def focFn (u c z : ℝ → ℝ) (i q : ℝ) : ℝ :=
  -i * deriv z q + (1 - nOf u c z i q) * (deriv u q - deriv z q)

/-- Nosal and Rocheteau (2011), p. 147: social welfare `W = n (1 − n)[u(q) − c(q)]`. -/
noncomputable def welfare (u c z : ℝ → ℝ) (i q : ℝ) : ℝ :=
  nOf u c z i q * (1 - nOf u c z i q) * (u q - c q)

/-- Nosal and Rocheteau (2011), p. 147: the derivative of `i ↦ n(i, q(i))` at `0` along a path
`q(i)` differentiable at `0` (quotient rule). -/
theorem hasDerivAt_n_path {u c z qf : ℝ → ℝ} {q' u1 c1 z1 : ℝ} (hq : HasDerivAt qf q' 0)
    (hu : HasDerivAt u u1 (qf 0)) (hc : HasDerivAt c c1 (qf 0)) (hz : HasDerivAt z z1 (qf 0))
    (hD : u (qf 0) - c (qf 0) ≠ 0) :
    HasDerivAt (fun i => nOf u c z i (qf i))
      ((-z (qf 0) + (u1 - z1) * q' - nOf u c z 0 (qf 0) * ((u1 - c1) * q')) /
        (u (qf 0) - c (qf 0))) 0 := by
  have hU : HasDerivAt (fun i => u (qf i)) (u1 * q') 0 := hu.comp 0 hq
  have hZ : HasDerivAt (fun i => z (qf i)) (z1 * q') 0 := hz.comp 0 hq
  have hC : HasDerivAt (fun i => c (qf i)) (c1 * q') 0 := hc.comp 0 hq
  have hN : HasDerivAt (fun i => u (qf i) - (1 + i) * z (qf i))
      (u1 * q' - (1 * z (qf 0) + (1 + 0) * (z1 * q'))) 0 :=
    hU.sub (((hasDerivAt_id' 0).const_add 1).mul hZ)
  have hDen : HasDerivAt (fun i => u (qf i) - c (qf i)) (u1 * q' - c1 * q') 0 := hU.sub hC
  have h := hN.div hDen hD
  refine h.congr_deriv ?_
  unfold nOf
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 146: along an equilibrium path the first-order condition at
`i = 0` gives `u'(q(0)) = z'(q(0))` when `n(0) ≠ 1`. -/
theorem deriv_eq_of_foc_zero {u c z qf : ℝ → ℝ} (hfoc : ∀ᶠ i in 𝓝 0, focFn u c z i (qf i) = 0)
    (hn1 : nOf u c z 0 (qf 0) ≠ 1) : deriv u (qf 0) = deriv z (qf 0) := by
  have h0 := hfoc.self_of_nhds
  unfold focFn at h0
  have h1 : (1 - nOf u c z 0 (qf 0)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hn1)
  have : (1 - nOf u c z 0 (qf 0)) * (deriv u (qf 0) - deriv z (qf 0)) = 0 := by
    simpa using h0
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h h1
  · linarith

/-- Nosal and Rocheteau (2011), p. 147, (6.37): along an equilibrium path `q(i)`, differentiable
at `0` and satisfying the first-order condition of (6.36) for all `i` near `0`, with
`u''(q) ≠ z''(q)`, `n(0) ≠ 1` and `u(q) ≠ c(q)` at `q = q(0)`:
`dq/di|₀ = z'(q) / ((1 − n)[u''(q) − z''(q)])`. -/
theorem hasDerivAt_q_637 {u c z qf : ℝ → ℝ} {q' u1 c1 z1 u2 z2 : ℝ}
    (hq : HasDerivAt qf q' 0) (hu : HasDerivAt u u1 (qf 0)) (hc : HasDerivAt c c1 (qf 0))
    (hz : HasDerivAt z z1 (qf 0)) (hu2 : HasDerivAt (deriv u) u2 (qf 0))
    (hz2 : HasDerivAt (deriv z) z2 (qf 0)) (hD : u (qf 0) - c (qf 0) ≠ 0)
    (hn1 : nOf u c z 0 (qf 0) ≠ 1) (h2 : u2 - z2 ≠ 0)
    (hfoc : ∀ᶠ i in 𝓝 0, focFn u c z i (qf i) = 0) :
    HasDerivAt qf (z1 / ((1 - nOf u c z 0 (qf 0)) * (u2 - z2))) 0 := by
  have hfoc0 := deriv_eq_of_foc_zero hfoc hn1
  have hNd := hasDerivAt_n_path hq hu hc hz hD
  set n' := (-z (qf 0) + (u1 - z1) * q' - nOf u c z 0 (qf 0) * ((u1 - c1) * q')) /
        (u (qf 0) - c (qf 0))
  have hU1 : HasDerivAt (fun i => deriv u (qf i)) (u2 * q') 0 := hu2.comp 0 hq
  have hZ1 : HasDerivAt (fun i => deriv z (qf i)) (z2 * q') 0 := hz2.comp 0 hq
  have hΦ : HasDerivAt (fun i => focFn u c z i (qf i))
      ((-1 * deriv z (qf 0) + -0 * (z2 * q')) +
        ((0 - n') * (deriv u (qf 0) - deriv z (qf 0)) +
          (1 - nOf u c z 0 (qf 0)) * (u2 * q' - z2 * q'))) 0 :=
    (((hasDerivAt_id' 0).neg).mul hZ1).add (((hasDerivAt_const 0 1).sub hNd).mul (hU1.sub hZ1))
  have h0 : HasDerivAt (fun i => focFn u c z i (qf i)) 0 0 :=
    (hasDerivAt_const 0 0).congr_of_eventuallyEq hfoc
  have he := hΦ.unique h0
  rw [hfoc0, sub_self, mul_zero, zero_add, hz.deriv] at he
  have h1 : (1 - nOf u c z 0 (qf 0)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hn1)
  have hq' : q' = z1 / ((1 - nOf u c z 0 (qf 0)) * (u2 - z2)) := by
    field_simp
    linarith
  rwa [← hq']

/-- Nosal and Rocheteau (2011), p. 147, (6.38): under the hypotheses of `hasDerivAt_q_637`,
`dn/di|₀ = −[u(q) − c(q)]⁻¹ (n/(1 − n) · z'(q)[u'(q) − c'(q)]/[u''(q) − z''(q)] + z(q))`. -/
theorem hasDerivAt_n_638 {u c z qf : ℝ → ℝ} {q' u1 c1 z1 u2 z2 : ℝ}
    (hq : HasDerivAt qf q' 0) (hu : HasDerivAt u u1 (qf 0)) (hc : HasDerivAt c c1 (qf 0))
    (hz : HasDerivAt z z1 (qf 0)) (hu2 : HasDerivAt (deriv u) u2 (qf 0))
    (hz2 : HasDerivAt (deriv z) z2 (qf 0)) (hD : u (qf 0) - c (qf 0) ≠ 0)
    (hn1 : nOf u c z 0 (qf 0) ≠ 1) (h2 : u2 - z2 ≠ 0)
    (hfoc : ∀ᶠ i in 𝓝 0, focFn u c z i (qf i) = 0) :
    HasDerivAt (fun i => nOf u c z i (qf i))
      (-(u (qf 0) - c (qf 0))⁻¹ *
        (nOf u c z 0 (qf 0) / (1 - nOf u c z 0 (qf 0)) * (z1 * (u1 - c1) / (u2 - z2)) +
          z (qf 0))) 0 := by
  have hq' := (hasDerivAt_q_637 hq hu hc hz hu2 hz2 hD hn1 h2 hfoc).unique hq
  have hfoc0 := deriv_eq_of_foc_zero hfoc hn1
  rw [hu.deriv, hz.deriv] at hfoc0
  refine (hasDerivAt_n_path hq hu hc hz hD).congr_deriv ?_
  rw [← hq', hfoc0, sub_self, zero_mul]
  have h1 : (1 - nOf u c z 0 (qf 0)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hn1)
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 148, (6.41): under the hypotheses of `hasDerivAt_q_637`,
`dW/di|₀ = u'(q)[u'(q) − c'(q)] n² / ([u''(q) − z''(q)](1 − n)) + (2n − 1) z(q)`
(the book's `u'(q)` in the first term equals `z'(q)` by the first-order condition). -/
theorem hasDerivAt_W_641 {u c z qf : ℝ → ℝ} {q' u1 c1 z1 u2 z2 : ℝ}
    (hq : HasDerivAt qf q' 0) (hu : HasDerivAt u u1 (qf 0)) (hc : HasDerivAt c c1 (qf 0))
    (hz : HasDerivAt z z1 (qf 0)) (hu2 : HasDerivAt (deriv u) u2 (qf 0))
    (hz2 : HasDerivAt (deriv z) z2 (qf 0)) (hD : u (qf 0) - c (qf 0) ≠ 0)
    (hn1 : nOf u c z 0 (qf 0) ≠ 1) (h2 : u2 - z2 ≠ 0)
    (hfoc : ∀ᶠ i in 𝓝 0, focFn u c z i (qf i) = 0) :
    HasDerivAt (fun i => welfare u c z i (qf i))
      (u1 * (u1 - c1) * nOf u c z 0 (qf 0) ^ 2 / ((u2 - z2) * (1 - nOf u c z 0 (qf 0))) +
        (2 * nOf u c z 0 (qf 0) - 1) * z (qf 0)) 0 := by
  have hq' := (hasDerivAt_q_637 hq hu hc hz hu2 hz2 hD hn1 h2 hfoc).unique hq
  have hfoc0 := deriv_eq_of_foc_zero hfoc hn1
  rw [hu.deriv, hz.deriv] at hfoc0
  have hN := hasDerivAt_n_path hq hu hc hz hD
  have hS : HasDerivAt (fun i => u (qf i) - c (qf i)) (u1 * q' - c1 * q') 0 :=
    (hu.comp 0 hq).sub (hc.comp 0 hq)
  set n' := (-z (qf 0) + (u1 - z1) * q' - nOf u c z 0 (qf 0) * ((u1 - c1) * q')) /
    (u (qf 0) - c (qf 0)) with hn'
  have hW : HasDerivAt (fun i => welfare u c z i (qf i))
      ((n' * (1 - nOf u c z 0 (qf 0)) + nOf u c z 0 (qf 0) * (0 - n')) * (u (qf 0) - c (qf 0)) +
        nOf u c z 0 (qf 0) * (1 - nOf u c z 0 (qf 0)) * (u1 * q' - c1 * q')) 0 :=
    (hN.mul ((hasDerivAt_const 0 1).sub hN)).mul hS
  refine hW.congr_deriv ?_
  rw [hn', ← hq', hfoc0, sub_self, zero_mul]
  have h1 : (1 - nOf u c z 0 (qf 0)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hn1)
  field_simp
  ring

/-! ## When the protocol delivers `q*` at the Friedman rule -/

/-- Nosal and Rocheteau (2011), p. 147: if `q(0) = q*` (so `u'(q) = c'(q)`), then
`dn/di|₀ = −z(q*)/(u(q*) − c(q*))`. -/
theorem hasDerivAt_n_eff {u c z qf : ℝ → ℝ} {q' u1 c1 z1 u2 z2 : ℝ}
    (hq : HasDerivAt qf q' 0) (hu : HasDerivAt u u1 (qf 0)) (hc : HasDerivAt c c1 (qf 0))
    (hz : HasDerivAt z z1 (qf 0)) (hu2 : HasDerivAt (deriv u) u2 (qf 0))
    (hz2 : HasDerivAt (deriv z) z2 (qf 0)) (hD : u (qf 0) - c (qf 0) ≠ 0)
    (hn1 : nOf u c z 0 (qf 0) ≠ 1) (h2 : u2 - z2 ≠ 0)
    (hfoc : ∀ᶠ i in 𝓝 0, focFn u c z i (qf i) = 0) (heff : u1 = c1) :
    HasDerivAt (fun i => nOf u c z i (qf i)) (-z (qf 0) / (u (qf 0) - c (qf 0))) 0 := by
  refine (hasDerivAt_n_638 hq hu hc hz hu2 hz2 hD hn1 h2 hfoc).congr_deriv ?_
  rw [heff, sub_self, mul_zero, zero_div, mul_zero, zero_add]
  ring

/-- Nosal and Rocheteau (2011), p. 147: with `q(0) = q*`, `z(q*) > 0` and `u(q*) > c(q*)`, the
measure of buyers falls with inflation near the Friedman rule (the hot potato effect). -/
theorem dn_di_neg {zq D : ℝ} (hz : 0 < zq) (hD : 0 < D) : -zq / D < 0 :=
  div_neg_of_neg_of_pos (by linarith) hD

/-- Nosal and Rocheteau (2011), p. 148: if `q(0) = q*` (`u'(q) = c'(q)`), then
`dW/di|₀ = (2n − 1) z(q*)`. -/
theorem hasDerivAt_W_eff {u c z qf : ℝ → ℝ} {q' u1 c1 z1 u2 z2 : ℝ}
    (hq : HasDerivAt qf q' 0) (hu : HasDerivAt u u1 (qf 0)) (hc : HasDerivAt c c1 (qf 0))
    (hz : HasDerivAt z z1 (qf 0)) (hu2 : HasDerivAt (deriv u) u2 (qf 0))
    (hz2 : HasDerivAt (deriv z) z2 (qf 0)) (hD : u (qf 0) - c (qf 0) ≠ 0)
    (hn1 : nOf u c z 0 (qf 0) ≠ 1) (h2 : u2 - z2 ≠ 0)
    (hfoc : ∀ᶠ i in 𝓝 0, focFn u c z i (qf i) = 0) (heff : u1 = c1) :
    HasDerivAt (fun i => welfare u c z i (qf i))
      ((2 * nOf u c z 0 (qf 0) - 1) * z (qf 0)) 0 := by
  refine (hasDerivAt_W_641 hq hu hc hz hu2 hz2 hD hn1 h2 hfoc).congr_deriv ?_
  rw [heff, sub_self, mul_zero, zero_mul, zero_div, zero_add]

/-- Nosal and Rocheteau (2011), p. 148: with `z(q*) > 0`, `dW/di|₀ = (2n − 1) z(q*) > 0` iff
`n > 1/2`. -/
theorem deviation_optimal_iff {n zq : ℝ} (hz : 0 < zq) : 0 < (2 * n - 1) * zq ↔ 1 / 2 < n := by
  rw [mul_pos_iff_of_pos_right hz]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 148: a positive derivative at `x` means the function is larger
just to the right of `x`. -/
theorem eventually_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x)
    (hd : 0 < d) : ∀ᶠ y in 𝓝[>] x, f x < f y := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp h).mono_left
    (nhdsWithin_mono _ (fun y (hy : x < y) => hy.ne'))
  filter_upwards [ht.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with y h1 (h2 : x < y)
  rw [slope_def_field] at h1
  have := (div_pos_iff_of_pos_right (sub_pos.mpr h2)).mp h1
  linarith

/-- Nosal and Rocheteau (2011), p. 148: if `q(0) = q*`, `z(q*) > 0` and `n(0) > 1/2`, then a
small deviation from the Friedman rule raises welfare: `W(i) > W(0)` for all small `i > 0`. -/
theorem eventually_W_gt_of_half_lt {u c z qf : ℝ → ℝ} {q' u1 c1 z1 u2 z2 : ℝ}
    (hq : HasDerivAt qf q' 0) (hu : HasDerivAt u u1 (qf 0)) (hc : HasDerivAt c c1 (qf 0))
    (hz : HasDerivAt z z1 (qf 0)) (hu2 : HasDerivAt (deriv u) u2 (qf 0))
    (hz2 : HasDerivAt (deriv z) z2 (qf 0)) (hD : u (qf 0) - c (qf 0) ≠ 0)
    (hn1 : nOf u c z 0 (qf 0) ≠ 1) (h2 : u2 - z2 ≠ 0)
    (hfoc : ∀ᶠ i in 𝓝 0, focFn u c z i (qf i) = 0) (heff : u1 = c1) (hzq : 0 < z (qf 0))
    (hhalf : 1 / 2 < nOf u c z 0 (qf 0)) :
    ∀ᶠ i in 𝓝[>] 0, welfare u c z 0 (qf 0) < welfare u c z i (qf i) :=
  eventually_gt_of_hasDerivAt_pos (f := fun i => welfare u c z i (qf i))
    (hasDerivAt_W_eff hq hu hc hz hu2 hz2 hD hn1 h2 hfoc heff)
    ((deviation_optimal_iff hzq).mpr hhalf)

/-! ## (6.39)–(6.40): the Hosios condition -/

/-- Nosal and Rocheteau (2011), p. 148: the matching function `ℳ(b, s) = b s/(b + s)` has
`∂ℳ/∂b = s²/(b + s)²`. -/
theorem hasDerivAt_matching {b s : ℝ} (h : b + s ≠ 0) :
    HasDerivAt (fun x => x * s / (x + s)) (s ^ 2 / (b + s) ^ 2) b := by
  have h1 := ((hasDerivAt_id' b).mul_const s).div ((hasDerivAt_id' b).add_const s) h
  refine h1.congr_deriv ?_
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 148, (6.40): the elasticity of the matching function with
respect to the measure of buyers is `(∂ℳ/∂b)(b/ℳ) = s/(b + s)`. -/
theorem matching_elasticity {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    s ^ 2 / (b + s) ^ 2 * (b / (b * s / (b + s))) = s / (b + s) := by
  field_simp

/-- Nosal and Rocheteau (2011), p. 148, (6.40): with `b = n` buyers and `s = 1 − n` sellers the
elasticity is `1 − n`. -/
theorem matching_elasticity_n {n : ℝ} (h0 : 0 < n) (h1 : n < 1) :
    (1 - n) ^ 2 / (n + (1 - n)) ^ 2 * (n / (n * (1 - n) / (n + (1 - n)))) = 1 - n := by
  rw [matching_elasticity h0 (by linarith)]
  ring

/-- Nosal and Rocheteau (2011), p. 148, (6.40): at the Friedman rule, with `n` the buyer's share
(6.35), the Hosios condition `1 − n = [u(q*) − z(q*)]/[u(q*) − c(q*)]` holds iff `n = 1/2`. -/
theorem hosios_iff_half (u c z : ℝ → ℝ) (qs : ℝ) :
    1 - nOf u c z 0 qs = (u qs - z qs) / (u qs - c qs) ↔ nOf u c z 0 qs = 1 / 2 := by
  rw [← nOf_zero]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 147, (6.39): the buyer's share of the surplus is `1/2` iff the
equilibrium measure of buyers at the Friedman rule is `n = 1/2`. -/
theorem cond639_iff_half (u c z : ℝ → ℝ) (qs : ℝ) :
    (u qs - z qs) / (u qs - c qs) = 1 / 2 ↔ nOf u c z 0 qs = 1 / 2 := by
  rw [nOf_zero]

/-- Nosal and Rocheteau (2011), p. 145: the number of matches `n (1 − n)` is at most `1/4`. -/
theorem matches_le (n : ℝ) : n * (1 - n) ≤ 1 / 4 := by nlinarith [sq_nonneg (n - 1 / 2)]

/-- Nosal and Rocheteau (2011), p. 145: the number of matches is maximised only at `n = 1/2`. -/
theorem matches_eq_iff (n : ℝ) : n * (1 - n) = 1 / 4 ↔ n = 1 / 2 := by
  constructor
  · intro h
    have : (n - 1 / 2) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro h
    rw [h]
    norm_num

/-- Nosal and Rocheteau (2011), p. 149: the number of matches `n (1 − n)` is strictly increasing
for `n ≤ 1/2`. -/
theorem matches_strictMonoOn : StrictMonoOn (fun n : ℝ => n * (1 - n)) (Set.Iic (1 / 2)) := by
  intro x (hx : x ≤ 1 / 2) y (hy : y ≤ 1 / 2) hxy
  simp only
  nlinarith

/-! ## Proportional bargaining -/

/-- Nosal and Rocheteau (2011), p. 149: under proportional bargaining,
`z(q) = θ c(q) + (1 − θ) u(q)`, the measure of buyers is `n = θ − i z(q)/(u(q) − c(q))`. -/
theorem nOf_prop (u c : ℝ → ℝ) (θ i q : ℝ) (hD : u q - c q ≠ 0) :
    nOf u c (fun x => θ * c x + (1 - θ) * u x) i q =
      θ - i * (θ * c q + (1 - θ) * u q) / (u q - c q) := by
  unfold nOf
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 149: under proportional bargaining (preferences `P`),
`n < θ` for every `i > 0` and `q ∈ (0, q*]`. -/
theorem nOf_prop_lt (P : DMPrefs) {θ i q : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hi : 0 < i)
    (hq : 0 < q) (hqs : q ≤ P.qstar) : nOf P.u P.c (zP P θ) i q < θ := by
  have hD : P.c q < P.u q := (P.c_lt_u_iff hq).mpr (hqs.trans_lt P.qstar_lt_qbar)
  have hz : 0 < zP P θ q := by
    unfold zP
    have := P.c_pos hq
    have := P.u_pos hq
    rcases h0.lt_or_eq with h | h
    · positivity
    · rw [← h]; simpa using P.u_pos hq
  have := nOf_prop P.u P.c θ i q (by linarith)
  unfold zP
  rw [this]
  have : 0 < i * (θ * P.c q + (1 - θ) * P.u q) / (P.u q - P.c q) :=
    div_pos (mul_pos hi (by simpa [zP] using hz)) (by linarith)
  linarith

/-- Nosal and Rocheteau (2011), p. 149: under proportional bargaining with `θ ∈ (0, 1)` the
Friedman rule equilibrium is `(q*, θ)`. -/
theorem prop_fr_isEqm (P : DMPrefs) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    IsEqm P.u P.c (zP P θ) P.qstar 0 P.qstar θ := by
  have hS := P.surplus_qstar_pos
  have hn : nOf P.u P.c (zP P θ) 0 P.qstar = θ := by
    rw [nOf_zero, u_sub_zP]
    unfold DMPrefs.surplus at hS ⊢
    field_simp
  refine ⟨P.qstar_pos, le_rfl, ?_, h0, h1, hn.symm⟩
  rw [isMaxOn_fr_iff _ _ h1]
  intro x hx
  simp only [Set.mem_ofPred_eq, u_sub_zP]
  exact mul_le_mul_of_nonneg_left (P.qstar_isMaxOn (Set.mem_Ici.mpr hx.1)) h0.le

/-- Nosal and Rocheteau (2011), p. 149: under proportional bargaining with `θ < 1/2` the Friedman
rule is globally optimal: in every equilibrium `(q, n)` at `i > 0`,
`n (1 − n)[u(q) − c(q)] < θ (1 − θ)[u(q*) − c(q*)]`, the welfare at the Friedman rule. -/
theorem prop_fr_optimal (P : DMPrefs) {θ i q n : ℝ} (h0 : 0 ≤ θ) (hθ : θ < 1 / 2) (hi : 0 < i)
    (h : IsEqm P.u P.c (zP P θ) P.qstar i q n) :
    n * (1 - n) * P.surplus q < θ * (1 - θ) * P.surplus P.qstar := by
  obtain ⟨hq, hqs, _, hn0, _, hne⟩ := h
  have hlt : n < θ := hne ▸ nOf_prop_lt P h0 (by linarith) hi hq hqs
  have hm : n * (1 - n) < θ * (1 - θ) :=
    matches_strictMonoOn (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr hθ.le) hlt
  have hSq : 0 ≤ P.surplus q := by
    have := P.surplus_strictMonoOn.monotoneOn ⟨le_rfl, P.qstar_pos.le⟩ ⟨hq.le, hqs⟩ hq.le
    rwa [P.surplus_zero] at this
  have hSle : P.surplus q ≤ P.surplus P.qstar := P.qstar_isMaxOn (Set.mem_Ici.mpr hq.le)
  have hS := P.surplus_qstar_pos
  have hnn : 0 < n * (1 - n) := by nlinarith
  calc n * (1 - n) * P.surplus q ≤ n * (1 - n) * P.surplus P.qstar :=
        mul_le_mul_of_nonneg_left hSle hnn.le
    _ < θ * (1 - θ) * P.surplus P.qstar := mul_lt_mul_of_pos_right hm hS

/-- Nosal and Rocheteau (2011), p. 148: under proportional bargaining with `θ ∈ (1/2, 1)`, along
an equilibrium path through `q(0) = q*` (`u'(q*) = c'(q*)`) satisfying the hypotheses of
`hasDerivAt_q_637`, welfare is higher for all small `i > 0` than at the Friedman rule. -/
theorem prop_deviation_optimal {u c qf : ℝ → ℝ} {θ q' u1 c1 z1 u2 z2 : ℝ} (hθ : 1 / 2 < θ)
    (hq : HasDerivAt qf q' 0) (hu : HasDerivAt u u1 (qf 0)) (hc : HasDerivAt c c1 (qf 0))
    (hz : HasDerivAt (fun x => θ * c x + (1 - θ) * u x) z1 (qf 0))
    (hu2 : HasDerivAt (deriv u) u2 (qf 0))
    (hz2 : HasDerivAt (deriv (fun x => θ * c x + (1 - θ) * u x)) z2 (qf 0))
    (hD : c (qf 0) < u (qf 0)) (hzq : 0 < θ * c (qf 0) + (1 - θ) * u (qf 0))
    (hθ1 : θ < 1) (h2 : u2 - z2 ≠ 0)
    (hfoc : ∀ᶠ i in 𝓝 0, focFn u c (fun x => θ * c x + (1 - θ) * u x) i (qf i) = 0)
    (heff : u1 = c1) :
    ∀ᶠ i in 𝓝[>] 0, welfare u c (fun x => θ * c x + (1 - θ) * u x) 0 (qf 0) <
      welfare u c (fun x => θ * c x + (1 - θ) * u x) i (qf i) := by
  have hn : nOf u c (fun x => θ * c x + (1 - θ) * u x) 0 (qf 0) = θ := by
    rw [nOf_prop u c θ 0 (qf 0) (by linarith)]
    ring
  exact eventually_W_gt_of_half_lt hq hu hc hz hu2 hz2 (by linarith) (by rw [hn]; linarith) h2
    hfoc heff hzq (by rw [hn]; exact hθ)

/-! ## Instance of the derivative hypotheses -/

/-- Nosal and Rocheteau (2011), p. 148: instance `u = 2q − q²`, `c = 0` of the derivative of the
utility function, `u'(q) = 2 − 2q`. -/
theorem toy_deriv_u : deriv (fun x : ℝ => 2 * x - x ^ 2) = fun x => 2 - 2 * x := by
  funext x
  have h := ((hasDerivAt_id' x).const_mul 2).sub (hasDerivAt_pow 2 x)
  refine h.deriv.trans ?_
  ring

/-- Nosal and Rocheteau (2011), p. 148: instance of the proportional payment
`z = θ c + (1 − θ) u` with `u = 2q − q²`, `c = 0`: `z'(q) = (1 − θ)(2 − 2q)`. -/
theorem toy_deriv_z (θ : ℝ) :
    deriv (fun x : ℝ => θ * (fun _ : ℝ => (0 : ℝ)) x + (1 - θ) * (2 * x - x ^ 2)) =
      fun x => (1 - θ) * (2 - 2 * x) := by
  funext x
  have h := ((((hasDerivAt_id' x).const_mul 2).sub (hasDerivAt_pow 2 x)).const_mul
    (1 - θ)).const_add (θ * 0)
  have e : (fun x : ℝ => θ * (fun _ : ℝ => (0 : ℝ)) x + (1 - θ) * (2 * x - x ^ 2)) =
      fun x => θ * 0 + (1 - θ) * (2 * x - x ^ 2) := rfl
  rw [e]
  refine h.deriv.trans ?_
  ring

/-- Nosal and Rocheteau (2011), p. 148: the hypotheses of `prop_deviation_optimal` are
satisfiable: for `u = 2q − q²`, `c = 0`, proportional bargaining with `θ ∈ (1/2, 1)` and the
equilibrium path `q(i) = 1 = q*` (`n(i) = θ − i(1 − θ)`), welfare rises for small `i > 0`. -/
theorem toy_prop_deviation {θ : ℝ} (hθ : 1 / 2 < θ) (hθ1 : θ < 1) :
    ∀ᶠ i in 𝓝[>] 0,
      welfare (fun x => 2 * x - x ^ 2) (fun _ => 0)
          (fun x => θ * (fun _ : ℝ => (0 : ℝ)) x + (1 - θ) * (2 * x - x ^ 2)) 0 1 <
        welfare (fun x => 2 * x - x ^ 2) (fun _ => 0)
          (fun x => θ * (fun _ : ℝ => (0 : ℝ)) x + (1 - θ) * (2 * x - x ^ 2)) i 1 := by
  have hu1 : HasDerivAt (fun x : ℝ => 2 * x - x ^ 2) 0 1 := by
    have h := ((hasDerivAt_id' (1 : ℝ)).const_mul 2).sub (hasDerivAt_pow 2 (1 : ℝ))
    refine h.congr_deriv ?_
    norm_num
  have hu2 : HasDerivAt (deriv (fun x : ℝ => 2 * x - x ^ 2)) (-2) 1 := by
    rw [toy_deriv_u]
    have h := ((hasDerivAt_id' (1 : ℝ)).const_mul 2).const_sub 2
    refine h.congr_deriv ?_
    norm_num
  have hz1 : HasDerivAt
      (fun x : ℝ => θ * (fun _ : ℝ => (0 : ℝ)) x + (1 - θ) * (2 * x - x ^ 2)) 0 1 := by
    have h := (hu1.const_mul (1 - θ)).const_add (θ * 0)
    refine h.congr_deriv ?_
    ring
  have hz2 : HasDerivAt
      (deriv (fun x : ℝ => θ * (fun _ : ℝ => (0 : ℝ)) x + (1 - θ) * (2 * x - x ^ 2)))
      (-2 * (1 - θ)) 1 := by
    rw [toy_deriv_z]
    have h := ((((hasDerivAt_id' (1 : ℝ)).const_mul 2).const_sub 2).const_mul (1 - θ))
    refine h.congr_deriv ?_
    ring
  have hfoc : ∀ᶠ i in 𝓝 (0 : ℝ), focFn (fun x => 2 * x - x ^ 2) (fun _ => 0)
      (fun x => θ * (fun _ : ℝ => (0 : ℝ)) x + (1 - θ) * (2 * x - x ^ 2)) i ((fun _ => 1) i) = 0 :=
    Eventually.of_forall fun i => by
      simp only [focFn, toy_deriv_u, toy_deriv_z]
      ring
  exact prop_deviation_optimal (qf := fun _ => (1 : ℝ)) hθ (hasDerivAt_const 0 1) hu1
    (hasDerivAt_const 1 0) hz1 hu2 hz2 (by norm_num) (by norm_num; linarith) hθ1
    (by linarith) hfoc rfl

/-! ## Instance with book preferences: `u = 2√q`, `c = q`, proportional bargaining -/

/-- Nosal and Rocheteau (2011), p. 146, (6.36) for `u = 2√q`, `c = q` and proportional
bargaining: with `s = √q`, `s (2 − s)` times the first-order condition is the quadratic
`A s² + B s + C`; this is `A(i) = θ (1 − θ)(1 + i)`. -/
def pathA (θ i : ℝ) : ℝ := θ * (1 - θ) * (1 + i)

/-- Nosal and Rocheteau (2011), p. 146: the linear coefficient
`B(i) = −3θ(1 − θ) + i (1 − 5θ + 3θ²)` of the first-order quadratic. -/
def pathB (θ i : ℝ) : ℝ := -3 * θ * (1 - θ) + i * (1 - 5 * θ + 3 * θ ^ 2)

/-- Nosal and Rocheteau (2011), p. 146: the constant `C(i) = 2(1 − θ)(θ − i(1 − θ))` of the
first-order quadratic. -/
def pathC (θ i : ℝ) : ℝ := 2 * (1 - θ) * (θ - i * (1 - θ))

/-- Nosal and Rocheteau (2011), p. 147: `s(i) = √q(i)`, the smaller root of the first-order
quadratic (`s(0) = 1`). -/
noncomputable def pathS (θ i : ℝ) : ℝ :=
  (-pathB θ i - Real.sqrt (pathB θ i ^ 2 - 4 * pathA θ i * pathC θ i)) / (2 * pathA θ i)

/-- Nosal and Rocheteau (2011), p. 147: the equilibrium path `q(i) = s(i)²` of (6.36) for
`u = 2√q`, `c = q` and proportional bargaining. -/
noncomputable def qPath (θ i : ℝ) : ℝ := pathS θ i ^ 2

/-- Nosal and Rocheteau (2011), p. 147: `s(0) = 1`, so `q(0) = 1 = q*`. -/
theorem pathS_zero {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : pathS θ 0 = 1 := by
  have hp : 0 < θ * (1 - θ) := mul_pos h0 (by linarith)
  have hD : pathB θ 0 ^ 2 - 4 * pathA θ 0 * pathC θ 0 = (θ * (1 - θ)) ^ 2 := by
    simp only [pathA, pathB, pathC]
    ring
  unfold pathS
  rw [hD, Real.sqrt_sq hp.le]
  simp only [pathA, pathB]
  have hne : (1 - θ) ≠ 0 := by linarith
  have hne' : θ ≠ 0 := h0.ne'
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 147: the root `s(i)` is differentiable at `i = 0`. -/
theorem pathS_differentiableAt {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    DifferentiableAt ℝ (pathS θ) 0 := by
  have hp : 0 < θ * (1 - θ) := mul_pos h0 (by linarith)
  have hD : (-3 * θ * (1 - θ) + 0 * (1 - 5 * θ + 3 * θ ^ 2)) ^ 2 -
      4 * (θ * (1 - θ) * (1 + 0)) * (2 * (1 - θ) * (θ - 0 * (1 - θ))) ≠ 0 := by
    have : (-3 * θ * (1 - θ) + 0 * (1 - 5 * θ + 3 * θ ^ 2)) ^ 2 -
        4 * (θ * (1 - θ) * (1 + 0)) * (2 * (1 - θ) * (θ - 0 * (1 - θ))) = (θ * (1 - θ)) ^ 2 := by
      ring
    rw [this]
    positivity
  have hA : 2 * (θ * (1 - θ) * (1 + 0)) ≠ 0 := by
    rw [add_zero, mul_one]
    positivity
  have h : DifferentiableAt ℝ (fun i : ℝ => (-(-3 * θ * (1 - θ) + i * (1 - 5 * θ + 3 * θ ^ 2)) -
      Real.sqrt ((-3 * θ * (1 - θ) + i * (1 - 5 * θ + 3 * θ ^ 2)) ^ 2 -
        4 * (θ * (1 - θ) * (1 + i)) * (2 * (1 - θ) * (θ - i * (1 - θ))))) /
      (2 * (θ * (1 - θ) * (1 + i)))) 0 := by
    fun_prop (disch := assumption)
  exact h

/-- Nosal and Rocheteau (2011), p. 147: wherever the discriminant is nonnegative and
`A(i) ≠ 0`, `s(i)` solves the first-order quadratic `A s² + B s + C = 0`. -/
theorem pathS_quad {θ i : ℝ} (hA : pathA θ i ≠ 0)
    (hD : 0 ≤ pathB θ i ^ 2 - 4 * pathA θ i * pathC θ i) :
    pathA θ i * pathS θ i ^ 2 + pathB θ i * pathS θ i + pathC θ i = 0 := by
  have hr := Real.sq_sqrt hD
  unfold pathS
  set r := Real.sqrt (pathB θ i ^ 2 - 4 * pathA θ i * pathC θ i)
  field_simp
  linear_combination hr

/-- Nosal and Rocheteau (2011), p. 147: `u'(q) = 1/√q` for `u = 2√q` at `q > 0`. -/
theorem sqrtLinear_hasDerivAt_u {q : ℝ} (hq : 0 < q) :
    HasDerivAt Examples.sqrtLinear.u (Real.sqrt q)⁻¹ q := by
  have h := (Real.hasDerivAt_sqrt hq.ne').const_mul 2
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  refine h.congr_deriv ?_
  field_simp

/-- Nosal and Rocheteau (2011), p. 147: the proportional payment `θ q + (1 − θ) 2√q` has
derivative `θ + (1 − θ)/√q` at `q > 0`. -/
theorem sqrtLinear_hasDerivAt_z (θ : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun x => θ * Examples.sqrtLinear.c x + (1 - θ) * Examples.sqrtLinear.u x)
      (θ + (1 - θ) * (Real.sqrt q)⁻¹) q := by
  have h := ((hasDerivAt_id' q).const_mul θ).add ((sqrtLinear_hasDerivAt_u hq).const_mul (1 - θ))
  refine h.congr_deriv ?_
  ring

/-- Nosal and Rocheteau (2011), p. 147: the second derivatives at `q* = 1`: `u''(1) = −1/2`. -/
theorem sqrtLinear_hasDerivAt_du : HasDerivAt (deriv Examples.sqrtLinear.u) (-1 / 2) 1 := by
  have h := (Real.hasDerivAt_sqrt (one_ne_zero (α := ℝ))).inv (by simp)
  have e : deriv Examples.sqrtLinear.u =ᶠ[𝓝 1] fun q => (Real.sqrt q)⁻¹ := by
    filter_upwards [Ioi_mem_nhds one_pos] with q (hq : 0 < q)
    exact (sqrtLinear_hasDerivAt_u hq).deriv
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  simp
  norm_num

/-- Nosal and Rocheteau (2011), p. 147: `z''(1) = −(1 − θ)/2` for the proportional payment. -/
theorem sqrtLinear_hasDerivAt_dz (θ : ℝ) :
    HasDerivAt
      (deriv (fun x => θ * Examples.sqrtLinear.c x + (1 - θ) * Examples.sqrtLinear.u x))
      (-(1 - θ) / 2) 1 := by
  have h := (((Real.hasDerivAt_sqrt (one_ne_zero (α := ℝ))).inv (by simp)).const_mul
    (1 - θ)).const_add θ
  have e : deriv (fun x => θ * Examples.sqrtLinear.c x + (1 - θ) * Examples.sqrtLinear.u x)
      =ᶠ[𝓝 1] fun q => θ + (1 - θ) * (Real.sqrt q)⁻¹ := by
    filter_upwards [Ioi_mem_nhds one_pos] with q (hq : 0 < q)
    exact (sqrtLinear_hasDerivAt_z θ hq).deriv
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  simp
  ring

/-- Nosal and Rocheteau (2011), pp. 146–147: for `u = 2√q`, `c = q` and proportional bargaining
with `θ ∈ (0, 1)`, `q(i) = s(i)²` is a genuine equilibrium path near the Friedman rule:
`q(0) = 1 = q*`, `q` is differentiable at `0`, and for all `i` near `0`, `q(i) > 0` and the
first-order condition of (6.36) (with `n` from (6.35)) holds. -/
theorem sqrtLinear_prop_path {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    qPath θ 0 = Examples.sqrtLinear.qstar ∧ (∃ q', HasDerivAt (qPath θ) q' 0) ∧
      ∀ᶠ i in 𝓝 0, 0 < qPath θ i ∧
        focFn Examples.sqrtLinear.u Examples.sqrtLinear.c
          (fun x => θ * Examples.sqrtLinear.c x + (1 - θ) * Examples.sqrtLinear.u x) i
          (qPath θ i) = 0 := by
  have hp : 0 < θ * (1 - θ) := mul_pos h0 (by linarith)
  have hs0 := pathS_zero h0 h1
  have hsd := pathS_differentiableAt h0 h1
  refine ⟨?_, ⟨_, hsd.hasDerivAt.pow 2⟩, ?_⟩
  · rw [qPath, hs0, Examples.sqrtLinear_qstar]
    norm_num
  -- eventually `s ∈ (1/2, 3/2)`, the discriminant is positive and `A > 0`
  have hsI : ∀ᶠ i in 𝓝 0, pathS θ i ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := by
    have := hsd.continuousAt.eventually (Ioo_mem_nhds (by rw [hs0]; norm_num : (1 / 2 : ℝ) <
      pathS θ 0) (by rw [hs0]; norm_num : pathS θ 0 < 3 / 2))
    exact this
  have hDc : ContinuousAt (fun i => pathB θ i ^ 2 - 4 * pathA θ i * pathC θ i) 0 := by
    simp only [pathA, pathB, pathC]
    fun_prop
  have hD0 : 0 < pathB θ 0 ^ 2 - 4 * pathA θ 0 * pathC θ 0 := by
    have : pathB θ 0 ^ 2 - 4 * pathA θ 0 * pathC θ 0 = (θ * (1 - θ)) ^ 2 := by
      simp only [pathA, pathB, pathC]
      ring
    rw [this]
    positivity
  have hDev := hDc.eventually (lt_mem_nhds hD0)
  have hAev : ∀ᶠ i in 𝓝 (0 : ℝ), i ∈ Set.Ioo (-1 : ℝ) 1 := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hsI, hDev, hAev] with i hsi hDi hi
  set s := pathS θ i with hsdef
  have hspos : 0 < s := by linarith [hsi.1]
  have hq : 0 < qPath θ i := by rw [qPath]; positivity
  refine ⟨hq, ?_⟩
  have hA : 0 < pathA θ i := by unfold pathA; nlinarith [hi.1]
  have hquad := pathS_quad hA.ne' hDi.le
  rw [← hsdef] at hquad
  have hsq : Real.sqrt (qPath θ i) = s := by rw [qPath, ← hsdef, Real.sqrt_sq hspos.le]
  have hdu := (sqrtLinear_hasDerivAt_u hq).deriv
  have hdz := (sqrtLinear_hasDerivAt_z θ hq).deriv
  rw [hsq] at hdu hdz
  have hu : Examples.sqrtLinear.u (qPath θ i) = 2 * s := by
    change 2 * Real.sqrt (qPath θ i) = 2 * s
    rw [hsq]
  have hc : Examples.sqrtLinear.c (qPath θ i) = s ^ 2 := by
    change qPath θ i = s ^ 2
    rw [qPath]
  have h2s : 2 - s ≠ 0 := by linarith [hsi.2]
  have hden : 2 * s - s ^ 2 ≠ 0 := by
    have : 2 * s - s ^ 2 = s * (2 - s) := by ring
    rw [this]
    exact mul_ne_zero hspos.ne' h2s
  unfold focFn nOf
  simp only
  rw [hdu, hdz, hu, hc]
  have key : -i * (θ + (1 - θ) * s⁻¹) +
      (1 - (2 * s - (1 + i) * (θ * s ^ 2 + (1 - θ) * (2 * s))) / (2 * s - s ^ 2)) *
        (s⁻¹ - (θ + (1 - θ) * s⁻¹)) =
      (pathA θ i * s ^ 2 + pathB θ i * s + pathC θ i) / (s * (2 - s)) := by
    simp only [pathA, pathB, pathC]
    field_simp
    ring
  rw [key, hquad, zero_div]

/-- Nosal and Rocheteau (2011), p. 148: for `u = 2√q`, `c = q` and proportional bargaining with
`θ ∈ (1/2, 1)`, along the equilibrium path `sqrtLinear_prop_path` welfare
`n (1 − n)[u(q) − c(q)]` is strictly higher for all small `i > 0` than at the Friedman rule:
the hypotheses of (6.37), (6.38) and (6.41) hold for the book's preferences. -/
theorem sqrtLinear_prop_deviation {θ : ℝ} (hθ : 1 / 2 < θ) (hθ1 : θ < 1) :
    ∀ᶠ i in 𝓝[>] 0,
      welfare Examples.sqrtLinear.u Examples.sqrtLinear.c
          (fun x => θ * Examples.sqrtLinear.c x + (1 - θ) * Examples.sqrtLinear.u x) 0
          (qPath θ 0) <
        welfare Examples.sqrtLinear.u Examples.sqrtLinear.c
          (fun x => θ * Examples.sqrtLinear.c x + (1 - θ) * Examples.sqrtLinear.u x) i
          (qPath θ i) := by
  have h0 : 0 < θ := by linarith
  obtain ⟨hq0, ⟨q', hq⟩, hev⟩ := sqrtLinear_prop_path h0 hθ1
  rw [Examples.sqrtLinear_qstar] at hq0
  have hu1 : HasDerivAt Examples.sqrtLinear.u 1 (qPath θ 0) := by
    have := sqrtLinear_hasDerivAt_u (q := 1) one_pos
    rw [Real.sqrt_one, inv_one] at this
    rwa [hq0]
  have hc1 : HasDerivAt Examples.sqrtLinear.c 1 (qPath θ 0) := by
    rw [hq0]
    exact hasDerivAt_id' 1
  have hz1 : HasDerivAt
      (fun x => θ * Examples.sqrtLinear.c x + (1 - θ) * Examples.sqrtLinear.u x)
      (θ + (1 - θ) * (Real.sqrt 1)⁻¹) (qPath θ 0) := by
    rw [hq0]
    exact sqrtLinear_hasDerivAt_z θ one_pos
  have hu2 : HasDerivAt (deriv Examples.sqrtLinear.u) (-1 / 2) (qPath θ 0) := by
    rw [hq0]
    exact sqrtLinear_hasDerivAt_du
  have hz2 : HasDerivAt
      (deriv (fun x => θ * Examples.sqrtLinear.c x + (1 - θ) * Examples.sqrtLinear.u x))
      (-(1 - θ) / 2) (qPath θ 0) := by
    rw [hq0]
    exact sqrtLinear_hasDerivAt_dz θ
  have hcu : Examples.sqrtLinear.c (qPath θ 0) < Examples.sqrtLinear.u (qPath θ 0) := by
    rw [hq0]
    change (1 : ℝ) < 2 * Real.sqrt 1
    rw [Real.sqrt_one]
    norm_num
  have hzq : 0 < θ * Examples.sqrtLinear.c (qPath θ 0) +
      (1 - θ) * Examples.sqrtLinear.u (qPath θ 0) := by
    rw [hq0]
    change 0 < θ * 1 + (1 - θ) * (2 * Real.sqrt 1)
    rw [Real.sqrt_one]
    linarith
  exact prop_deviation_optimal hθ hq hu1 hc1 hz1 hu2 hz2 hcu hzq hθ1 (by intro h; linarith)
    (hev.mono fun _ h => h.2) rfl

end NosalRocheteau.OptimumQuantity.TradingFrictions
