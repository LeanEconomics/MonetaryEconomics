/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.Proportional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Deriv

/-!
# The welfare cost of inflation

Nosal and Rocheteau (2011), Chapter 6 "The Optimum Quantity of Money", Section 6.8,
pp. 154–158 (Figures 6.8–6.9).

The area under the inverse money-demand curve equals the change in the buyer's surplus. A
generic version (`area_eq_of_concave`): if `g` is concave on `[a, b]` with derivative `f`,
then `∫_a^b f = g(b) − g(a)` (the derivative of a concave function is antitone, hence
integrable). Take-it-or-leave-it: with `i(z) = σ [u'(q(z))/c'(q(z)) − 1]` and `q(z) = c⁻¹(z)`
(6.8), `∫_{z_{1.1}}^{z_1} i(z) dz = σ [S(q(z_1)) − S(q(z_{1.1}))]`, the change in society's
welfare (`area_tioli`, `area_tioli_qD`), and the same number is `∫ σ [u'(q) − c'(q)] dq` over
`[q(z_{1.1}), q(z_1)]` (change of variables, `area_tioli_eq_q`). A general protocol with
payment `z(q)` and inverse `q(z)`: `i(z) = σ [u'(q(z))/z'(q(z)) − 1]` and the area is
`σ [u(q(z_1)) − z_1] − σ [u(q(z_{1.1})) − z_{1.1}]` (`area_general`). Proportional bargaining
satisfies the hypotheses (`area_prop_general`), and since `u(q) − z(q) = θ [u(q) − c(q)]` the
private loss is `θ` times the social loss (`area_prop`); pointwise, the private return of real
balances is `θ` times their social return `σ [u' − c']/z'` (`hasDerivAt_social_prop`,
`private_eq_theta_social`).

Printed error (p. 156): both integrals have lower limit `z_0`; it must be `z_{1.1}` (the right
sides use `z_{1.1}`). With `z_0 ≠ z_{1.1}` the printed identity is false
(`printed_area_lower_limit_false`, instance `sqrtLinear_printed_area_false`). Table 6.1 and the
calibrated welfare-cost numbers are not formalised.
-/

namespace NosalRocheteau.OptimumQuantity.WelfareCost

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.Proportional

/-! ## The area under a demand curve -/

/-- Nosal and Rocheteau (2011), p. 154: the area under a demand curve `f = g'` with `g` concave
equals the change in `g`: `∫_a^b f = g(b) − g(a)` (FTC; `f` is antitone, hence integrable). -/
theorem area_eq_of_concave {g f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ConcaveOn ℝ (Set.Icc a b) g) (hd : ∀ z ∈ Set.Icc a b, HasDerivAt g (f z) z) :
    ∫ z in a..b, f z = g b - g a := by
  have hanti : AntitoneOn f (Set.Icc a b) := by
    intro x hx y hy hxy
    have h := hg.antitoneOn_deriv (fun z hz => (hd z hz).differentiableAt) hx hy hxy
    rwa [(hd x hx).deriv, (hd y hy).deriv] at h
  rw [← Set.uIcc_of_le hab] at hanti hd
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hanti.intervalIntegrable

/-! ## Take-it-or-leave-it -/

/-- Nosal and Rocheteau (2011), p. 154: the inverse (individual) money-demand function under
take-it-or-leave-it offers, `i(z) = σ [u'(q(z))/c'(q(z)) − 1]` with `q(z) = c⁻¹(z)` (6.8). -/
noncomputable def iInv (P : DMPrefs) (σ z : ℝ) : ℝ := σ * (ratio P (P.cinv z) - 1)

variable {P : DMPrefs} {σ : ℝ}

/-- Nosal and Rocheteau (2011), p. 155: `i(z(i)) = i`: `i(·)` inverts the money demand. -/
theorem iInv_zD (hS : P.Smooth) (hσ : 0 < σ) {i : ℝ} (hi : 0 < i) :
    iInv P σ (P.c (qD P σ i)) = i := by
  rw [iInv, P.cinv_c (qD_mem hS hσ hi).1.1.le, ratio_qD hS hσ hi]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 154: `σ [u(c⁻¹(z)) − z]` is concave on `[a, b] ⊆ (0, ∞)`. -/
theorem tioli_value_concaveOn (hσ : 0 ≤ σ) {a b : ℝ} (ha : 0 < a) :
    ConcaveOn ℝ (Set.Icc a b) (fun z => σ * (P.u (P.cinv z) - z)) := by
  have h1 : ConcaveOn ℝ (Set.Ici 0) (fun z => P.u (P.cinv z) - z) :=
    P.u_cinv_strictConcaveOn.concaveOn.sub (convexOn_id (convex_Ici 0))
  have h2 : ConcaveOn ℝ (Set.Ici 0) (fun z => σ * (P.u (P.cinv z) - z)) := h1.smul hσ
  exact h2.subset (fun z hz => Set.mem_Ici.mpr (ha.le.trans hz.1)) (convex_Icc a b)

/-- Nosal and Rocheteau (2011), p. 154: `σ [u(c⁻¹(z)) − z]` has derivative `i(z)` at `z > 0`. -/
theorem hasDerivAt_tioli_value (hS : P.Smooth) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun z => σ * (P.u (P.cinv z) - z)) (iInv P σ z) z :=
  ((hS.hasDerivAt_u_cinv hz).sub (hasDerivAt_id z)).const_mul σ

/-- Nosal and Rocheteau (2011), pp. 154–155: the area under the take-it-or-leave-it money-demand
curve between `a ≤ b` (both positive) is the change in the match surplus,
`∫_a^b i(z) dz = σ [S(q(b)) − S(q(a))]`. -/
theorem area_tioli_le (hS : P.Smooth) (hσ : 0 ≤ σ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ z in a..b, iInv P σ z = σ * (P.surplus (P.cinv b) - P.surplus (P.cinv a)) := by
  rw [area_eq_of_concave hab (tioli_value_concaveOn hσ ha)
    (fun z hz => hasDerivAt_tioli_value hS (ha.trans_le hz.1))]
  unfold DMPrefs.surplus
  rw [P.c_cinv (ha.le.trans hab), P.c_cinv ha.le]
  ring

/-- Nosal and Rocheteau (2011), pp. 154–155: the area identity for any two positive real
balances `a`, `b`, `∫_a^b i(z) dz = σ [S(q(b)) − S(q(a))]`. -/
theorem area_tioli (hS : P.Smooth) (hσ : 0 ≤ σ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ z in a..b, iInv P σ z = σ * (P.surplus (P.cinv b) - P.surplus (P.cinv a)) := by
  rcases le_total a b with h | h
  · exact area_tioli_le hS hσ ha h
  · rw [intervalIntegral.integral_symm, area_tioli_le hS hσ hb h]
    ring

/-- Nosal and Rocheteau (2011), pp. 154–155: with `z_1 = z(i)` and `z_{1.1} = z(i')` the real
balances at two nominal rates, `∫_{z_{1.1}}^{z_1} i(z) dz = σ [S(q(i)) − S(q(i'))]`. -/
theorem area_tioli_qD (hS : P.Smooth) (hσ : 0 < σ) {i i' : ℝ} (hi : 0 < i) (hi' : 0 < i') :
    ∫ z in P.c (qD P σ i')..P.c (qD P σ i), iInv P σ z =
      σ * (P.surplus (qD P σ i) - P.surplus (qD P σ i')) := by
  rw [area_tioli hS hσ.le (P.c_pos (qD_mem hS hσ hi').1.1) (P.c_pos (qD_mem hS hσ hi).1.1),
    P.cinv_c (qD_mem hS hσ hi).1.1.le, P.cinv_c (qD_mem hS hσ hi').1.1.le]

/-- Nosal and Rocheteau (2011), p. 155: in quantities, the welfare change is
`∫_{q_a}^{q_b} σ [u'(q) − c'(q)] dq = σ [S(q_b) − S(q_a)]` for `0 < q_a ≤ q_b`. -/
theorem area_q (hS : P.Smooth) (hσ : 0 ≤ σ) {qa qb : ℝ} (ha : 0 < qa) (hab : qa ≤ qb) :
    ∫ q in qa..qb, σ * (deriv P.u q - deriv P.c q) =
      σ * (P.surplus qb - P.surplus qa) := by
  have hconc : ConcaveOn ℝ (Set.Icc qa qb) (fun q => σ * P.surplus q) :=
    (P.surplus_strictConcaveOn.concaveOn.smul hσ).subset
      (fun q hq => Set.mem_Ici.mpr (ha.le.trans hq.1)) (convex_Icc qa qb)
  rw [area_eq_of_concave hab hconc]
  · ring
  · intro q hq
    have hq0 : 0 < q := ha.trans_le hq.1
    exact (((hS.u_differentiableAt q hq0).hasDerivAt).sub
      ((hS.c_differentiableAt q hq0).hasDerivAt)).const_mul σ

/-- Nosal and Rocheteau (2011), p. 155, change of variables `z = c(q)`: the area under money
demand equals the area between `u'` and `c'`,
`∫_a^b i(z) dz = ∫_{q(a)}^{q(b)} σ [u'(q) − c'(q)] dq` for `0 < a ≤ b`. -/
theorem area_tioli_eq_q (hS : P.Smooth) (hσ : 0 ≤ σ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ z in a..b, iInv P σ z = ∫ q in P.cinv a..P.cinv b, σ * (deriv P.u q - deriv P.c q) := by
  rw [area_tioli_le hS hσ ha hab, area_q hS hσ (P.cinv_pos ha)
    (P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr ha.le) (Set.mem_Ici.mpr (ha.le.trans hab))
      hab)]

/-! ## A general protocol and proportional bargaining -/

/-- Nosal and Rocheteau (2011), p. 156: for a protocol with payment `Z(q)`, strictly
monotone with local inverse `Q` (`Z(Q(y)) = y` near `z`, `Q` continuous at `z`, `Z'(Q(z)) ≠ 0`),
the buyer's value `u(Q(z)) − z` has derivative `u'(Q(z))/Z'(Q(z)) − 1`. -/
theorem hasDerivAt_value_general {u Z Q : ℝ → ℝ} {u1 Z1 z : ℝ} (hQ : ContinuousAt Q z)
    (hZ : HasDerivAt Z Z1 (Q z)) (hZ1 : Z1 ≠ 0) (hZQ : ∀ᶠ y in 𝓝 z, Z (Q y) = y)
    (hu : HasDerivAt u u1 (Q z)) :
    HasDerivAt (fun y => u (Q y) - y) (u1 / Z1 - 1) z := by
  have hQd := HasDerivAt.of_local_left_inverse hQ hZ hZ1 hZQ
  have h := (hu.comp z hQd).sub (hasDerivAt_id z)
  rw [div_eq_mul_inv]
  exact h

/-- Nosal and Rocheteau (2011), p. 156: for a general protocol with inverse money demand
`i(z) = σ [u'(q(z))/z'(q(z)) − 1]`, if the buyer's value `u(q(z)) − z` is concave on `[a, b]`
with that derivative, `∫_a^b i(z) dz = σ [u(q(b)) − b] − σ [u(q(a)) − a]` (corrected lower
limit). -/
theorem area_general {u Q iz : ℝ → ℝ} (hσ : 0 ≤ σ) {a b : ℝ} (hab : a ≤ b)
    (hconc : ConcaveOn ℝ (Set.Icc a b) (fun y => u (Q y) - y))
    (hd : ∀ z ∈ Set.Icc a b, HasDerivAt (fun y => u (Q y) - y) (iz z) z) :
    ∫ z in a..b, σ * iz z = σ * (u (Q b) - b) - σ * (u (Q a) - a) := by
  have hconc' : ConcaveOn ℝ (Set.Icc a b) (fun y => σ * (u (Q y) - y)) := hconc.smul hσ
  rw [area_eq_of_concave hab hconc' (fun z hz => (hd z hz).const_mul σ)]

/-- Nosal and Rocheteau (2011), p. 156: proportional bargaining: the derivative of `z_θ` is
`θ c' + (1 − θ) u'`. -/
theorem hasDerivAt_zP (hS : P.Smooth) (θ : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (zP P θ) (θ * deriv P.c q + (1 - θ) * deriv P.u q) q :=
  ((hS.c_differentiableAt q hq).hasDerivAt.const_mul θ).add
    ((hS.u_differentiableAt q hq).hasDerivAt.const_mul (1 - θ))

/-- Nosal and Rocheteau (2011), p. 156: for `θ ∈ [0, 1]`, `z_θ'(q) > 0` at `q > 0`. -/
theorem deriv_zP_pos (hS : P.Smooth) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    0 < θ * deriv P.c q + (1 - θ) * deriv P.u q := by
  have hc := hS.deriv_c_pos hq
  have hu := hS.deriv_u_pos hq
  rcases h0.lt_or_eq with h | h
  · have := mul_pos h hc
    have := mul_nonneg (sub_nonneg.mpr h1) hu.le
    linarith
  · rw [← h]
    simpa using hu

/-- Nosal and Rocheteau (2011), p. 156: under proportional bargaining `q(z) > 0` for `z > 0`. -/
theorem qP_pos {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {z : ℝ} (hz : 0 < z)
    (hzb : z ≤ zP P θ P.qstar) : 0 < qP P θ z := by
  rcases (qP_mem (P := P) θ z).1.lt_or_eq with h | h
  · exact h
  · have := zP_qP_of_le (P := P) h0 h1 hz.le hzb
    rw [← h, zP_zero] at this
    linarith

/-- Nosal and Rocheteau (2011), p. 156: under proportional bargaining, at `z ∈ (0, z_θ(q*))` the
buyer's value `u(q(z)) − z` has derivative `u'(q(z))/z_θ'(q(z)) − 1`. -/
theorem hasDerivAt_value_prop (hS : P.Smooth) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {z : ℝ}
    (hz : 0 < z) (hzb : z < zP P θ P.qstar) :
    HasDerivAt (fun y => P.u (qP P θ y) - y)
      (deriv P.u (qP P θ z) / (θ * deriv P.c (qP P θ z) + (1 - θ) * deriv P.u (qP P θ z)) - 1)
      z := by
  have hq := qP_pos (P := P) h0 h1 hz hzb.le
  refine hasDerivAt_value_general (qP_continuous h0 h1).continuousAt (hasDerivAt_zP hS θ hq)
    (deriv_zP_pos hS h0 h1 hq).ne' ?_ (hS.u_differentiableAt _ hq).hasDerivAt
  filter_upwards [Ioo_mem_nhds hz hzb] with y hy
  exact zP_qP_of_le h0 h1 hy.1.le hy.2.le

/-- Nosal and Rocheteau (2011), p. 156: under proportional bargaining (`θ ∈ (0, 1]`) the buyer's
value `u(q(z)) − z` is concave on `[a, b] ⊆ [0, z_θ(q*)]`. -/
theorem value_prop_concaveOn {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ zP P θ P.qstar) :
    ConcaveOn ℝ (Set.Icc a b) (fun y => P.u (qP P θ y) - y) := by
  have h := (propSb_strictConcaveOn (P := P) h0 h1).concaveOn.subset
    (Set.Icc_subset_Icc ha hb) (convex_Icc a b)
  refine h.congr ?_
  intro y hy
  exact propSb_eq h0.le h1 (ha.trans hy.1) (hy.2.trans hb)

/-- Nosal and Rocheteau (2011), p. 156: proportional bargaining is an instance of the general
protocol: for `0 < a ≤ b < z_θ(q*)`,
`∫_a^b σ [u'(q(z))/z'(q(z)) − 1] dz = σ [u(q(b)) − b] − σ [u(q(a)) − a]`. -/
theorem area_prop_general (hS : P.Smooth) (hσ : 0 ≤ σ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < zP P θ P.qstar) :
    ∫ z in a..b, σ * (deriv P.u (qP P θ z) /
        (θ * deriv P.c (qP P θ z) + (1 - θ) * deriv P.u (qP P θ z)) - 1) =
      σ * (P.u (qP P θ b) - b) - σ * (P.u (qP P θ a) - a) :=
  area_general hσ hab (value_prop_concaveOn h0 h1 ha.le hb.le)
    (fun _ hz => hasDerivAt_value_prop hS h0.le h1 (ha.trans_le hz.1) (hz.2.trans_lt hb))

/-- Nosal and Rocheteau (2011), p. 156: under proportional bargaining the area under money demand
(the private loss) is `θ` times the change in society's welfare,
`∫_a^b i(z) dz = θ σ [S(q(b)) − S(q(a))]`. -/
theorem area_prop (hS : P.Smooth) (hσ : 0 ≤ σ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < zP P θ P.qstar) :
    ∫ z in a..b, σ * (deriv P.u (qP P θ z) /
        (θ * deriv P.c (qP P θ z) + (1 - θ) * deriv P.u (qP P θ z)) - 1) =
      θ * (σ * (P.surplus (qP P θ b) - P.surplus (qP P θ a))) := by
  rw [area_prop_general hS hσ h0 h1 ha hab hb, ← propSb_eq h0.le h1 (ha.le.trans hab) hb.le,
    ← propSb_eq h0.le h1 ha.le ((hab.trans hb.le)), propSb, propSb]
  ring

/-- Nosal and Rocheteau (2011), p. 157: the marginal social return of real balances under
proportional bargaining, `d/dz σ [u(q(z)) − c(q(z))] = σ [u'(q) − c'(q)]/z'(q)`. -/
theorem hasDerivAt_social_prop (hS : P.Smooth) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {z : ℝ}
    (hz : 0 < z) (hzb : z < zP P θ P.qstar) :
    HasDerivAt (fun y => σ * P.surplus (qP P θ y))
      (σ * (deriv P.u (qP P θ z) - deriv P.c (qP P θ z)) /
        (θ * deriv P.c (qP P θ z) + (1 - θ) * deriv P.u (qP P θ z))) z := by
  have hq := qP_pos (P := P) h0 h1 hz hzb.le
  have hQ := HasDerivAt.of_local_left_inverse (qP_continuous (P := P) h0 h1).continuousAt
    (hasDerivAt_zP hS θ hq) (deriv_zP_pos hS h0 h1 hq).ne'
    (by filter_upwards [Ioo_mem_nhds hz hzb] with y hy; exact zP_qP_of_le h0 h1 hy.1.le hy.2.le)
  have hSd : HasDerivAt P.surplus (deriv P.u (qP P θ z) - deriv P.c (qP P θ z)) (qP P θ z) :=
    (hS.u_differentiableAt _ hq).hasDerivAt.sub (hS.c_differentiableAt _ hq).hasDerivAt
  have h := (hSd.comp z hQ).const_mul σ
  refine h.congr_deriv ?_
  rw [div_eq_mul_inv]
  ring

/-- Nosal and Rocheteau (2011), p. 157: the private return `σ [u'/z' − 1]` is `θ` times the
social return `σ [u' − c']/z'` when `z' = θ c' + (1 − θ) u' ≠ 0`. -/
theorem private_eq_theta_social {θ u1 c1 : ℝ} (hz : θ * c1 + (1 - θ) * u1 ≠ 0) :
    σ * (u1 / (θ * c1 + (1 - θ) * u1) - 1) =
      θ * (σ * (u1 - c1) / (θ * c1 + (1 - θ) * u1)) := by
  rw [div_sub_one hz, mul_div_assoc', mul_div_assoc']
  congr 1
  ring

/-! ## The printed lower limit `z_0` -/

/-- Nosal and Rocheteau (2011), p. 156: `z ↦ S(c⁻¹(z))` is strictly increasing on `[0, c(q*)]`. -/
theorem surplus_cinv_strictMonoOn :
    StrictMonoOn (fun z => P.surplus (P.cinv z)) (Set.Icc 0 (P.c P.qstar)) := by
  intro x hx y hy hxy
  have hle : ∀ w ∈ Set.Icc 0 (P.c P.qstar), P.cinv w ∈ Set.Icc 0 P.qstar := fun w hw =>
    ⟨P.cinv_nonneg w, by
      have := P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hw.1)
        (Set.mem_Ici.mpr (zbar_pos P).le) hw.2
      rwa [P.cinv_c P.qstar_pos.le] at this⟩
  exact P.surplus_strictMonoOn (hle x hx) (hle y hy)
    (P.cinv_strictMonoOn (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) hxy)

/-- Nosal and Rocheteau (2011), p. 156, printed error: the printed lower limit `z_0` is wrong:
whenever `z_0 ≠ z_{1.1}` (both in `(0, c(q*)]`) and `σ > 0`,
`∫_{z_0}^{z_1} i(z) dz ≠ σ [S(q(z_1)) − S(q(z_{1.1}))]`. -/
theorem printed_area_lower_limit_false (hS : P.Smooth) (hσ : 0 < σ) {z0 z11 z1 : ℝ}
    (h0 : 0 < z0) (h0' : z0 ≤ P.c P.qstar) (h11 : 0 < z11) (h11' : z11 ≤ P.c P.qstar)
    (h1 : 0 < z1) (hne : z0 ≠ z11) :
    ∫ z in z0..z1, iInv P σ z ≠ σ * (P.surplus (P.cinv z1) - P.surplus (P.cinv z11)) := by
  rw [area_tioli hS hσ.le h0 h1]
  intro h
  have : P.surplus (P.cinv z0) = P.surplus (P.cinv z11) := by
    have := mul_left_cancel₀ hσ.ne' h
    linarith
  exact hne (surplus_cinv_strictMonoOn.injOn ⟨h0.le, h0'⟩ ⟨h11.le, h11'⟩ this)

/-- Nosal and Rocheteau (2011), p. 156, printed error, instance `u = 2√q`, `c = q`, `σ = 1`,
`z_0 = 1/4`, `z_{1.1} = 1/2`, `z_1 = 1`: the printed identity fails. -/
theorem sqrtLinear_printed_area_false :
    ∫ z in (1 / 4 : ℝ)..1, iInv Examples.sqrtLinear 1 z ≠
      1 * (Examples.sqrtLinear.surplus (Examples.sqrtLinear.cinv 1) -
        Examples.sqrtLinear.surplus (Examples.sqrtLinear.cinv (1 / 2))) := by
  have hq : Examples.sqrtLinear.c Examples.sqrtLinear.qstar = 1 := by
    rw [Examples.sqrtLinear_qstar]
    rfl
  exact printed_area_lower_limit_false Examples.sqrtLinear_smooth one_pos (by norm_num)
    (by rw [hq]; norm_num) (by norm_num) (by rw [hq]; norm_num) one_pos (by norm_num)

end NosalRocheteau.OptimumQuantity.WelfareCost
