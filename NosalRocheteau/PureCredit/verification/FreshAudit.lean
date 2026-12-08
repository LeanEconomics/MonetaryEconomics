import NREnvironment.Allocations
import NREnvironment.Bargaining
import NREnvironment.Env
import NREnvironment.Examples
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import NREnvironment.Prefs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.LeftRight
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Credit with commitment

Nosal and Rocheteau (2011), Chapter 2, Section 2.1, pp. 22–26, and the appendix (2.48)–(2.49),
pp. 45–46. Buyers who can commit to repay: stationary values (2.1)–(2.2), participation
constraints (2.3)–(2.4), the incentive-feasible set `A^C = {c(q) ≤ y ≤ u(q)}` (2.5), and the
generalised Nash solution (2.6)–(2.8).

Main results: `eq_2_5` (the participation constraints define `A^C`, independently of `β`, `σ`
and the continuation values); `qstar_prod_subset_AC`; `nash_isMaxOn_AC_iff` and
`nash_existsUnique_AC` (for every `θ ∈ [0, 1]` the Nash solution over `A^C` is
`q = q*`, `y = (1 − θ)u(q*) + θc(q*)`, by the core's surplus-splitting argument);
`nash_set_eq` (as `θ` ranges over `[0, 1]` the solutions are `{q*} × [c(q*), u(q*)]`);
`bargaining_set_eq` and `pareto_frontier_iff` (the bargaining set of Figure 2.3); the appendix
first-order conditions `nash_focs` and their converse `focs_imp_nash` for `θ ∈ (0, 1)`.

Printed-error note (appendix p. 45): the appendix's logarithmic first-order conditions cover
only `θ ∈ (0, 1)` and interior solutions; at `θ = 1` (resp. `θ = 0`) the Nash solution lies on
the boundary `y = c(q*)` (resp. `y = u(q*)`) where (2.49) is not defined
(`nash_boundary_theta_one`, `nash_boundary_theta_zero`, `not_foc_2_49_theta_one`). The claim of
p. 26 is nevertheless true on all of `[0, 1]` (`nash_existsUnique_AC`).
-/

namespace NosalRocheteau.PureCredit.Commitment

open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Allocations
  NosalRocheteau.Environment.Bargaining NosalRocheteau.Environment.Env
  NosalRocheteau.Environment.Examples

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), p. 24, eq. (2.1): the buyer's stationary value
`V^b = σ(u(q) − y)/(1 − β)`. -/
noncomputable def buyerValue (β σ q y : ℝ) : ℝ := σ * (P.u q - y) / (1 - β)

/-- Nosal and Rocheteau (2011), p. 24, eq. (2.2): the seller's stationary value
`V^s = σ(−c(q) + y)/(1 − β)`. -/
noncomputable def sellerValue (β σ q y : ℝ) : ℝ := σ * (-P.c q + y) / (1 - β)

/-- Nosal and Rocheteau (2011), p. 24, eq. (2.1): `V^b = σ[u(q) − y] + βV^b` iff
`V^b = σ(u(q) − y)/(1 − β)`. -/
theorem eq_2_1_iff {β σ q y V : ℝ} (h1 : β < 1) :
    V = σ * (P.u q - y) + β * V ↔ V = buyerValue P β σ q y := by
  unfold buyerValue
  exact stationary_value_iff h1

/-- Nosal and Rocheteau (2011), p. 24, eq. (2.2): `V^s = σ[−c(q) + y] + βV^s` iff
`V^s = σ(−c(q) + y)/(1 − β)`. -/
theorem eq_2_2_iff {β σ q y V : ℝ} (h1 : β < 1) :
    V = σ * (-P.c q + y) + β * V ↔ V = sellerValue P β σ q y := by
  unfold sellerValue
  exact stationary_value_iff h1

/-- Nosal and Rocheteau (2011), p. 24, eq. (2.1): the stationary value is the only bounded
solution of the recursion `V_t = σ[u(q) − y] + βV_{t+1}`. -/
theorem eq_2_1_bounded {β σ q y : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (V : ℕ → ℝ)
    (hrec : ∀ t, V t = σ * (P.u q - y) + β * V (t + 1)) (hbdd : ∃ B, ∀ t, |V t| ≤ B) (t : ℕ) :
    V t = buyerValue P β σ q y :=
  bounded_recursion_eq h0 h1 V hrec hbdd t

/-- Nosal and Rocheteau (2011), p. 24, eq. (2.3): the buyer's participation constraint
`u(q) − y + βV^b ≥ βV^b`. -/
def buyerPC (β Vb q y : ℝ) : Prop := β * Vb ≤ P.u q - y + β * Vb

/-- Nosal and Rocheteau (2011), p. 24, eq. (2.4): the seller's participation constraint
`−c(q) + y + βV^s ≥ βV^s`. -/
def sellerPC (β Vs q y : ℝ) : Prop := β * Vs ≤ -P.c q + y + β * Vs

/-- Nosal and Rocheteau (2011), p. 24, eq. (2.5): the incentive-feasible set under commitment
`A^C = {(q, y) ∈ ℝ²₊ : c(q) ≤ y ≤ u(q)}`, the core allocation set with `k = 1`. -/
def AC : Set (ℝ × ℝ) := allocSet P 1

/-- Nosal and Rocheteau (2011), p. 24, eq. (2.5): membership in `A^C`. -/
theorem mem_AC_iff {x : ℝ × ℝ} : x ∈ AC P ↔ 0 ≤ x.1 ∧ P.c x.1 ≤ x.2 ∧ x.2 ≤ P.u x.1 := by
  unfold AC allocSet
  simp only [Set.mem_ofPred_eq, one_mul]

/-- Nosal and Rocheteau (2011), p. 24, eq. (2.5): `A^C ⊆ ℝ²₊` (the payment is nonnegative). -/
theorem snd_nonneg_of_mem_AC {x : ℝ × ℝ} (hx : x ∈ AC P) : 0 ≤ x.2 := by
  obtain ⟨hq, hc, _⟩ := (mem_AC_iff P).mp hx
  exact (P.c_nonneg hq).trans hc

/-- Nosal and Rocheteau (2011), p. 24, eqs. (2.3)–(2.5): for every `β`, `V^b`, `V^s`, an
allocation in `ℝ²₊` satisfies both participation constraints iff it lies in `A^C`. -/
theorem eq_2_5 (β Vb Vs q y : ℝ) :
    (0 ≤ q ∧ 0 ≤ y ∧ buyerPC P β Vb q y ∧ sellerPC P β Vs q y) ↔ (q, y) ∈ AC P := by
  rw [mem_AC_iff]
  unfold buyerPC sellerPC
  constructor
  · rintro ⟨hq, _, hb, hs⟩
    exact ⟨hq, by linarith, by linarith⟩
  · rintro ⟨hq, hc, hu⟩
    exact ⟨hq, (P.c_nonneg hq).trans hc, by linarith, by linarith⟩

/-- Nosal and Rocheteau (2011), p. 25: `{q*} × [c(q*), u(q*)] ⊆ A^C`. -/
theorem qstar_prod_subset_AC :
    {P.qstar} ×ˢ Set.Icc (P.c P.qstar) (P.u P.qstar) ⊆ AC P := by
  rintro ⟨q, y⟩ ⟨hq, hy⟩
  rw [Set.mem_singleton_iff] at hq
  subst hq
  exact qstar_mem_allocSet_one P hy.1 hy.2

/-- Nosal and Rocheteau (2011), p. 25: the efficient quantity `q*` is incentive-feasible for
any values of `β` and `σ` (`A^C` does not depend on them). -/
theorem exists_qstar_mem_AC : ∃ y, (P.qstar, y) ∈ AC P := by
  have h := P.surplus_qstar_pos
  unfold DMPrefs.surplus at h
  exact ⟨P.c P.qstar, qstar_prod_subset_AC P ⟨rfl, le_rfl, by linarith⟩⟩

/-- Nosal and Rocheteau (2011), pp. 25–26, eqs. (2.7)–(2.8): the participation set of the Nash
problem is `A^C`. -/
theorem irFeasible_iff_mem_AC (q y : ℝ) : IRFeasible P q y ↔ (q, y) ∈ AC P := by
  rw [mem_AC_iff]
  unfold IRFeasible
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩

/-- Nosal and Rocheteau (2011), p. 26: the Nash solution `(q*, (1 − θ)u(q*) + θc(q*))` lies in
`A^C` for `θ ∈ [0, 1]`. -/
theorem nash_mem_AC {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (P.qstar, nashPayment P θ) ∈ AC P :=
  (irFeasible_iff_mem_AC P _ _).mp (nashPayment_feasible P h0 h1)

/-- Nosal and Rocheteau (2011), p. 26, eqs. (2.6)–(2.8): for every `θ ∈ [0, 1]`, an allocation
of `A^C` maximises the generalised Nash product over `A^C` iff it is
`(q*, (1 − θ)u(q*) + θc(q*))`. -/
theorem nash_isMaxOn_AC_iff {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {x : ℝ × ℝ} (hx : x ∈ AC P) :
    IsMaxOn (fun z : ℝ × ℝ => nashProduct P θ z.1 z.2) (AC P) x ↔
      x = (P.qstar, nashPayment P θ) := by
  constructor
  · intro h
    have hle := isMaxOn_iff.mp h _ (nash_mem_AC P h0 h1)
    have hf := (irFeasible_iff_mem_AC P x.1 x.2).mpr hx
    have hge := nashProduct_le P h0 h1 hf
    obtain ⟨hq, hy⟩ := (nashProduct_eq_max_iff P h0 h1 hf).mp (le_antisymm hge hle)
    exact Prod.ext hq hy
  · rintro rfl
    refine isMaxOn_iff.mpr fun z hz => ?_
    exact nashProduct_le P h0 h1 ((irFeasible_iff_mem_AC P z.1 z.2).mpr hz)

/-- Nosal and Rocheteau (2011), p. 26, eqs. (2.6)–(2.8): existence and uniqueness of the
generalised Nash solution over `A^C` for every `θ ∈ [0, 1]`. -/
theorem nash_existsUnique_AC {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∃! x : ℝ × ℝ, x ∈ AC P ∧ IsMaxOn (fun z : ℝ × ℝ => nashProduct P θ z.1 z.2) (AC P) x :=
  ⟨(P.qstar, nashPayment P θ), ⟨nash_mem_AC P h0 h1,
    (nash_isMaxOn_AC_iff P h0 h1 (nash_mem_AC P h0 h1)).mpr rfl⟩,
    fun _ hx => (nash_isMaxOn_AC_iff P h0 h1 hx.1).mp hx.2⟩

/-- Nosal and Rocheteau (2011), p. 26: in the Nash solution the buyer's surplus is
`u(q*) − y = θ(u(q*) − c(q*))`. -/
theorem nash_buyer_surplus (θ : ℝ) :
    P.u P.qstar - nashPayment P θ = θ * P.surplus P.qstar := by
  rw [nashPayment_eq]
  ring

/-- Nosal and Rocheteau (2011), p. 26: in the Nash solution the seller's surplus is
`−c(q*) + y = (1 − θ)(u(q*) − c(q*))`. -/
theorem nash_seller_surplus (θ : ℝ) :
    -P.c P.qstar + nashPayment P θ = (1 - θ) * P.surplus P.qstar := by
  rw [nashPayment_eq]
  unfold DMPrefs.surplus
  ring

/-- Nosal and Rocheteau (2011), p. 26: the Nash allocation is efficient for every
`θ ∈ [0, 1]`, and as `θ` ranges over `[0, 1]` the set of Nash solutions is
`{q*} × [c(q*), u(q*)]`. -/
theorem nash_set_eq :
    (fun θ => (P.qstar, nashPayment P θ)) '' Set.Icc 0 1 =
      {P.qstar} ×ˢ Set.Icc (P.c P.qstar) (P.u P.qstar) := by
  ext ⟨q, y⟩
  have h := Set.ext_iff.mp (nashPayment_image P) y
  simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Prod.mk.injEq] at h ⊢
  constructor
  · rintro ⟨θ, hθ, rfl, rfl⟩
    exact ⟨rfl, h.mp ⟨θ, hθ, rfl⟩⟩
  · rintro ⟨rfl, hy⟩
    obtain ⟨θ, hθ, hθy⟩ := h.mpr hy
    exact ⟨θ, hθ, rfl, hθy⟩

/-- Nosal and Rocheteau (2011), p. 26: as `θ` increases the Nash payment strictly decreases
(the solution moves down the Pareto frontier of Figure 2.3). -/
theorem nash_payment_strictAntiOn : StrictAntiOn (nashPayment P) (Set.Icc 0 1) :=
  (nashPayment_strictAnti P).strictAntiOn _

/-- Nosal and Rocheteau (2011), p. 26: as `θ` increases the buyer's Nash surplus strictly
increases and the seller's strictly decreases. -/
theorem nash_surplus_strictMono {θ₁ θ₂ : ℝ} (h : θ₁ < θ₂) :
    P.u P.qstar - nashPayment P θ₁ < P.u P.qstar - nashPayment P θ₂ ∧
      -P.c P.qstar + nashPayment P θ₂ < -P.c P.qstar + nashPayment P θ₁ := by
  rw [nash_buyer_surplus, nash_buyer_surplus, nash_seller_surplus, nash_seller_surplus]
  have := P.surplus_qstar_pos
  constructor <;> nlinarith

/-- Nosal and Rocheteau (2011), p. 26, Figure 2.3: the map from an allocation to the pair of
surpluses `(S_b, S_s) = (u(q) − y, −c(q) + y)`. -/
def surplusPair (x : ℝ × ℝ) : ℝ × ℝ := (P.u x.1 - x.2, -P.c x.1 + x.2)

/-- Nosal and Rocheteau (2011), p. 26, Figure 2.3: the bargaining set, the surplus pairs
reachable from `A^C`, is the triangle `S_b, S_s ≥ 0`, `S_b + S_s ≤ u(q*) − c(q*)`. -/
theorem bargaining_set_eq :
    surplusPair P '' AC P = {s | 0 ≤ s.1 ∧ 0 ≤ s.2 ∧ s.1 + s.2 ≤ P.surplus P.qstar} := by
  ext ⟨a, b⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨q, y⟩, hx, he⟩
    obtain ⟨hq, hc, hu⟩ := (mem_AC_iff P).mp hx
    simp only [surplusPair, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hS : P.surplus q ≤ P.surplus P.qstar := P.qstar_isMaxOn (Set.mem_Ici.mpr hq)
    unfold DMPrefs.surplus at hS ⊢
    simp only at hc hu ⊢
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨ha, hb, hab⟩
    have hcont : ContinuousOn P.surplus (Set.Icc 0 P.qstar) :=
      P.surplus_continuousOn.mono (fun x hx => Set.mem_Ici.mpr hx.1)
    obtain ⟨q, hq, hSq⟩ := intermediate_value_Icc P.qstar_pos.le hcont
      ⟨by rw [P.surplus_zero]; linarith, hab⟩
    refine ⟨(q, P.u q - a), (mem_AC_iff P).mpr ⟨hq.1, ?_, by simp only; linarith⟩, ?_⟩
    · unfold DMPrefs.surplus at hSq
      simp only
      linarith
    · unfold DMPrefs.surplus at hSq
      simp only [surplusPair, Prod.mk.injEq]
      constructor <;> linarith

/-- Nosal and Rocheteau (2011), p. 26, Figure 2.3: an allocation of `A^C` is on the Pareto
frontier `S_b + S_s = u(q*) − c(q*)` iff it trades `q = q*`. -/
theorem pareto_frontier_iff {x : ℝ × ℝ} (hx : x ∈ AC P) :
    (surplusPair P x).1 + (surplusPair P x).2 = P.surplus P.qstar ↔ x.1 = P.qstar := by
  have hq := ((mem_AC_iff P).mp hx).1
  have hsum : (surplusPair P x).1 + (surplusPair P x).2 = P.surplus x.1 := by
    unfold surplusPair DMPrefs.surplus
    ring
  rw [hsum]
  constructor
  · intro h
    by_contra hne
    exact (P.surplus_lt_qstar hq hne).ne h
  · intro h
    rw [h]

/-- Nosal and Rocheteau (2011), appendix p. 45, eq. (2.48): the first-order condition in `q` of
`θ ln(u(q) − y) + (1 − θ) ln(y − c(q))`. -/
def foc_2_48 (θ q y : ℝ) : Prop :=
  θ * deriv P.u q / (P.u q - y) - (1 - θ) * deriv P.c q / (y - P.c q) = 0

/-- Nosal and Rocheteau (2011), appendix p. 46, eq. (2.49): the first-order condition in `y` of
`θ ln(u(q) − y) + (1 − θ) ln(y − c(q))`. -/
def foc_2_49 (θ q y : ℝ) : Prop := -(θ / (P.u q - y)) + (1 - θ) / (y - P.c q) = 0

/-- Nosal and Rocheteau (2011), appendix p. 46, eq. (2.49): at an interior point
`c(q) < y < u(q)`, the left side of (2.49) is the derivative in `y` of the log Nash product. -/
theorem hasDerivAt_logNash_y (θ q : ℝ) {y : ℝ} (hc : P.c q < y) (hu : y < P.u q) :
    HasDerivAt (fun y' => θ * Real.log (P.u q - y') + (1 - θ) * Real.log (y' - P.c q))
      (-(θ / (P.u q - y)) + (1 - θ) / (y - P.c q)) y := by
  have h1 : HasDerivAt (fun y' => P.u q - y') (-1) y := by
    simpa using (hasDerivAt_id y).const_sub (P.u q)
  have h2 : HasDerivAt (fun y' => y' - P.c q) 1 y := (hasDerivAt_id y).sub_const (P.c q)
  have hA : P.u q - y ≠ 0 := by linarith
  have hB : y - P.c q ≠ 0 := by linarith
  have := ((h1.log hA).const_mul θ).add ((h2.log hB).const_mul (1 - θ))
  convert this using 1
  ring

/-- Nosal and Rocheteau (2011), appendix p. 45, eq. (2.48): at an interior point with `q > 0`
and differentiable `u`, `c`, the left side of (2.48) is the derivative in `q` of the log Nash
product. -/
theorem hasDerivAt_logNash_q (hS : P.Smooth) (θ y : ℝ) {q : ℝ} (hq : 0 < q) (hc : P.c q < y)
    (hu : y < P.u q) :
    HasDerivAt (fun q' => θ * Real.log (P.u q' - y) + (1 - θ) * Real.log (y - P.c q'))
      (θ * deriv P.u q / (P.u q - y) - (1 - θ) * deriv P.c q / (y - P.c q)) q := by
  have h1 : HasDerivAt (fun q' => P.u q' - y) (deriv P.u q) q :=
    (hS.u_differentiableAt q hq).hasDerivAt.sub_const y
  have h2 : HasDerivAt (fun q' => y - P.c q') (-deriv P.c q) q :=
    (hS.c_differentiableAt q hq).hasDerivAt.const_sub y
  have hA : P.u q - y ≠ 0 := by linarith
  have hB : y - P.c q ≠ 0 := by linarith
  have := ((h1.log hA).const_mul θ).add ((h2.log hB).const_mul (1 - θ))
  convert this using 1
  ring

/-- Nosal and Rocheteau (2011), appendix pp. 45–46, eqs. (2.48)–(2.49): for `θ ∈ (0, 1)` the
Nash solution `(q*, (1 − θ)u(q*) + θc(q*))` is interior and satisfies both first-order
conditions. -/
theorem nash_focs (hS : P.Smooth) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    P.c P.qstar < nashPayment P θ ∧ nashPayment P θ < P.u P.qstar ∧
      foc_2_48 P θ P.qstar (nashPayment P θ) ∧ foc_2_49 P θ P.qstar (nashPayment P θ) := by
  have hS0 := P.surplus_qstar_pos
  have hb := nash_buyer_surplus P θ
  have hs := nash_seller_surplus P θ
  have hθ1 : (0 : ℝ) < 1 - θ := by linarith
  have hB : nashPayment P θ - P.c P.qstar = (1 - θ) * P.surplus P.qstar := by linarith
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · unfold foc_2_48
    rw [hb, hB, hS.deriv_u_qstar]
    field_simp
    ring
  · unfold foc_2_49
    rw [hb, hB]
    field_simp
    ring

/-- Nosal and Rocheteau (2011), appendix p. 46: conversely, for `θ > 0` an interior
`(q, y)` (`q > 0`, `c(q) < y < u(q)`) satisfying (2.48)–(2.49) is the Nash solution
`q = q*`, `y = (1 − θ)u(q*) + θc(q*)`. -/
theorem focs_imp_nash (hS : P.Smooth) {θ q y : ℝ} (h0 : 0 < θ) (hq : 0 < q)
    (hc : P.c q < y) (hu : y < P.u q) (h48 : foc_2_48 P θ q y) (h49 : foc_2_49 P θ q y) :
    q = P.qstar ∧ y = nashPayment P θ := by
  unfold foc_2_48 at h48
  unfold foc_2_49 at h49
  have hA : 0 < P.u q - y := by linarith
  have hB : 0 < y - P.c q := by linarith
  have k1 : θ / (P.u q - y) = (1 - θ) / (y - P.c q) := by linarith
  have k2 : θ * deriv P.u q / (P.u q - y) = (1 - θ) * deriv P.c q / (y - P.c q) := by linarith
  rw [div_eq_div_iff hA.ne' hB.ne'] at k1 k2
  have k3 : θ * (y - P.c q) * (deriv P.u q - deriv P.c q) = 0 := by
    linear_combination k2 - deriv P.c q * k1
  have hne : θ * (y - P.c q) ≠ 0 := (mul_pos h0 hB).ne'
  have hd : deriv P.u q = deriv P.c q := by
    have := (mul_eq_zero.mp k3).resolve_left hne
    linarith
  have hqq : q = P.qstar := (hS.deriv_eq_iff hq).mp hd
  refine ⟨hqq, ?_⟩
  subst hqq
  unfold nashPayment
  linarith

/-- Nosal and Rocheteau (2011), appendix p. 45 (printed-error note): at `θ = 1` the Nash
solution is on the boundary `y = c(q*)`, outside the interior where (2.48)–(2.49) are
derived. -/
theorem nash_boundary_theta_one : nashPayment P 1 - P.c P.qstar = 0 := by
  rw [nashPayment_one]
  ring

/-- Nosal and Rocheteau (2011), appendix p. 45 (printed-error note): at `θ = 0` the Nash
solution is on the boundary `y = u(q*)`. -/
theorem nash_boundary_theta_zero : P.u P.qstar - nashPayment P 0 = 0 := by
  unfold nashPayment
  ring

/-- Nosal and Rocheteau (2011), appendix p. 46 (printed-error note): the Nash solution at
`θ = 1` does not satisfy (2.49) as written (its second term is `0/0`, read as `0` in Lean, and
the first term is `−1/(u(q*) − c(q*)) ≠ 0`): the appendix derivation does not cover `θ = 1`,
although the solution of p. 26 is still correct there (`nash_existsUnique_AC`). -/
theorem not_foc_2_49_theta_one : ¬ foc_2_49 P 1 P.qstar (nashPayment P 1) := by
  unfold foc_2_49
  have hS0 := P.surplus_qstar_pos
  have hb := nash_buyer_surplus P 1
  rw [nash_boundary_theta_one, hb, sub_self, zero_div, add_zero, one_mul, neg_eq_zero]
  exact (one_div_pos.mpr hS0).ne'

/-- Nosal and Rocheteau (2011), p. 26 with `u = 2√q`, `c = q` (instance): the Nash payment is
`2 − θ` (`q* = 1`, `u(q*) = 2`, `c(q*) = 1`). -/
theorem sqrtLinear_nashPayment (θ : ℝ) : nashPayment sqrtLinear θ = 2 - θ := by
  unfold nashPayment
  rw [sqrtLinear_qstar]
  change (1 - θ) * (2 * Real.sqrt 1) + θ * 1 = 2 - θ
  rw [Real.sqrt_one]
  ring

/-- Nosal and Rocheteau (2011), pp. 45–46 with `u = 2√q`, `c = q` (instance, non-vacuity of
the appendix hypotheses): for `θ ∈ (0, 1)` the Nash solution `(1, 2 − θ)` satisfies
(2.48)–(2.49). -/
theorem sqrtLinear_nash_focs {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    foc_2_48 sqrtLinear θ 1 (2 - θ) ∧ foc_2_49 sqrtLinear θ 1 (2 - θ) := by
  have h := nash_focs sqrtLinear sqrtLinear_smooth h0 h1
  rw [sqrtLinear_qstar, sqrtLinear_nashPayment] at h
  exact ⟨h.2.2.1, h.2.2.2⟩

end NosalRocheteau.PureCredit.Commitment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Credit with public record keeping

Nosal and Rocheteau (2011), Chapter 2, Section 2.3, pp. 31–38. Buyers cannot commit; a public
record of all trades and the threat of global autarky support credit. Constraints (2.19)–(2.21)
with the stationary values (2.1)–(2.2) reduce to (2.22)–(2.23) and define
`A^PR = {c(q) ≤ y ≤ σ u(q)/(r + σ)}` (2.24), the core allocation set with `k = σ/(r + σ)`.

Main results: `mem_APR_iff` ((2.19)–(2.21) ⇔ `A^PR`, (2.24)); `eq_2_21_imp_2_20`;
`APR_ssubset_AC`; `APR_ssubset_sigma`, `APR_ssubset_r` (strictly expanding in `σ`, shrinking
in `r`); the patient limit in its precise form `iUnion_APR` (`⋃_{r > 0} A^PR` is `A^C` without
its upper boundary `y = u(q)`, plus autarky) with `eventually_mem_APR`; (2.25) and the
threshold `β̄(σ) = c(q*)/(c(q*) + σ(u(q*) − c(q*)))`, strictly decreasing in `σ`
(`qstar_IF_iff_betaBar`, `betaBar_strictAntiOn`), and `lt_qstar_of_lt_betaBar`; the buyer's
take-it-or-leave-it problem (2.26)–(2.28) (`tioli_isMaxOn_iff`); its equilibria
(`isTioliEq_iff`: autarky, and exactly one credit equilibrium, with `V^s = 0` and
`V^b = σ(u(q) − c(q))/(1 − β)`), efficient iff (2.25) (`tioli_efficient_iff`), otherwise
trading `q_e = q̂(σ/(r + σ))`, the largest root of `c(q) = σu(q)/(r + σ)`
(`isTioliEq_fst_eq_qe`, `roots_eq`), increasing in `σ` and decreasing in `r`
(`qhat_strictMonoOn_sigma`, `qhat_strictAntiOn_r`); autarky is always an equilibrium
(`autarky_isTioliEq`, `autarky_only_allocation`). Instances with `u = 2√q`, `c = q`:
`β̄(σ) = 1/(1 + σ)`, `q̂(k) = 4k²`, an efficient and an inefficient parameterisation.
-/

namespace NosalRocheteau.PureCredit.PublicRecord

open Filter Topology NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Allocations
  NosalRocheteau.Environment.Bargaining NosalRocheteau.Environment.Env
  NosalRocheteau.Environment.Examples NosalRocheteau.PureCredit.Commitment

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), p. 32, eq. (2.19): the seller's participation constraint
against global autarky, `−c(q) + y + βV^s ≥ 0`. -/
def sellerPartPR (β Vs q y : ℝ) : Prop := 0 ≤ -P.c q + y + β * Vs

/-- Nosal and Rocheteau (2011), p. 32, eq. (2.20): the buyer's participation constraint
against global autarky, `u(q) − y + βV^b ≥ 0`. -/
def buyerPartPR (β Vb q y : ℝ) : Prop := 0 ≤ P.u q - y + β * Vb

/-- Nosal and Rocheteau (2011), p. 33, eq. (2.21): the buyer's repayment incentive constraint
`−y + βV^b ≥ 0`. -/
def buyerIC (β Vb y : ℝ) : Prop := 0 ≤ -y + β * Vb

/-- Nosal and Rocheteau (2011), p. 33: (2.21) implies (2.20) (for `q ≥ 0`, as `u(q) ≥ 0`). -/
theorem eq_2_21_imp_2_20 {β Vb q y : ℝ} (hq : 0 ≤ q) (h : buyerIC β Vb y) :
    buyerPartPR P β Vb q y := by
  unfold buyerIC at h
  unfold buyerPartPR
  linarith [P.u_nonneg hq]

/-- Nosal and Rocheteau (2011), p. 33, eq. (2.22): with the stationary seller value (2.2),
the seller's participation constraint (2.19) is `−c(q) + y ≥ 0`. -/
theorem eq_2_22 {β σ q y : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 ≤ σ) :
    sellerPartPR P β (sellerValue P β σ q y) q y ↔ P.c q ≤ y := by
  unfold sellerPartPR sellerValue
  have hb : (1 : ℝ) - β ≠ 0 := by linarith
  have hk : 0 ≤ β * σ / (1 - β) := div_nonneg (mul_nonneg h0.le hσ) (by linarith)
  have e : -P.c q + y + β * (σ * (-P.c q + y) / (1 - β)) =
      (-P.c q + y) * (1 + β * σ / (1 - β)) := by
    field_simp
  rw [e]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    nlinarith
  · intro h
    exact mul_nonneg (by linarith) (by linarith)

/-- Nosal and Rocheteau (2011), p. 33, eq. (2.23): with the stationary buyer value (2.1), the
buyer's incentive constraint (2.21) is `σ(u(q) − y)/r ≥ y`, `r = β⁻¹ − 1`. -/
theorem eq_2_23 {β σ q y : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    buyerIC β (buyerValue P β σ q y) y ↔ y ≤ σ * (P.u q - y) / rate β := by
  unfold buyerIC buyerValue
  have hr := beta_div_one_sub h0 h1
  have e : β * (σ * (P.u q - y) / (1 - β)) = σ * (P.u q - y) / rate β := by
    calc β * (σ * (P.u q - y) / (1 - β)) = σ * (P.u q - y) * (β / (1 - β)) := by ring
      _ = σ * (P.u q - y) / rate β := by rw [hr]; ring
  rw [e]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 34, eq. (2.24): the incentive-feasible set under public
record keeping `A^PR = {(q, y) ∈ ℝ²₊ : c(q) ≤ y ≤ σu(q)/(r + σ)}`, the core allocation set
with `k = σ/(r + σ)`. -/
def APR (r σ : ℝ) : Set (ℝ × ℝ) := allocSet P (σ / (r + σ))

/-- Nosal and Rocheteau (2011), p. 34, eq. (2.24): membership in `A^PR`. -/
theorem mem_APR {r σ q y : ℝ} :
    (q, y) ∈ APR P r σ ↔ 0 ≤ q ∧ P.c q ≤ y ∧ y ≤ σ / (r + σ) * P.u q :=
  Iff.rfl

/-- Nosal and Rocheteau (2011), pp. 32–34, eqs. (2.19)–(2.24): with the stationary values
(2.1)–(2.2), an allocation with `q ≥ 0` satisfies the seller's participation constraint (2.19),
the buyer's participation constraint (2.20) and the buyer's repayment constraint (2.21) iff it
lies in `A^PR` with `r = β⁻¹ − 1`. -/
theorem mem_APR_iff {β σ q y : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    (0 ≤ q ∧ sellerPartPR P β (sellerValue P β σ q y) q y ∧
        buyerPartPR P β (buyerValue P β σ q y) q y ∧ buyerIC β (buyerValue P β σ q y) y) ↔
      (q, y) ∈ APR P (rate β) σ := by
  rw [mem_APR]
  constructor
  · rintro ⟨hq, hs, _, hic⟩
    refine ⟨hq, (eq_2_22 P h0 h1 hσ.le).mp hs, (le_beta_value_iff h0 h1 hσ).mp ?_⟩
    unfold buyerIC buyerValue at hic
    linarith
  · rintro ⟨hq, hc, hk⟩
    have hic : buyerIC β (buyerValue P β σ q y) y := by
      have := (le_beta_value_iff h0 h1 hσ).mpr hk
      unfold buyerIC buyerValue
      linarith
    exact ⟨hq, (eq_2_22 P h0 h1 hσ.le).mpr hc, eq_2_21_imp_2_20 P hq hic, hic⟩

/-- Nosal and Rocheteau (2011), p. 35 (first relaxation): replacing (2.19)–(2.20) by the
commitment participation constraints (2.3)–(2.4) leaves `A^PR` unchanged. -/
theorem mem_APR_iff_commitment_pc {β σ q y Vb Vs : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hσ : 0 < σ) :
    (0 ≤ q ∧ buyerPC P β Vb q y ∧ sellerPC P β Vs q y ∧ buyerIC β (buyerValue P β σ q y) y) ↔
      (q, y) ∈ APR P (rate β) σ := by
  rw [mem_APR]
  unfold buyerPC sellerPC
  constructor
  · rintro ⟨hq, _, hs, hic⟩
    refine ⟨hq, by linarith, (le_beta_value_iff h0 h1 hσ).mp ?_⟩
    unfold buyerIC buyerValue at hic
    linarith
  · rintro ⟨hq, hc, hk⟩
    have hic : buyerIC β (buyerValue P β σ q y) y := by
      have := (le_beta_value_iff h0 h1 hσ).mpr hk
      unfold buyerIC buyerValue
      linarith
    have hr := rate_pos h0 h1
    have hk1 : σ / (rate β + σ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hu := P.u_nonneg hq
    have hyu : y ≤ P.u q := hk.trans (by nlinarith)
    exact ⟨hq, by linarith, by linarith, hic⟩

/-- Nosal and Rocheteau (2011), p. 34: in `A^PR` (`r ≥ 0`) the payment is nonnegative and the
stationary values satisfy `V^s ≥ 0`, `V^b ≥ 0`. -/
theorem values_nonneg_of_mem_APR {β σ q y : ℝ} (h1 : β < 1) (hσ : 0 < σ) (hr : 0 ≤ rate β)
    (hx : (q, y) ∈ APR P (rate β) σ) :
    0 ≤ y ∧ 0 ≤ sellerValue P β σ q y ∧ 0 ≤ buyerValue P β σ q y := by
  obtain ⟨hq, hc, hk⟩ := (mem_APR P).mp hx
  have hk1 : σ / (rate β + σ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hu := P.u_nonneg hq
  have hcq := P.c_nonneg hq
  have hyu : y ≤ P.u q := hk.trans (by nlinarith)
  refine ⟨by linarith, ?_, ?_⟩
  · unfold sellerValue
    exact div_nonneg (mul_nonneg hσ.le (by linarith)) (by linarith)
  · unfold buyerValue
    exact div_nonneg (mul_nonneg hσ.le (by linarith)) (by linarith)

/-- Nosal and Rocheteau (2011), p. 34: `u(q) − y ≥ 0` is necessary for (2.23) (with `q, y ≥ 0`,
`σ ≥ 0`, `r > 0`). -/
theorem u_sub_nonneg_of_eq_2_23 {r σ q y : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) (hq : 0 ≤ q)
    (hy : 0 ≤ y) (h : y ≤ σ * (P.u q - y) / r) : 0 ≤ P.u q - y := by
  by_contra hneg
  push Not at hneg
  have : σ * (P.u q - y) / r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hσ hneg.le) hr.le
  have hy0 : y = 0 := by linarith
  have := P.u_nonneg hq
  linarith

/-- Nosal and Rocheteau (2011), p. 34: `u(q) − y ≥ 0` is not sufficient for (2.23): for `q > 0`
the payment `y = u(q)` leaves `u(q) − y = 0` but violates (2.23). -/
theorem not_eq_2_23_of_upper {r σ q : ℝ} (hq : 0 < q) :
    ¬ P.u q ≤ σ * (P.u q - P.u q) / r := by
  rw [sub_self, mul_zero, zero_div, not_le]
  exact P.u_pos hq

/-- Nosal and Rocheteau (2011), p. 34: allocation sets strictly increase with `k > 0`. -/
theorem allocSet_ssubset {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk : k₁ < k₂) :
    allocSet P k₁ ⊂ allocSet P k₂ := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨allocSet_mono P hk.le, fun h => ?_⟩
  obtain ⟨q, hq, hlt⟩ := P.exists_c_lt_mul_u hk₁
  have hu := P.u_pos hq
  have hmem : (q, k₂ * P.u q) ∈ allocSet P k₂ := ⟨hq.le, by simp only; nlinarith, le_rfl⟩
  rw [← h] at hmem
  obtain ⟨_, _, h3⟩ := hmem
  nlinarith

/-- Nosal and Rocheteau (2011), p. 34: `A^PR ⊆ A^C` (for `r ≥ 0`, `σ > 0`). -/
theorem APR_subset_AC {r σ : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ) : APR P r σ ⊆ AC P :=
  allocSet_mono P ((div_le_one (by linarith)).mpr (by linarith))

/-- Nosal and Rocheteau (2011), p. 34: `A^PR` is strictly smaller than `A^C` (for `r > 0`):
`(q*, u(q*)) ∈ A^C \ A^PR`. -/
theorem APR_ssubset_AC {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) : APR P r σ ⊂ AC P := by
  have h := allocSet_ssubset P (sigma_div_pos hr.le hσ) (sigma_div_lt_one hr hσ)
  exact h

/-- Nosal and Rocheteau (2011), p. 34: `A^PR` expands as `σ` increases (`r ≥ 0`). -/
theorem APR_mono_sigma {r σ₁ σ₂ : ℝ} (hr : 0 ≤ r) (hσ₁ : 0 < σ₁) (h : σ₁ ≤ σ₂) :
    APR P r σ₁ ⊆ APR P r σ₂ := by
  refine allocSet_mono P ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 34: `A^PR` strictly expands as `σ` increases (`r > 0`). -/
theorem APR_ssubset_sigma {r σ₁ σ₂ : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (h : σ₁ < σ₂) :
    APR P r σ₁ ⊂ APR P r σ₂ :=
  allocSet_ssubset P (sigma_div_pos hr.le hσ₁)
    (sigma_div_strictMonoOn hr (Set.mem_Ioi.mpr hσ₁) (Set.mem_Ioi.mpr (hσ₁.trans h)) h)

/-- Nosal and Rocheteau (2011), p. 34: `A^PR` expands as agents become more patient (`r`
decreases, `r ≥ 0`). -/
theorem APR_anti_r {r₁ r₂ σ : ℝ} (hr₁ : 0 ≤ r₁) (hσ : 0 < σ) (h : r₁ ≤ r₂) :
    APR P r₂ σ ⊆ APR P r₁ σ := by
  refine allocSet_mono P ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 34: `A^PR` strictly expands as `r` decreases. -/
theorem APR_ssubset_r {r₁ r₂ σ : ℝ} (hr₁ : 0 ≤ r₁) (hσ : 0 < σ) (h : r₁ < r₂) :
    APR P r₂ σ ⊂ APR P r₁ σ :=
  allocSet_ssubset P (sigma_div_pos (hr₁.trans h.le) hσ)
    (sigma_div_strictAntiOn hσ (Set.mem_Ici.mpr hr₁) (Set.mem_Ici.mpr (hr₁.trans h.le)) h)

/-- Nosal and Rocheteau (2011), pp. 34–35 (`A^PR → A^C` as `r → 0`, precise form): every
allocation of `A^C` strictly below the upper boundary `y = u(q)` belongs to `A^PR` for all
sufficiently small `r > 0`. -/
theorem eventually_mem_APR {σ : ℝ} (hσ : 0 < σ) {x : ℝ × ℝ} (hx : x ∈ AC P)
    (hlt : x.2 < P.u x.1) : ∀ᶠ r in 𝓝[>] 0, x ∈ APR P r σ := by
  obtain ⟨hq, hc, _⟩ := (mem_AC_iff P).mp hx
  have hu : 0 < P.u x.1 := by linarith [P.c_nonneg hq]
  have hratio : x.2 / P.u x.1 < 1 := (div_lt_one hu).mpr hlt
  filter_upwards [(tendsto_order.1 (tendsto_sigma_div hσ)).1 _ hratio] with r hr
  refine ⟨hq, hc, ?_⟩
  have := (div_lt_iff₀ hu).mp hr
  linarith

/-- Nosal and Rocheteau (2011), p. 34: for `r > 0` no allocation on the upper boundary
`y = u(q)`, `q > 0`, of `A^C` is in `A^PR`. -/
theorem not_mem_APR_of_upper {r σ q : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hq : 0 < q) :
    (q, P.u q) ∉ APR P r σ := by
  rintro ⟨_, _, h⟩
  have hk := sigma_div_lt_one hr hσ
  have hu := P.u_pos hq
  simp only at h
  nlinarith

/-- Nosal and Rocheteau (2011), pp. 34–35 (`A^PR → A^C` as `r → 0`, precise form): the union of
the sets `A^PR` over `r > 0` is `A^C` without its upper boundary `y = u(q)`, together with
autarky `(0, 0)`. -/
theorem iUnion_APR {σ : ℝ} (hσ : 0 < σ) :
    (⋃ r > 0, APR P r σ) = {x | x ∈ AC P ∧ x.2 < P.u x.1} ∪ {((0 : ℝ), (0 : ℝ))} := by
  ext ⟨q, y⟩
  simp only [Set.mem_iUnion, exists_prop, Set.mem_union, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, hx⟩
    have hAC := APR_subset_AC P hr.le hσ hx
    obtain ⟨hq, hc, hk⟩ := (mem_APR P).mp hx
    rcases hq.lt_or_eq with hq | hq
    · left
      refine ⟨hAC, ?_⟩
      have := sigma_div_lt_one hr hσ
      have := P.u_pos hq
      nlinarith
    · right
      subst hq
      rw [P.c_zero] at hc
      rw [P.u_zero, mul_zero] at hk
      exact ⟨rfl, le_antisymm hk hc⟩
  · rintro (⟨hx, hlt⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨r, hr, hr0⟩ := ((eventually_mem_APR P hσ hx hlt).and self_mem_nhdsWithin).exists
      exact ⟨r, hr0, hr⟩
    · exact ⟨1, one_pos, zero_mem_allocSet P _⟩

/-- Nosal and Rocheteau (2011), p. 34 (correction of "`A^PR → A^C`" read as set equality): the
union of the `A^PR` over `r > 0` is not `A^C`, since `(q*, u(q*))` is never reached. -/
theorem iUnion_APR_ne_AC {σ : ℝ} (hσ : 0 < σ) : (⋃ r > 0, APR P r σ) ≠ AC P := by
  intro h
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  have hmem : (P.qstar, P.u P.qstar) ∈ AC P :=
    qstar_prod_subset_AC P ⟨rfl, by linarith, le_rfl⟩
  rw [← h] at hmem
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨r, hr, hx⟩ := hmem
  exact not_mem_APR_of_upper P hr hσ P.qstar_pos hx

/-- Nosal and Rocheteau (2011), p. 35, eq. (2.25): `q*` is incentive-feasible under public
record keeping iff `c(q*) ≤ σu(q*)/(r + σ)`. -/
theorem eq_2_25 (r σ : ℝ) :
    (∃ y, (P.qstar, y) ∈ APR P r σ) ↔ P.c P.qstar ≤ σ / (r + σ) * P.u P.qstar :=
  exists_qstar_mem_iff P _

/-- Nosal and Rocheteau (2011), p. 35: the threshold discount factor
`β̄(σ) = c(q*)/(c(q*) + σ(u(q*) − c(q*)))`. -/
noncomputable def betaBar (σ : ℝ) : ℝ :=
  P.c P.qstar / (P.c P.qstar + σ * (P.u P.qstar - P.c P.qstar))

/-- Nosal and Rocheteau (2011), p. 35: (2.25) holds iff `β ≥ β̄(σ)` (`β ∈ (0, 1)`, `σ > 0`). -/
theorem eq_2_25_iff_betaBar {β σ : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    P.c P.qstar ≤ σ / (rate β + σ) * P.u P.qstar ↔ betaBar P σ ≤ β := by
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  have hc := P.c_pos P.qstar_pos
  have hd : 0 < 1 - β + β * σ := by nlinarith
  have hden : 0 < P.c P.qstar + σ * (P.u P.qstar - P.c P.qstar) := by nlinarith
  rw [sigma_div_eq_beta h0 h1 hσ, div_mul_eq_mul_div, le_div_iff₀ hd]
  unfold betaBar
  rw [div_le_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 35: `q*` is incentive-feasible under public record keeping
iff `β ≥ β̄(σ)`. -/
theorem qstar_IF_iff_betaBar {β σ : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    (∃ y, (P.qstar, y) ∈ APR P (rate β) σ) ↔ betaBar P σ ≤ β :=
  (eq_2_25 P _ _).trans (eq_2_25_iff_betaBar P h0 h1 hσ)

/-- Nosal and Rocheteau (2011), p. 35: `β̄(σ) ∈ (0, 1)` for `σ > 0`. -/
theorem betaBar_mem_Ioo {σ : ℝ} (hσ : 0 < σ) : betaBar P σ ∈ Set.Ioo 0 1 := by
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  have hc := P.c_pos P.qstar_pos
  have hden : 0 < P.c P.qstar + σ * (P.u P.qstar - P.c P.qstar) := by nlinarith
  refine ⟨div_pos hc hden, (div_lt_one hden).mpr (by nlinarith)⟩

/-- Nosal and Rocheteau (2011), p. 35: the threshold `β̄(σ)` is strictly decreasing in `σ`. -/
theorem betaBar_strictAntiOn : StrictAntiOn (betaBar P) (Set.Ioi 0) := by
  intro σ₁ (h₁ : 0 < σ₁) σ₂ (h₂ : 0 < σ₂) hlt
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  have hc := P.c_pos P.qstar_pos
  unfold betaBar
  rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith [mul_lt_mul_of_pos_left hlt (mul_pos hc hS)]

/-- Nosal and Rocheteau (2011), p. 35: if `β < β̄(σ)`, every incentive-feasible allocation
has `q < q*`. -/
theorem lt_qstar_of_lt_betaBar {β σ q y : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ)
    (hβ : β < betaBar P σ) (hx : (q, y) ∈ APR P (rate β) σ) : q < P.qstar := by
  have hnot : ¬ P.c P.qstar ≤ σ / (rate β + σ) * P.u P.qstar := by
    rw [eq_2_25_iff_betaBar P h0 h1 hσ]
    exact not_le.mpr hβ
  obtain ⟨hq, hc, hk⟩ := (mem_APR P).mp hx
  by_contra hge
  push Not at hge
  have hqpos : 0 < q := P.qstar_pos.trans_le hge
  have hmono : P.c P.qstar / P.u P.qstar ≤ P.c q / P.u q :=
    P.c_div_u_strictMonoOn.monotoneOn (Set.mem_Ioi.mpr P.qstar_pos) (Set.mem_Ioi.mpr hqpos) hge
  have h2 : P.c q / P.u q ≤ σ / (rate β + σ) := (P.c_le_mul_u_iff hqpos).mp (hc.trans hk)
  exact hnot ((P.c_le_mul_u_iff P.qstar_pos).mpr (hmono.trans h2))

/-- Nosal and Rocheteau (2011), p. 36, eqs. (2.26)–(2.28): the constraint set of the buyer's
take-it-or-leave-it offer given `W = βV^b`: `q ≥ 0`, `−c(q) + y ≥ 0`, `−y + W ≥ 0`. -/
def tioliSet (W : ℝ) : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ P.c x.1 ≤ x.2 ∧ x.2 ≤ W}

/-- Nosal and Rocheteau (2011), p. 36: the solution of (2.26)–(2.28): `(q*, c(q*))` if
`c(q*) ≤ βV^b`, otherwise `(c⁻¹(βV^b), βV^b)`. -/
noncomputable def tioliSol (W : ℝ) : ℝ × ℝ :=
  if P.c P.qstar ≤ W then (P.qstar, P.c P.qstar) else (P.cinv W, W)

/-- Nosal and Rocheteau (2011), p. 36: the unconstrained case of `tioliSol`. -/
theorem tioliSol_of_le {W : ℝ} (h : P.c P.qstar ≤ W) : tioliSol P W = (P.qstar, P.c P.qstar) := by
  simp only [tioliSol, h, ↓reduceIte]

/-- Nosal and Rocheteau (2011), p. 36: the constrained case of `tioliSol`. -/
theorem tioliSol_of_lt {W : ℝ} (h : W < P.c P.qstar) : tioliSol P W = (P.cinv W, W) := by
  simp only [tioliSol, not_le.mpr h, ↓reduceIte]

/-- Nosal and Rocheteau (2011), p. 36: with `W < 0` the constraint set (2.27)–(2.28) is empty
(the seller would need `y ≥ c(q) ≥ 0`). -/
theorem tioliSet_eq_empty {W : ℝ} (hW : W < 0) : tioliSet P W = ∅ := by
  ext x
  simp only [tioliSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hq, hc, hy⟩
  linarith [P.c_nonneg hq]

/-- Nosal and Rocheteau (2011), p. 36, eqs. (2.26)–(2.28): for `W = βV^b ≥ 0`, `tioliSol W` is
feasible, gives the buyer at least the surplus of every feasible offer, and is the only feasible
offer doing so. -/
theorem tioli_solution {W : ℝ} (hW : 0 ≤ W) :
    tioliSol P W ∈ tioliSet P W ∧ ∀ x ∈ tioliSet P W,
      P.u x.1 - x.2 ≤ P.u (tioliSol P W).1 - (tioliSol P W).2 ∧
        (P.u x.1 - x.2 = P.u (tioliSol P W).1 - (tioliSol P W).2 → x = tioliSol P W) := by
  by_cases hW' : P.c P.qstar ≤ W
  · rw [tioliSol_of_le P hW']
    refine ⟨⟨P.qstar_pos.le, le_rfl, hW'⟩, fun x hx => ?_⟩
    obtain ⟨hq, hc, _⟩ := hx
    refine ⟨tioli_le P hq hc, fun heq => ?_⟩
    obtain ⟨e1, e2⟩ := (tioli_eq_iff P hq hc).mp heq
    exact Prod.ext e1 e2
  · have hlt : W < P.c P.qstar := lt_of_not_ge hW'
    rw [tioliSol_of_lt P hlt]
    have hq₀ : 0 ≤ P.cinv W := P.cinv_nonneg W
    have hcq₀ : P.c (P.cinv W) = W := P.c_cinv hW
    have hq₀s : P.cinv W < P.qstar := (P.cinv_lt_iff hW P.qstar_pos.le).mpr hlt
    refine ⟨⟨hq₀, hcq₀.le, le_rfl⟩, fun x hx => ?_⟩
    obtain ⟨hq, hc, hy⟩ := hx
    have hqq₀ : x.1 ≤ P.cinv W := by
      by_contra h
      push Not at h
      have := P.c_strictMonoOn (Set.mem_Ici.mpr hq₀) (Set.mem_Ici.mpr hq) h
      linarith
    have hmem₁ : x.1 ∈ Set.Icc 0 P.qstar := ⟨hq, hqq₀.trans hq₀s.le⟩
    have hmem₀ : P.cinv W ∈ Set.Icc 0 P.qstar := ⟨hq₀, hq₀s.le⟩
    have hS : P.surplus x.1 ≤ P.surplus (P.cinv W) :=
      P.surplus_strictMonoOn.monotoneOn hmem₁ hmem₀ hqq₀
    unfold DMPrefs.surplus at hS
    refine ⟨by simp only; linarith, fun heq => ?_⟩
    simp only at heq
    have hy' : x.2 = P.c x.1 := by linarith
    have hSeq : P.surplus x.1 = P.surplus (P.cinv W) := by
      unfold DMPrefs.surplus
      linarith
    have hqe : x.1 = P.cinv W := P.surplus_strictMonoOn.injOn hmem₁ hmem₀ hSeq
    exact Prod.ext hqe (by rw [hy', hqe, hcq₀])

/-- Nosal and Rocheteau (2011), p. 36, eqs. (2.26)–(2.28): for `W = βV^b ≥ 0` a feasible offer
solves the buyer's problem iff it is `tioliSol W`. -/
theorem tioli_isMaxOn_iff {W : ℝ} (hW : 0 ≤ W) {x : ℝ × ℝ} (hx : x ∈ tioliSet P W) :
    IsMaxOn (fun z : ℝ × ℝ => P.u z.1 - z.2) (tioliSet P W) x ↔ x = tioliSol P W := by
  obtain ⟨hmem, hsol⟩ := tioli_solution P hW
  constructor
  · intro h
    have h1 := isMaxOn_iff.mp h _ hmem
    exact (hsol x hx).2 (le_antisymm (hsol x hx).1 h1)
  · rintro rfl
    exact isMaxOn_iff.mpr fun z hz => (hsol z hz).1

/-- Nosal and Rocheteau (2011), p. 36: in the take-it-or-leave-it solution the seller gets no
surplus, `y = c(q)`. -/
theorem tioliSol_snd {W : ℝ} (hW : 0 ≤ W) : (tioliSol P W).2 = P.c (tioliSol P W).1 := by
  by_cases h : P.c P.qstar ≤ W
  · rw [tioliSol_of_le P h]
  · rw [tioliSol_of_lt P (lt_of_not_ge h)]
    exact (P.c_cinv hW).symm

/-- Nosal and Rocheteau (2011), p. 36: the take-it-or-leave-it offer trades `q*` iff
`c(q*) ≤ βV^b`. -/
theorem tioliSol_fst_eq_qstar_iff {W : ℝ} (hW : 0 ≤ W) :
    (tioliSol P W).1 = P.qstar ↔ P.c P.qstar ≤ W := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rw [tioliSol_of_lt P hlt] at h
    exact ((P.cinv_lt_iff hW P.qstar_pos.le).mpr hlt).ne h
  · intro h
    rw [tioliSol_of_le P h]

/-- Nosal and Rocheteau (2011), p. 36: a stationary equilibrium of the take-it-or-leave-it game
under public record keeping: `V^b ≥ 0` and `V^b` is the stationary buyer value (2.1) of the
offer `tioliSol (βV^b)`. -/
def IsTioliEq (β σ Vb : ℝ) : Prop :=
  0 ≤ Vb ∧ Vb = buyerValue P β σ (tioliSol P (β * Vb)).1 (tioliSol P (β * Vb)).2

/-- Nosal and Rocheteau (2011), p. 36: in every take-it-or-leave-it equilibrium the seller's
value is `V^s = 0`. -/
theorem isTioliEq_sellerValue {β σ Vb : ℝ} (h0 : 0 < β) (h : IsTioliEq P β σ Vb) :
    sellerValue P β σ (tioliSol P (β * Vb)).1 (tioliSol P (β * Vb)).2 = 0 := by
  unfold sellerValue
  rw [tioliSol_snd P (mul_nonneg h0.le h.1)]
  simp

/-- Nosal and Rocheteau (2011), p. 36: in every take-it-or-leave-it equilibrium
`V^b = σ(u(q) − c(q))/(1 − β)`. -/
theorem isTioliEq_buyerValue {β σ Vb : ℝ} (h0 : 0 < β) (h : IsTioliEq P β σ Vb) :
    Vb = σ * P.surplus (tioliSol P (β * Vb)).1 / (1 - β) := by
  have e := h.2
  unfold buyerValue at e
  rw [tioliSol_snd P (mul_nonneg h0.le h.1)] at e
  exact e

/-- Nosal and Rocheteau (2011), p. 36: the identity behind the take-it-or-leave-it fixed point:
`β · σ(u(q) − c(q))/(1 − β) = c(q)` iff `c(q) = σu(q)/(r + σ)`. -/
theorem key_eq {β σ q : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    β * (σ * (P.u q - P.c q) / (1 - β)) = P.c q ↔ P.c q = σ / (rate β + σ) * P.u q := by
  have hD : (1 : ℝ) - β ≠ 0 := by linarith
  have hd : 0 < 1 - β + β * σ := by nlinarith
  rw [sigma_div_eq_beta h0 h1 hσ, div_mul_eq_mul_div, eq_div_iff hd.ne', mul_div_assoc',
    div_eq_iff hD]
  constructor <;> intro h <;> linear_combination -h

/-- Nosal and Rocheteau (2011), p. 36: the condition `c(q*) ≤ σ(u(q*) − c(q*))/r` of the book
is equivalent to (2.25). -/
theorem tioli_condition_iff_2_25 {β σ : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    P.c P.qstar ≤ σ * (P.u P.qstar - P.c P.qstar) / rate β ↔
      P.c P.qstar ≤ σ / (rate β + σ) * P.u P.qstar := by
  rw [← le_beta_value_iff h0 h1 hσ]
  have hr := beta_div_one_sub h0 h1
  have e : β * (σ * (P.u P.qstar - P.c P.qstar) / (1 - β)) =
      σ * (P.u P.qstar - P.c P.qstar) / rate β := by
    calc β * (σ * (P.u P.qstar - P.c P.qstar) / (1 - β))
        = σ * (P.u P.qstar - P.c P.qstar) * (β / (1 - β)) := by ring
      _ = σ * (P.u P.qstar - P.c P.qstar) / rate β := by rw [hr]; ring
  rw [e]

/-- Nosal and Rocheteau (2011), p. 36: the buyer's value in the efficient credit equilibrium,
`σ(u(q*) − c(q*))/(1 − β)`. -/
noncomputable def VbStar (β σ : ℝ) : ℝ := buyerValue P β σ P.qstar (P.c P.qstar)

/-- Nosal and Rocheteau (2011), p. 38: the buyer's value in the inefficient credit equilibrium,
`σ(u(q_e) − c(q_e))/(1 − β)` with `q_e = q̂(σ/(r + σ))`. -/
noncomputable def VbE (β σ : ℝ) : ℝ :=
  buyerValue P β σ (P.qhat (σ / (rate β + σ))) (P.c (P.qhat (σ / (rate β + σ))))

/-- Nosal and Rocheteau (2011), p. 36: if (2.25) holds, `V^b = σ(u(q*) − c(q*))/(1 − β)` is an
equilibrium and the buyer offers `(q*, c(q*))`. -/
theorem isTioliEq_VbStar {β σ : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ)
    (heff : P.c P.qstar ≤ σ / (rate β + σ) * P.u P.qstar) :
    IsTioliEq P β σ (VbStar P β σ) ∧
      tioliSol P (β * VbStar P β σ) = (P.qstar, P.c P.qstar) := by
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  have hc : P.c P.qstar ≤ β * VbStar P β σ := by
    unfold VbStar buyerValue
    exact (le_beta_value_iff h0 h1 hσ).mpr heff
  have hsol := tioliSol_of_le P hc
  refine ⟨⟨?_, ?_⟩, hsol⟩
  · unfold VbStar buyerValue
    exact div_nonneg (mul_nonneg hσ.le (by linarith)) (by linarith)
  · rw [hsol]
    rfl

/-- Nosal and Rocheteau (2011), pp. 36–38: if (2.25) fails, `V^b = σ(u(q_e) − c(q_e))/(1 − β)`
is an equilibrium and the buyer offers `(q_e, c(q_e))`, `q_e = q̂(σ/(r + σ)) < q*`. -/
theorem isTioliEq_VbE {β σ : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ)
    (hineff : σ / (rate β + σ) * P.u P.qstar < P.c P.qstar) :
    IsTioliEq P β σ (VbE P β σ) ∧
      tioliSol P (β * VbE P β σ) =
        (P.qhat (σ / (rate β + σ)), P.c (P.qhat (σ / (rate β + σ)))) ∧
      P.qhat (σ / (rate β + σ)) < P.qstar := by
  have hr := rate_pos h0 h1
  have hk0 := sigma_div_pos hr.le hσ
  have hk1 := sigma_div_lt_one hr hσ
  have hroot := P.exists_root_of_le_one hk0 hk1.le
  obtain ⟨hpos, hspec⟩ := P.qhat_spec hroot
  have hlt : P.qhat (σ / (rate β + σ)) < P.qstar := by
    by_contra hge
    push Not at hge
    exact absurd ((P.qstar_le_qhat_iff hroot).mp hge) (not_le.mpr hineff)
  have hW : β * VbE P β σ = P.c (P.qhat (σ / (rate β + σ))) := by
    unfold VbE buyerValue
    exact (key_eq P h0 h1 hσ).mpr hspec
  have hclt : P.c (P.qhat (σ / (rate β + σ))) < P.c P.qstar :=
    P.c_strictMonoOn (Set.mem_Ici.mpr hpos.le) (Set.mem_Ici.mpr P.qstar_pos.le) hlt
  have hsol : tioliSol P (β * VbE P β σ) =
      (P.qhat (σ / (rate β + σ)), P.c (P.qhat (σ / (rate β + σ)))) := by
    rw [hW, tioliSol_of_lt P hclt, P.cinv_c hpos.le]
  refine ⟨⟨?_, ?_⟩, hsol, hlt⟩
  · unfold VbE buyerValue
    have hu := P.u_pos hpos
    have : P.c (P.qhat (σ / (rate β + σ))) ≤ P.u (P.qhat (σ / (rate β + σ))) := by
      rw [hspec]; nlinarith
    exact div_nonneg (mul_nonneg hσ.le (by linarith)) (by linarith)
  · rw [hsol]
    rfl

/-- Nosal and Rocheteau (2011), p. 38: autarky `V^b = 0` (offer `(0, 0)`) is always an
equilibrium of the take-it-or-leave-it game. -/
theorem autarky_isTioliEq (β σ : ℝ) : IsTioliEq P β σ 0 ∧ tioliSol P (β * 0) = (0, 0) := by
  have hsol : tioliSol P (β * 0) = (0, 0) := by
    rw [mul_zero, tioliSol_of_lt P (P.c_pos P.qstar_pos), P.cinv_zero]
  refine ⟨⟨le_rfl, ?_⟩, hsol⟩
  rw [hsol]
  unfold buyerValue
  simp [P.u_zero]

/-- Nosal and Rocheteau (2011), pp. 36–38: the take-it-or-leave-it equilibria are exactly
autarky `V^b = 0` and one credit equilibrium: `V^b = σ(u(q*) − c(q*))/(1 − β)` if (2.25) holds,
`V^b = σ(u(q_e) − c(q_e))/(1 − β)` with `q_e = q̂(σ/(r + σ))` otherwise. -/
theorem isTioliEq_iff {β σ Vb : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    IsTioliEq P β σ Vb ↔ Vb = 0 ∨
      (P.c P.qstar ≤ σ / (rate β + σ) * P.u P.qstar ∧ Vb = VbStar P β σ) ∨
      (σ / (rate β + σ) * P.u P.qstar < P.c P.qstar ∧ Vb = VbE P β σ) := by
  constructor
  · rintro ⟨hV, hfix⟩
    have hW : 0 ≤ β * Vb := mul_nonneg h0.le hV
    by_cases hc : P.c P.qstar ≤ β * Vb
    · rw [tioliSol_of_le P hc] at hfix
      simp only at hfix
      refine Or.inr (Or.inl ⟨?_, hfix⟩)
      have hc' := hc
      rw [hfix] at hc'
      unfold buyerValue at hc'
      exact (le_beta_value_iff h0 h1 hσ).mp hc'
    · push Not at hc
      rw [tioliSol_of_lt P hc] at hfix
      simp only at hfix
      have hcq : P.c (P.cinv (β * Vb)) = β * Vb := P.c_cinv hW
      have hqs : P.cinv (β * Vb) < P.qstar := (P.cinv_lt_iff hW P.qstar_pos.le).mpr hc
      set q := P.cinv (β * Vb) with hqdef
      have hfix' : Vb = buyerValue P β σ q (P.c q) := by rw [hcq]; exact hfix
      have hroot : P.c q = σ / (rate β + σ) * P.u q := by
        have e : β * buyerValue P β σ q (P.c q) = P.c q := by rw [← hfix', hcq]
        unfold buyerValue at e
        exact (key_eq P h0 h1 hσ).mp e
      rcases (P.cinv_nonneg (β * Vb)).lt_or_eq with hpos | hzero
      · have hqhat : q = P.qhat (σ / (rate β + σ)) := P.eq_qhat hpos hroot
        refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · by_contra hle
          push Not at hle
          have hr := rate_pos h0 h1
          have hroot' := P.exists_root_of_le_one (sigma_div_pos hr.le hσ)
            (sigma_div_lt_one hr hσ).le
          have := (P.qstar_le_qhat_iff hroot').mpr hle
          rw [← hqhat] at this
          linarith
        · rw [hfix', hqhat]
          rfl
      · left
        have hq0 : q = 0 := hzero.symm
        rw [hfix', hq0, P.c_zero]
        unfold buyerValue
        simp [P.u_zero]
  · rintro (rfl | ⟨heff, rfl⟩ | ⟨hineff, rfl⟩)
    · exact (autarky_isTioliEq P β σ).1
    · exact (isTioliEq_VbStar P h0 h1 hσ heff).1
    · exact (isTioliEq_VbE P h0 h1 hσ hineff).1

/-- Nosal and Rocheteau (2011), p. 36: there is at most one credit (non-autarky)
take-it-or-leave-it equilibrium. -/
theorem credit_eq_unique {β σ V₁ V₂ : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ)
    (e₁ : IsTioliEq P β σ V₁) (e₂ : IsTioliEq P β σ V₂) (n₁ : V₁ ≠ 0) (n₂ : V₂ ≠ 0) :
    V₁ = V₂ := by
  rcases (isTioliEq_iff P h0 h1 hσ).mp e₁ with h | ⟨a, h⟩ | ⟨a, h⟩ <;>
    rcases (isTioliEq_iff P h0 h1 hσ).mp e₂ with g | ⟨b, g⟩ | ⟨b, g⟩
  all_goals first
    | exact absurd h n₁
    | exact absurd g n₂
    | (exfalso; linarith)
    | (rw [h, g])

/-- Nosal and Rocheteau (2011), p. 36: the take-it-or-leave-it game implements the efficient
allocation in some equilibrium iff `c(q*) ≤ σ(u(q*) − c(q*))/r`, i.e. iff (2.25). -/
theorem tioli_efficient_iff {β σ : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ) :
    (∃ Vb, IsTioliEq P β σ Vb ∧ (tioliSol P (β * Vb)).1 = P.qstar) ↔
      P.c P.qstar ≤ σ * (P.u P.qstar - P.c P.qstar) / rate β := by
  rw [tioli_condition_iff_2_25 P h0 h1 hσ]
  constructor
  · rintro ⟨Vb, ⟨hV, hfix⟩, hq⟩
    have hW : 0 ≤ β * Vb := mul_nonneg h0.le hV
    have hc := (tioliSol_fst_eq_qstar_iff P hW).mp hq
    rw [tioliSol_of_le P hc] at hfix
    simp only at hfix
    rw [hfix] at hc
    unfold buyerValue at hc
    exact (le_beta_value_iff h0 h1 hσ).mp hc
  · intro heff
    obtain ⟨he, hsol⟩ := isTioliEq_VbStar P h0 h1 hσ heff
    exact ⟨_, he, by rw [hsol]⟩

/-- Nosal and Rocheteau (2011), p. 38: the quantity traded in the credit equilibrium,
`min(q*, q̂(σ/(r + σ)))`. -/
noncomputable def qe (r σ : ℝ) : ℝ := min P.qstar (P.qhat (σ / (r + σ)))

/-- Nosal and Rocheteau (2011), p. 36: `q_e = q*` iff (2.25) (`r > 0`, `σ > 0`). -/
theorem qe_eq_qstar_iff {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    qe P r σ = P.qstar ↔ P.c P.qstar ≤ σ / (r + σ) * P.u P.qstar := by
  have hroot := P.exists_root_of_le_one (sigma_div_pos hr.le hσ) (sigma_div_lt_one hr hσ).le
  rw [← P.qstar_le_qhat_iff hroot]
  unfold qe
  exact min_eq_left_iff

/-- Nosal and Rocheteau (2011), p. 38: if (2.25) fails, `q_e = q̂(σ/(r + σ))`. -/
theorem qe_eq_qhat {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (hineff : σ / (r + σ) * P.u P.qstar < P.c P.qstar) :
    qe P r σ = P.qhat (σ / (r + σ)) := by
  have hroot := P.exists_root_of_le_one (sigma_div_pos hr.le hσ) (sigma_div_lt_one hr hσ).le
  have : ¬ P.qstar ≤ P.qhat (σ / (r + σ)) := by
    rw [P.qstar_le_qhat_iff hroot]
    exact not_le.mpr hineff
  unfold qe
  exact min_eq_right (le_of_not_ge this)

/-- Nosal and Rocheteau (2011), pp. 36–38: in every credit (non-autarky) take-it-or-leave-it
equilibrium the quantity traded is `q_e = min(q*, q̂(σ/(r + σ)))` and the payment is `c(q_e)`. -/
theorem isTioliEq_fst_eq_qe {β σ Vb : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ : 0 < σ)
    (h : IsTioliEq P β σ Vb) (hne : Vb ≠ 0) :
    tioliSol P (β * Vb) = (qe P (rate β) σ, P.c (qe P (rate β) σ)) := by
  have hr := rate_pos h0 h1
  rcases (isTioliEq_iff P h0 h1 hσ).mp h with g | ⟨heff, g⟩ | ⟨hineff, g⟩
  · exact absurd g hne
  · rw [g, (isTioliEq_VbStar P h0 h1 hσ heff).2, (qe_eq_qstar_iff P hr hσ).mpr heff]
  · rw [g, (isTioliEq_VbE P h0 h1 hσ hineff).2.1, qe_eq_qhat P hr hσ hineff]

/-- Nosal and Rocheteau (2011), p. 38 ("the largest solution"): for `0 < k ≤ 1` the solutions
of `c(q) = k u(q)` in `ℝ₊` are exactly `0` and `q̂(k)`; `q̂(k)` is the largest. -/
theorem roots_eq {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    {q | 0 ≤ q ∧ P.c q = k * P.u q} = {0, P.qhat k} ∧
      IsGreatest {q | 0 ≤ q ∧ P.c q = k * P.u q} (P.qhat k) := by
  have hroot := P.exists_root_of_le_one hk hk1
  obtain ⟨hpos, hspec⟩ := P.qhat_spec hroot
  have hset : {q | 0 ≤ q ∧ P.c q = k * P.u q} = {0, P.qhat k} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hq, he⟩
      rcases hq.lt_or_eq with hq | hq
      · exact Or.inr (P.eq_qhat hq he)
      · exact Or.inl hq.symm
    · rintro (rfl | rfl)
      · exact ⟨le_rfl, by rw [P.c_zero, P.u_zero, mul_zero]⟩
      · exact ⟨hpos.le, hspec⟩
  refine ⟨hset, ?_, ?_⟩
  · exact ⟨hpos.le, hspec⟩
  · intro q hq
    rw [hset] at hq
    rcases hq with rfl | hq
    · exact hpos.le
    · exact le_of_eq hq

/-- Nosal and Rocheteau (2011), p. 38: `q̂(σ/(r + σ))` is strictly increasing in `σ` (`r > 0`). -/
theorem qhat_strictMonoOn_sigma {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun σ => P.qhat (σ / (r + σ))) (Set.Ioi 0) := by
  intro σ₁ (h₁ : 0 < σ₁) σ₂ (h₂ : 0 < σ₂) hlt
  have hk := sigma_div_strictMonoOn hr (Set.mem_Ioi.mpr h₁) (Set.mem_Ioi.mpr h₂) hlt
  exact (P.qhat_strictMono (sigma_div_pos hr.le h₁) hk
    (P.exists_root_of_le_one (sigma_div_pos hr.le h₂) (sigma_div_lt_one hr h₂).le)).2

/-- Nosal and Rocheteau (2011), p. 38: `q̂(σ/(r + σ))` is strictly decreasing in `r ≥ 0`. -/
theorem qhat_strictAntiOn_r {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (fun r => P.qhat (σ / (r + σ))) (Set.Ici 0) := by
  intro r₁ (h₁ : 0 ≤ r₁) r₂ (h₂ : 0 ≤ r₂) hlt
  have hk := sigma_div_strictAntiOn hσ (Set.mem_Ici.mpr h₁) (Set.mem_Ici.mpr h₂) hlt
  have hk1 : σ / (r₁ + σ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  exact (P.qhat_strictMono (sigma_div_pos h₂ hσ) hk
    (P.exists_root_of_le_one (sigma_div_pos h₁ hσ) hk1)).2

/-- Nosal and Rocheteau (2011), p. 38: the equilibrium quantity `q_e` is nondecreasing in `σ`
(strictly increasing where (2.25) fails, by `qhat_strictMonoOn_sigma`). -/
theorem qe_monotoneOn_sigma {r : ℝ} (hr : 0 < r) :
    MonotoneOn (fun σ => qe P r σ) (Set.Ioi 0) := by
  intro σ₁ h₁ σ₂ h₂ hle
  exact min_le_min_left _ ((qhat_strictMonoOn_sigma P hr).monotoneOn h₁ h₂ hle)

/-- Nosal and Rocheteau (2011), p. 38: the equilibrium quantity `q_e` is nonincreasing in `r`
(strictly decreasing where (2.25) fails, by `qhat_strictAntiOn_r`). -/
theorem qe_antitoneOn_r {σ : ℝ} (hσ : 0 < σ) :
    AntitoneOn (fun r => qe P r σ) (Set.Ici 0) := by
  intro r₁ h₁ r₂ h₂ hle
  exact min_le_min_left _ ((qhat_strictAntiOn_r P hσ).antitoneOn h₁ h₂ hle)

/-- Nosal and Rocheteau (2011), p. 38: if agents expect no future credit (`V^b = V^s = 0`),
the only allocation satisfying (2.19) and (2.21) is autarky `(0, 0)`. -/
theorem autarky_only_allocation {β q y : ℝ} (hq : 0 ≤ q) :
    (sellerPartPR P β 0 q y ∧ buyerIC β 0 y) ↔ (q, y) = (0, 0) := by
  unfold sellerPartPR buyerIC
  simp only [mul_zero, add_zero, Prod.mk.injEq]
  constructor
  · rintro ⟨hs, hb⟩
    have hc : P.c q ≤ 0 := by linarith
    have hq0 : q = 0 := by
      by_contra hne
      exact absurd hc (not_le.mpr (P.c_pos (lt_of_le_of_ne hq (Ne.symm hne))))
    subst hq0
    rw [P.c_zero] at hs
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    simp [P.c_zero]

/-- Nosal and Rocheteau (2011), p. 35 with `u = 2√q`, `c = q` (instance): `u(q*) = 2`. -/
theorem sqrtLinear_u_qstar : sqrtLinear.u sqrtLinear.qstar = 2 := by
  rw [sqrtLinear_qstar]
  change 2 * Real.sqrt 1 = 2
  rw [Real.sqrt_one, mul_one]

/-- Nosal and Rocheteau (2011), p. 35 with `u = 2√q`, `c = q` (instance): `c(q*) = 1`. -/
theorem sqrtLinear_c_qstar : sqrtLinear.c sqrtLinear.qstar = 1 := by
  rw [sqrtLinear_qstar]
  rfl

/-- Nosal and Rocheteau (2011), p. 35 with `u = 2√q`, `c = q` (instance): `β̄(σ) = 1/(1 + σ)`. -/
theorem sqrtLinear_betaBar (σ : ℝ) : betaBar sqrtLinear σ = 1 / (1 + σ) := by
  unfold betaBar
  rw [sqrtLinear_u_qstar, sqrtLinear_c_qstar]
  ring

/-- Nosal and Rocheteau (2011), p. 38 with `u = 2√q`, `c = q` (instance): `q̂(k) = 4k²`. -/
theorem sqrtLinear_qhat {k : ℝ} (hk : 0 < k) : sqrtLinear.qhat k = 4 * k ^ 2 := by
  refine (sqrtLinear.eq_qhat (by positivity) ?_).symm
  change 4 * k ^ 2 = k * (2 * Real.sqrt (4 * k ^ 2))
  rw [show 4 * k ^ 2 = (2 * k) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  ring

/-- Nosal and Rocheteau (2011), p. 15: `r = 2` for `β = 1/3`. -/
theorem rate_one_third : rate (1 / 3) = 2 := by
  unfold rate
  norm_num

/-- Nosal and Rocheteau (2011), p. 15: `r = 1/9` for `β = 9/10`. -/
theorem rate_nine_tenths : rate (9 / 10) = 1 / 9 := by
  unfold rate
  norm_num

/-- Nosal and Rocheteau (2011), pp. 36–38 with `u = 2√q`, `c = q`, `σ = 1` (instance): for
`β = 1/3 < β̄(1) = 1/2`, (2.25) fails and the credit equilibrium trades `q_e = 4/9 < q* = 1`. -/
theorem sqrtLinear_inefficient :
    1 / (rate (1 / 3) + 1) * sqrtLinear.u sqrtLinear.qstar < sqrtLinear.c sqrtLinear.qstar ∧
      qe sqrtLinear (rate (1 / 3)) 1 = 4 / 9 := by
  have hr := rate_pos (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
  have hineff : 1 / (rate (1 / 3) + 1) * sqrtLinear.u sqrtLinear.qstar <
      sqrtLinear.c sqrtLinear.qstar := by
    rw [sqrtLinear_u_qstar, sqrtLinear_c_qstar, rate_one_third]
    norm_num
  refine ⟨hineff, ?_⟩
  rw [qe_eq_qhat sqrtLinear hr one_pos hineff, rate_one_third,
    sqrtLinear_qhat (by norm_num)]
  norm_num

/-- Nosal and Rocheteau (2011), p. 36 with `u = 2√q`, `c = q`, `σ = 1` (instance): for
`β = 9/10 ≥ β̄(1) = 1/2`, (2.25) holds and the credit equilibrium is efficient. -/
theorem sqrtLinear_efficient :
    sqrtLinear.c sqrtLinear.qstar ≤ 1 / (rate (9 / 10) + 1) * sqrtLinear.u sqrtLinear.qstar ∧
      qe sqrtLinear (rate (9 / 10)) 1 = sqrtLinear.qstar := by
  have hr := rate_pos (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num)
  have heff : sqrtLinear.c sqrtLinear.qstar ≤
      1 / (rate (9 / 10) + 1) * sqrtLinear.u sqrtLinear.qstar := by
    rw [sqrtLinear_u_qstar, sqrtLinear_c_qstar, rate_nine_tenths]
    norm_num
  exact ⟨heff, (qe_eq_qstar_iff sqrtLinear hr one_pos).mpr heff⟩

end NosalRocheteau.PureCredit.PublicRecord

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Credit default

Nosal and Rocheteau (2011), Chapter 2, Section 2.2, pp. 26–31. Buyers repay with probability
`δ`. With homogeneous `δ` the values (2.9)–(2.10) replace `y` by `δy`, and the incentive-feasible
set is `A^C` rescaled (`default_rescale_bijOn`): default risk is irrelevant unless general-good
production is bounded, in which case the set shrinks as `δ` falls
(`rescale_ADeltaBdd_mono`, `bounded_default_reduces`). With two privately known types
`δ_L < δ_H` (values (2.11)–(2.12), constraints (2.13)–(2.16)):

* pooling menus: (2.13)–(2.16) ⇔ `c(q)/δ̄ ≤ y ≤ u(q)/δ_H` (`pooling_iff`); `q*` can be pooled
  iff `c(q*) ≤ (1 − π_L(δ_H − δ_L)/δ_H) u(q*)` (`pooling_efficient_iff`), a factor equal to
  `π_H + π_L/(δ_H/δ_L)`, strictly decreasing in `δ_H/δ_L` (`poolingFactor_strictAntiOn`), so
  the (rescaled) pooling set shrinks as `δ_H/δ_L` rises (`rescale_AP_eq`, `APscaled_mono`);
* separating menus: (2.15)–(2.16) ⇔ (2.17), (2.13)–(2.14) ⇔ (2.18); `y_L ≥ y_H` and
  `q_L ≥ q_H` (`separating_order`), strictly when the menu separates and `δ_L > 0`
  (`separating_strict`); separating menus are never efficient (`separating_not_efficient`);
  with a bound on `y_L` trade shuts down as `δ_L → 0` (`separating_shutdown`, a genuine
  `Tendsto`), and not without one (`no_shutdown_without_bound`).

Printed-error note (p. 31): the claim that `q_L > q_H` strictly for every separating menu needs
`δ_L > 0`; with `δ_L = 0` the separating menu `{(0, 1), (0, 0)}` is incentive-feasible and has
`q_L = q_H` (`separating_not_strict_deltaL_zero`).
-/

namespace NosalRocheteau.PureCredit.Default

open Filter Topology NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Allocations
  NosalRocheteau.Environment.Env NosalRocheteau.Environment.Examples
  NosalRocheteau.PureCredit.Commitment

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), p. 27, eq. (2.9): `V^b = σ[u(q) − δy] + βV^b` iff
`V^b = σ(u(q) − δy)/(1 − β)`. -/
theorem eq_2_9_iff {β σ δ q y V : ℝ} (h1 : β < 1) :
    V = σ * (P.u q - δ * y) + β * V ↔ V = σ * (P.u q - δ * y) / (1 - β) :=
  stationary_value_iff h1

/-- Nosal and Rocheteau (2011), p. 27, eq. (2.10): `V^s = σ[−c(q) + δy] + βV^s` iff
`V^s = σ(−c(q) + δy)/(1 − β)`. -/
theorem eq_2_10_iff {β σ δ q y V : ℝ} (h1 : β < 1) :
    V = σ * (-P.c q + δ * y) + β * V ↔ V = σ * (-P.c q + δ * y) / (1 - β) :=
  stationary_value_iff h1

/-- Nosal and Rocheteau (2011), p. 28: the incentive-feasible set with repayment probability
`δ`, `{(q, y) : q ≥ 0, c(q) ≤ δy ≤ u(q)}` (the participation constraints with `y` replaced by
`δy`). -/
def ADelta (δ : ℝ) : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ P.c x.1 ≤ δ * x.2 ∧ δ * x.2 ≤ P.u x.1}

/-- Nosal and Rocheteau (2011), p. 28: `(q, y)` is incentive-feasible with default risk iff
`(q, δy) ∈ A^C`. -/
theorem mem_ADelta_iff {δ : ℝ} {x : ℝ × ℝ} : x ∈ ADelta P δ ↔ (x.1, δ * x.2) ∈ AC P := by
  rw [mem_AC_iff]
  rfl

/-- Nosal and Rocheteau (2011), p. 28: for `δ > 0`, `(q, y) ↦ (q, δy)` is a bijection from the
incentive-feasible set with default risk onto `A^C`: the promised payment is simply scaled up
to compensate for default, and default risk has no real effect. -/
theorem default_rescale_bijOn {δ : ℝ} (hδ : 0 < δ) :
    Set.BijOn (fun x : ℝ × ℝ => (x.1, δ * x.2)) (ADelta P δ) (AC P) := by
  refine ⟨fun x hx => (mem_ADelta_iff P).mp hx, ?_, ?_⟩
  · intro x _ x' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (mul_left_cancel₀ hδ.ne' h.2)
  · intro z hz
    refine ⟨(z.1, z.2 / δ), (mem_ADelta_iff P).mpr ?_, ?_⟩
    · simp only
      rw [mul_div_cancel₀ _ hδ.ne']
      exact hz
    · simp only
      rw [mul_div_cancel₀ _ hδ.ne']

/-- Nosal and Rocheteau (2011), p. 28: for `δ > 0` the traded quantities are the same as under
commitment; in particular `q*` is incentive-feasible for every `δ > 0`. -/
theorem fst_image_ADelta {δ : ℝ} (hδ : 0 < δ) : Prod.fst '' ADelta P δ = Prod.fst '' AC P := by
  rw [← (default_rescale_bijOn P hδ).image_eq, Set.image_image]

/-- Nosal and Rocheteau (2011), p. 28: with an upper bound `ȳ` on general-good production, the
incentive-feasible set with repayment probability `δ`. -/
def ADeltaBdd (δ ybar : ℝ) : Set (ℝ × ℝ) := {x | x ∈ ADelta P δ ∧ x.2 ≤ ybar}

/-- Nosal and Rocheteau (2011), p. 28: with the bound `ȳ`, the rescaled set is
`{(q, z) ∈ A^C : z ≤ δȳ}` (`δ > 0`). -/
theorem rescale_ADeltaBdd {δ ybar : ℝ} (hδ : 0 < δ) :
    (fun x : ℝ × ℝ => (x.1, δ * x.2)) '' ADeltaBdd P δ ybar = {z | z ∈ AC P ∧ z.2 ≤ δ * ybar} := by
  ext ⟨q, z⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨q', y⟩, ⟨hx, hy⟩, rfl, rfl⟩
    exact ⟨(mem_ADelta_iff P).mp hx, mul_le_mul_of_nonneg_left hy hδ.le⟩
  · rintro ⟨hz, hzb⟩
    refine ⟨(q, z / δ), ⟨(mem_ADelta_iff P).mpr ?_, ?_⟩, rfl, ?_⟩
    · simp only
      rw [mul_div_cancel₀ _ hδ.ne']
      exact hz
    · simp only
      rw [div_le_iff₀ hδ, mul_comm]
      exact hzb
    · simp only
      rw [mul_div_cancel₀ _ hδ.ne']

/-- Nosal and Rocheteau (2011), p. 28: with a bound `ȳ ≥ 0`, the (rescaled) incentive-feasible
set shrinks as the repayment probability `δ` falls. -/
theorem rescale_ADeltaBdd_mono {δ₁ δ₂ ybar : ℝ} (h₁ : 0 < δ₁) (h : δ₁ ≤ δ₂) (hy : 0 ≤ ybar) :
    (fun x : ℝ × ℝ => (x.1, δ₁ * x.2)) '' ADeltaBdd P δ₁ ybar ⊆
      (fun x : ℝ × ℝ => (x.1, δ₂ * x.2)) '' ADeltaBdd P δ₂ ybar := by
  rw [rescale_ADeltaBdd P h₁, rescale_ADeltaBdd P (h₁.trans_le h)]
  rintro z ⟨hz, hzb⟩
  exact ⟨hz, hzb.trans (mul_le_mul_of_nonneg_right h hy)⟩

/-- Nosal and Rocheteau (2011), p. 28: with the bound `ȳ`, `q*` is incentive-feasible iff
`c(q*) ≤ δȳ` (`δ > 0`). -/
theorem qstar_mem_ADeltaBdd_iff {δ ybar : ℝ} (hδ : 0 < δ) :
    (∃ y, (P.qstar, y) ∈ ADeltaBdd P δ ybar) ↔ P.c P.qstar ≤ δ * ybar := by
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  constructor
  · rintro ⟨y, ⟨_, hc, _⟩, hy⟩
    exact hc.trans (mul_le_mul_of_nonneg_left hy hδ.le)
  · intro h
    refine ⟨P.c P.qstar / δ, ⟨P.qstar_pos.le, ?_, ?_⟩, ?_⟩
    · simp only
      rw [mul_div_cancel₀ _ hδ.ne']
    · simp only
      rw [mul_div_cancel₀ _ hδ.ne']
      linarith
    · simp only
      rw [div_le_iff₀ hδ, mul_comm]
      exact h

/-- Nosal and Rocheteau (2011), p. 28: with a bound `ȳ ≥ c(q*)`, `q*` is incentive-feasible
without default (`δ = 1`) but not once the default probability is high enough that
`δȳ < c(q*)`. -/
theorem bounded_default_reduces {δ ybar : ℝ} (hδ : 0 < δ) (hy : P.c P.qstar ≤ ybar)
    (hlow : δ * ybar < P.c P.qstar) :
    (∃ y, (P.qstar, y) ∈ ADeltaBdd P 1 ybar) ∧ ¬ ∃ y, (P.qstar, y) ∈ ADeltaBdd P δ ybar := by
  rw [qstar_mem_ADeltaBdd_iff P hδ, qstar_mem_ADeltaBdd_iff P one_pos, one_mul]
  exact ⟨hy, not_le.mpr hlow⟩

/-- Nosal and Rocheteau (2011), p. 28: with the bound `ȳ ≥ 0` and `δ ≥ 0`, every incentive-
feasible quantity satisfies `q ≤ c⁻¹(δȳ)`. -/
theorem fst_le_cinv_of_mem_ADeltaBdd {δ ybar : ℝ} (hδ : 0 ≤ δ) (hy : 0 ≤ ybar) {x : ℝ × ℝ}
    (hx : x ∈ ADeltaBdd P δ ybar) : x.1 ≤ P.cinv (δ * ybar) := by
  obtain ⟨⟨hq, hc, _⟩, hyb⟩ := hx
  have hcb : P.c x.1 ≤ δ * ybar := hc.trans (mul_le_mul_of_nonneg_left hyb hδ)
  by_contra hlt
  push Not at hlt
  have := (P.cinv_lt_iff (mul_nonneg hδ hy) hq).mp hlt
  linarith

/-- Nosal and Rocheteau (2011), pp. 28 and 31: `c⁻¹(δȳ) → 0` as `δ → 0⁺` (`ȳ ≥ 0`). -/
theorem tendsto_cinv_mul {ybar : ℝ} (hy : 0 ≤ ybar) :
    Tendsto (fun d => P.cinv (d * ybar)) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousWithinAt P.cinv (Set.Ici 0) 0 :=
    P.cinv_continuousOn 0 (Set.mem_Ici.mpr le_rfl)
  have ht : Tendsto (fun d : ℝ => d * ybar) (𝓝[>] 0) (𝓝[Set.Ici 0] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun d : ℝ => d * ybar) (𝓝 0) (𝓝 (0 * ybar)) :=
        tendsto_id.mul_const ybar
      rw [zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
      exact Set.mem_Ici.mpr (mul_nonneg hd.le hy)
  have h := hc.tendsto.comp ht
  rw [P.cinv_zero] at h
  exact h

/-- Nosal and Rocheteau (2011), p. 28: the average repayment probability
`δ̄ = π_H δ_H + π_L δ_L`, `π_L = 1 − π_H`. -/
def dbar (piH δL δH : ℝ) : ℝ := piH * δH + (1 - piH) * δL

/-- Nosal and Rocheteau (2011), p. 28: `0 < δ̄ ≤ δ_H` for `0 ≤ δ_L ≤ δ_H`, `δ_H > 0`,
`π_H ∈ (0, 1]`. -/
theorem dbar_pos_le {piH δL δH : ℝ} (hp0 : 0 < piH) (hp1 : piH ≤ 1) (hL : 0 ≤ δL)
    (hLH : δL ≤ δH) (hH : 0 < δH) : 0 < dbar piH δL δH ∧ dbar piH δL δH ≤ δH := by
  unfold dbar
  constructor <;> nlinarith

/-- Nosal and Rocheteau (2011), p. 28, eq. (2.11): the value of a type-`χ` buyer,
`V^b_χ = σ[u(q_χ) − δ_χ y_χ] + βV^b_χ` iff `V^b_χ = σ(u(q_χ) − δ_χ y_χ)/(1 − β)`. -/
theorem eq_2_11_iff {β σ δχ q y V : ℝ} (h1 : β < 1) :
    V = σ * (P.u q - δχ * y) + β * V ↔ V = σ * (P.u q - δχ * y) / (1 - β) :=
  stationary_value_iff h1

/-- Nosal and Rocheteau (2011), p. 28, eq. (2.12): the seller's value with the expectation over
the buyer's type, `V^s = σ E[−c(q_χ) + δ_χ y_χ] + βV^s`, iff
`V^s = σ E[−c(q_χ) + δ_χ y_χ]/(1 − β)`. -/
theorem eq_2_12_iff {β σ piH δL δH qL yL qH yH V : ℝ} (h1 : β < 1) :
    V = σ * (piH * (-P.c qH + δH * yH) + (1 - piH) * (-P.c qL + δL * yL)) + β * V ↔
      V = σ * (piH * (-P.c qH + δH * yH) + (1 - piH) * (-P.c qL + δL * yL)) / (1 - β) :=
  stationary_value_iff h1

/-- Nosal and Rocheteau (2011), p. 29, eq. (2.13): the buyer's participation constraint
`u(q) − δ_χ y ≥ 0`. -/
def eq_2_13 (δχ q y : ℝ) : Prop := 0 ≤ P.u q - δχ * y

/-- Nosal and Rocheteau (2011), p. 29, eq. (2.14): the seller's participation constraint
`−c(q) + y E[δ | (q, y)] ≥ 0`, with `Eδ` the seller's expectation of `δ` given the choice. -/
def eq_2_14 (Eδ q y : ℝ) : Prop := 0 ≤ -P.c q + y * Eδ

/-- Nosal and Rocheteau (2011), p. 29, eqs. (2.15)–(2.16): the type-`χ` buyer weakly prefers
`(q, y)` to `(q', y')`: `u(q) − δ_χ y ≥ u(q') − δ_χ y'`. -/
def prefers (δχ q y q' y' : ℝ) : Prop := P.u q' - δχ * y' ≤ P.u q - δχ * y

/-- Nosal and Rocheteau (2011), p. 29: for pooling menus the incentive constraints (2.15)–(2.16)
hold automatically. -/
theorem pooling_IC_auto (δχ q y : ℝ) : prefers P δχ q y q y :=
  le_refl _

/-- Nosal and Rocheteau (2011), p. 29: for `y ≥ 0` and `δ_L ≤ δ_H`, (2.13) for the `H` type
implies (2.13) for the `L` type. -/
theorem eq_2_13_H_imp_L {δL δH q y : ℝ} (hLH : δL ≤ δH) (hy : 0 ≤ y)
    (h : eq_2_13 P δH q y) : eq_2_13 P δL q y := by
  unfold eq_2_13 at *
  nlinarith

/-- Nosal and Rocheteau (2011), p. 29: the set of incentive-feasible pooling allocations
`A^P = {(q, y) ∈ ℝ²₊ : c(q)/δ̄ ≤ y ≤ u(q)/δ_H}`. -/
def AP (db δH : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ P.c x.1 / db ≤ x.2 ∧ x.2 ≤ P.u x.1 / δH}

/-- Nosal and Rocheteau (2011), p. 29: a pooling allocation `(q, y)` with `q ≥ 0` satisfies
(2.13) for both types and (2.14) with `E[δ | (q, y)] = δ̄` iff it lies in `A^P`
(`0 ≤ δ_L ≤ δ_H`, `δ̄ > 0`, `δ_H > 0`). -/
theorem pooling_iff {δL δH db q y : ℝ} (hLH : δL ≤ δH) (hb : 0 < db) (hH : 0 < δH) :
    (0 ≤ q ∧ eq_2_13 P δL q y ∧ eq_2_13 P δH q y ∧ eq_2_14 P db q y) ↔ (q, y) ∈ AP P db δH := by
  unfold eq_2_14
  constructor
  · rintro ⟨hq, _, hH', hs⟩
    unfold eq_2_13 at hH'
    have hy : P.c q / db ≤ y := by rw [div_le_iff₀ hb]; linarith
    refine ⟨hq, (div_nonneg (P.c_nonneg hq) hb.le).trans hy, hy, ?_⟩
    rw [le_div_iff₀ hH]
    linarith
  · rintro ⟨hq, hy0, hc, hu⟩
    rw [div_le_iff₀ hb] at hc
    rw [le_div_iff₀ hH] at hu
    have hHc : eq_2_13 P δH q y := by unfold eq_2_13; linarith
    exact ⟨hq, eq_2_13_H_imp_L P hLH hy0 hHc, hHc, by linarith⟩

/-- Nosal and Rocheteau (2011), p. 30: the pooling factor `1 − π_L(δ_H − δ_L)/δ_H` equals
`δ̄/δ_H = π_H + π_L δ_L/δ_H`. -/
theorem poolingFactor_eq {piH δL δH : ℝ} (hH : 0 < δH) :
    1 - (1 - piH) * (δH - δL) / δH = dbar piH δL δH / δH ∧
      1 - (1 - piH) * (δH - δL) / δH = piH + (1 - piH) * (δL / δH) := by
  unfold dbar
  constructor <;> field_simp <;> ring

/-- Nosal and Rocheteau (2011), p. 30: `q*` can be traded in a pooling menu iff
`c(q*) ≤ (1 − π_L(δ_H − δ_L)/δ_H) u(q*)`. -/
theorem pooling_efficient_iff {piH δL δH : ℝ} (hp0 : 0 < piH) (hp1 : piH ≤ 1) (hL : 0 ≤ δL)
    (hLH : δL ≤ δH) (hH : 0 < δH) :
    (∃ y, (P.qstar, y) ∈ AP P (dbar piH δL δH) δH) ↔
      P.c P.qstar ≤ (1 - (1 - piH) * (δH - δL) / δH) * P.u P.qstar := by
  obtain ⟨hb, _⟩ := dbar_pos_le hp0 hp1 hL hLH hH
  rw [(poolingFactor_eq hH).1, div_mul_eq_mul_div, le_div_iff₀ hH]
  have hc := P.c_nonneg P.qstar_pos.le
  constructor
  · rintro ⟨y, _, _, h1, h2⟩
    have := h1.trans h2
    rw [div_le_div_iff₀ hb hH] at this
    linarith
  · intro h
    refine ⟨P.c P.qstar / dbar piH δL δH, P.qstar_pos.le, div_nonneg hc hb.le, le_rfl, ?_⟩
    rw [div_le_div_iff₀ hb hH]
    linarith

/-- Nosal and Rocheteau (2011), p. 30: if `δ_H = δ_L` the pooling-efficiency condition always
holds. -/
theorem pooling_efficient_of_eq {piH δ : ℝ} :
    P.c P.qstar ≤ (1 - (1 - piH) * (δ - δ) / δ) * P.u P.qstar := by
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  rw [sub_self, mul_zero, zero_div, sub_zero, one_mul]
  linarith

/-- Nosal and Rocheteau (2011), p. 30: as a function of the ratio `ρ = δ_H/δ_L`, the pooling
factor is `π_H + π_L/ρ`. -/
theorem poolingFactor_ratio {piH δL δH : ℝ} (hH : 0 < δH) :
    1 - (1 - piH) * (δH - δL) / δH = piH + (1 - piH) / (δH / δL) := by
  rw [(poolingFactor_eq hH).2]
  field_simp

/-- Nosal and Rocheteau (2011), p. 30: the pooling factor `π_H + π_L/ρ` is strictly decreasing
in the ratio `ρ = δ_H/δ_L > 0` when `π_L > 0`, so the efficiency condition becomes harder to
satisfy as `δ_H/δ_L` increases. -/
theorem poolingFactor_strictAntiOn {piH : ℝ} (hp1 : piH < 1) :
    StrictAntiOn (fun ρ => piH + (1 - piH) / ρ) (Set.Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  simp only
  have : (1 - piH) / b < (1 - piH) / a := div_lt_div_of_pos_left (by linarith) ha hab
  linarith

/-- Nosal and Rocheteau (2011), p. 29, Figure 2.4: the pooling set in the coordinates
`(q, δ_H y)`, `{c(q) ≤ f·z, z ≤ u(q)}` with `f = δ̄/δ_H`. -/
def APscaled (f : ℝ) : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ P.c x.1 ≤ f * x.2 ∧ x.2 ≤ P.u x.1}

/-- Nosal and Rocheteau (2011), p. 29, Figure 2.4: in the coordinates `(q, δ_H y)` the pooling
set is `APscaled (δ̄/δ_H)`; it depends on the types only through the pooling factor. -/
theorem rescale_AP_eq {db δH : ℝ} (hb : 0 < db) (hH : 0 < δH) :
    (fun x : ℝ × ℝ => (x.1, δH * x.2)) '' AP P db δH = APscaled P (db / δH) := by
  ext ⟨q, z⟩
  simp only [Set.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨q', y⟩, ⟨hq, _, hc, hu⟩, rfl, rfl⟩
    rw [div_le_iff₀ hb] at hc
    rw [le_div_iff₀ hH] at hu
    refine ⟨hq, ?_, ?_⟩
    · have e : db / δH * (δH * y) = db * y := by field_simp
      simp only
      rw [e]
      linarith
    · simp only
      linarith
  · rintro ⟨hq, hc, hu⟩
    simp only at hq hc hu
    have hz : 0 ≤ z := by
      have := P.c_nonneg hq
      by_contra hneg
      push Not at hneg
      have : db / δH * z < 0 := mul_neg_of_pos_of_neg (div_pos hb hH) hneg
      linarith
    refine ⟨(q, z / δH), ⟨hq, div_nonneg hz hH.le, ?_, ?_⟩, rfl, ?_⟩
    · simp only
      rw [div_le_div_iff₀ hb hH]
      rw [div_mul_eq_mul_div, le_div_iff₀ hH] at hc
      linarith
    · simp only
      rw [le_div_iff₀ hH, div_mul_cancel₀ _ hH.ne']
      linarith
    · simp only
      rw [mul_div_cancel₀ _ hH.ne']

/-- Nosal and Rocheteau (2011), p. 29: the rescaled pooling set grows with the pooling factor,
hence (`poolingFactor_strictAntiOn`) shrinks as `δ_H/δ_L` increases. -/
theorem APscaled_mono {f₁ f₂ : ℝ} (h₁ : 0 < f₁) (h : f₁ ≤ f₂) :
    APscaled P f₁ ⊆ APscaled P f₂ := by
  rintro ⟨q, z⟩ ⟨hq, hc, hu⟩
  simp only at hq hc hu
  have hz : 0 ≤ z := by
    have := P.c_nonneg hq
    by_contra hneg
    push Not at hneg
    have : f₁ * z < 0 := mul_neg_of_pos_of_neg h₁ hneg
    linarith
  exact ⟨hq, hc.trans (mul_le_mul_of_nonneg_right h hz), hu⟩

/-- Nosal and Rocheteau (2011), pp. 29–31, eqs. (2.13)–(2.16): an incentive-feasible separating
menu `{(q_L, y_L), (q_H, y_H)}`: the seller's expectation after the choice of `(q_χ, y_χ)` is
`δ_χ`. -/
def SepIF (δL δH qL yL qH yH : ℝ) : Prop :=
  0 ≤ qL ∧ 0 ≤ qH ∧ eq_2_13 P δL qL yL ∧ eq_2_13 P δH qH yH ∧ eq_2_14 P δL qL yL ∧
    eq_2_14 P δH qH yH ∧ prefers P δL qL yL qH yH ∧ prefers P δH qH yH qL yL

/-- Nosal and Rocheteau (2011), p. 30, eq. (2.17): the incentive constraints (2.15)–(2.16) iff
`δ_L(y_L − y_H) ≤ u(q_L) − u(q_H) ≤ δ_H(y_L − y_H)`. -/
theorem eq_2_17 (δL δH qL yL qH yH : ℝ) :
    (prefers P δL qL yL qH yH ∧ prefers P δH qH yH qL yL) ↔
      (δL * (yL - yH) ≤ P.u qL - P.u qH ∧ P.u qL - P.u qH ≤ δH * (yL - yH)) := by
  unfold prefers
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Nosal and Rocheteau (2011), p. 30, eq. (2.18): the participation constraints (2.13)–(2.14)
of type `χ` (with `E[δ | (q_χ, y_χ)] = δ_χ`) iff `c(q_χ) ≤ δ_χ y_χ ≤ u(q_χ)`. -/
theorem eq_2_18 (δχ q y : ℝ) :
    (eq_2_13 P δχ q y ∧ eq_2_14 P δχ q y) ↔ (P.c q ≤ δχ * y ∧ δχ * y ≤ P.u q) := by
  unfold eq_2_13 eq_2_14
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Nosal and Rocheteau (2011), p. 30, eqs. (2.17)–(2.18): a separating menu is
incentive-feasible iff (2.17) and (2.18) for both types hold. -/
theorem sepIF_iff (δL δH qL yL qH yH : ℝ) :
    SepIF P δL δH qL yL qH yH ↔ 0 ≤ qL ∧ 0 ≤ qH ∧
      (δL * (yL - yH) ≤ P.u qL - P.u qH ∧ P.u qL - P.u qH ≤ δH * (yL - yH)) ∧
      (P.c qL ≤ δL * yL ∧ δL * yL ≤ P.u qL) ∧ (P.c qH ≤ δH * yH ∧ δH * yH ≤ P.u qH) := by
  rw [← eq_2_17, ← eq_2_18, ← eq_2_18]
  unfold SepIF
  tauto

/-- Nosal and Rocheteau (2011), p. 31: with `0 ≤ δ_L < δ_H`, (2.17) forces `y_L ≥ y_H` and
`q_L ≥ q_H`. -/
theorem separating_order {δL δH qL yL qH yH : ℝ} (hL : 0 ≤ δL) (hLH : δL < δH)
    (hqL : 0 ≤ qL) (hqH : 0 ≤ qH)
    (h : δL * (yL - yH) ≤ P.u qL - P.u qH ∧ P.u qL - P.u qH ≤ δH * (yL - yH)) :
    yH ≤ yL ∧ qH ≤ qL := by
  obtain ⟨h1, h2⟩ := h
  have hy : yH ≤ yL := by
    by_contra hlt
    push Not at hlt
    nlinarith
  refine ⟨hy, ?_⟩
  by_contra hlt
  push Not at hlt
  have := P.u_strictMonoOn (Set.mem_Ici.mpr hqL) (Set.mem_Ici.mpr hqH) hlt
  nlinarith [mul_nonneg hL (sub_nonneg.mpr hy)]

/-- Nosal and Rocheteau (2011), p. 31: in a separating menu (`(q_L, y_L) ≠ (q_H, y_H)`) with
`0 < δ_L < δ_H`, (2.17) gives `y_L > y_H` and `q_L > q_H`: the low-repayment type consumes and
promises more. -/
theorem separating_strict {δL δH qL yL qH yH : ℝ} (hL : 0 < δL) (hLH : δL < δH)
    (hqL : 0 ≤ qL) (hqH : 0 ≤ qH)
    (h : δL * (yL - yH) ≤ P.u qL - P.u qH ∧ P.u qL - P.u qH ≤ δH * (yL - yH))
    (hsep : (qL, yL) ≠ (qH, yH)) : yH < yL ∧ qH < qL := by
  obtain ⟨hy, hq⟩ := separating_order P hL.le hLH hqL hqH h
  have hylt : yH < yL := by
    rcases hy.lt_or_eq with hy | hy
    · exact hy
    · exfalso
      have hu : P.u qL ≤ P.u qH := by rw [hy, sub_self, mul_zero] at h; linarith [h.2]
      have hqq : qL = qH := by
        rcases hq.lt_or_eq with hq | hq
        · exact absurd hu (not_le.mpr
            (P.u_strictMonoOn (Set.mem_Ici.mpr hqH) (Set.mem_Ici.mpr hqL) hq))
        · exact hq.symm
      exact hsep (by rw [hqq, hy])
  refine ⟨hylt, ?_⟩
  rcases hq.lt_or_eq with hq | hq
  · exact hq
  · exfalso
    rw [hq, sub_self] at h
    have : 0 < δL * (yL - yH) := mul_pos hL (by linarith)
    linarith [h.1]

/-- Nosal and Rocheteau (2011), p. 31 (printed-error counterexample): with `δ_L = 0` the strict
inequality `q_L > q_H` fails: the separating menu `{(0, 1), (0, 0)}` is incentive-feasible
(`δ_H = 1`) and has `q_L = q_H = 0`. -/
theorem separating_not_strict_deltaL_zero :
    SepIF P 0 1 0 1 0 0 ∧ ((0 : ℝ), (1 : ℝ)) ≠ (0, 0) ∧ ¬ ((0 : ℝ) < 0) := by
  refine ⟨?_, by simp, lt_irrefl 0⟩
  rw [sepIF_iff]
  simp [P.c_zero, P.u_zero]

/-- Nosal and Rocheteau (2011), p. 31: an incentive-feasible separating menu (`0 ≤ δ_L < δ_H`)
never trades `q*` with both types: separating menus are never efficient. -/
theorem separating_not_efficient {δL δH qL yL qH yH : ℝ} (hL : 0 ≤ δL) (hLH : δL < δH)
    (hIF : SepIF P δL δH qL yL qH yH) (hsep : (qL, yL) ≠ (qH, yH)) :
    ¬ (qL = P.qstar ∧ qH = P.qstar) := by
  rintro ⟨hqL, hqH⟩
  obtain ⟨h0L, h0H, h17, ⟨hcL, _⟩, _⟩ := (sepIF_iff P _ _ _ _ _ _).mp hIF
  rcases hL.lt_or_eq with hL | hL
  · have := (separating_strict P hL hLH h0L h0H h17 hsep).2
    rw [hqL, hqH] at this
    exact lt_irrefl _ this
  · subst hL
    rw [zero_mul, hqL] at hcL
    exact absurd hcL (not_le.mpr (P.c_pos P.qstar_pos))

/-- Nosal and Rocheteau (2011), p. 31: with a bound `ȳ ≥ 0` on the general good produced by
`L` buyers, any family of incentive-feasible separating menus indexed by `δ_L ∈ (0, δ_H)` has
`q_L → 0` and `q_H → 0` as `δ_L → 0⁺`: trade shuts down. -/
theorem separating_shutdown {δH ybar : ℝ} (hH : 0 < δH) (hy : 0 ≤ ybar)
    (qL yL qH yH : ℝ → ℝ)
    (hIF : ∀ d ∈ Set.Ioo 0 δH, SepIF P d δH (qL d) (yL d) (qH d) (yH d))
    (hbd : ∀ d ∈ Set.Ioo 0 δH, yL d ≤ ybar) :
    Tendsto qL (𝓝[>] 0) (𝓝 0) ∧ Tendsto qH (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Set.Ioo 0 δH := Ioo_mem_nhdsGT hH
  have hbounds : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      0 ≤ qH d ∧ qH d ≤ qL d ∧ qL d ≤ P.cinv (d * ybar) := by
    filter_upwards [hev] with d hd
    obtain ⟨h0L, h0H, h17, ⟨hcL, _⟩, _⟩ := (sepIF_iff P _ _ _ _ _ _).mp (hIF d hd)
    have hord := (separating_order P hd.1.le hd.2 h0L h0H h17).2
    refine ⟨h0H, hord, ?_⟩
    have hmem : (qL d, yL d) ∈ ADeltaBdd P d ybar :=
      ⟨⟨h0L, hcL, (((sepIF_iff P _ _ _ _ _ _).mp (hIF d hd)).2.2.2.1).2⟩, hbd d hd⟩
    exact fst_le_cinv_of_mem_ADeltaBdd P hd.1.le hy hmem
  have hlim := tendsto_cinv_mul P hy
  have hL : Tendsto qL (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hbounds.mono fun _ h => h.1.trans h.2.1) (hbounds.mono fun _ h => h.2.2)
  exact ⟨hL, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2.1)⟩

/-- Nosal and Rocheteau (2011), p. 31 (the bound is needed): without a bound on `y_L`, the
separating menus `{(q*, c(q*)/δ_L), (0, 0)}` are incentive-feasible for all small `δ_L > 0` and
`q_L = q*` does not tend to `0`. -/
theorem no_shutdown_without_bound {δH : ℝ} (hH : 0 < δH) :
    ∃ d₀ > 0, (∀ d ∈ Set.Ioo 0 d₀, SepIF P d δH P.qstar (P.c P.qstar / d) 0 0) ∧
      ¬ Tendsto (fun _ : ℝ => P.qstar) (𝓝[>] 0) (𝓝 0) := by
  have hS := P.surplus_qstar_pos
  unfold DMPrefs.surplus at hS
  have hc := P.c_pos P.qstar_pos
  have hu := P.u_pos P.qstar_pos
  refine ⟨δH * P.c P.qstar / P.u P.qstar, by positivity, fun d hd => ?_, fun h => ?_⟩
  · obtain ⟨hd0, hd1⟩ := hd
    have hdc : d * (P.c P.qstar / d) = P.c P.qstar := mul_div_cancel₀ _ hd0.ne'
    have hdu : d * P.u P.qstar < δH * P.c P.qstar := by
      rwa [lt_div_iff₀ hu] at hd1
    have hHy : P.u P.qstar ≤ δH * (P.c P.qstar / d) := by
      rw [mul_div_assoc', le_div_iff₀ hd0]
      linarith
    rw [sepIF_iff]
    simp only [P.u_zero, P.c_zero, mul_zero, sub_zero, le_refl, and_true, true_and]
    refine ⟨P.qstar_pos.le, ?_, ⟨by rw [hdc], by rw [hdc]; linarith⟩⟩
    rw [hdc]
    exact ⟨by linarith, hHy⟩
  · exact P.qstar_pos.ne' (tendsto_nhds_unique tendsto_const_nhds h)

/-- Nosal and Rocheteau (2011), p. 31 with `u = 2√q`, `c = q` (instance, non-vacuity): with
`δ_L = 1/2`, `δ_H = 1` the separating menu `{(1, 2), (0, 0)}` is incentive-feasible. -/
theorem sqrtLinear_separating : SepIF sqrtLinear (1 / 2) 1 1 2 0 0 := by
  have hu1 : sqrtLinear.u 1 = 2 := by
    change 2 * Real.sqrt 1 = 2
    rw [Real.sqrt_one, mul_one]
  have hc1 : sqrtLinear.c 1 = 1 := rfl
  rw [sepIF_iff, hu1, hc1, sqrtLinear.u_zero, sqrtLinear.c_zero]
  norm_num

/-- Nosal and Rocheteau (2011), p. 30 with `u = 2√q`, `c = q` (instance): with `π_H = 1/2`,
`δ_L = 1/2`, `δ_H = 1` the pooling factor is `3/4` and `q*` can be pooled; with `π_H = 1/4`,
`δ_L = 0`, `δ_H = 1` the factor is `1/4` and it cannot. -/
theorem sqrtLinear_pooling :
    (∃ y, (sqrtLinear.qstar, y) ∈ AP sqrtLinear (dbar (1 / 2) (1 / 2) 1) 1) ∧
      ¬ ∃ y, (sqrtLinear.qstar, y) ∈ AP sqrtLinear (dbar (1 / 4) 0 1) 1 := by
  have hu : sqrtLinear.u sqrtLinear.qstar = 2 := by
    rw [sqrtLinear_qstar]
    change 2 * Real.sqrt 1 = 2
    rw [Real.sqrt_one, mul_one]
  have hc : sqrtLinear.c sqrtLinear.qstar = 1 := by
    rw [sqrtLinear_qstar]
    rfl
  rw [pooling_efficient_iff sqrtLinear (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    one_pos, pooling_efficient_iff sqrtLinear (by norm_num) (by norm_num) le_rfl
    (by norm_num) one_pos, hu, hc]
  norm_num

end NosalRocheteau.PureCredit.Default

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Long-term partnerships: matching dynamics and value functions

Nosal and Rocheteau (2011), Chapter 2, Section 2.4 "Credit with Reputation", pp. 38–41, and the
Chapter 2 appendix, p. 46.

Partnerships are destroyed at the end of a period with probability `λ` (written `l`), and
unmatched agents find a partner with probability `σ`. The measure of partnerships follows
(2.29), `e_{t+1} = (1 − λ)e_t + σ[1 − (1 − λ)e_t]`; its unique steady state is
`ē = σ/(σ + λ(1 − σ))` (2.30), every path converges to it (a genuine `Filter.Tendsto`), and
`ē` is strictly increasing in `σ` and strictly decreasing in `λ` (p. 40).

The value functions (2.31)–(2.32) of a buyer and (2.35)–(2.36) of a seller form the 2×2 linear
system of the appendix; its determinant is `Δ = (1 − β)[1 − (1 − σ)(1 − λ)β] ∈ (0, 1)`, the
inverse matrix is `Δ⁻¹` times the adjugate, and the system holds iff the closed forms
(2.33)–(2.34), (2.37)–(2.38) (= (2.50)–(2.53)) hold. The algebra of the system is reused from
the core: `NosalRocheteau.Environment.Env.partnership_values_iff`.

Standing ranges: `β ∈ (0, 1)`, `σ ∈ [0, 1]`, `λ ∈ (0, 1]` (the book has `λ ∈ (0, 1)`,
`σ ∈ (0, 1]`; `σ = 0` is needed for the welfare function of p. 43).
-/

namespace NosalRocheteau.PureCredit.Partnership

open Filter Topology
open NosalRocheteau.Environment.Env NosalRocheteau.Environment.Prefs

/-- Nosal and Rocheteau (2011), eq. (2.29), p. 39: the law of motion of the measure of
partnerships, `e_{t+1} = (1 − λ)e_t + σ[1 − (1 − λ)e_t]`. -/
def eNext (σ l e : ℝ) : ℝ := (1 - l) * e + σ * (1 - (1 - l) * e)

/-- Nosal and Rocheteau (2011), eq. (2.29), p. 39: the law of motion is affine,
`e_{t+1} = (1 − λ)(1 − σ)e_t + σ`. -/
theorem eNext_eq (σ l e : ℝ) : eNext σ l e = (1 - l) * (1 - σ) * e + σ := by
  unfold eNext
  ring

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: the steady-state measure of partnerships
`ē = σ/(σ + λ(1 − σ))`. -/
noncomputable def ebar (σ l : ℝ) : ℝ := σ / (σ + l * (1 - σ))

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: the denominator of `ē` is
`1 − (1 − λ)(1 − σ)`. -/
theorem ebar_denom_eq (σ l : ℝ) : σ + l * (1 - σ) = 1 - (1 - l) * (1 - σ) := by ring

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: the denominator `σ + λ(1 − σ)` is positive for
`σ ∈ [0, 1]` and `λ ∈ (0, 1]` (it is at least `λ`). -/
theorem ebar_denom_pos {σ l : ℝ} (hσ0 : 0 ≤ σ) (hl0 : 0 < l) (hl1 : l ≤ 1) :
    0 < σ + l * (1 - σ) := by
  nlinarith [mul_nonneg hσ0 (sub_nonneg.mpr hl1)]

/-- Nosal and Rocheteau (2011), eqs. (2.29)–(2.30), pp. 39–40: `e` is a steady state of (2.29)
iff `e = ē`, whenever `σ + λ(1 − σ) ≠ 0`. -/
theorem eNext_eq_self_iff {σ l e : ℝ} (hD : σ + l * (1 - σ) ≠ 0) :
    eNext σ l e = e ↔ e = ebar σ l := by
  unfold ebar
  rw [eq_div_iff hD]
  unfold eNext
  constructor <;> intro h <;> linear_combination (-1 : ℝ) * h

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: the steady state of (2.29) exists and is
unique (`σ ∈ [0, 1]`, `λ ∈ (0, 1]`). -/
theorem steady_state_existsUnique {σ l : ℝ} (hσ0 : 0 ≤ σ) (hl0 : 0 < l) (hl1 : l ≤ 1) :
    ∃! e, eNext σ l e = e := by
  have hD := (ebar_denom_pos hσ0 hl0 hl1).ne'
  refine ⟨ebar σ l, (eNext_eq_self_iff hD).mpr rfl, fun e he => (eNext_eq_self_iff hD).mp he⟩

/-- Nosal and Rocheteau (2011), eqs. (2.29)–(2.30), pp. 39–40: along any path of (2.29),
`e_t − ē = [(1 − λ)(1 − σ)]^t (e_0 − ē)`. -/
theorem ePath_eq {σ l : ℝ} (hσ0 : 0 ≤ σ) (hl0 : 0 < l) (hl1 : l ≤ 1) (e : ℕ → ℝ)
    (he : ∀ t, e (t + 1) = eNext σ l (e t)) (t : ℕ) :
    e t = ebar σ l + ((1 - l) * (1 - σ)) ^ t * (e 0 - ebar σ l) := by
  have hD := (ebar_denom_pos hσ0 hl0 hl1).ne'
  have hfix : eNext σ l (ebar σ l) = ebar σ l := (eNext_eq_self_iff hD).mpr rfl
  rw [eNext_eq] at hfix
  induction t with
  | zero => simp
  | succ n ih =>
    rw [he n, eNext_eq, ih, pow_succ]
    linear_combination hfix

/-- Nosal and Rocheteau (2011), eqs. (2.29)–(2.30), pp. 39–40: from any initial measure, the
measure of partnerships converges to the steady state `ē` (`σ ∈ [0, 1]`, `λ ∈ (0, 1]`). -/
theorem tendsto_ePath {σ l : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hl0 : 0 < l) (hl1 : l ≤ 1)
    (e : ℕ → ℝ) (he : ∀ t, e (t + 1) = eNext σ l (e t)) :
    Tendsto e atTop (𝓝 (ebar σ l)) := by
  have ha0 : 0 ≤ (1 - l) * (1 - σ) := mul_nonneg (by linarith) (by linarith)
  have ha1 : (1 - l) * (1 - σ) < 1 := by nlinarith
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul_const (e 0 - ebar σ l)
  have hlim := hpow.const_add (ebar σ l)
  rw [zero_mul, add_zero] at hlim
  refine hlim.congr (fun t => ?_)
  exact (ePath_eq hσ0 hl0 hl1 e he t).symm

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: `ē ≥ 0`. -/
theorem ebar_nonneg {σ l : ℝ} (hσ0 : 0 ≤ σ) (hl0 : 0 < l) (hl1 : l ≤ 1) : 0 ≤ ebar σ l :=
  div_nonneg hσ0 (ebar_denom_pos hσ0 hl0 hl1).le

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: `ē > 0` for `σ > 0`. -/
theorem ebar_pos {σ l : ℝ} (hσ0 : 0 < σ) (hl0 : 0 < l) (hl1 : l ≤ 1) : 0 < ebar σ l :=
  div_pos hσ0 (ebar_denom_pos hσ0.le hl0 hl1)

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: `ē ≤ 1` for `σ ≤ 1`. -/
theorem ebar_le_one {σ l : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hl0 : 0 < l) (hl1 : l ≤ 1) :
    ebar σ l ≤ 1 := by
  rw [ebar, div_le_one (ebar_denom_pos hσ0 hl0 hl1)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 43: with `σ = 0` there are no partnerships, `ē = 0`. -/
theorem ebar_zero (l : ℝ) : ebar 0 l = 0 := by simp [ebar]

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: with `σ = 1` every agent is matched, `ē = 1`. -/
theorem ebar_one (l : ℝ) : ebar 1 l = 1 := by simp [ebar]

/-- Nosal and Rocheteau (2011), p. 40: "the number of matches increases with the matching
probability `σ`": `ē` is strictly increasing in `σ ∈ [0, 1]` (`λ ∈ (0, 1]`). -/
theorem ebar_strictMonoOn_sigma {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    StrictMonoOn (fun σ => ebar σ l) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  simp only [ebar]
  rw [div_lt_div_iff₀ (ebar_denom_pos hx.1 hl0 hl1) (ebar_denom_pos hy.1 hl0 hl1)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 40: "the number of matches … decreases with the destruction
probability `λ`": for `σ ∈ (0, 1)`, `ē` is strictly decreasing in `λ ≥ 0`. -/
theorem ebar_strictAntiOn_l {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    StrictAntiOn (fun l => ebar σ l) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  simp only [ebar]
  have h1 : 0 < σ + x * (1 - σ) := by nlinarith
  have h2 : 0 < σ + y * (1 - σ) := by nlinarith
  rw [div_lt_div_iff₀ h2 h1]
  have : x * (1 - σ) < y * (1 - σ) := mul_lt_mul_of_pos_right hxy (by linarith)
  nlinarith

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40 (used p. 44): `dē/dσ = λ/(σ + λ(1 − σ))²`
wherever the denominator is nonzero. -/
theorem hasDerivAt_ebar {σ l : ℝ} (hD : σ + l * (1 - σ) ≠ 0) :
    HasDerivAt (fun s => ebar s l) (l / (σ + l * (1 - σ)) ^ 2) σ := by
  have hden : HasDerivAt (fun s : ℝ => s + l * (1 - s)) (1 + l * (0 - 1)) σ :=
    (hasDerivAt_id σ).add (((hasDerivAt_const σ (1 : ℝ)).sub (hasDerivAt_id σ)).const_mul l)
  have h := (hasDerivAt_id' σ).div hden hD
  have e : 1 * (σ + l * (1 - σ)) - σ * (1 + l * (0 - 1)) = l := by ring
  rw [e] at h
  exact h

/-- Nosal and Rocheteau (2011), eq. (2.30), p. 40: `ē` is continuous in `σ` on `[0, 1]`
(`λ ∈ (0, 1]`). -/
theorem ebar_continuousOn {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    ContinuousOn (fun σ => ebar σ l) (Set.Icc 0 1) :=
  fun _ hσ => (hasDerivAt_ebar (ebar_denom_pos hσ.1 hl0 hl1).ne').continuousAt.continuousWithinAt

/-- Nosal and Rocheteau (2011), appendix p. 46: the determinant
`Δ = (1 − β)[1 − (1 − σ)(1 − λ)β]` of the partnership system. -/
noncomputable def pdet (β σ l : ℝ) : ℝ := (1 - β) * (1 - (1 - σ) * (1 - l) * β)

/-- Nosal and Rocheteau (2011), appendix p. 46: the book's form of the determinant,
`Δ = [1 − (1 − λ)β][1 − (1 − σ)β] − σλβ`. -/
theorem pdet_eq_book (β σ l : ℝ) :
    pdet β σ l = (1 - (1 - l) * β) * (1 - (1 - σ) * β) - σ * l * β := by
  unfold pdet
  ring

/-- Nosal and Rocheteau (2011), appendix p. 46: `Δ ∈ (0, 1)` for `β ∈ (0, 1)`, `σ, λ ∈ [0, 1]`. -/
theorem pdet_mem_Ioo {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : pdet β σ l ∈ Set.Ioo 0 1 :=
  ⟨partnership_det_pos h0 h1 hσ0 hσ1 hl0 hl1, partnership_det_lt_one h0 h1 hσ0 hσ1 hl0 hl1⟩

/-- Nosal and Rocheteau (2011), appendix p. 46: the coefficient matrix of the system
(2.31)–(2.32), `[[1 − (1 − λ)β, −λβ], [−σ, 1 − (1 − σ)β]]`. -/
def pmat (β σ l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - (1 - l) * β, -(l * β); -σ, 1 - (1 - σ) * β]

/-- Nosal and Rocheteau (2011), appendix p. 46: the adjugate `[[1 − (1 − σ)β, λβ],
[σ, 1 − (1 − λ)β]]` of the coefficient matrix. -/
def padj (β σ l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - (1 - σ) * β, l * β; σ, 1 - (1 - l) * β]

/-- Nosal and Rocheteau (2011), appendix p. 46: `det = Δ`. -/
theorem pmat_det (β σ l : ℝ) : (pmat β σ l).det = pdet β σ l :=
  partnership_det β σ l

/-- Nosal and Rocheteau (2011), appendix p. 46: the coefficient matrix times its adjugate is
`Δ · I`. -/
theorem pmat_mul_padj (β σ l : ℝ) : pmat β σ l * padj β σ l = pdet β σ l • (1 : Matrix _ _ ℝ) := by
  rw [pmat, padj, pdet, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Nosal and Rocheteau (2011), appendix p. 46: the inverse of the coefficient matrix is
`Δ⁻¹` times the adjugate (`β ∈ (0, 1)`, `σ, λ ∈ [0, 1]`). -/
theorem pmat_inv {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : (pmat β σ l)⁻¹ = (pdet β σ l)⁻¹ • padj β σ l := by
  have hD := (pdet_mem_Ioo h0 h1 hσ0 hσ1 hl0 hl1).1.ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, pmat_mul_padj, smul_smul, inv_mul_cancel₀ hD, one_smul]

/-- Nosal and Rocheteau (2011), appendix p. 46: the matrix form of the system,
`M (V_e, V_u)ᵀ = (s, 0)ᵀ`, is the pair of Bellman equations (2.31)–(2.32). -/
theorem pmat_mulVec_iff (β σ l s Ve Vu : ℝ) :
    (pmat β σ l).mulVec ![Ve, Vu] = ![s, 0] ↔
      (Ve = s + l * β * Vu + (1 - l) * β * Ve ∧ Vu = σ * Ve + (1 - σ) * β * Vu) := by
  simp only [pmat, funext_iff, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- Nosal and Rocheteau (2011), appendix p. 46: the value of being in a partnership,
`V_e = [1 − (1 − σ)β] s/Δ`, for flow surplus `s`. -/
noncomputable def valE (β σ l s : ℝ) : ℝ := (1 - (1 - σ) * β) * s / pdet β σ l

/-- Nosal and Rocheteau (2011), appendix p. 46: the value of being unmatched,
`V_u = σ s/Δ`, for flow surplus `s`. -/
noncomputable def valU (β σ l s : ℝ) : ℝ := σ * s / pdet β σ l

/-- Nosal and Rocheteau (2011), appendix p. 46: `Δ⁻¹ · adj · (s, 0)ᵀ = (V_e, V_u)ᵀ`, the
inversion step of the appendix. -/
theorem padj_solution (β σ l s : ℝ) :
    (pdet β σ l)⁻¹ • (padj β σ l).mulVec ![s, 0] = ![valE β σ l s, valU β σ l s] := by
  ext i
  fin_cases i <;> simp [padj, valE, valU] <;> ring

/-- Nosal and Rocheteau (2011), eqs. (2.31)–(2.32), p. 40 and appendix (2.50)–(2.51), p. 46:
the buyer's Bellman equations `V_e = u(q) − y + λβV_u + (1 − λ)βV_e`,
`V_u = σV_e + (1 − σ)βV_u` hold iff `V_e`, `V_u` are the closed forms (2.33)–(2.34). -/
theorem buyer_values_iff (P : DMPrefs) {β σ l q y Ve Vu : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (Ve = P.u q - y + l * β * Vu + (1 - l) * β * Ve ∧ Vu = σ * Ve + (1 - σ) * β * Vu) ↔
      (Ve = valE β σ l (P.u q - y) ∧ Vu = valU β σ l (P.u q - y)) :=
  partnership_values_iff h0 h1 hσ0 hσ1 hl0 hl1

/-- Nosal and Rocheteau (2011), eqs. (2.35)–(2.36), p. 40 and appendix (2.52)–(2.53), p. 46:
the seller's Bellman equations `V_e = −c(q) + y + λβV_u + (1 − λ)βV_e`,
`V_u = σV_e + (1 − σ)βV_u` hold iff `V_e`, `V_u` are the closed forms (2.37)–(2.38). -/
theorem seller_values_iff (P : DMPrefs) {β σ l q y Ve Vu : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (Ve = -P.c q + y + l * β * Vu + (1 - l) * β * Ve ∧ Vu = σ * Ve + (1 - σ) * β * Vu) ↔
      (Ve = valE β σ l (-P.c q + y) ∧ Vu = valU β σ l (-P.c q + y)) :=
  partnership_values_iff h0 h1 hσ0 hσ1 hl0 hl1

/-- Nosal and Rocheteau (2011), eqs. (2.31)–(2.34), p. 40: the partnership system with flow
surplus `s` has exactly one solution `(V_e, V_u)`. -/
theorem values_existsUnique {β σ l s : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    ∃! V : ℝ × ℝ, V.1 = s + l * β * V.2 + (1 - l) * β * V.1 ∧
      V.2 = σ * V.1 + (1 - σ) * β * V.2 := by
  refine ⟨(valE β σ l s, valU β σ l s), (partnership_values_iff h0 h1 hσ0 hσ1 hl0 hl1).mpr
    ⟨rfl, rfl⟩, fun V hV => ?_⟩
  obtain ⟨e1, e2⟩ := (partnership_values_iff h0 h1 hσ0 hσ1 hl0 hl1).mp hV
  exact Prod.ext e1 e2

end NosalRocheteau.PureCredit.Partnership

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Credit with reputation: the endogenous borrowing limit

Nosal and Rocheteau (2011), Chapter 2, Section 2.4 "Credit with Reputation", pp. 41–43,
eqs. (2.39)–(2.47).

With the closed-form values of the Partnership module, the participation constraints
(2.39)–(2.40), the continuation constraints (2.41)–(2.42) and the buyer's repayment constraint
(2.45) are the book's one-shot-deviation inequalities; they define incentive feasibility
(`IncentiveFeasible`). The surpluses are (2.43)–(2.44); (2.45) is equivalent to the endogenous
borrowing limit `y ≤ β(1 − λ)(1 − σ)u(q)`, so the incentive-feasible set is
`A^R = {c(q) ≤ y ≤ β(1 − λ)(1 − σ)u(q)}` (2.46), the core allocation set with
`k = β(1 − λ)(1 − σ)`; the borrowing limit rises with `β` and `q` and falls with `λ` and `σ`;
`q*` is implementable iff (2.47).

Printed errors corrected here:
* p. 41, "(2.41) and (2.42) imply (2.39) and (2.40)": true when `σ < 1`, or under the implicit
  `V_u ≥ 0`; false for `σ = 1` (`printed_cont_imp_part_false`).
* p. 42, "(2.41) and (2.42) are satisfied if `u(q) − y ≥ 0` and `−c(y) + y ≥ 0`": the seller's
  condition is `−c(q) + y ≥ 0` (`cont_iff_surplus_nonneg`); the printed one does not suffice
  (`printed_p42_typo_false`).
* p. 42, "`A^R` will be empty if `λ = 1` and/or `σ = 1`": `A^R = {(0, 0)}`, never empty
  (`AR_eq_singleton`, `printed_AR_empty_false`); the book itself says `A^R = {(0, 0)}` on p. 44.
-/

namespace NosalRocheteau.PureCredit.Reputation

open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Allocations
open NosalRocheteau.Environment.Examples NosalRocheteau.PureCredit.Partnership

/-- Nosal and Rocheteau (2011), eq. (2.46), p. 42: the slope `β(1 − λ)(1 − σ)` of the
endogenous borrowing limit. -/
def kR (β σ l : ℝ) : ℝ := β * (1 - l) * (1 - σ)

/-- Nosal and Rocheteau (2011), eqs. (2.43)–(2.44), p. 41: the denominator
`1 − (1 − σ)(1 − λ)β` equals `1 − β(1 − λ)(1 − σ)`. -/
theorem den_eq_one_sub_kR (β σ l : ℝ) : 1 - (1 - σ) * (1 - l) * β = 1 - kR β σ l := by
  unfold kR
  ring

/-- Nosal and Rocheteau (2011), p. 42: `β(1 − λ)(1 − σ) ≥ 0` for `β ≥ 0`, `σ, λ ≤ 1`. -/
theorem kR_nonneg {β σ l : ℝ} (h0 : 0 ≤ β) (hσ1 : σ ≤ 1) (hl1 : l ≤ 1) : 0 ≤ kR β σ l :=
  mul_nonneg (mul_nonneg h0 (by linarith)) (by linarith)

/-- Nosal and Rocheteau (2011), p. 42: `β(1 − λ)(1 − σ) < 1` for `β < 1`, `σ, λ ∈ [0, 1]`. -/
theorem kR_lt_one {β σ l : ℝ} (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) : kR β σ l < 1 := by
  unfold kR
  have hm : 0 ≤ (1 - l) * (1 - σ) := mul_nonneg (by linarith) (by linarith)
  have hm1 : (1 - l) * (1 - σ) ≤ 1 := by nlinarith
  rcases le_or_gt β 0 with hb | hb
  · nlinarith
  · nlinarith

/-- Nosal and Rocheteau (2011), p. 42: `β(1 − λ)(1 − σ) > 0` iff `λ < 1` and `σ < 1`
(`β > 0`, `σ, λ ≤ 1`). -/
theorem kR_pos_iff {β σ l : ℝ} (h0 : 0 < β) (hσ1 : σ ≤ 1) (hl1 : l ≤ 1) :
    0 < kR β σ l ↔ l < 1 ∧ σ < 1 := by
  unfold kR
  constructor
  · intro h
    constructor
    · by_contra hl
      have : l = 1 := le_antisymm hl1 (not_lt.mp hl)
      rw [this] at h
      simp at h
    · by_contra hσ
      have : σ = 1 := le_antisymm hσ1 (not_lt.mp hσ)
      rw [this] at h
      simp at h
  · rintro ⟨hl, hσ⟩
    exact mul_pos (mul_pos h0 (by linarith)) (by linarith)

/-- Nosal and Rocheteau (2011), eqs. (2.43)–(2.44), p. 41: `1 − (1 − σ)(1 − λ)β > 0`. -/
theorem den_pos {β σ l : ℝ} (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) : 0 < 1 - (1 - σ) * (1 - l) * β := by
  rw [den_eq_one_sub_kR]
  linarith [kR_lt_one h1 hσ0 hσ1 hl0 hl1]

/-- Nosal and Rocheteau (2011), eqs. (2.43)–(2.44), p. 41: the surplus from being in a
partnership, `V_e − V_u = (1 − σ)s/[1 − (1 − σ)(1 − λ)β]`, for flow surplus `s`. -/
theorem valE_sub_valU {β σ l : ℝ} (s : ℝ) (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    valE β σ l s - valU β σ l s = (1 - σ) * s / (1 - (1 - σ) * (1 - l) * β) := by
  have hb : (1 : ℝ) - β ≠ 0 := by linarith
  have hd := (den_pos h1 hσ0 hσ1 hl0 hl1).ne'
  unfold valE valU pdet
  field_simp
  ring

/-- Nosal and Rocheteau (2011), eqs. (2.39)–(2.40), p. 41: the gain from accepting,
`V_e − βV_u = s/[1 − (1 − σ)(1 − λ)β]`. -/
theorem valE_sub_beta_valU {β σ l : ℝ} (s : ℝ) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    valE β σ l s - β * valU β σ l s = s / (1 - (1 - σ) * (1 - l) * β) := by
  have hb : (1 : ℝ) - β ≠ 0 := by linarith
  have hd := (den_pos h1 hσ0 hσ1 hl0 hl1).ne'
  unfold valE valU pdet
  field_simp
  ring

/-- Nosal and Rocheteau (2011), eq. (2.43), p. 41: the buyer's surplus
`V_e^b − V_u^b = (1 − σ)[u(q) − y]/[1 − (1 − σ)(1 − λ)β]`. -/
theorem eq_2_43 (P : DMPrefs) {β σ l : ℝ} (q y : ℝ) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    valE β σ l (P.u q - y) - valU β σ l (P.u q - y) =
      (1 - σ) * (P.u q - y) / (1 - (1 - σ) * (1 - l) * β) :=
  valE_sub_valU _ h1 hσ0 hσ1 hl0 hl1

/-- Nosal and Rocheteau (2011), eq. (2.44), p. 42: the seller's surplus
`V_e^s − V_u^s = (1 − σ)[−c(q) + y]/[1 − (1 − σ)(1 − λ)β]`. -/
theorem eq_2_44 (P : DMPrefs) {β σ l : ℝ} (q y : ℝ) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    valE β σ l (-P.c q + y) - valU β σ l (-P.c q + y) =
      (1 - σ) * (-P.c q + y) / (1 - (1 - σ) * (1 - l) * β) :=
  valE_sub_valU _ h1 hσ0 hσ1 hl0 hl1

/-- Nosal and Rocheteau (2011), eqs. (2.39)–(2.40), p. 41: the participation constraint
`V_e ≥ βV_u` holds iff the flow surplus is nonnegative, `s ≥ 0`. -/
theorem participation_iff {β σ l : ℝ} (s : ℝ) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    β * valU β σ l s ≤ valE β σ l s ↔ 0 ≤ s := by
  rw [← sub_nonneg, valE_sub_beta_valU s h1 hσ0 hσ1 hl0 hl1,
    le_div_iff₀ (den_pos h1 hσ0 hσ1 hl0 hl1), zero_mul]

/-- Nosal and Rocheteau (2011), eqs. (2.41)–(2.42), p. 41: for `σ < 1` the continuation
constraint `V_e ≥ V_u` holds iff `s ≥ 0`. -/
theorem continuation_iff {β σ l : ℝ} (s : ℝ) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    valU β σ l s ≤ valE β σ l s ↔ 0 ≤ s := by
  rw [← sub_nonneg, valE_sub_valU s h1 hσ0 hσ1.le hl0 hl1,
    le_div_iff₀ (den_pos h1 hσ0 hσ1.le hl0 hl1), zero_mul]
  constructor
  · intro h
    by_contra hs
    push Not at hs
    nlinarith
  · intro h
    exact mul_nonneg (by linarith) h

/-- Nosal and Rocheteau (2011), eqs. (2.41)–(2.42), p. 41: for `σ = 1` the continuation
constraint holds for every flow surplus (`V_e = V_u`). -/
theorem continuation_of_sigma_one {β l : ℝ} (s : ℝ) (h1 : β < 1) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) : valU β 1 l s ≤ valE β 1 l s := by
  rw [← sub_nonneg, valE_sub_valU s h1 zero_le_one le_rfl hl0 hl1]
  simp

/-- Nosal and Rocheteau (2011), p. 41 (corrected): `V_e ≥ V_u` together with the implicit
`V_u ≥ 0` gives `V_e ≥ βV_u` for `β ≤ 1`. -/
theorem part_of_cont_of_nonneg {β Ve Vu : ℝ} (h1 : β ≤ 1) (hc : Vu ≤ Ve) (hVu : 0 ≤ Vu) :
    β * Vu ≤ Ve := by
  nlinarith

/-- Nosal and Rocheteau (2011), p. 41 (corrected): for `σ < 1`, (2.41)–(2.42) imply
(2.39)–(2.40). -/
theorem part_of_cont {β σ l : ℝ} (s : ℝ) (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hc : valU β σ l s ≤ valE β σ l s) :
    β * valU β σ l s ≤ valE β σ l s :=
  (participation_iff s h1 hσ0 hσ1.le hl0 hl1).mpr
    ((continuation_iff s h1 hσ0 hσ1 hl0 hl1).mp hc)

/-- Nosal and Rocheteau (2011), p. 41, printed error: "(2.41) and (2.42) imply (2.39) and
(2.40)" fails for `σ = 1`: with `u = 2√q`, `c = q`, `β = λ = 1/2`, the allocation `q = 0`,
`y = 1` satisfies the buyer's (2.42) but violates his (2.40). -/
theorem printed_cont_imp_part_false :
    valU (1 / 2) 1 (1 / 2) (sqrtLinear.u 0 - 1) ≤ valE (1 / 2) 1 (1 / 2) (sqrtLinear.u 0 - 1) ∧
      ¬ (1 / 2 * valU (1 / 2) 1 (1 / 2) (sqrtLinear.u 0 - 1) ≤
        valE (1 / 2) 1 (1 / 2) (sqrtLinear.u 0 - 1)) := by
  refine ⟨continuation_of_sigma_one _ (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [participation_iff _ (by norm_num) zero_le_one le_rfl (by norm_num) (by norm_num),
    sqrtLinear.u_zero]
  norm_num

/-- Nosal and Rocheteau (2011), p. 42 (corrected): for `σ < 1`, (2.41) and (2.42) hold iff
`u(q) − y ≥ 0` and `−c(q) + y ≥ 0`. -/
theorem cont_iff_surplus_nonneg (P : DMPrefs) {β σ l : ℝ} (q y : ℝ) (h1 : β < 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (valU β σ l (-P.c q + y) ≤ valE β σ l (-P.c q + y) ∧
        valU β σ l (P.u q - y) ≤ valE β σ l (P.u q - y)) ↔
      (0 ≤ P.u q - y ∧ 0 ≤ -P.c q + y) := by
  rw [continuation_iff _ h1 hσ0 hσ1 hl0 hl1, continuation_iff _ h1 hσ0 hσ1 hl0 hl1]
  exact and_comm

/-- Nosal and Rocheteau (2011), p. 42, printed error: the printed condition
"`u(q) − y ≥ 0` and `−c(y) + y ≥ 0`" does not imply (2.41): with `u = 2√q`, `c = q`, `q = 1`,
`y = 0` it holds, but the seller's continuation constraint fails (for any `β ∈ (0, 1)`,
`σ ∈ [0, 1)`, `λ ∈ [0, 1]`). -/
theorem printed_p42_typo_false {β σ l : ℝ} (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (0 ≤ sqrtLinear.u 1 - 0 ∧ 0 ≤ -sqrtLinear.c 0 + 0) ∧
      ¬ (valU β σ l (-sqrtLinear.c 1 + 0) ≤ valE β σ l (-sqrtLinear.c 1 + 0)) := by
  refine ⟨⟨by rw [sub_zero]; exact sqrtLinear.u_nonneg zero_le_one, by
    rw [sqrtLinear.c_zero]; norm_num⟩, ?_⟩
  rw [continuation_iff _ h1 hσ0 hσ1 hl0 hl1]
  change ¬ (0 ≤ -(1 : ℝ) + 0)
  norm_num

/-- Nosal and Rocheteau (2011), eq. (2.45), p. 42: the repayment constraint
`−y + λβV_u + (1 − λ)βV_e ≥ βV_u` is `y ≤ (1 − λ)β(V_e − V_u)`. -/
theorem repay_iff_diff (β l y Ve Vu : ℝ) :
    β * Vu ≤ -y + l * β * Vu + (1 - l) * β * Ve ↔ y ≤ (1 - l) * β * (Ve - Vu) := by
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), eq. (2.45)–(2.46), p. 42: with the buyer's values (2.33)–(2.34)
for a utility `U = u(q)`, the repayment constraint (2.45) holds iff `y ≤ β(1 − λ)(1 − σ)U`. -/
theorem repay_iff {β σ l : ℝ} (U y : ℝ) (h1 : β < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    β * valU β σ l (U - y) ≤ -y + l * β * valU β σ l (U - y) + (1 - l) * β * valE β σ l (U - y)
      ↔ y ≤ kR β σ l * U := by
  rw [repay_iff_diff, valE_sub_valU _ h1 hσ0 hσ1 hl0 hl1, den_eq_one_sub_kR]
  have hk := kR_lt_one h1 hσ0 hσ1 hl0 hl1
  have hd : 0 < 1 - kR β σ l := by linarith
  rw [← mul_div_assoc, le_div_iff₀ hd]
  have e : (1 - l) * β * ((1 - σ) * (U - y)) = kR β σ l * (U - y) := by unfold kR; ring
  rw [e]
  constructor <;> intro h <;> nlinarith

/-- Nosal and Rocheteau (2011), pp. 41–42: incentive feasibility with reputation, the book's
one-shot-deviation inequalities at the closed-form values: `q ≥ 0`, the participation
constraints (2.39)–(2.40), the continuation constraints (2.41)–(2.42), and the repayment
constraint (2.45). -/
def IncentiveFeasible (P : DMPrefs) (β σ l q y : ℝ) : Prop :=
  0 ≤ q ∧
    β * valU β σ l (-P.c q + y) ≤ valE β σ l (-P.c q + y) ∧
    β * valU β σ l (P.u q - y) ≤ valE β σ l (P.u q - y) ∧
    valU β σ l (-P.c q + y) ≤ valE β σ l (-P.c q + y) ∧
    valU β σ l (P.u q - y) ≤ valE β σ l (P.u q - y) ∧
    β * valU β σ l (P.u q - y) ≤
      -y + l * β * valU β σ l (P.u q - y) + (1 - l) * β * valE β σ l (P.u q - y)

/-- Nosal and Rocheteau (2011), eq. (2.46), p. 42: the set of incentive-feasible allocations
with reputation, `A^R = {(q, y) : c(q) ≤ y ≤ β(1 − λ)(1 − σ)u(q)}`. -/
def AR (P : DMPrefs) (β σ l : ℝ) : Set (ℝ × ℝ) := allocSet P (kR β σ l)

/-- Nosal and Rocheteau (2011), eqs. (2.39)–(2.46), pp. 41–42: an allocation is
incentive-feasible iff it lies in `A^R` (`β ∈ (0, 1)`, `σ, λ ∈ [0, 1]`). -/
theorem incentiveFeasible_iff (P : DMPrefs) {β σ l : ℝ} (q y : ℝ) (h0 : 0 < β) (h1 : β < 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    IncentiveFeasible P β σ l q y ↔ (q, y) ∈ AR P β σ l := by
  unfold IncentiveFeasible AR allocSet
  simp only [Set.mem_ofPred_eq]
  rw [participation_iff _ h1 hσ0 hσ1 hl0 hl1, participation_iff _ h1 hσ0 hσ1 hl0 hl1,
    repay_iff _ _ h1 hσ0 hσ1 hl0 hl1]
  constructor
  · rintro ⟨hq, hs, _, _, _, hr⟩
    exact ⟨hq, by linarith, hr⟩
  · rintro ⟨hq, hc, hr⟩
    have hk0 := kR_nonneg h0.le hσ1 hl1
    have hk1 := kR_lt_one h1 hσ0 hσ1 hl0 hl1
    have hu := P.u_nonneg hq
    have hyu : 0 ≤ P.u q - y := by nlinarith
    have hyc : 0 ≤ -P.c q + y := by linarith
    have hcont : ∀ s, 0 ≤ s → valU β σ l s ≤ valE β σ l s := by
      intro s hs
      rw [← sub_nonneg, valE_sub_valU s h1 hσ0 hσ1 hl0 hl1]
      exact div_nonneg (mul_nonneg (by linarith) hs) (den_pos h1 hσ0 hσ1 hl0 hl1).le
    exact ⟨hq, hyc, hyu, hcont _ hyc, hcont _ hyu, hr⟩

/-- Nosal and Rocheteau (2011), eq. (2.46), p. 42: `A^R` is exactly the set of incentive-feasible
allocations. -/
theorem AR_eq_setOf (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    {x : ℝ × ℝ | IncentiveFeasible P β σ l x.1 x.2} = AR P β σ l := by
  ext ⟨q, y⟩
  exact incentiveFeasible_iff P q y h0 h1 hσ0 hσ1 hl0 hl1

/-- Nosal and Rocheteau (2011), p. 42: the borrowing limit is higher "the more patient he is":
`β(1 − λ)(1 − σ)` is strictly increasing in `β` when `λ, σ < 1`. -/
theorem kR_strictMono_beta {σ l : ℝ} (hσ1 : σ < 1) (hl1 : l < 1) :
    StrictMono (fun β => kR β σ l) := by
  intro x y hxy
  simp only [kR]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hxy (by linarith)) (by linarith)

/-- Nosal and Rocheteau (2011), p. 42: the borrowing limit is higher "the more stable is the
match": `β(1 − λ)(1 − σ)` is strictly decreasing in `λ` when `β > 0`, `σ < 1`. -/
theorem kR_strictAnti_l {β σ : ℝ} (h0 : 0 < β) (hσ1 : σ < 1) :
    StrictAnti (fun l => kR β σ l) := by
  intro x y hxy
  simp only [kR]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith) h0) (by linarith)

/-- Nosal and Rocheteau (2011), p. 42: the borrowing limit is higher "the greater is the
matching friction": `β(1 − λ)(1 − σ)` is strictly decreasing in `σ` when `β > 0`, `λ < 1`. -/
theorem kR_strictAnti_sigma {β l : ℝ} (h0 : 0 < β) (hl1 : l < 1) :
    StrictAnti (fun σ => kR β σ l) := by
  intro x y hxy
  simp only [kR]
  exact mul_lt_mul_of_pos_left (by linarith) (mul_pos h0 (by linarith))

/-- Nosal and Rocheteau (2011), p. 42: the borrowing limit `β(1 − λ)(1 − σ)u(q)` is higher "the
higher is his consumption the next DM": strictly increasing in `q ≥ 0` when `λ, σ < 1`,
`β > 0`. -/
theorem limit_strictMonoOn_q (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (hσ1 : σ < 1)
    (hl1 : l < 1) : StrictMonoOn (fun q => kR β σ l * P.u q) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hk : 0 < kR β σ l := (kR_pos_iff h0 hσ1.le hl1.le).mpr ⟨hl1, hσ1⟩
  exact mul_lt_mul_of_pos_left (P.u_strictMonoOn hx hy hxy) hk

/-- Nosal and Rocheteau (2011), p. 42: `A^R` grows with `β` (`σ, λ ≤ 1`). -/
theorem AR_mono_beta (P : DMPrefs) {β₁ β₂ σ l : ℝ} (hβ : β₁ ≤ β₂) (hσ1 : σ ≤ 1) (hl1 : l ≤ 1) :
    AR P β₁ σ l ⊆ AR P β₂ σ l :=
  allocSet_mono P (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ (by linarith))
    (by linarith))

/-- Nosal and Rocheteau (2011), p. 42: `A^R` shrinks as `λ` rises (`β ≥ 0`, `σ ≤ 1`). -/
theorem AR_anti_l (P : DMPrefs) {β σ l₁ l₂ : ℝ} (h0 : 0 ≤ β) (hσ1 : σ ≤ 1) (hl : l₁ ≤ l₂) :
    AR P β σ l₂ ⊆ AR P β σ l₁ :=
  allocSet_mono P (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) h0)
    (by linarith))

/-- Nosal and Rocheteau (2011), pp. 42–43: `A^R` shrinks as `σ` rises (`β ≥ 0`, `λ ≤ 1`). -/
theorem AR_anti_sigma (P : DMPrefs) {β σ₁ σ₂ l : ℝ} (h0 : 0 ≤ β) (hl1 : l ≤ 1)
    (hσ : σ₁ ≤ σ₂) : AR P β σ₂ l ⊆ AR P β σ₁ l :=
  allocSet_mono P (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h0 (by linarith)))

/-- Nosal and Rocheteau (2011), p. 42 (corrected) and p. 44: if `λ = 1` or `σ = 1` then
`A^R = {(0, 0)}`. -/
theorem AR_eq_singleton (P : DMPrefs) {β σ l : ℝ} (h : l = 1 ∨ σ = 1) :
    AR P β σ l = {((0 : ℝ), (0 : ℝ))} := by
  refine allocSet_eq_singleton P (le_of_eq ?_)
  unfold kR
  rcases h with h | h <;> simp [h]

/-- Nosal and Rocheteau (2011), p. 42: autarky `(0, 0)` is always in `A^R`. -/
theorem zero_mem_AR (P : DMPrefs) (β σ l : ℝ) : ((0 : ℝ), (0 : ℝ)) ∈ AR P β σ l :=
  zero_mem_allocSet P _

/-- Nosal and Rocheteau (2011), p. 42, printed error: "`A^R` will be empty if … `λ = 1`, and/or
… `σ = 1`" is false: `A^R` is never empty (it is `{(0, 0)}` in those cases). -/
theorem printed_AR_empty_false (P : DMPrefs) (β σ l : ℝ) : AR P β σ l ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp ⟨_, zero_mem_AR P β σ l⟩

/-- Nosal and Rocheteau (2011), p. 42: "the existence of credit relationships relies on the
threat of termination": `A^R` is strictly larger than autarky iff `λ < 1` and `σ < 1`
(`β > 0`, `σ, λ ≤ 1`). -/
theorem singleton_ssubset_AR_iff (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (hσ1 : σ ≤ 1)
    (hl1 : l ≤ 1) : {((0 : ℝ), (0 : ℝ))} ⊂ AR P β σ l ↔ l < 1 ∧ σ < 1 := by
  rw [AR, singleton_ssubset_allocSet_iff, kR_pos_iff h0 hσ1 hl1]

/-- Nosal and Rocheteau (2011), eq. (2.47), p. 42: `q*` is implementable, `(q*, y) ∈ A^R` for
some `y`, iff `c(q*) ≤ β(1 − λ)(1 − σ)u(q*)`. -/
theorem eq_2_47 (P : DMPrefs) (β σ l : ℝ) :
    (∃ y, (P.qstar, y) ∈ AR P β σ l) ↔ P.c P.qstar ≤ kR β σ l * P.u P.qstar :=
  exists_qstar_mem_iff P _

/-- Nosal and Rocheteau (2011), p. 43: (2.47) holds iff the curve `β(1 − λ)(1 − σ)u(q)` meets
`c(q)` at some `q̂ ≥ q*` (`β ∈ (0, 1)`, `λ, σ ∈ [0, 1)`); `q̂` is the core root
`NosalRocheteau.Environment.Prefs.DMPrefs.qhat`. -/
theorem eq_2_47_iff_le_qhat (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) (hl0 : 0 ≤ l) (hl1 : l < 1) :
    P.c P.qstar ≤ kR β σ l * P.u P.qstar ↔ P.qstar ≤ P.qhat (kR β σ l) := by
  have hk := (kR_pos_iff h0 hσ1.le hl1.le).mpr ⟨hl1, hσ1⟩
  have hk1 := kR_lt_one h1 hσ0 hσ1.le hl0 hl1.le
  exact (P.qstar_le_qhat_iff (P.exists_root_of_le_one hk hk1.le)).symm

/-- Nosal and Rocheteau (2011), p. 43: "agents are able to trade `q*` … if `λ` is low, if `σ` is
low, and if agents are patient": if (2.47) holds at `(β, σ, λ)` it holds at every `(β', σ', λ')`
with `β' ≥ β`, `σ' ≤ σ`, `λ' ≤ λ` (`β ≥ 0`, `σ, λ ≤ 1`). -/
theorem eq_2_47_mono (P : DMPrefs) {β β' σ σ' l l' : ℝ} (h0 : 0 ≤ β) (hσ1 : σ ≤ 1)
    (hl1 : l ≤ 1) (hβ : β ≤ β') (hσ : σ' ≤ σ) (hl : l' ≤ l)
    (h : P.c P.qstar ≤ kR β σ l * P.u P.qstar) :
    P.c P.qstar ≤ kR β' σ' l' * P.u P.qstar := by
  have hk : kR β σ l ≤ kR β' σ' l' := by
    unfold kR
    have a1 : β * (1 - l) ≤ β' * (1 - l') :=
      mul_le_mul hβ (by linarith) (by linarith) (h0.trans hβ)
    exact mul_le_mul a1 (by linarith) (by linarith)
      (mul_nonneg (h0.trans hβ) (by linarith))
  exact h.trans (mul_le_mul_of_nonneg_right hk (P.u_nonneg P.qstar_pos.le))

end NosalRocheteau.PureCredit.Reputation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Welfare with reputation and the optimal matching friction

Nosal and Rocheteau (2011), Chapter 2, Section 2.4 "Credit with Reputation", pp. 43–44.

Steady-state welfare is the measure of matches `ē(σ)` (2.30) times the match surplus; its
maximum over `A^R` (2.46) is `W*(σ) = ē(σ)·(u − c)(min(q*, q̂(β(1 − λ)(1 − σ))))`, where `q̂(k)`
is the core root of `c = k u` (`q̂(0) = 0`). We prove that this is the maximum (`isGreatest_Wstar`),
that `W*(0) = W*(1) = 0` and `W* > 0` on `(0, 1)`, so `W*` is not monotone (p. 44), that `W*` is
continuous on `[0, 1]` and attains its maximum there, and the planner's result of p. 44: every
maximiser `σ°` of `W*` on `[0, 1]` satisfies `σ° > σ*`, the repayment constraint binds and
`q(σ°) < q*` (`optimal_sigma_binds`).

The book's argument ("a first-order effect on the number of matches, but only a second-order
effect on match surplus") needs differentiability of `u` and `c` at `q*`; we assume the core
mixin `NosalRocheteau.Environment.Prefs.DMPrefs.Smooth`, which `u = 2√q`, `c = q` satisfies. The
proof parametrises by the quantity: for `q < q*` near `q*`, the `σ` at which the constraint binds
at `q` gives welfare `φ(q) = ē(1 − g(q)/(β(1 − λ)))·(u − c)(q)`, `g = c/u`, and `φ'(q*) < 0`
because `(u − c)'(q*) = 0` while `g'(q*) > 0` and `ē' > 0`.

Printed error (p. 44): `σ*`, defined by `c(q*) = β(1 − λ)(1 − σ*)u(q*)`, lies in `[0, 1)` only if
`c(q*) ≤ β(1 − λ)u(q*)`. Otherwise `σ* < 0` and the constraint binds for every `σ ∈ [0, 1]`
(`binds_everywhere_of_lt`), a case the book omits; `printed_sigmaStar_not_mem` is an instance.
-/

namespace NosalRocheteau.PureCredit.OptimalSigma

open Filter Topology
open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Allocations
open NosalRocheteau.Environment.Examples NosalRocheteau.PureCredit.Partnership
open NosalRocheteau.PureCredit.Reputation

/-- Nosal and Rocheteau (2011), p. 42 (`A^R = {(0, 0)}` when `σ = 1`): `q̂(k) = 0` for `k ≤ 0`,
since `c = k u` has no positive root. -/
theorem qhat_of_nonpos (P : DMPrefs) {k : ℝ} (hk : k ≤ 0) : P.qhat k = 0 := by
  unfold DMPrefs.qhat
  split_ifs with h
  · exfalso
    obtain ⟨q, hq, e⟩ := h
    have h1 := P.c_pos hq
    have h2 : k * P.u q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk (P.u_nonneg hq.le)
    linarith
  · rfl

/-- Nosal and Rocheteau (2011), p. 43: `q̂(k) ≥ 0` for every `k`. -/
theorem qhat_nonneg (P : DMPrefs) (k : ℝ) : 0 ≤ P.qhat k := by
  unfold DMPrefs.qhat
  split_ifs with h
  · exact h.choose_spec.1.le
  · exact le_rfl

/-- Nosal and Rocheteau (2011), p. 43: `q̂(k) < q̄` for `k ∈ (0, 1)`. -/
theorem qhat_lt_qbar (P : DMPrefs) {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : P.qhat k < P.qbar := by
  have h := (P.qhat_strictMono hk0 hk1 ⟨P.qbar, P.qbar_pos, by rw [one_mul, P.c_qbar]⟩).2
  rwa [P.qhat_one] at h

/-- Nosal and Rocheteau (2011), p. 44: every `q ∈ (0, q̄)` is `q̂(k)` for `k = c(q)/u(q) ∈ (0, 1)`
(the constraint binds at `q` for that `k`). -/
theorem qhat_c_div_u (P : DMPrefs) {q : ℝ} (hq : 0 < q) (hqb : q < P.qbar) :
    0 < P.c q / P.u q ∧ P.c q / P.u q < 1 ∧ P.qhat (P.c q / P.u q) = q := by
  have hu := P.u_pos hq
  refine ⟨div_pos (P.c_pos hq) hu, (div_lt_one hu).mpr ((P.c_lt_u_iff hq).mpr hqb), ?_⟩
  exact (P.eq_qhat hq ((P.c_eq_mul_u_iff hq).mpr rfl)).symm

/-- Nosal and Rocheteau (2011), p. 43: `q̂` is continuous at every `k ∈ (0, 1)` (inverse of the
continuous strictly increasing `c/u`). -/
theorem qhat_continuousAt_pos (P : DMPrefs) {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ContinuousAt P.qhat k := by
  have hmono : StrictMonoOn P.qhat (Set.Ioo 0 1) := by
    intro a ha b hb hab
    exact (P.qhat_strictMono ha.1 hab (P.exists_root_of_le_one hb.1 hb.2.le)).2
  refine hmono.continuousAt_of_image_mem_nhds (Ioo_mem_nhds hk0 hk1) ?_
  have hpos := (P.qhat_spec (P.exists_root_of_le_one hk0 hk1.le)).1
  refine Filter.mem_of_superset (Ioo_mem_nhds hpos (qhat_lt_qbar P hk0 hk1)) ?_
  intro q hq
  obtain ⟨h0, h1, he⟩ := qhat_c_div_u P hq.1 hq.2
  exact ⟨_, ⟨h0, h1⟩, he⟩

/-- Nosal and Rocheteau (2011), p. 44 (`q → 0` as `σ → 1`): `q̂` is continuous at `k = 0`. -/
theorem qhat_continuousAt_zero (P : DMPrefs) : ContinuousAt P.qhat 0 := by
  refine continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
  · exact (continuousWithinAt_const (b := (0 : ℝ))).congr (fun x hx => qhat_of_nonpos P hx)
      (qhat_of_nonpos P le_rfl)
  · have hmono : MonotoneOn P.qhat (Set.Ico 0 1) := by
      intro a ha b hb hab
      rcases ha.1.lt_or_eq with ha0 | ha0
      · rcases hab.lt_or_eq with h | h
        · exact (P.qhat_strictMono ha0 h (P.exists_root_of_le_one (ha0.trans h) hb.2.le)).2.le
        · rw [h]
      · rw [← ha0, qhat_of_nonpos P le_rfl]
        exact qhat_nonneg P b
    refine continuousWithinAt_right_of_monotoneOn_of_exists_between hmono
      (Ico_mem_nhdsGE zero_lt_one) (fun b hb => ?_)
    rw [qhat_of_nonpos P le_rfl] at hb ⊢
    set q := min b P.qbar / 2 with hqdef
    have hm : 0 < min b P.qbar := lt_min hb P.qbar_pos
    have hq0 : 0 < q := by positivity
    have hqb : q < P.qbar := by
      have := min_le_right b P.qbar
      linarith
    have hqb' : q < b := by
      have := min_le_left b P.qbar
      linarith
    obtain ⟨h0, h1, he⟩ := qhat_c_div_u P hq0 hqb
    exact ⟨_, ⟨h0.le, h1⟩, by rw [he]; exact ⟨hq0, hqb'⟩⟩

/-- Nosal and Rocheteau (2011), p. 43: the welfare-maximising quantity in `A^R`,
`q(σ) = min(q*, q̂(β(1 − λ)(1 − σ)))`. -/
noncomputable def qR (P : DMPrefs) (β σ l : ℝ) : ℝ := min P.qstar (P.qhat (kR β σ l))

/-- Nosal and Rocheteau (2011), p. 43: maximum steady-state welfare over `A^R`,
`W*(σ) = ē(σ)·[u(q(σ)) − c(q(σ))]`. -/
noncomputable def Wstar (P : DMPrefs) (β σ l : ℝ) : ℝ := ebar σ l * P.surplus (qR P β σ l)

/-- Nosal and Rocheteau (2011), p. 43: `q(σ) ≥ 0`. -/
theorem qR_nonneg (P : DMPrefs) (β σ l : ℝ) : 0 ≤ qR P β σ l :=
  le_min P.qstar_pos.le (qhat_nonneg P _)

/-- Nosal and Rocheteau (2011), p. 43: on `[0, b]` the surplus is maximised at `min(q*, b)`. -/
theorem surplus_le_surplus_min (P : DMPrefs) {q b : ℝ} (hq : 0 ≤ q) (hqb : q ≤ b) :
    P.surplus q ≤ P.surplus (min P.qstar b) := by
  rcases le_total P.qstar b with h | h
  · rw [min_eq_left h]
    exact P.qstar_isMaxOn (Set.mem_Ici.mpr hq)
  · rw [min_eq_right h]
    exact P.surplus_strictMonoOn.monotoneOn ⟨hq, hqb.trans h⟩ ⟨hq.trans hqb, h⟩ hqb

/-- Nosal and Rocheteau (2011), p. 43: `W*(σ)` is the maximum of `ē(σ)[u(q) − c(q)]` over
`(q, y) ∈ A^R` (`β ∈ (0, 1)`, `λ ∈ (0, 1)`, `σ ∈ [0, 1]`). -/
theorem isGreatest_Wstar (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {w | ∃ x ∈ AR P β σ l, w = ebar σ l * (P.u x.1 - P.c x.1)} (Wstar P β σ l) := by
  have he := ebar_nonneg hσ.1 hl0 hl1.le
  rcases hσ.2.lt_or_eq with hσ1 | hσ1
  · have hk := (kR_pos_iff h0 hσ.2 hl1.le).mpr ⟨hl1, hσ1⟩
    have hk1 := kR_lt_one h1 hσ.1 hσ.2 hl0.le hl1.le
    have hroot := P.exists_root_of_le_one hk hk1.le
    have hset := P.setOf_c_le_mul_u hroot
    refine ⟨⟨(qR P β σ l, P.c (qR P β σ l)), ⟨qR_nonneg P β σ l, le_rfl, ?_⟩, rfl⟩, ?_⟩
    · have hmem : qR P β σ l ∈ {q | 0 ≤ q ∧ P.c q ≤ kR β σ l * P.u q} := by
        rw [hset]
        exact ⟨qR_nonneg P β σ l, min_le_right _ _⟩
      exact hmem.2
    · rintro w ⟨⟨q, y⟩, ⟨hq, hc, hu⟩, rfl⟩
      have hmem : q ∈ {q | 0 ≤ q ∧ P.c q ≤ kR β σ l * P.u q} := ⟨hq, hc.trans hu⟩
      rw [hset] at hmem
      exact mul_le_mul_of_nonneg_left (surplus_le_surplus_min P hq hmem.2) he
  · subst hσ1
    have hAR := AR_eq_singleton P (β := β) (l := l) (σ := 1) (Or.inr rfl)
    have hq0 : qR P β 1 l = 0 := by
      unfold qR
      rw [qhat_of_nonpos P (by simp [kR]), min_eq_right P.qstar_pos.le]
    refine ⟨⟨(0, 0), by rw [hAR]; rfl, ?_⟩, ?_⟩
    · simp [Wstar, hq0, DMPrefs.surplus]
    · rintro w ⟨x, hx, rfl⟩
      rw [hAR, Set.mem_singleton_iff] at hx
      simp [Wstar, hq0, DMPrefs.surplus, hx]

/-- Nosal and Rocheteau (2011), p. 43: `W*(σ)` is the supremum of steady-state welfare over
`A^R`. -/
theorem Wstar_eq_sSup (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    sSup {w | ∃ x ∈ AR P β σ l, w = ebar σ l * (P.u x.1 - P.c x.1)} = Wstar P β σ l :=
  (isGreatest_Wstar P h0 h1 hl0 hl1 hσ).csSup_eq

/-- Nosal and Rocheteau (2011), p. 44: `W*(0) = 0` (no matches). -/
theorem Wstar_zero (P : DMPrefs) (β l : ℝ) : Wstar P β 0 l = 0 := by
  simp [Wstar, ebar_zero]

/-- Nosal and Rocheteau (2011), p. 44: `W*(1) = 0` (`A^R = {(0, 0)}`). -/
theorem Wstar_one (P : DMPrefs) (β l : ℝ) : Wstar P β 1 l = 0 := by
  have hq0 : qR P β 1 l = 0 := by
    unfold qR
    rw [qhat_of_nonpos P (by simp [kR]), min_eq_right P.qstar_pos.le]
  simp [Wstar, hq0, P.surplus_zero]

/-- Nosal and Rocheteau (2011), p. 44: `W*(σ) > 0` for `σ ∈ (0, 1)` (`β ∈ (0, 1)`,
`λ ∈ (0, 1)`). -/
theorem Wstar_pos (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) : 0 < Wstar P β σ l := by
  have hk := (kR_pos_iff h0 hσ1.le hl1.le).mpr ⟨hl1, hσ1⟩
  have hk1 := kR_lt_one h1 hσ0.le hσ1.le hl0.le hl1.le
  have hq := (P.qhat_spec (P.exists_root_of_le_one hk hk1.le)).1
  have hqR : 0 < qR P β σ l := lt_min P.qstar_pos hq
  have hqb : qR P β σ l < P.qbar := (min_le_left _ _).trans_lt P.qstar_lt_qbar
  exact mul_pos (ebar_pos hσ0 hl0 hl1.le) (P.surplus_pos hqR hqb)

/-- Nosal and Rocheteau (2011), p. 44: `W*` is not monotone nondecreasing on `[0, 1]`. -/
theorem Wstar_not_monotoneOn (P : DMPrefs) {β l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) : ¬ MonotoneOn (fun σ => Wstar P β σ l) (Set.Icc 0 1) := by
  intro h
  have := h ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ (by norm_num : (1 / 2 : ℝ) ≤ 1)
  simp only [Wstar_one] at this
  linarith [Wstar_pos P h0 h1 hl0 hl1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)]

/-- Nosal and Rocheteau (2011), p. 44: `W*` is not monotone nonincreasing on `[0, 1]`. -/
theorem Wstar_not_antitoneOn (P : DMPrefs) {β l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) : ¬ AntitoneOn (fun σ => Wstar P β σ l) (Set.Icc 0 1) := by
  intro h
  have := h ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simp only [Wstar_zero] at this
  linarith [Wstar_pos P h0 h1 hl0 hl1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)]

/-- Nosal and Rocheteau (2011), p. 44: `W*` is continuous on `[0, 1]` (`β ∈ (0, 1)`,
`λ ∈ (0, 1)`). -/
theorem Wstar_continuousOn (P : DMPrefs) {β l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) : ContinuousOn (fun σ => Wstar P β σ l) (Set.Icc 0 1) := by
  intro σ hσ
  have hkc : ContinuousAt (fun s => kR β s l) σ := by
    unfold kR
    fun_prop
  have hqhat : ContinuousAt (fun s => P.qhat (kR β s l)) σ := by
    have hk0 := kR_nonneg h0.le hσ.2 hl1.le
    have hk1 := kR_lt_one h1 hσ.1 hσ.2 hl0.le hl1.le
    rcases hk0.lt_or_eq with hk | hk
    · exact ContinuousAt.comp (g := P.qhat) (f := fun s => kR β s l)
        (qhat_continuousAt_pos P hk hk1) hkc
    · have := qhat_continuousAt_zero P
      rw [hk] at this
      exact ContinuousAt.comp (g := P.qhat) (f := fun s => kR β s l) this hkc
  have hqRat : ContinuousAt (fun s => qR P β s l) σ := continuousAt_const.min hqhat
  have hqR : ContinuousWithinAt (fun s => qR P β s l) (Set.Icc 0 1) σ :=
    hqRat.continuousWithinAt
  have hS : ContinuousWithinAt (fun s => P.surplus (qR P β s l)) (Set.Icc 0 1) σ :=
    ContinuousWithinAt.comp (g := P.surplus) (f := fun s => qR P β s l)
      (P.surplus_continuousOn _ (qR_nonneg P β σ l)) hqR
      (fun s _ => Set.mem_Ici.mpr (qR_nonneg P β s l))
  exact (ebar_continuousOn hl0 hl1.le σ hσ).mul hS

/-- Nosal and Rocheteau (2011), p. 44: a welfare-maximising `σ° ∈ [0, 1]` exists. -/
theorem exists_isMaxOn_Wstar (P : DMPrefs) {β l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) : ∃ σ ∈ Set.Icc (0 : ℝ) 1, IsMaxOn (fun σ => Wstar P β σ l) (Set.Icc 0 1) σ :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (Wstar_continuousOn P h0 h1 hl0 hl1)

/-- Nosal and Rocheteau (2011), p. 44: `σ*`, the solution of
`c(q*) = β(1 − λ)(1 − σ*)u(q*)`, i.e. `σ* = 1 − [c(q*)/u(q*)]/[β(1 − λ)]`. -/
noncomputable def sigmaStar (P : DMPrefs) (β l : ℝ) : ℝ :=
  1 - P.c P.qstar / P.u P.qstar / (β * (1 - l))

/-- Nosal and Rocheteau (2011), p. 44: `σ*` solves `c(q*) = β(1 − λ)(1 − σ*)u(q*)`, uniquely
(`β > 0`, `λ < 1`). -/
theorem sigmaStar_iff (P : DMPrefs) {β l σ : ℝ} (h0 : 0 < β) (hl1 : l < 1) :
    P.c P.qstar = kR β σ l * P.u P.qstar ↔ σ = sigmaStar P β l := by
  have hu := P.u_pos P.qstar_pos
  have hK : 0 < β * (1 - l) := mul_pos h0 (by linarith)
  unfold kR sigmaStar
  rw [div_div, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 44: for `q = q*`, the repayment constraint
`c(q*) ≤ β(1 − λ)(1 − σ)u(q*)` holds iff `σ ≤ σ*` (`β > 0`, `λ < 1`). -/
theorem constraint_qstar_iff (P : DMPrefs) {β l σ : ℝ} (h0 : 0 < β) (hl1 : l < 1) :
    P.c P.qstar ≤ kR β σ l * P.u P.qstar ↔ σ ≤ sigmaStar P β l := by
  have hu := P.u_pos P.qstar_pos
  have hK : 0 < β * (1 - l) := mul_pos h0 (by linarith)
  unfold kR sigmaStar
  rw [div_div, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 44: `σ* < 1`. -/
theorem sigmaStar_lt_one (P : DMPrefs) {β l : ℝ} (h0 : 0 < β) (hl1 : l < 1) :
    sigmaStar P β l < 1 := by
  have hK : 0 < β * (1 - l) := mul_pos h0 (by linarith)
  unfold sigmaStar
  have := div_pos (div_pos (P.c_pos P.qstar_pos) (P.u_pos P.qstar_pos)) hK
  linarith

/-- Nosal and Rocheteau (2011), p. 44 (the book's implicit case): `σ* ≥ 0` iff
`c(q*) ≤ β(1 − λ)u(q*)`. -/
theorem sigmaStar_nonneg_iff (P : DMPrefs) {β l : ℝ} (h0 : 0 < β) (hl1 : l < 1) :
    0 ≤ sigmaStar P β l ↔ P.c P.qstar ≤ β * (1 - l) * P.u P.qstar := by
  rw [← constraint_qstar_iff P h0 hl1]
  unfold kR
  simp

/-- Nosal and Rocheteau (2011), p. 44: for `σ ∈ [0, σ*]` the constraint does not bind at `q*`:
`q(σ) = q*`. -/
theorem qR_eq_qstar (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) (hσ0 : 0 ≤ σ) (hσ : σ ≤ sigmaStar P β l) : qR P β σ l = P.qstar := by
  have hσ1 := hσ.trans_lt (sigmaStar_lt_one P h0 hl1)
  have h := (constraint_qstar_iff P h0 hl1).mpr hσ
  rw [eq_2_47_iff_le_qhat P h0 h1 hσ0 hσ1 hl0.le hl1] at h
  exact min_eq_left h

/-- Nosal and Rocheteau (2011), p. 44: for `σ ∈ (σ*, 1]` the constraint binds and `q(σ) < q*`:
`q(σ) = q̂(β(1 − λ)(1 − σ))`, `c(q(σ)) = β(1 − λ)(1 − σ)u(q(σ))`. -/
theorem qR_binds (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hσ : sigmaStar P β l < σ) :
    qR P β σ l < P.qstar ∧ P.c (qR P β σ l) = kR β σ l * P.u (qR P β σ l) := by
  rcases hσ1.lt_or_eq with hσ1 | hσ1
  · have hk := (kR_pos_iff h0 hσ1.le hl1.le).mpr ⟨hl1, hσ1⟩
    have hk1 := kR_lt_one h1 hσ0 hσ1.le hl0.le hl1.le
    have hroot := P.exists_root_of_le_one hk hk1.le
    have hn : ¬ P.c P.qstar ≤ kR β σ l * P.u P.qstar := by
      rw [constraint_qstar_iff P h0 hl1]
      exact not_le.mpr hσ
    rw [← P.qstar_le_qhat_iff hroot] at hn
    have hlt := not_le.mp hn
    have hq : qR P β σ l = P.qhat (kR β σ l) := min_eq_right hlt.le
    rw [hq]
    exact ⟨hlt, (P.qhat_spec hroot).2⟩
  · subst hσ1
    have hq0 : qR P β 1 l = 0 := by
      unfold qR
      rw [qhat_of_nonpos P (by simp [kR]), min_eq_right P.qstar_pos.le]
    rw [hq0, P.c_zero, P.u_zero, mul_zero]
    exact ⟨P.qstar_pos, rfl⟩

/-- Nosal and Rocheteau (2011), p. 44: on `[0, σ*]` welfare is `ē(σ)[u(q*) − c(q*)]`, strictly
increasing ("a planner would never choose `σ < σ*`"). -/
theorem Wstar_strictMonoOn (P : DMPrefs) {β l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) : StrictMonoOn (fun σ => Wstar P β σ l) (Set.Icc 0 (sigmaStar P β l)) := by
  intro a ha b hb hab
  have hs1 := sigmaStar_lt_one P h0 hl1
  simp only [Wstar]
  rw [qR_eq_qstar P h0 h1 hl0 hl1 ha.1 ha.2, qR_eq_qstar P h0 h1 hl0 hl1 hb.1 hb.2]
  exact mul_lt_mul_of_pos_right (ebar_strictMonoOn_sigma hl0 hl1.le ⟨ha.1, by linarith [ha.2]⟩
    ⟨hb.1, by linarith [hb.2]⟩ hab) P.surplus_qstar_pos

/-- Nosal and Rocheteau (2011), p. 44: for `σ ∈ [0, σ*]`, `W*(σ) ≤ W*(σ*)`. -/
theorem Wstar_le_sigmaStar (P : DMPrefs) {β σ l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) (hσ0 : 0 ≤ σ) (hσ : σ ≤ sigmaStar P β l) :
    Wstar P β σ l ≤ Wstar P β (sigmaStar P β l) l :=
  (Wstar_strictMonoOn P h0 h1 hl0 hl1).monotoneOn ⟨hσ0, hσ⟩ ⟨hσ0.trans hσ, le_rfl⟩ hσ

/-- Nosal and Rocheteau (2011), p. 44 ("a small increase of `σ` above `σ*` has a first-order
effect on the number of matches, but only a second-order effect on match surplus"): under
`DMPrefs.Smooth`, if `σ* ≥ 0` there is `σ ∈ (σ*, 1)` with `W*(σ) > W*(σ*)`. -/
theorem exists_Wstar_gt (P : DMPrefs) (hS : P.Smooth) {β l : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hl0 : 0 < l) (hl1 : l < 1) (hA : 0 ≤ sigmaStar P β l) :
    ∃ σ, sigmaStar P β l < σ ∧ σ < 1 ∧ Wstar P β (sigmaStar P β l) l < Wstar P β σ l := by
  set K := β * (1 - l) with hKdef
  have hK : 0 < K := mul_pos h0 (by linarith)
  set qs := P.qstar with hqs
  have hqs0 : 0 < qs := P.qstar_pos
  have hus : 0 < P.u qs := P.u_pos hqs0
  set u' := deriv P.u qs with hu'
  have hu : HasDerivAt P.u u' qs := (hS.u_differentiableAt qs hqs0).hasDerivAt
  have hc : HasDerivAt P.c u' qs := by
    have := (hS.c_differentiableAt qs hqs0).hasDerivAt
    rwa [← hS.deriv_u_qstar] at this
  have hu'pos : 0 < u' := hS.deriv_u_pos hqs0
  -- the binding `σ` as a function of `q`, and welfare along it
  have hg := hc.div hu hus.ne'
  have hsig := (hasDerivAt_const qs (1 : ℝ)).sub (hg.div_const K)
  have hD : sigmaStar P β l + l * (1 - sigmaStar P β l) ≠ 0 :=
    (ebar_denom_pos hA hl0 hl1.le).ne'
  have heb := hasDerivAt_ebar (l := l) hD
  have hsx : (fun q => (1 : ℝ) - P.c q / P.u q / K) qs = sigmaStar P β l := rfl
  rw [← hsx] at heb
  have hφ := (heb.comp qs hsig).mul (hu.sub hc)
  set φ' := l / (sigmaStar P β l + l * (1 - sigmaStar P β l)) ^ 2 *
      (0 - (u' * P.u qs - P.c qs * u') / P.u qs ^ 2 / K) * (P.u qs - P.c qs) +
    ((fun s => ebar s l) ∘ fun q => 1 - P.c q / P.u q / K) qs * (u' - u') with hφ'
  have hneg : φ' < 0 := by
    have hSs : 0 < P.u qs - P.c qs := P.surplus_qstar_pos
    have hg' : 0 < (u' * P.u qs - P.c qs * u') / P.u qs ^ 2 / K := by
      have : u' * P.u qs - P.c qs * u' = u' * (P.u qs - P.c qs) := by ring
      rw [this]
      positivity
    have hl2 : 0 < l / (sigmaStar P β l + l * (1 - sigmaStar P β l)) ^ 2 := by
      have := ebar_denom_pos hA hl0 hl1.le
      positivity
    rw [hφ', sub_self, mul_zero, add_zero, zero_sub, mul_neg, neg_mul]
    exact neg_neg_of_pos (mul_pos (mul_pos hl2 hg') hSs)
  have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp hφ).1
  have hev := hslope.eventually_lt_const hneg
  obtain ⟨q, hq_slope, hq⟩ := (hev.and (Ioo_mem_nhdsLT hqs0)).exists
  -- the corresponding `σ`
  set σ := 1 - P.c q / P.u q / K with hσdef
  have hq0 : 0 < q := hq.1
  have hqlt : q < qs := hq.2
  have hgq : P.c q / P.u q < P.c qs / P.u qs :=
    P.c_div_u_strictMonoOn (Set.mem_Ioi.mpr hq0) (Set.mem_Ioi.mpr hqs0) hqlt
  have hgq0 : 0 < P.c q / P.u q := div_pos (P.c_pos hq0) (P.u_pos hq0)
  have hσgt : sigmaStar P β l < σ := by
    simp only [hσdef, sigmaStar, ← hKdef, ← hqs]
    have := div_lt_div_of_pos_right hgq hK
    linarith
  have hσlt : σ < 1 := by
    have := div_pos hgq0 hK
    simp only [hσdef]
    linarith
  have hkσ : kR β σ l = P.c q / P.u q := by
    simp only [kR, hσdef]
    field_simp
    ring
  have hqR : qR P β σ l = q := by
    unfold qR
    rw [hkσ, ← P.eq_qhat hq0 ((P.c_eq_mul_u_iff hq0).mpr rfl)]
    exact min_eq_right hqlt.le
  have hqRs : qR P β (sigmaStar P β l) l = qs :=
    qR_eq_qstar P h0 h1 hl0 hl1 hA le_rfl
  refine ⟨σ, hσgt, hσlt, ?_⟩
  rw [slope_def_field] at hq_slope
  have hdiff : 0 < ((fun q => ((fun s => ebar s l) ∘ fun q => 1 - P.c q / P.u q / K) q *
      (P.u q - P.c q)) q - (fun q => ((fun s => ebar s l) ∘ fun q => 1 - P.c q / P.u q / K) q *
      (P.u q - P.c q)) qs) := by
    by_contra hle
    push Not at hle
    exact absurd hq_slope (not_lt.mpr (div_nonneg_of_nonpos hle (by linarith)))
  simp only [Function.comp_apply] at hdiff
  simp only [Wstar, hqR, hqRs, DMPrefs.surplus]
  rw [hsx.symm]
  linarith

/-- Nosal and Rocheteau (2011), p. 44: "the optimal `σ` would have the repayment constraint bind
and `q < q*`": under `DMPrefs.Smooth`, every maximiser `σ°` of `W*` on `[0, 1]` satisfies
`σ° > σ*`, `q(σ°) < q*` and `c(q(σ°)) = β(1 − λ)(1 − σ°)u(q(σ°))`; both when `σ* ∈ [0, 1)` and
in the case `σ* < 0` the book omits (`β ∈ (0, 1)`, `λ ∈ (0, 1)`). -/
theorem optimal_sigma_binds (P : DMPrefs) (hS : P.Smooth) {β l σo : ℝ} (h0 : 0 < β)
    (h1 : β < 1) (hl0 : 0 < l) (hl1 : l < 1) (hσo : σo ∈ Set.Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (fun σ => Wstar P β σ l) (Set.Icc 0 1) σo) :
    sigmaStar P β l < σo ∧ qR P β σo l < P.qstar ∧
      P.c (qR P β σo l) = kR β σo l * P.u (qR P β σo l) := by
  have hgt : sigmaStar P β l < σo := by
    by_cases hA : 0 ≤ sigmaStar P β l
    · obtain ⟨σ, hσgt, hσlt, hW⟩ := exists_Wstar_gt P hS h0 h1 hl0 hl1 hA
      by_contra hle
      push Not at hle
      have h2 : Wstar P β σ l ≤ Wstar P β σo l := hmax ⟨hA.trans hσgt.le, hσlt.le⟩
      have h3 := Wstar_le_sigmaStar P h0 h1 hl0 hl1 hσo.1 hle
      linarith
    · exact (not_le.mp hA).trans_le hσo.1
  exact ⟨hgt, qR_binds P h0 h1 hl0 hl1 hσo.1 hσo.2 hgt⟩

/-- Nosal and Rocheteau (2011), p. 44, the case the book omits: if `c(q*) > β(1 − λ)u(q*)` then
`σ* < 0` and the repayment constraint binds with `q(σ) < q*` for every `σ ∈ [0, 1]`. -/
theorem binds_everywhere_of_lt (P : DMPrefs) {β l : ℝ} (h0 : 0 < β) (h1 : β < 1) (hl0 : 0 < l)
    (hl1 : l < 1) (h : β * (1 - l) * P.u P.qstar < P.c P.qstar) :
    sigmaStar P β l < 0 ∧ ∀ σ ∈ Set.Icc (0 : ℝ) 1, qR P β σ l < P.qstar ∧
      P.c (qR P β σ l) = kR β σ l * P.u (qR P β σ l) := by
  have hneg : sigmaStar P β l < 0 := by
    by_contra hle
    exact absurd ((sigmaStar_nonneg_iff P h0 hl1).mp (not_lt.mp hle)) (not_le.mpr h)
  exact ⟨hneg, fun σ hσ => qR_binds P h0 h1 hl0 hl1 hσ.1 hσ.2 (hneg.trans_le hσ.1)⟩

/-- Nosal and Rocheteau (2011), p. 44, printed error: `σ*` need not lie in `[0, 1]`; with
`u = 2√q`, `c = q` (`q* = 1`), `β = λ = 1/2`, `σ* = −1`. -/
theorem printed_sigmaStar_not_mem :
    sigmaStar sqrtLinear (1 / 2) (1 / 2) = -1 ∧
      sigmaStar sqrtLinear (1 / 2) (1 / 2) ∉ Set.Icc (0 : ℝ) 1 := by
  have h : sigmaStar sqrtLinear (1 / 2) (1 / 2) = -1 := by
    unfold sigmaStar
    rw [sqrtLinear_qstar]
    change 1 - 1 / (2 * Real.sqrt 1) / (1 / 2 * (1 - 1 / 2)) = (-1 : ℝ)
    rw [Real.sqrt_one]
    norm_num
  refine ⟨h, ?_⟩
  rw [h]
  intro hm
  linarith [hm.1]

/-- Nosal and Rocheteau (2011), p. 44, instance: with `u = 2√q`, `c = q`, `β = 9/10`,
`λ = 1/10`, `σ* = 31/81`, a welfare-maximising `σ°` exists, and every one has `σ° > 31/81` and
`q(σ°) < q* = 1` with the constraint binding. -/
theorem sqrtLinear_optimal_sigma :
    sigmaStar sqrtLinear (9 / 10) (1 / 10) = 31 / 81 ∧
      (∃ σ ∈ Set.Icc (0 : ℝ) 1,
        IsMaxOn (fun σ => Wstar sqrtLinear (9 / 10) σ (1 / 10)) (Set.Icc 0 1) σ) ∧
      ∀ σo ∈ Set.Icc (0 : ℝ) 1,
        IsMaxOn (fun σ => Wstar sqrtLinear (9 / 10) σ (1 / 10)) (Set.Icc 0 1) σo →
          31 / 81 < σo ∧ qR sqrtLinear (9 / 10) σo (1 / 10) < 1 ∧
            sqrtLinear.c (qR sqrtLinear (9 / 10) σo (1 / 10)) =
              kR (9 / 10) σo (1 / 10) * sqrtLinear.u (qR sqrtLinear (9 / 10) σo (1 / 10)) := by
  have hs : sigmaStar sqrtLinear (9 / 10) (1 / 10) = 31 / 81 := by
    unfold sigmaStar
    rw [sqrtLinear_qstar]
    change 1 - 1 / (2 * Real.sqrt 1) / (9 / 10 * (1 - 1 / 10)) = (31 / 81 : ℝ)
    rw [Real.sqrt_one]
    norm_num
  refine ⟨hs, exists_isMaxOn_Wstar sqrtLinear (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), fun σo hσo hmax => ?_⟩
  have := optimal_sigma_binds sqrtLinear sqrtLinear_smooth (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hσo hmax
  rw [hs, sqrtLinear_qstar] at this
  exact this

end NosalRocheteau.PureCredit.OptimalSigma

set_option linter.style.longLine false
#print axioms NosalRocheteau.PureCredit.Commitment.buyerValue
#print axioms NosalRocheteau.PureCredit.Commitment.sellerValue
#print axioms NosalRocheteau.PureCredit.Commitment.eq_2_1_iff
#print axioms NosalRocheteau.PureCredit.Commitment.eq_2_2_iff
#print axioms NosalRocheteau.PureCredit.Commitment.eq_2_1_bounded
#print axioms NosalRocheteau.PureCredit.Commitment.buyerPC
#print axioms NosalRocheteau.PureCredit.Commitment.sellerPC
#print axioms NosalRocheteau.PureCredit.Commitment.AC
#print axioms NosalRocheteau.PureCredit.Commitment.mem_AC_iff
#print axioms NosalRocheteau.PureCredit.Commitment.snd_nonneg_of_mem_AC
#print axioms NosalRocheteau.PureCredit.Commitment.eq_2_5
#print axioms NosalRocheteau.PureCredit.Commitment.qstar_prod_subset_AC
#print axioms NosalRocheteau.PureCredit.Commitment.exists_qstar_mem_AC
#print axioms NosalRocheteau.PureCredit.Commitment.irFeasible_iff_mem_AC
#print axioms NosalRocheteau.PureCredit.Commitment.nash_mem_AC
#print axioms NosalRocheteau.PureCredit.Commitment.nash_isMaxOn_AC_iff
#print axioms NosalRocheteau.PureCredit.Commitment.nash_existsUnique_AC
#print axioms NosalRocheteau.PureCredit.Commitment.nash_buyer_surplus
#print axioms NosalRocheteau.PureCredit.Commitment.nash_seller_surplus
#print axioms NosalRocheteau.PureCredit.Commitment.nash_set_eq
#print axioms NosalRocheteau.PureCredit.Commitment.nash_payment_strictAntiOn
#print axioms NosalRocheteau.PureCredit.Commitment.nash_surplus_strictMono
#print axioms NosalRocheteau.PureCredit.Commitment.surplusPair
#print axioms NosalRocheteau.PureCredit.Commitment.bargaining_set_eq
#print axioms NosalRocheteau.PureCredit.Commitment.pareto_frontier_iff
#print axioms NosalRocheteau.PureCredit.Commitment.foc_2_48
#print axioms NosalRocheteau.PureCredit.Commitment.foc_2_49
#print axioms NosalRocheteau.PureCredit.Commitment.hasDerivAt_logNash_y
#print axioms NosalRocheteau.PureCredit.Commitment.hasDerivAt_logNash_q
#print axioms NosalRocheteau.PureCredit.Commitment.nash_focs
#print axioms NosalRocheteau.PureCredit.Commitment.focs_imp_nash
#print axioms NosalRocheteau.PureCredit.Commitment.nash_boundary_theta_one
#print axioms NosalRocheteau.PureCredit.Commitment.nash_boundary_theta_zero
#print axioms NosalRocheteau.PureCredit.Commitment.not_foc_2_49_theta_one
#print axioms NosalRocheteau.PureCredit.Commitment.sqrtLinear_nashPayment
#print axioms NosalRocheteau.PureCredit.Commitment.sqrtLinear_nash_focs
#print axioms NosalRocheteau.PureCredit.PublicRecord.sellerPartPR
#print axioms NosalRocheteau.PureCredit.PublicRecord.buyerPartPR
#print axioms NosalRocheteau.PureCredit.PublicRecord.buyerIC
#print axioms NosalRocheteau.PureCredit.PublicRecord.eq_2_21_imp_2_20
#print axioms NosalRocheteau.PureCredit.PublicRecord.eq_2_22
#print axioms NosalRocheteau.PureCredit.PublicRecord.eq_2_23
#print axioms NosalRocheteau.PureCredit.PublicRecord.APR
#print axioms NosalRocheteau.PureCredit.PublicRecord.mem_APR
#print axioms NosalRocheteau.PureCredit.PublicRecord.mem_APR_iff
#print axioms NosalRocheteau.PureCredit.PublicRecord.mem_APR_iff_commitment_pc
#print axioms NosalRocheteau.PureCredit.PublicRecord.values_nonneg_of_mem_APR
#print axioms NosalRocheteau.PureCredit.PublicRecord.u_sub_nonneg_of_eq_2_23
#print axioms NosalRocheteau.PureCredit.PublicRecord.not_eq_2_23_of_upper
#print axioms NosalRocheteau.PureCredit.PublicRecord.allocSet_ssubset
#print axioms NosalRocheteau.PureCredit.PublicRecord.APR_subset_AC
#print axioms NosalRocheteau.PureCredit.PublicRecord.APR_ssubset_AC
#print axioms NosalRocheteau.PureCredit.PublicRecord.APR_mono_sigma
#print axioms NosalRocheteau.PureCredit.PublicRecord.APR_ssubset_sigma
#print axioms NosalRocheteau.PureCredit.PublicRecord.APR_anti_r
#print axioms NosalRocheteau.PureCredit.PublicRecord.APR_ssubset_r
#print axioms NosalRocheteau.PureCredit.PublicRecord.eventually_mem_APR
#print axioms NosalRocheteau.PureCredit.PublicRecord.not_mem_APR_of_upper
#print axioms NosalRocheteau.PureCredit.PublicRecord.iUnion_APR
#print axioms NosalRocheteau.PureCredit.PublicRecord.iUnion_APR_ne_AC
#print axioms NosalRocheteau.PureCredit.PublicRecord.eq_2_25
#print axioms NosalRocheteau.PureCredit.PublicRecord.betaBar
#print axioms NosalRocheteau.PureCredit.PublicRecord.eq_2_25_iff_betaBar
#print axioms NosalRocheteau.PureCredit.PublicRecord.qstar_IF_iff_betaBar
#print axioms NosalRocheteau.PureCredit.PublicRecord.betaBar_mem_Ioo
#print axioms NosalRocheteau.PureCredit.PublicRecord.betaBar_strictAntiOn
#print axioms NosalRocheteau.PureCredit.PublicRecord.lt_qstar_of_lt_betaBar
#print axioms NosalRocheteau.PureCredit.PublicRecord.tioliSet
#print axioms NosalRocheteau.PureCredit.PublicRecord.tioliSol
#print axioms NosalRocheteau.PureCredit.PublicRecord.tioliSol_of_le
#print axioms NosalRocheteau.PureCredit.PublicRecord.tioliSol_of_lt
#print axioms NosalRocheteau.PureCredit.PublicRecord.tioliSet_eq_empty
#print axioms NosalRocheteau.PureCredit.PublicRecord.tioli_solution
#print axioms NosalRocheteau.PureCredit.PublicRecord.tioli_isMaxOn_iff
#print axioms NosalRocheteau.PureCredit.PublicRecord.tioliSol_snd
#print axioms NosalRocheteau.PureCredit.PublicRecord.tioliSol_fst_eq_qstar_iff
#print axioms NosalRocheteau.PureCredit.PublicRecord.IsTioliEq
#print axioms NosalRocheteau.PureCredit.PublicRecord.isTioliEq_sellerValue
#print axioms NosalRocheteau.PureCredit.PublicRecord.isTioliEq_buyerValue
#print axioms NosalRocheteau.PureCredit.PublicRecord.key_eq
#print axioms NosalRocheteau.PureCredit.PublicRecord.tioli_condition_iff_2_25
#print axioms NosalRocheteau.PureCredit.PublicRecord.VbStar
#print axioms NosalRocheteau.PureCredit.PublicRecord.VbE
#print axioms NosalRocheteau.PureCredit.PublicRecord.isTioliEq_VbStar
#print axioms NosalRocheteau.PureCredit.PublicRecord.isTioliEq_VbE
#print axioms NosalRocheteau.PureCredit.PublicRecord.autarky_isTioliEq
#print axioms NosalRocheteau.PureCredit.PublicRecord.isTioliEq_iff
#print axioms NosalRocheteau.PureCredit.PublicRecord.credit_eq_unique
#print axioms NosalRocheteau.PureCredit.PublicRecord.tioli_efficient_iff
#print axioms NosalRocheteau.PureCredit.PublicRecord.qe
#print axioms NosalRocheteau.PureCredit.PublicRecord.qe_eq_qstar_iff
#print axioms NosalRocheteau.PureCredit.PublicRecord.qe_eq_qhat
#print axioms NosalRocheteau.PureCredit.PublicRecord.isTioliEq_fst_eq_qe
#print axioms NosalRocheteau.PureCredit.PublicRecord.roots_eq
#print axioms NosalRocheteau.PureCredit.PublicRecord.qhat_strictMonoOn_sigma
#print axioms NosalRocheteau.PureCredit.PublicRecord.qhat_strictAntiOn_r
#print axioms NosalRocheteau.PureCredit.PublicRecord.qe_monotoneOn_sigma
#print axioms NosalRocheteau.PureCredit.PublicRecord.qe_antitoneOn_r
#print axioms NosalRocheteau.PureCredit.PublicRecord.autarky_only_allocation
#print axioms NosalRocheteau.PureCredit.PublicRecord.sqrtLinear_u_qstar
#print axioms NosalRocheteau.PureCredit.PublicRecord.sqrtLinear_c_qstar
#print axioms NosalRocheteau.PureCredit.PublicRecord.sqrtLinear_betaBar
#print axioms NosalRocheteau.PureCredit.PublicRecord.sqrtLinear_qhat
#print axioms NosalRocheteau.PureCredit.PublicRecord.rate_one_third
#print axioms NosalRocheteau.PureCredit.PublicRecord.rate_nine_tenths
#print axioms NosalRocheteau.PureCredit.PublicRecord.sqrtLinear_inefficient
#print axioms NosalRocheteau.PureCredit.PublicRecord.sqrtLinear_efficient
#print axioms NosalRocheteau.PureCredit.Default.eq_2_9_iff
#print axioms NosalRocheteau.PureCredit.Default.eq_2_10_iff
#print axioms NosalRocheteau.PureCredit.Default.ADelta
#print axioms NosalRocheteau.PureCredit.Default.mem_ADelta_iff
#print axioms NosalRocheteau.PureCredit.Default.default_rescale_bijOn
#print axioms NosalRocheteau.PureCredit.Default.fst_image_ADelta
#print axioms NosalRocheteau.PureCredit.Default.ADeltaBdd
#print axioms NosalRocheteau.PureCredit.Default.rescale_ADeltaBdd
#print axioms NosalRocheteau.PureCredit.Default.rescale_ADeltaBdd_mono
#print axioms NosalRocheteau.PureCredit.Default.qstar_mem_ADeltaBdd_iff
#print axioms NosalRocheteau.PureCredit.Default.bounded_default_reduces
#print axioms NosalRocheteau.PureCredit.Default.fst_le_cinv_of_mem_ADeltaBdd
#print axioms NosalRocheteau.PureCredit.Default.tendsto_cinv_mul
#print axioms NosalRocheteau.PureCredit.Default.dbar
#print axioms NosalRocheteau.PureCredit.Default.dbar_pos_le
#print axioms NosalRocheteau.PureCredit.Default.eq_2_11_iff
#print axioms NosalRocheteau.PureCredit.Default.eq_2_12_iff
#print axioms NosalRocheteau.PureCredit.Default.eq_2_13
#print axioms NosalRocheteau.PureCredit.Default.eq_2_14
#print axioms NosalRocheteau.PureCredit.Default.prefers
#print axioms NosalRocheteau.PureCredit.Default.pooling_IC_auto
#print axioms NosalRocheteau.PureCredit.Default.eq_2_13_H_imp_L
#print axioms NosalRocheteau.PureCredit.Default.AP
#print axioms NosalRocheteau.PureCredit.Default.pooling_iff
#print axioms NosalRocheteau.PureCredit.Default.poolingFactor_eq
#print axioms NosalRocheteau.PureCredit.Default.pooling_efficient_iff
#print axioms NosalRocheteau.PureCredit.Default.pooling_efficient_of_eq
#print axioms NosalRocheteau.PureCredit.Default.poolingFactor_ratio
#print axioms NosalRocheteau.PureCredit.Default.poolingFactor_strictAntiOn
#print axioms NosalRocheteau.PureCredit.Default.APscaled
#print axioms NosalRocheteau.PureCredit.Default.rescale_AP_eq
#print axioms NosalRocheteau.PureCredit.Default.APscaled_mono
#print axioms NosalRocheteau.PureCredit.Default.SepIF
#print axioms NosalRocheteau.PureCredit.Default.eq_2_17
#print axioms NosalRocheteau.PureCredit.Default.eq_2_18
#print axioms NosalRocheteau.PureCredit.Default.sepIF_iff
#print axioms NosalRocheteau.PureCredit.Default.separating_order
#print axioms NosalRocheteau.PureCredit.Default.separating_strict
#print axioms NosalRocheteau.PureCredit.Default.separating_not_strict_deltaL_zero
#print axioms NosalRocheteau.PureCredit.Default.separating_not_efficient
#print axioms NosalRocheteau.PureCredit.Default.separating_shutdown
#print axioms NosalRocheteau.PureCredit.Default.no_shutdown_without_bound
#print axioms NosalRocheteau.PureCredit.Default.sqrtLinear_separating
#print axioms NosalRocheteau.PureCredit.Default.sqrtLinear_pooling
#print axioms NosalRocheteau.PureCredit.Partnership.eNext
#print axioms NosalRocheteau.PureCredit.Partnership.eNext_eq
#print axioms NosalRocheteau.PureCredit.Partnership.ebar
#print axioms NosalRocheteau.PureCredit.Partnership.ebar_denom_eq
#print axioms NosalRocheteau.PureCredit.Partnership.ebar_denom_pos
#print axioms NosalRocheteau.PureCredit.Partnership.eNext_eq_self_iff
#print axioms NosalRocheteau.PureCredit.Partnership.steady_state_existsUnique
#print axioms NosalRocheteau.PureCredit.Partnership.ePath_eq
#print axioms NosalRocheteau.PureCredit.Partnership.tendsto_ePath
#print axioms NosalRocheteau.PureCredit.Partnership.ebar_nonneg
#print axioms NosalRocheteau.PureCredit.Partnership.ebar_pos
#print axioms NosalRocheteau.PureCredit.Partnership.ebar_le_one
#print axioms NosalRocheteau.PureCredit.Partnership.ebar_zero
#print axioms NosalRocheteau.PureCredit.Partnership.ebar_one
#print axioms NosalRocheteau.PureCredit.Partnership.ebar_strictMonoOn_sigma
#print axioms NosalRocheteau.PureCredit.Partnership.ebar_strictAntiOn_l
#print axioms NosalRocheteau.PureCredit.Partnership.hasDerivAt_ebar
#print axioms NosalRocheteau.PureCredit.Partnership.ebar_continuousOn
#print axioms NosalRocheteau.PureCredit.Partnership.pdet
#print axioms NosalRocheteau.PureCredit.Partnership.pdet_eq_book
#print axioms NosalRocheteau.PureCredit.Partnership.pdet_mem_Ioo
#print axioms NosalRocheteau.PureCredit.Partnership.pmat
#print axioms NosalRocheteau.PureCredit.Partnership.padj
#print axioms NosalRocheteau.PureCredit.Partnership.pmat_det
#print axioms NosalRocheteau.PureCredit.Partnership.pmat_mul_padj
#print axioms NosalRocheteau.PureCredit.Partnership.pmat_inv
#print axioms NosalRocheteau.PureCredit.Partnership.pmat_mulVec_iff
#print axioms NosalRocheteau.PureCredit.Partnership.valE
#print axioms NosalRocheteau.PureCredit.Partnership.valU
#print axioms NosalRocheteau.PureCredit.Partnership.padj_solution
#print axioms NosalRocheteau.PureCredit.Partnership.buyer_values_iff
#print axioms NosalRocheteau.PureCredit.Partnership.seller_values_iff
#print axioms NosalRocheteau.PureCredit.Partnership.values_existsUnique
#print axioms NosalRocheteau.PureCredit.Reputation.kR
#print axioms NosalRocheteau.PureCredit.Reputation.den_eq_one_sub_kR
#print axioms NosalRocheteau.PureCredit.Reputation.kR_nonneg
#print axioms NosalRocheteau.PureCredit.Reputation.kR_lt_one
#print axioms NosalRocheteau.PureCredit.Reputation.kR_pos_iff
#print axioms NosalRocheteau.PureCredit.Reputation.den_pos
#print axioms NosalRocheteau.PureCredit.Reputation.valE_sub_valU
#print axioms NosalRocheteau.PureCredit.Reputation.valE_sub_beta_valU
#print axioms NosalRocheteau.PureCredit.Reputation.eq_2_43
#print axioms NosalRocheteau.PureCredit.Reputation.eq_2_44
#print axioms NosalRocheteau.PureCredit.Reputation.participation_iff
#print axioms NosalRocheteau.PureCredit.Reputation.continuation_iff
#print axioms NosalRocheteau.PureCredit.Reputation.continuation_of_sigma_one
#print axioms NosalRocheteau.PureCredit.Reputation.part_of_cont_of_nonneg
#print axioms NosalRocheteau.PureCredit.Reputation.part_of_cont
#print axioms NosalRocheteau.PureCredit.Reputation.printed_cont_imp_part_false
#print axioms NosalRocheteau.PureCredit.Reputation.cont_iff_surplus_nonneg
#print axioms NosalRocheteau.PureCredit.Reputation.printed_p42_typo_false
#print axioms NosalRocheteau.PureCredit.Reputation.repay_iff_diff
#print axioms NosalRocheteau.PureCredit.Reputation.repay_iff
#print axioms NosalRocheteau.PureCredit.Reputation.IncentiveFeasible
#print axioms NosalRocheteau.PureCredit.Reputation.AR
#print axioms NosalRocheteau.PureCredit.Reputation.incentiveFeasible_iff
#print axioms NosalRocheteau.PureCredit.Reputation.AR_eq_setOf
#print axioms NosalRocheteau.PureCredit.Reputation.kR_strictMono_beta
#print axioms NosalRocheteau.PureCredit.Reputation.kR_strictAnti_l
#print axioms NosalRocheteau.PureCredit.Reputation.kR_strictAnti_sigma
#print axioms NosalRocheteau.PureCredit.Reputation.limit_strictMonoOn_q
#print axioms NosalRocheteau.PureCredit.Reputation.AR_mono_beta
#print axioms NosalRocheteau.PureCredit.Reputation.AR_anti_l
#print axioms NosalRocheteau.PureCredit.Reputation.AR_anti_sigma
#print axioms NosalRocheteau.PureCredit.Reputation.AR_eq_singleton
#print axioms NosalRocheteau.PureCredit.Reputation.zero_mem_AR
#print axioms NosalRocheteau.PureCredit.Reputation.printed_AR_empty_false
#print axioms NosalRocheteau.PureCredit.Reputation.singleton_ssubset_AR_iff
#print axioms NosalRocheteau.PureCredit.Reputation.eq_2_47
#print axioms NosalRocheteau.PureCredit.Reputation.eq_2_47_iff_le_qhat
#print axioms NosalRocheteau.PureCredit.Reputation.eq_2_47_mono
#print axioms NosalRocheteau.PureCredit.OptimalSigma.qhat_of_nonpos
#print axioms NosalRocheteau.PureCredit.OptimalSigma.qhat_nonneg
#print axioms NosalRocheteau.PureCredit.OptimalSigma.qhat_lt_qbar
#print axioms NosalRocheteau.PureCredit.OptimalSigma.qhat_c_div_u
#print axioms NosalRocheteau.PureCredit.OptimalSigma.qhat_continuousAt_pos
#print axioms NosalRocheteau.PureCredit.OptimalSigma.qhat_continuousAt_zero
#print axioms NosalRocheteau.PureCredit.OptimalSigma.qR
#print axioms NosalRocheteau.PureCredit.OptimalSigma.Wstar
#print axioms NosalRocheteau.PureCredit.OptimalSigma.qR_nonneg
#print axioms NosalRocheteau.PureCredit.OptimalSigma.surplus_le_surplus_min
#print axioms NosalRocheteau.PureCredit.OptimalSigma.isGreatest_Wstar
#print axioms NosalRocheteau.PureCredit.OptimalSigma.Wstar_eq_sSup
#print axioms NosalRocheteau.PureCredit.OptimalSigma.Wstar_zero
#print axioms NosalRocheteau.PureCredit.OptimalSigma.Wstar_one
#print axioms NosalRocheteau.PureCredit.OptimalSigma.Wstar_pos
#print axioms NosalRocheteau.PureCredit.OptimalSigma.Wstar_not_monotoneOn
#print axioms NosalRocheteau.PureCredit.OptimalSigma.Wstar_not_antitoneOn
#print axioms NosalRocheteau.PureCredit.OptimalSigma.Wstar_continuousOn
#print axioms NosalRocheteau.PureCredit.OptimalSigma.exists_isMaxOn_Wstar
#print axioms NosalRocheteau.PureCredit.OptimalSigma.sigmaStar
#print axioms NosalRocheteau.PureCredit.OptimalSigma.sigmaStar_iff
#print axioms NosalRocheteau.PureCredit.OptimalSigma.constraint_qstar_iff
#print axioms NosalRocheteau.PureCredit.OptimalSigma.sigmaStar_lt_one
#print axioms NosalRocheteau.PureCredit.OptimalSigma.sigmaStar_nonneg_iff
#print axioms NosalRocheteau.PureCredit.OptimalSigma.qR_eq_qstar
#print axioms NosalRocheteau.PureCredit.OptimalSigma.qR_binds
#print axioms NosalRocheteau.PureCredit.OptimalSigma.Wstar_strictMonoOn
#print axioms NosalRocheteau.PureCredit.OptimalSigma.Wstar_le_sigmaStar
#print axioms NosalRocheteau.PureCredit.OptimalSigma.exists_Wstar_gt
#print axioms NosalRocheteau.PureCredit.OptimalSigma.optimal_sigma_binds
#print axioms NosalRocheteau.PureCredit.OptimalSigma.binds_everywhere_of_lt
#print axioms NosalRocheteau.PureCredit.OptimalSigma.printed_sigmaStar_not_mem
#print axioms NosalRocheteau.PureCredit.OptimalSigma.sqrtLinear_optimal_sigma
