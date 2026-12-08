/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NREnvironment.Allocations
import NREnvironment.Bargaining
import NREnvironment.Env
import NREnvironment.Examples
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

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
