import NREnvironment.Prefs
import NREnvironment.Examples
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Frictionless settlement

Nosal and Rocheteau (2011), Chapter 9 "Money, Negotiable Debt, and Settlement", Sections 9.1–9.2,
pp. 229–236, and the first part of the appendix, eqs. (9.31)–(9.38), pp. 248–249.

Buyers live one period. Early producers buy money in CM1 and spend it all in the DM under a
take-it-or-leave-it offer, `q^m = c⁻¹(φ₂ m)` (9.2)–(9.3); their CM1 problem (9.4) is concave and
has the first-order condition `u'(q^m)/c'(q^m) = φ₁/φ₂` (9.5) (`cm1_isMaxOn_iff`). Late producers
issue an IOU `b` valued by the seller at `φ₁`; their problem (9.8)–(9.9) gives
`u'(q^b)/c'(q^b) = φ₂/φ₁` (9.10) (`late_isMaxOn_iff`, stated for a general creditor valuation so
that §9.3–9.4 reuse it). Sellers spend their money in CM2 or the next CM1, so CM2 clears only if
`φ₁ ≤ φ₂` and then (9.12) holds (`eq_912_of_choice`).

The equilibrium (`FrictionlessEqm`) is stated for an arbitrary marginal-rate function `R` (the
book's `u'/c'`) and cost `c`; for preferences `P` it is used with `R = mrs P = u'/c'`. The efficient
tuple `(q*, q*, c(q*)/2M, c(q*)/2M, 2M)` is an equilibrium (`efficient_isEqm`), and it is the only
one with `φ₁ = φ₂` (`eqm_of_phi_eq`). Uniqueness of the frictionless equilibrium is NOT automatic:
* for `u = 2√q`, `c = q` it holds, with the appendix closed form (9.31)–(9.38)
  (`sqrt_closed_form_iff`, `sqrtLinear_eqm_iff`);
* more generally, with `c(q) = q` and constant relative risk aversion `u'(q) = q^(−η)`, it holds
  for every `η > 0`, `η ≠ 2` (`crra_frictionlessUnique`), in particular for the power family of
  the core (`powerPrefs_eqm_iff`);
* for `η = 2` there is a continuum of equilibria with `φ₁ < φ₂` (`crra_two_eqm`,
  `crra_two_not_unique`, `crra_two_eqm_infinite`), so the book's "for some specifications" is a
  genuine restriction (the hypothesis (H) of §9.3, `FrictionlessUnique`).

Ch 4's take-it-or-leave-it offer `min(q*, c⁻¹(z))` is not used: a Ch 9 buyer dies at the end of
the period and so spends all his money (the book's (9.3) as an equality).
-/

namespace NosalRocheteau.Settlement.Frictionless

open Filter Topology NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples

/-- Nosal and Rocheteau (2011), eqs. (9.5), (9.10), pp. 234–235: the marginal rate
`u'(q)/c'(q)` of the preferences `P`. -/
noncomputable def mrs (P : DMPrefs) (q : ℝ) : ℝ := deriv P.u q / deriv P.c q

/-- Nosal and Rocheteau (2011), p. 234 (the first-order conditions (9.5), (9.10)): a concave
function on `[0, ∞)` with derivative f' at an interior point `x` is maximised at `x` iff
`f' = 0`. -/
theorem isMaxOn_iff_hasDerivAt_zero {f : ℝ → ℝ} {f' x : ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hx : 0 < x) (hd : HasDerivAt f f' x) : IsMaxOn f (Set.Ici 0) x ↔ f' = 0 := by
  constructor
  · intro hmax
    exact (hmax.isLocalMax (Ici_mem_nhds hx)).hasDerivAt_eq_zero hd
  · rintro rfl
    rw [isMaxOn_iff]
    intro y (hy : 0 ≤ y)
    rcases lt_trichotomy y x with h | h | h
    · have hs := hf.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hx.le) h hd
      rw [slope_def_field] at hs
      have := (le_div_iff₀ (sub_pos.mpr h)).mp hs
      linarith
    · rw [h]
    · have hs := hf.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hy) h hd
      rw [slope_def_field] at hs
      have := (div_le_iff₀ (sub_pos.mpr h)).mp hs
      linarith

/-! ### The marginal rate `u'/c'` and `q*` -/

/-- Nosal and Rocheteau (2011), p. 234: above `q*`, `u'(q) < c'(q)` (the surplus is strictly
concave with its maximum at `q*`). -/
theorem deriv_u_lt_deriv_c {P : DMPrefs} (hS : P.Smooth) {q : ℝ} (hq : P.qstar < q) :
    deriv P.u q < deriv P.c q := by
  have hq0 : 0 < q := P.qstar_pos.trans hq
  have hd : HasDerivAt P.surplus (deriv P.u q - deriv P.c q) q :=
    (hS.u_differentiableAt q hq0).hasDerivAt.sub (hS.c_differentiableAt q hq0).hasDerivAt
  have hs := P.surplus_strictConcaveOn.concaveOn.le_slope_of_hasDerivAt
    (Set.mem_Ici.mpr P.qstar_pos.le) (Set.mem_Ici.mpr hq0.le) hq hd
  rw [slope_def_field] at hs
  have hlt := P.surplus_lt_qstar hq0.le hq.ne'
  have : (P.surplus q - P.surplus P.qstar) / (q - P.qstar) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith

/-- Nosal and Rocheteau (2011), p. 234: below `q*`, `u'(q) > c'(q)`. -/
theorem deriv_c_lt_deriv_u {P : DMPrefs} (hS : P.Smooth) {q : ℝ} (hq0 : 0 < q)
    (hq : q < P.qstar) : deriv P.c q < deriv P.u q := by
  have hd : HasDerivAt P.surplus (deriv P.u q - deriv P.c q) q :=
    (hS.u_differentiableAt q hq0).hasDerivAt.sub (hS.c_differentiableAt q hq0).hasDerivAt
  have hs := P.surplus_strictConcaveOn.concaveOn.slope_le_of_hasDerivAt
    (Set.mem_Ici.mpr hq0.le) (Set.mem_Ici.mpr P.qstar_pos.le) hq hd
  rw [slope_def_field] at hs
  have hlt := P.surplus_lt_qstar hq0.le hq.ne
  have : 0 < (P.surplus P.qstar - P.surplus q) / (P.qstar - q) :=
    div_pos (by linarith) (by linarith)
  linarith

/-- Nosal and Rocheteau (2011), p. 234 (after (9.5)): for `q > 0`, `u'(q)/c'(q) = 1` iff
`q = q*`. -/
theorem mrs_eq_one_iff {P : DMPrefs} (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    mrs P q = 1 ↔ q = P.qstar := by
  rw [mrs, div_eq_one_iff_eq (hS.deriv_c_pos hq).ne']
  exact hS.deriv_eq_iff hq

/-- Nosal and Rocheteau (2011), p. 234 (after (9.5)): for `q > 0`, `u'(q)/c'(q) < 1` iff
`q > q*`. -/
theorem mrs_lt_one_iff {P : DMPrefs} (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    mrs P q < 1 ↔ P.qstar < q := by
  rw [mrs, div_lt_one (hS.deriv_c_pos hq)]
  constructor
  · intro h
    by_contra hle
    rcases (not_lt.mp hle).lt_or_eq with hlt | heq
    · exact absurd h (not_lt.mpr (deriv_c_lt_deriv_u hS hq hlt).le)
    · have := (hS.deriv_eq_iff hq).mpr heq
      linarith
  · exact deriv_u_lt_deriv_c hS

/-- Nosal and Rocheteau (2011), p. 235 (after (9.10)): for `q > 0`, `u'(q)/c'(q) > 1` iff
`q < q*`. -/
theorem one_lt_mrs_iff {P : DMPrefs} (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    1 < mrs P q ↔ q < P.qstar := by
  rw [mrs, one_lt_div (hS.deriv_c_pos hq)]
  constructor
  · intro h
    by_contra hle
    rcases (not_lt.mp hle).lt_or_eq with hlt | heq
    · exact absurd h (not_lt.mpr (deriv_u_lt_deriv_c hS hlt).le)
    · have := (hS.deriv_eq_iff hq).mpr heq.symm
      linarith
  · exact deriv_c_lt_deriv_u hS hq

/-! ### The early producer: (9.1)–(9.7) -/

/-- Nosal and Rocheteau (2011), eqs. (9.2)–(9.3), p. 234: the take-it-or-leave-it offer of an
early buyer holding `m`, subject to the seller's participation `c(q) ≤ φ₂ m` (9.1), is
`q^m = c⁻¹(φ₂ m)`: it maximises `u` on the participation set. -/
theorem early_offer_isMaxOn (P : DMPrefs) {φ2 m : ℝ} (hz : 0 ≤ φ2 * m) :
    P.cinv (φ2 * m) ∈ {q | 0 ≤ q ∧ P.c q ≤ φ2 * m} ∧
      IsMaxOn P.u {q | 0 ≤ q ∧ P.c q ≤ φ2 * m} (P.cinv (φ2 * m)) := by
  refine ⟨⟨P.cinv_nonneg _, (P.c_cinv hz).le⟩, ?_⟩
  rw [isMaxOn_iff]
  rintro q ⟨hq, hc⟩
  have hle : q ≤ P.cinv (φ2 * m) := by
    by_contra hlt
    have := (P.cinv_lt_iff hz hq).mp (not_le.mp hlt)
    linarith
  exact P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr (P.cinv_nonneg _)) hle

/-- Nosal and Rocheteau (2011), eqs. (9.2)–(9.3), p. 234: the offer is unique, and the buyer
spends all his money: `c(q^m) = φ₂ m`. -/
theorem early_offer_unique (P : DMPrefs) {φ2 m q : ℝ} (hz : 0 ≤ φ2 * m) (hq : 0 ≤ q)
    (hc : P.c q ≤ φ2 * m) (hmax : P.u (P.cinv (φ2 * m)) ≤ P.u q) :
    q = P.cinv (φ2 * m) ∧ P.c q = φ2 * m := by
  have hle : q ≤ P.cinv (φ2 * m) := by
    by_contra hlt
    have := (P.cinv_lt_iff hz hq).mp (not_le.mp hlt)
    linarith
  have heq : q = P.cinv (φ2 * m) := by
    by_contra hne
    have := P.u_strictMonoOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr (P.cinv_nonneg _))
      (lt_of_le_of_ne hle hne)
    linarith
  exact ⟨heq, by rw [heq, P.c_cinv hz]⟩

/-- Nosal and Rocheteau (2011), p. 234: a seller with money chooses how much `s ∈ [0, m]` to
spend in CM2 at value `a` per dollar, keeping the rest at value `v` per dollar: `s = m` if
`a > v`, `s = 0` if `a < v`, anything if `a = v`. -/
theorem seller_choice_iff {a v m s : ℝ} (hm : 0 < m) (hs : s ∈ Set.Icc 0 m) :
    IsMaxOn (fun x => a * x + v * (m - x)) (Set.Icc 0 m) s ↔
      (v < a ∧ s = m) ∨ (a < v ∧ s = 0) ∨ a = v := by
  obtain ⟨hs0, hsm⟩ := hs
  rw [isMaxOn_iff]
  constructor
  · intro h
    rcases lt_trichotomy v a with hva | hva | hva
    · refine Or.inl ⟨hva, ?_⟩
      have := h m ⟨hm.le, le_rfl⟩
      by_contra hne
      have hlt : s < m := lt_of_le_of_ne hsm hne
      nlinarith
    · exact Or.inr (Or.inr hva.symm)
    · refine Or.inr (Or.inl ⟨hva, ?_⟩)
      have := h 0 ⟨le_rfl, hm.le⟩
      by_contra hne
      have hlt : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hne)
      nlinarith
  · rintro (⟨hva, rfl⟩ | ⟨hva, rfl⟩ | rfl) x ⟨hx0, hxm⟩
    · nlinarith
    · nlinarith
    · nlinarith

/-- Nosal and Rocheteau (2011), p. 234: "`max(φ₁, φ₂) = φ₂`". If sellers holding `2M` each choose
their CM2 spending `s` optimally and the CM2 clears (`b/2 = s/2`) with a positive debt `b`, then
`φ₁ ≤ φ₂`. -/
theorem phi1_le_phi2_of_choice {φ1 φ2 M b s : ℝ} (hM : 0 < M) (hs : s ∈ Set.Icc 0 (2 * M))
    (hmax : IsMaxOn (fun x => φ2 * x + φ1 * (2 * M - x)) (Set.Icc 0 (2 * M)) s)
    (hclear : b / 2 = s / 2) (hb : 0 < b) : φ1 ≤ φ2 := by
  rcases (seller_choice_iff (by linarith) hs).mp hmax with ⟨h, _⟩ | ⟨_, h⟩ | h
  · exact h.le
  · linarith
  · exact h.symm.le

/-- Nosal and Rocheteau (2011), eq. (9.1), p. 234: given `max(φ₁, φ₂) = φ₂`, the seller's
participation constraint `−c(q^m) + max(φ₁, φ₂) m ≥ 0` is `−c(q^m) + φ₂ m ≥ 0`. -/
theorem eq_91_iff {φ1 φ2 m cq : ℝ} (h : φ1 ≤ φ2) :
    0 ≤ -cq + max φ1 φ2 * m ↔ 0 ≤ -cq + φ2 * m := by
  rw [max_eq_right h]

/-- Nosal and Rocheteau (2011), eq. (9.12), p. 236: the CM2 clearing condition follows from the
sellers' optimal spending and `b/2 = s/2`: `b = 2M` if `φ₂ > φ₁`, `b ≤ 2M` if `φ₂ = φ₁`. -/
theorem eq_912_of_choice {φ1 φ2 M b s : ℝ} (hM : 0 < M) (hs : s ∈ Set.Icc 0 (2 * M))
    (hmax : IsMaxOn (fun x => φ2 * x + φ1 * (2 * M - x)) (Set.Icc 0 (2 * M)) s)
    (hclear : b / 2 = s / 2) (hb : 0 < b) :
    (φ1 < φ2 ∧ b = 2 * M) ∨ (φ2 = φ1 ∧ b ≤ 2 * M) := by
  rcases (seller_choice_iff (by linarith) hs).mp hmax with ⟨h, h'⟩ | ⟨_, h'⟩ | h
  · exact Or.inl ⟨h, by linarith⟩
  · linarith
  · exact Or.inr ⟨h, by linarith [hs.2]⟩

/-- Nosal and Rocheteau (2011), eqs. (9.4)–(9.5), p. 234: the early buyer's CM1 problem
`max_m −φ₁ m + u(c⁻¹(φ₂ m))` is concave, and an interior `m > 0` solves it iff
`u'(q^m)/c'(q^m) = φ₁/φ₂` with `q^m = c⁻¹(φ₂ m)`. -/
theorem cm1_isMaxOn_iff {P : DMPrefs} (hS : P.Smooth) {φ1 φ2 m : ℝ} (hφ2 : 0 < φ2)
    (hm : 0 < m) :
    IsMaxOn (fun x => -φ1 * x + P.u (P.cinv (φ2 * x))) (Set.Ici 0) m ↔
      mrs P (P.cinv (φ2 * m)) = φ1 / φ2 := by
  have hg := P.u_cinv_strictConcaveOn.concaveOn
  have hconc : ConcaveOn ℝ (Set.Ici 0) (fun x => -φ1 * x + P.u (P.cinv (φ2 * x))) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hx' : φ2 * x ∈ Set.Ici (0 : ℝ) :=
      Set.mem_Ici.mpr (mul_nonneg hφ2.le (Set.mem_Ici.mp hx))
    have hy' : φ2 * y ∈ Set.Ici (0 : ℝ) :=
      Set.mem_Ici.mpr (mul_nonneg hφ2.le (Set.mem_Ici.mp hy))
    have h := hg.2 hx' hy' ha hb hab
    simp only [smul_eq_mul] at h ⊢
    have e : a * (φ2 * x) + b * (φ2 * y) = φ2 * (a * x + b * y) := by ring
    rw [e] at h
    linarith
  have hy : 0 < φ2 * m := mul_pos hφ2 hm
  have h1 := (hS.hasDerivAt_u_cinv hy).comp m ((hasDerivAt_id' m).const_mul φ2)
  have h2 : HasDerivAt (fun x => -φ1 * x + P.u (P.cinv (φ2 * x)))
      (-φ1 * 1 + deriv P.u (P.cinv (φ2 * m)) / deriv P.c (P.cinv (φ2 * m)) * (φ2 * 1)) m :=
    ((hasDerivAt_id' m).const_mul (-φ1)).add h1
  have hd : HasDerivAt (fun x => -φ1 * x + P.u (P.cinv (φ2 * x)))
      (-φ1 + φ2 * mrs P (P.cinv (φ2 * m))) m := by
    refine h2.congr_deriv ?_
    simp only [mrs]
    ring
  rw [isMaxOn_iff_hasDerivAt_zero hconc hm hd, eq_div_iff hφ2.ne']
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), eq. (9.6), p. 234: the early buyer's money demand
`m = c(q^m)/φ₂`, from `c(q^m) = φ₂ m`. -/
theorem eq_96 {c : ℝ → ℝ} {φ2 m q : ℝ} (hφ2 : 0 < φ2) (h : c q = φ2 * m) : m = c q / φ2 := by
  rw [h]
  field_simp

/-- Nosal and Rocheteau (2011), eq. (9.7), p. 235: CM1 clearing `M = m/2` with (9.6) gives
`c(q^m) = 2Mφ₂`. -/
theorem eq_97 {c : ℝ → ℝ} {φ2 m q M : ℝ} (hφ2 : 0 < φ2) (hclear : M = m / 2)
    (h96 : m = c q / φ2) : c q = 2 * M * φ2 := by
  rw [hclear, h96]
  field_simp

/-- Nosal and Rocheteau (2011), eq. (9.5), p. 234: `q^m = q*` iff `φ₁ = φ₂`. -/
theorem qm_eq_qstar_iff {P : DMPrefs} (hS : P.Smooth) {qm φ1 φ2 : ℝ} (hqm : 0 < qm)
    (hφ2 : 0 < φ2) (h : mrs P qm = φ1 / φ2) : qm = P.qstar ↔ φ1 = φ2 := by
  rw [← mrs_eq_one_iff hS hqm, h, div_eq_one_iff_eq hφ2.ne']

/-- Nosal and Rocheteau (2011), eq. (9.5), p. 234: if `φ₂ > φ₁` then `q^m > q*`. -/
theorem qstar_lt_qm {P : DMPrefs} (hS : P.Smooth) {qm φ1 φ2 : ℝ} (hqm : 0 < qm)
    (hφ2 : 0 < φ2) (h : mrs P qm = φ1 / φ2) (hlt : φ1 < φ2) : P.qstar < qm := by
  rw [← mrs_lt_one_iff hS hqm, h, div_lt_one hφ2]
  exact hlt

/-! ### The late producer: (9.8)–(9.11) -/

/-- Nosal and Rocheteau (2011), eqs. (9.9), (9.11), p. 235 (and (9.14), (9.17), (9.22)): the
seller's participation constraint `−c(q^b) + v b = 0` gives the debt `b = c(q^b)/v`. -/
theorem late_constraint_iff {c : ℝ → ℝ} {q v b : ℝ} (hv : v ≠ 0) :
    -c q + v * b = 0 ↔ b = c q / v := by
  rw [eq_div_iff hv]
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), eqs. (9.8)–(9.10), p. 235 (and (9.13)–(9.16), (9.21)–(9.23)):
the late buyer's problem `max u(q) − κ b` subject to `c(q) = v b` (the creditor values a dollar of
debt at `v`) is, with `b = c(q)/v`, concave in `q`, and `q > 0` solves it iff
`u'(q)/c'(q) = κ/v`. Here `κ = v = φ` -prices give (9.10); `v = ϖφ₁` gives (9.16). -/
theorem late_isMaxOn_iff {P : DMPrefs} (hS : P.Smooth) {κ v q : ℝ} (hκ : 0 < κ) (hv : 0 < v)
    (hq : 0 < q) :
    IsMaxOn (fun x => P.u x - κ * (P.c x / v)) (Set.Ici 0) q ↔ mrs P q = κ / v := by
  have hk : 0 < κ / v := div_pos hκ hv
  have e : ∀ x, κ * (P.c x / v) = κ / v * P.c x := fun x => by ring
  simp only [e]
  have hconc : ConcaveOn ℝ (Set.Ici 0) (fun x => P.u x - κ / v * P.c x) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hu := P.u_strictConcaveOn.concaveOn.2 hx hy ha hb hab
    have hc := P.c_convexOn.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hu hc ⊢
    nlinarith [mul_le_mul_of_nonneg_left hc hk.le]
  have hd : HasDerivAt (fun x => P.u x - κ / v * P.c x)
      (deriv P.u q - κ / v * deriv P.c q) q :=
    (hS.u_differentiableAt q hq).hasDerivAt.sub
      ((hS.c_differentiableAt q hq).hasDerivAt.const_mul (κ / v))
  rw [isMaxOn_iff_hasDerivAt_zero hconc hq hd, mrs, div_eq_iff (hS.deriv_c_pos hq).ne']
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), eq. (9.10), p. 235: `q^b = q*` iff `φ₁ = φ₂`. -/
theorem qb_eq_qstar_iff {P : DMPrefs} (hS : P.Smooth) {qb φ1 φ2 : ℝ} (hqb : 0 < qb)
    (hφ1 : 0 < φ1) (h : mrs P qb = φ2 / φ1) : qb = P.qstar ↔ φ1 = φ2 := by
  rw [← mrs_eq_one_iff hS hqb, h, div_eq_one_iff_eq hφ1.ne']
  exact eq_comm

/-- Nosal and Rocheteau (2011), eq. (9.10), p. 235: if `φ₁ < φ₂` then `q^b < q*`. -/
theorem qb_lt_qstar {P : DMPrefs} (hS : P.Smooth) {qb φ1 φ2 : ℝ} (hqb : 0 < qb)
    (hφ1 : 0 < φ1) (h : mrs P qb = φ2 / φ1) (hlt : φ1 < φ2) : qb < P.qstar := by
  rw [← one_lt_mrs_iff hS hqb, h, one_lt_div hφ1]
  exact hlt

/-! ### The equilibrium -/

variable (R c : ℝ → ℝ) (M qm qb φ1 φ2 b : ℝ)

/-- Nosal and Rocheteau (2011), p. 236: a steady-state equilibrium of the frictionless economy
is a list `(q^m, q^b, φ₁, φ₂, b)` satisfying (9.5), (9.7), (9.10), (9.11) and (9.12), with
positive prices and quantities; `R` stands for the marginal rate `u'/c'` (`mrs P`). -/
structure FrictionlessEqm : Prop where
  phi1_pos : 0 < φ1
  phi2_pos : 0 < φ2
  qm_pos : 0 < qm
  qb_pos : 0 < qb
  eq_95 : R qm = φ1 / φ2
  eq_97 : c qm = 2 * M * φ2
  eq_910 : R qb = φ2 / φ1
  eq_911 : b = c qb / φ1
  eq_912 : (φ1 < φ2 ∧ b = 2 * M) ∨ (φ2 = φ1 ∧ b ≤ 2 * M)

/-- Nosal and Rocheteau (2011), p. 236 and p. 241 (the standing hypothesis (H) of §9.3): the
frictionless equilibrium is unique, in the sense that every equilibrium has `φ₁ = φ₂`. -/
def FrictionlessUnique : Prop :=
  ∀ qm qb φ1 φ2 b : ℝ, FrictionlessEqm R c M qm qb φ1 φ2 b → φ1 = φ2

variable {R c M qm qb φ1 φ2 b}

/-- Nosal and Rocheteau (2011), p. 236: the equilibrium conditions only involve `R` and `c` at
positive quantities. -/
theorem eqm_congr {R' c' : ℝ → ℝ} (hR : ∀ q, 0 < q → R q = R' q)
    (hc : ∀ q, 0 < q → c q = c' q) :
    FrictionlessEqm R c M qm qb φ1 φ2 b ↔ FrictionlessEqm R' c' M qm qb φ1 φ2 b := by
  constructor
  · intro h
    exact ⟨h.phi1_pos, h.phi2_pos, h.qm_pos, h.qb_pos, by rw [← hR _ h.qm_pos, h.eq_95],
      by rw [← hc _ h.qm_pos, h.eq_97], by rw [← hR _ h.qb_pos, h.eq_910],
      by rw [← hc _ h.qb_pos, h.eq_911], h.eq_912⟩
  · intro h
    exact ⟨h.phi1_pos, h.phi2_pos, h.qm_pos, h.qb_pos, by rw [hR _ h.qm_pos, h.eq_95],
      by rw [hc _ h.qm_pos, h.eq_97], by rw [hR _ h.qb_pos, h.eq_910],
      by rw [hc _ h.qb_pos, h.eq_911], h.eq_912⟩

/-- Nosal and Rocheteau (2011), p. 236: in any equilibrium `φ₁ ≤ φ₂`. -/
theorem FrictionlessEqm.phi1_le_phi2 (h : FrictionlessEqm R c M qm qb φ1 φ2 b) : φ1 ≤ φ2 := by
  rcases h.eq_912 with ⟨hlt, _⟩ | ⟨he, _⟩
  · exact hlt.le
  · exact he.symm.le

/-- Nosal and Rocheteau (2011), p. 236: the efficient list
`q^m = q^b = q*`, `φ₁ = φ₂ = c(q*)/2M`, `b = 2M` is an equilibrium. -/
theorem efficient_isEqm {P : DMPrefs} (hS : P.Smooth) (hM : 0 < M) :
    FrictionlessEqm (mrs P) P.c M P.qstar P.qstar (P.c P.qstar / (2 * M))
      (P.c P.qstar / (2 * M)) (2 * M) := by
  have hc := P.c_pos P.qstar_pos
  have hφ : 0 < P.c P.qstar / (2 * M) := div_pos hc (by linarith)
  have h1 : mrs P P.qstar = 1 := (mrs_eq_one_iff hS P.qstar_pos).mpr rfl
  refine ⟨hφ, hφ, P.qstar_pos, P.qstar_pos, ?_, ?_, ?_, ?_, Or.inr ⟨rfl, le_rfl⟩⟩
  · rw [h1, div_self hφ.ne']
  · field_simp
  · rw [h1, div_self hφ.ne']
  · field_simp

/-- Nosal and Rocheteau (2011), p. 236: "If `φ₁ = φ₂`, then from (9.5) and (9.10),
`q^m = q^b = q*`. And from (9.7), `φ₁ = φ₂ = c(q*)/2M`. From (9.11), `b = 2M`." -/
theorem eqm_of_phi_eq {P : DMPrefs} (hS : P.Smooth)
    (h : FrictionlessEqm (mrs P) P.c M qm qb φ1 φ2 b) (he : φ1 = φ2) :
    qm = P.qstar ∧ qb = P.qstar ∧ φ1 = P.c P.qstar / (2 * M) ∧ φ2 = P.c P.qstar / (2 * M) ∧
      b = 2 * M := by
  have hqm := (qm_eq_qstar_iff hS h.qm_pos h.phi2_pos h.eq_95).mpr he
  have hqb := (qb_eq_qstar_iff hS h.qb_pos h.phi1_pos h.eq_910).mpr he
  have h97 := h.eq_97
  rw [hqm] at h97
  have hc := P.c_pos P.qstar_pos
  have hM : 0 < M := by
    by_contra hM
    have : 2 * M * φ2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hM]) h.phi2_pos.le
    linarith
  have hφ2 : φ2 = P.c P.qstar / (2 * M) := by
    rw [h97]
    field_simp
  refine ⟨hqm, hqb, he ▸ hφ2, hφ2, ?_⟩
  rw [h.eq_911, hqb, he, hφ2]
  field_simp

/-- Nosal and Rocheteau (2011), p. 236: under the uniqueness hypothesis (H), every equilibrium
is the efficient one. -/
theorem eqm_unique_of {P : DMPrefs} (hS : P.Smooth) (hU : FrictionlessUnique (mrs P) P.c M)
    (h : FrictionlessEqm (mrs P) P.c M qm qb φ1 φ2 b) :
    qm = P.qstar ∧ qb = P.qstar ∧ φ1 = P.c P.qstar / (2 * M) ∧ φ2 = P.c P.qstar / (2 * M) ∧
      b = 2 * M :=
  eqm_of_phi_eq hS h (hU _ _ _ _ _ h)

/-- Nosal and Rocheteau (2011), p. 236: under (H) the equilibrium set is exactly the efficient
list. -/
theorem eqm_iff_of_unique {P : DMPrefs} (hS : P.Smooth) (hU : FrictionlessUnique (mrs P) P.c M)
    (hM : 0 < M) :
    FrictionlessEqm (mrs P) P.c M qm qb φ1 φ2 b ↔
      qm = P.qstar ∧ qb = P.qstar ∧ φ1 = P.c P.qstar / (2 * M) ∧
        φ2 = P.c P.qstar / (2 * M) ∧ b = 2 * M := by
  constructor
  · exact eqm_unique_of hS hU
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact efficient_isEqm hS hM

/-! ### The appendix: `u = 2√q`, `c = q`, eqs. (9.31)–(9.38) -/

/-- Nosal and Rocheteau (2011), appendix, p. 248: for `u = 2√q`, `c = q`,
`u'(q)/c'(q) = 1/√q` at `q > 0`. -/
theorem sqrtLinear_mrs {q : ℝ} (hq : 0 < q) : mrs sqrtLinear q = (Real.sqrt q)⁻¹ := by
  have hu : HasDerivAt sqrtLinear.u (2 * (1 / (2 * Real.sqrt q))) q :=
    HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt hq.ne')
  have hc : HasDerivAt sqrtLinear.c 1 q := hasDerivAt_id q
  have hs := (Real.sqrt_pos.mpr hq).ne'
  rw [mrs, hu.deriv, hc.deriv]
  field_simp

/-- Nosal and Rocheteau (2011), appendix, p. 248: for `u = 2√q`, `c = q` the equilibrium
conditions are those with `R(q) = 1/√q` and `c(q) = q`. -/
theorem sqrtLinear_eqm_iff :
    FrictionlessEqm (mrs sqrtLinear) sqrtLinear.c M qm qb φ1 φ2 b ↔
      FrictionlessEqm (fun q => (Real.sqrt q)⁻¹) (fun q => q) M qm qb φ1 φ2 b :=
  eqm_congr (fun _ hq => sqrtLinear_mrs hq) (fun _ _ => rfl)

/-- Nosal and Rocheteau (2011), eqs. (9.31)–(9.34), pp. 248–249: in an equilibrium with
`u = 2√q`, `c = q`: `q^m = (φ₂/φ₁)²`, `q^b = (φ₁/φ₂)²`, `q^m = 2Mφ₂`, `q^b = bφ₁`. -/
theorem sqrt_eq_931_934
    (h : FrictionlessEqm (fun q => (Real.sqrt q)⁻¹) (fun q => q) M qm qb φ1 φ2 b) :
    qm = (φ2 / φ1) ^ 2 ∧ qb = (φ1 / φ2) ^ 2 ∧ qm = 2 * M * φ2 ∧ qb = b * φ1 := by
  have h1 := h.phi1_pos
  have h2 := h.phi2_pos
  have e95 : (Real.sqrt qm)⁻¹ = φ1 / φ2 := h.eq_95
  have e910 : (Real.sqrt qb)⁻¹ = φ2 / φ1 := h.eq_910
  have e911 : b = qb / φ1 := h.eq_911
  refine ⟨?_, ?_, h.eq_97, ?_⟩
  · have : Real.sqrt qm = φ2 / φ1 := by
      rw [← inv_div, ← e95, inv_inv]
    rw [← this, Real.sq_sqrt h.qm_pos.le]
  · have : Real.sqrt qb = φ1 / φ2 := by
      rw [← inv_div, ← e910, inv_inv]
    rw [← this, Real.sq_sqrt h.qb_pos.le]
  · rw [e911]
    field_simp

/-- Nosal and Rocheteau (2011), eqs. (9.35)–(9.36), p. 249: in an equilibrium with `u = 2√q`,
`c = q`: `φ₂ = 2M φ₁²` and `φ₁ = b φ₂²`. -/
theorem sqrt_eq_935_936
    (h : FrictionlessEqm (fun q => (Real.sqrt q)⁻¹) (fun q => q) M qm qb φ1 φ2 b) :
    φ2 = 2 * M * φ1 ^ 2 ∧ φ1 = b * φ2 ^ 2 := by
  obtain ⟨e31, e32, e33, e34⟩ := sqrt_eq_931_934 h
  have h1 := h.phi1_pos
  have h2 := h.phi2_pos
  constructor
  · rw [e31] at e33
    field_simp at e33
    nlinarith
  · rw [e32] at e34
    field_simp at e34
    nlinarith

/-- Nosal and Rocheteau (2011), p. 249: `(x^(k/3))³ = x^k` for `x ≥ 0`. -/
theorem rpow_div_three_pow_three {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (x ^ ((k : ℝ) / 3)) ^ 3 = x ^ k := by
  rw [← Real.rpow_natCast (x ^ _) 3, ← Real.rpow_mul hx,
    show (k : ℝ) / 3 * ((3 : ℕ) : ℝ) = k by push_cast; ring, Real.rpow_natCast]

/-- Nosal and Rocheteau (2011), p. 249: "There is a unique positive solution to (9.35)–(9.36),
and it is `φ₂ = 1/((2M)^{1/3} b^{2/3})`, `φ₁ = 1/((2M)^{2/3} b^{1/3})`." -/
theorem sqrt_closed_form_iff {Mb : ℝ} (hM : 0 < M) (hb : 0 < Mb) {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) :
    (y = 2 * M * x ^ 2 ∧ x = Mb * y ^ 2) ↔
      y = 1 / ((2 * M) ^ (1 / 3 : ℝ) * Mb ^ (2 / 3 : ℝ)) ∧
        x = 1 / ((2 * M) ^ (2 / 3 : ℝ) * Mb ^ (1 / 3 : ℝ)) := by
  have h2M : 0 < 2 * M := by linarith
  have hA1 := Real.rpow_pos_of_pos h2M (1 / 3 : ℝ)
  have hA2 := Real.rpow_pos_of_pos h2M (2 / 3 : ℝ)
  have hB1 := Real.rpow_pos_of_pos hb (1 / 3 : ℝ)
  have hB2 := Real.rpow_pos_of_pos hb (2 / 3 : ℝ)
  have cA1 : ((2 * M) ^ (1 / 3 : ℝ)) ^ 3 = 2 * M := by
    have := rpow_div_three_pow_three h2M.le 1
    norm_num at this
    exact this
  have cA2 : ((2 * M) ^ (2 / 3 : ℝ)) ^ 3 = (2 * M) ^ 2 := by
    have := rpow_div_three_pow_three h2M.le 2
    norm_num at this
    exact this
  have cB1 : (Mb ^ (1 / 3 : ℝ)) ^ 3 = Mb := by
    have := rpow_div_three_pow_three hb.le 1
    norm_num at this
    exact this
  have cB2 : (Mb ^ (2 / 3 : ℝ)) ^ 3 = Mb ^ 2 := by
    have := rpow_div_three_pow_three hb.le 2
    norm_num at this
    exact this
  have hY : 0 < 1 / ((2 * M) ^ (1 / 3 : ℝ) * Mb ^ (2 / 3 : ℝ)) := by positivity
  have hX : 0 < 1 / ((2 * M) ^ (2 / 3 : ℝ) * Mb ^ (1 / 3 : ℝ)) := by positivity
  have cY : (1 / ((2 * M) ^ (1 / 3 : ℝ) * Mb ^ (2 / 3 : ℝ))) ^ 3 = 1 / (2 * M * Mb ^ 2) := by
    rw [div_pow, mul_pow, cA1, cB2, one_pow]
  have cX : (1 / ((2 * M) ^ (2 / 3 : ℝ) * Mb ^ (1 / 3 : ℝ))) ^ 3 = 1 / ((2 * M) ^ 2 * Mb) := by
    rw [div_pow, mul_pow, cA2, cB1, one_pow]
  constructor
  · rintro ⟨e1, e2⟩
    have hx3 : x ^ 3 = 1 / ((2 * M) ^ 2 * Mb) := by
      rw [eq_div_iff (by positivity)]
      have h' : x * (x ^ 3 * ((2 * M) ^ 2 * Mb) - 1) = 0 := by
        rw [e1] at e2
        linear_combination (-1 : ℝ) * e2
      rcases mul_eq_zero.mp h' with h0 | h0
      · exact absurd h0 hx.ne'
      · linarith
    have hy3 : y ^ 3 = 1 / (2 * M * Mb ^ 2) := by
      rw [eq_div_iff (by positivity)]
      have h' : y * (y ^ 3 * (2 * M * Mb ^ 2) - 1) = 0 := by
        rw [e2] at e1
        linear_combination (-1 : ℝ) * e1
      rcases mul_eq_zero.mp h' with h0 | h0
      · exact absurd h0 hy.ne'
      · linarith
    refine ⟨?_, ?_⟩
    · exact (pow_left_inj₀ hy.le hY.le (by norm_num : (3 : ℕ) ≠ 0)).mp (by rw [hy3, cY])
    · exact (pow_left_inj₀ hx.le hX.le (by norm_num : (3 : ℕ) ≠ 0)).mp (by rw [hx3, cX])
  · rintro ⟨hyY, hxX⟩
    have hx3 : x ^ 3 = 1 / ((2 * M) ^ 2 * Mb) := by rw [hxX, cX]
    have hy3 : y ^ 3 = 1 / (2 * M * Mb ^ 2) := by rw [hyY, cY]
    constructor
    · refine (pow_left_inj₀ hy.le (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).mp ?_
      rw [show (2 * M * x ^ 2) ^ 3 = (2 * M) ^ 3 * (x ^ 3) ^ 2 by ring, hx3, hy3]
      field_simp
    · refine (pow_left_inj₀ hx.le (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).mp ?_
      rw [show (Mb * y ^ 2) ^ 3 = Mb ^ 3 * (y ^ 3) ^ 2 by ring, hx3, hy3]
      field_simp

/-- Nosal and Rocheteau (2011), eq. (9.37), p. 249: in an equilibrium with `u = 2√q`, `c = q`,
`(φ₂/φ₁)³ = 2M/b`. -/
theorem sqrt_eq_937_cube
    (h : FrictionlessEqm (fun q => (Real.sqrt q)⁻¹) (fun q => q) M qm qb φ1 φ2 b) :
    (φ2 / φ1) ^ 3 = 2 * M / b := by
  obtain ⟨e35, e36⟩ := sqrt_eq_935_936 h
  have h1 := h.phi1_pos
  have h2 := h.phi2_pos
  have hb : 0 < b := by
    by_contra hb
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hb) (sq_nonneg φ2)
    linarith
  rw [div_pow, eq_div_iff hb.ne', div_mul_eq_mul_div, div_eq_iff (by positivity)]
  have e35' : φ2 ^ 3 * b = φ2 * (b * φ2 ^ 2) := by ring
  rw [e35', ← e36, e35]
  ring

/-- Nosal and Rocheteau (2011), eq. (9.37), p. 249: `φ₂/φ₁ = (2M/b)^{1/3}`. -/
theorem sqrt_eq_937
    (h : FrictionlessEqm (fun q => (Real.sqrt q)⁻¹) (fun q => q) M qm qb φ1 φ2 b) :
    φ2 / φ1 = (2 * M / b) ^ (1 / 3 : ℝ) := by
  have h3 := sqrt_eq_937_cube h
  have hpos : 0 < φ2 / φ1 := div_pos h.phi2_pos h.phi1_pos
  have hz : 0 ≤ 2 * M / b := by rw [← h3]; positivity
  refine (pow_left_inj₀ hpos.le (Real.rpow_nonneg hz _) (by norm_num : (3 : ℕ) ≠ 0)).mp ?_
  rw [h3]
  have := rpow_div_three_pow_three hz 1
  norm_num at this
  exact this.symm

/-- Nosal and Rocheteau (2011), eqs. (9.37)–(9.38), p. 249: with `u = 2√q`, `c = q`, every
frictionless equilibrium has `φ₁ = φ₂` (the uniqueness hypothesis (H) holds). -/
theorem sqrt_frictionlessUnique :
    FrictionlessUnique (fun q => (Real.sqrt q)⁻¹) (fun q => q) M := by
  intro qm qb φ1 φ2 b h
  rcases h.eq_912 with ⟨hlt, hb⟩ | ⟨he, _⟩
  · exfalso
    have h3 := sqrt_eq_937_cube h
    have h1 := h.phi1_pos
    have hM : b ≠ 0 := by
      rw [hb]
      intro h0
      have e97 := h.eq_97
      have hq := h.qm_pos
      have e97' : qm = 2 * M * φ2 := e97
      nlinarith
    rw [hb, div_self (by rwa [← hb])] at h3
    have hr : 1 < φ2 / φ1 := (one_lt_div h1).mpr hlt
    have : 1 < (φ2 / φ1) ^ 3 := one_lt_pow₀ hr (by norm_num)
    linarith
  · exact he.symm

/-- Nosal and Rocheteau (2011), p. 236 and p. 249: for `u = 2√q`, `c = q` the uniqueness
hypothesis (H) holds. -/
theorem sqrtLinear_frictionlessUnique :
    FrictionlessUnique (mrs sqrtLinear) sqrtLinear.c M :=
  fun _ _ _ _ _ h => sqrt_frictionlessUnique _ _ _ _ _ (sqrtLinear_eqm_iff.mp h)

/-- Nosal and Rocheteau (2011), p. 249: "the unique solution is such that `b = 2M` and
`φ₂/φ₁ = 1`. Consequently `φ₂ = φ₁ = 1/2M` and `q^b = q^m = 1`." -/
theorem sqrtLinear_eqm_iff_efficient (hM : 0 < M) :
    FrictionlessEqm (mrs sqrtLinear) sqrtLinear.c M qm qb φ1 φ2 b ↔
      qm = 1 ∧ qb = 1 ∧ φ1 = 1 / (2 * M) ∧ φ2 = 1 / (2 * M) ∧ b = 2 * M := by
  rw [eqm_iff_of_unique sqrtLinear_smooth sqrtLinear_frictionlessUnique hM, sqrtLinear_qstar]
  rfl

/-! ### Constant relative risk aversion with `c(q) = q` -/

/-- Nosal and Rocheteau (2011), p. 236 ("unique ... for some specifications"), generalised: with
`c(q) = q` and `u'(q) = q^(−η)`, `η > 0`, `η ≠ 2`, every frictionless equilibrium has `φ₁ = φ₂`.
(With `φ₁ < φ₂` and `b = 2M`, logs of (9.5), (9.7), (9.10), (9.11) give
`(2 − η)(log φ₂ − log φ₁) = 0`.) -/
theorem crra_frictionlessUnique {η : ℝ} (hη2 : η ≠ 2) :
    FrictionlessUnique (fun q => q ^ (-η)) (fun q => q) M := by
  intro qm qb φ1 φ2 b h
  rcases h.eq_912 with ⟨hlt, hb⟩ | ⟨he, _⟩
  · exfalso
    have h1 := h.phi1_pos
    have h2 := h.phi2_pos
    have hqm := h.qm_pos
    have hqb := h.qb_pos
    have e95 : qm ^ (-η) = φ1 / φ2 := h.eq_95
    have e910 : qb ^ (-η) = φ2 / φ1 := h.eq_910
    have e97 : qm = 2 * M * φ2 := h.eq_97
    have e911 : b = qb / φ1 := h.eq_911
    have hM : 0 < 2 * M := by
      by_contra hM
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hM) h2.le
      linarith
    have eqb : qb = 2 * M * φ1 := by
      rw [e911, div_eq_iff h1.ne'] at hb
      exact hb
    have l95 := congrArg Real.log e95
    have l910 := congrArg Real.log e910
    rw [Real.log_rpow hqm, Real.log_div h1.ne' h2.ne', e97, Real.log_mul hM.ne' h2.ne'] at l95
    rw [Real.log_rpow hqb, Real.log_div h2.ne' h1.ne', eqb, Real.log_mul hM.ne' h1.ne'] at l910
    have key : (2 - η) * (Real.log φ2 - Real.log φ1) = 0 := by linear_combination l95 - l910
    rcases mul_eq_zero.mp key with h0 | h0
    · exact hη2 (by linarith)
    · have : φ2 = φ1 := Real.log_injOn_pos (Set.mem_Ioi.mpr h2) (Set.mem_Ioi.mpr h1) (by linarith)
      linarith
  · exact he.symm

/-- Nosal and Rocheteau (2011), Ch 4 power utility with `c(q) = q`: for
`u(q) = q^(1−a)/(1−a)`, `c(q) = q`, `u'(q)/c'(q) = q^(−a)` at `q > 0`. -/
theorem powerPrefs_mrs {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {q : ℝ} (hq : 0 < q) :
    mrs (powerPrefs a 0 ha0 ha1 le_rfl) q = q ^ (-a) := by
  rw [mrs, (powerPrefs_hasDerivAt_u ha0 ha1 le_rfl hq).deriv,
    (powerPrefs_hasDerivAt_c ha0 ha1 le_rfl hq).deriv, Real.rpow_zero, div_one]

/-- Nosal and Rocheteau (2011), Ch 4 power cost with `b = 0`: `c(q) = q`. -/
theorem powerPrefs_c {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (q : ℝ) :
    (powerPrefs a 0 ha0 ha1 le_rfl).c q = q := by
  change (1 + 0)⁻¹ * q ^ ((1 : ℝ) + 0) = q
  simp

/-- Nosal and Rocheteau (2011), p. 236: for `u(q) = q^(1−a)/(1−a)`, `a ∈ (0, 1)`, `c(q) = q`, the
uniqueness hypothesis (H) holds. -/
theorem powerPrefs_frictionlessUnique {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    FrictionlessUnique (mrs (powerPrefs a 0 ha0 ha1 le_rfl)) (powerPrefs a 0 ha0 ha1 le_rfl).c M :=
  fun _ _ _ _ _ h => crra_frictionlessUnique (ne_of_lt (by linarith)) _ _ _ _ _
    ((eqm_congr (fun _ hq => powerPrefs_mrs ha0 ha1 hq) (fun q _ => powerPrefs_c ha0 ha1 q)).mp h)

/-- Nosal and Rocheteau (2011), p. 236: for `u(q) = q^(1−a)/(1−a)`, `a ∈ (0, 1)`, `c(q) = q`, the
unique frictionless equilibrium is `q^m = q^b = 1`, `φ₁ = φ₂ = 1/2M`, `b = 2M`. -/
theorem powerPrefs_eqm_iff {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hM : 0 < M) :
    FrictionlessEqm (mrs (powerPrefs a 0 ha0 ha1 le_rfl)) (powerPrefs a 0 ha0 ha1 le_rfl).c M
        qm qb φ1 φ2 b ↔
      qm = 1 ∧ qb = 1 ∧ φ1 = 1 / (2 * M) ∧ φ2 = 1 / (2 * M) ∧ b = 2 * M := by
  rw [eqm_iff_of_unique (powerPrefs_smooth a 0 ha0 ha1 le_rfl)
    (powerPrefs_frictionlessUnique ha0 ha1) hM, powerPrefs_qstar, powerPrefs_c]

/-- Nosal and Rocheteau (2011), p. 236, counterexample to uniqueness in general: with `c(q) = q`
and `u'(q) = q^(−2)` (`η = 2`), for every `s ≥ 1` the list `q^m = s`, `q^b = 1/s`,
`φ₁ = 1/(2Ms)`, `φ₂ = s/2M`, `b = 2M` is a frictionless equilibrium. -/
theorem crra_two_eqm (hM : 0 < M) {s : ℝ} (hs : 1 ≤ s) :
    FrictionlessEqm (fun q => q ^ (-(2 : ℝ))) (fun q => q) M s s⁻¹ (s⁻¹ / (2 * M))
      (s / (2 * M)) (2 * M) := by
  have hs0 : 0 < s := by linarith
  have h2M : 0 < 2 * M := by linarith
  refine ⟨by positivity, by positivity, hs0, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.rpow_neg hs0.le, Real.rpow_two]
    field_simp
  · field_simp
  · rw [Real.rpow_neg (inv_nonneg.mpr hs0.le), Real.rpow_two]
    field_simp
  · field_simp
  · rcases hs.lt_or_eq with h | h
    · refine Or.inl ⟨(div_lt_div_iff_of_pos_right h2M).mpr ?_, rfl⟩
      exact (inv_lt_one_of_one_lt₀ h).trans h
    · subst h
      exact Or.inr ⟨by simp, le_rfl⟩

/-- Nosal and Rocheteau (2011), p. 236: with `η = 2` the uniqueness hypothesis (H) fails. -/
theorem crra_two_not_unique (hM : 0 < M) :
    ¬ FrictionlessUnique (fun q => q ^ (-(2 : ℝ))) (fun q => q) M := by
  intro hU
  have h := hU _ _ _ _ _ (crra_two_eqm hM (s := 2) (by norm_num))
  have h2M : (0 : ℝ) < 2 * M := by linarith
  rw [div_eq_div_iff h2M.ne' h2M.ne'] at h
  have : (2 : ℝ)⁻¹ < 2 := by norm_num
  nlinarith

/-- Nosal and Rocheteau (2011), p. 236: with `η = 2` the set of frictionless equilibria
`(q^m, q^b, φ₁, φ₂, b)` is infinite (a continuum indexed by `s ≥ 1`). -/
theorem crra_two_eqm_infinite (hM : 0 < M) :
    {p : ℝ × ℝ × ℝ × ℝ × ℝ | FrictionlessEqm (fun q => q ^ (-(2 : ℝ))) (fun q => q) M
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2}.Infinite := by
  have := (Set.Ici_infinite (1 : ℝ)).to_subtype
  refine Set.infinite_of_injective_forall_mem
    (f := fun s : Set.Ici (1 : ℝ) => ((s : ℝ), (s : ℝ)⁻¹, (s : ℝ)⁻¹ / (2 * M), (s : ℝ) / (2 * M),
      2 * M)) ?_ ?_
  · intro s t hst
    exact Subtype.ext (congrArg Prod.fst hst)
  · intro s
    exact crra_two_eqm hM s.2

end NosalRocheteau.Settlement.Frictionless

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Settlement frictions and liquidity

Nosal and Rocheteau (2011), Chapter 9 "Money, Negotiable Debt, and Settlement", Section 9.3
"Settlement and Liquidity", eqs. (9.13)–(9.20), pp. 236–241.

A share `α` of debtors arrives early at the settlement place and a share `δ` of creditors leaves
early; IOUs are resold at the price `ρ`. The expected dollar value of a one-dollar IOU is `ϖ`
(9.15) (`varpi`), the expectation of Table 9.1 (`varpi_eq_expectation`). The late buyer's problem
(9.13)–(9.14) reuses `Frictionless.late_isMaxOn_iff` with creditor valuation `ϖφ₁` (9.16)
(`eq_916_of_problem`). The
CM2 clearing (9.18)–(9.19) follows from the money-holding sellers' choice (`eq_919_of_choice`),
and (9.20) is the clearing of the resale market (`eq_920_iff_clearing`); `ρ ≤ 1`.

The equilibrium is `FrictionsEqm`. Results:
* `ρ = 1` makes the equilibrium a frictionless one with `ϖ = 1`, `Δ = 0`
  (`frictionless_of_rho_eq_one`, `delta_eq_zero_of_rho_eq_one`), which needs `α ≥ δ`
  (`delta_le_alpha_of_rho_eq_one`); conversely `α ≥ δ` forces `ρ = 1` in every equilibrium
  (`rho_eq_one_of_delta_le_alpha`), and the efficient list is then an equilibrium
  (`efficient_isFrictionsEqm`), the only one under (H) (`frictionsEqm_iff_of_le`).
* If `ρ < 1` then `q^b < q* < q^m` — this needs NO uniqueness hypothesis
  (`qb_lt_qstar_lt_qm`); under the uniqueness hypothesis (H) also `Δ > 0` and `φ₂ = φ₁/ρ`
  (`delta_pos_of_rho_lt_one`, `phi2_eq_of_rho_lt_one`). Without (H) the claim `Δ > 0` is false:
  `delta_pos_needs_uniqueness` is an equilibrium with `ρ = 1/3` and `Δ = 0` for `u'(q) = q^(−2)`.
* New (not in the book): for `u = 2√q`, `c = q` and `α < δ` there is exactly one equilibrium; its
  `ρ ∈ (0, 1)` is the unique root of the polynomial `G` (`sqrtLinear_existsUnique_of_lt`).
  For `α ≥ δ` the unique equilibrium is the efficient one (`sqrtLinear_eqm_iff_of_le`).

Correction to the chapter survey (not a book error): `ϖ = 1` iff `ρ = 1` OR
`ρ = (1−δ)α/(δ(1−α))` (`varpi_eq_one_iff`); the book itself uses the second root on p. 241.
-/

namespace NosalRocheteau.Settlement.Frictions

open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.Settlement.Frictionless

/-! ### The value of an IOU, eq. (9.15) and Table 9.1 -/

/-- Nosal and Rocheteau (2011), eq. (9.15), p. 238: the expected dollar value of a one-dollar
IOU, `ϖ = δ[α + (1 − α)ρ] + (1 − δ)[α/ρ + (1 − α)]`. -/
noncomputable def varpi (α δ ρ : ℝ) : ℝ := δ * (α + (1 - α) * ρ) + (1 - δ) * (α / ρ + (1 - α))

/-- Nosal and Rocheteau (2011), Table 9.1, p. 239: the dollar value of a one-dollar IOU when the
creditor leaves early (`true`) or late and the debtor arrives early (`true`) or late. -/
noncomputable def table91 (ρ : ℝ) (leaveEarly arriveEarly : Bool) : ℝ :=
  if leaveEarly then (if arriveEarly then 1 else ρ) else (if arriveEarly then 1 / ρ else 1)

/-- Nosal and Rocheteau (2011), Table 9.1, p. 239: the probabilities of the four outcomes
(independent departures with probability `δ` and arrivals with probability `α`). -/
def prob91 (α δ : ℝ) (leaveEarly arriveEarly : Bool) : ℝ :=
  (if leaveEarly then δ else 1 - δ) * (if arriveEarly then α else 1 - α)

/-- Nosal and Rocheteau (2011), Table 9.1, p. 239: the outcome probabilities sum to one. -/
theorem prob91_sum (α δ : ℝ) : ∑ l : Bool, ∑ a : Bool, prob91 α δ l a = 1 := by
  simp only [prob91, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Nosal and Rocheteau (2011), eq. (9.15) and Table 9.1, pp. 238–239: `ϖ` is the expectation of
the values of Table 9.1. -/
theorem varpi_eq_expectation (α δ ρ : ℝ) :
    ∑ l : Bool, ∑ a : Bool, prob91 α δ l a * table91 ρ l a = varpi α δ ρ := by
  simp only [prob91, table91, varpi, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Nosal and Rocheteau (2011), p. 240: at `ρ = 1`, `ϖ = 1`. -/
theorem varpi_one (α δ : ℝ) : varpi α δ 1 = 1 := by
  simp only [varpi, div_one]
  ring

/-- Nosal and Rocheteau (2011), eq. (9.15): `ρϖ` as a polynomial in `ρ`. -/
theorem mul_varpi (α δ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ρ * varpi α δ ρ = δ * α * ρ + δ * (1 - α) * ρ ^ 2 + (1 - δ) * α + (1 - δ) * (1 - α) * ρ := by
  simp only [varpi]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), eq. (9.15): `ϖ > 0` for `ρ > 0` and `α, δ ∈ (0, 1)`. -/
theorem varpi_pos {α δ ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hρ : 0 < ρ) : 0 < varpi α δ ρ := by
  have h1 : 0 < α / ρ := div_pos hα0 hρ
  unfold varpi
  nlinarith [mul_pos (sub_pos.2 hδ1) (sub_pos.2 hα1), mul_pos hδ0 hα0,
    mul_pos (sub_pos.2 hδ1) h1, mul_pos (mul_pos hδ0 (sub_pos.2 hα1)) hρ]

/-- Nosal and Rocheteau (2011), p. 241: `ρϖ − 1 = (ρ − 1)(δ(1 − α)ρ + 1 − (1 − δ)α)`. -/
theorem mul_varpi_sub_one (α δ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ρ * varpi α δ ρ - 1 = (ρ - 1) * (δ * (1 - α) * ρ + 1 - (1 - δ) * α) := by
  rw [mul_varpi α δ hρ]
  ring

/-- Nosal and Rocheteau (2011), p. 241: "From (9.15), `ϖ < 1/ρ`" when `ρ ∈ (0, 1)`. -/
theorem varpi_lt_inv {α δ ρ : ℝ} (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) : varpi α δ ρ < 1 / ρ := by
  rw [lt_div_iff₀ hρ0, mul_comm]
  have h := mul_varpi_sub_one α δ hρ0.ne'
  have hpos : 0 < δ * (1 - α) * ρ + 1 - (1 - δ) * α := by
    nlinarith [mul_pos (mul_pos hδ0 (sub_pos.2 hα1)) hρ0, mul_lt_mul_of_pos_left hα1
      (sub_pos.2 hδ1)]
  nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 hρ1) hpos]

/-- Nosal and Rocheteau (2011), p. 241: the price of resold IOUs when sellers with money
provide no liquidity, `ρ = (1 − δ)α / (δ(1 − α))`. -/
noncomputable def rhoAut (α δ : ℝ) : ℝ := (1 - δ) * α / (δ * (1 - α))

/-- Nosal and Rocheteau (2011), p. 240–241 (correcting the survey's "`ϖ = 1` iff `ρ = 1`"):
`ϖ = 1` iff `ρ = 1` or `ρ = (1 − δ)α/(δ(1 − α))`; the book uses the second root on p. 241. -/
theorem varpi_eq_one_iff {α δ ρ : ℝ} (hα1 : α < 1) (hδ0 : 0 < δ) (hρ : 0 < ρ) :
    varpi α δ ρ = 1 ↔ ρ = 1 ∨ ρ = rhoAut α δ := by
  have hD : 0 < δ * (1 - α) := mul_pos hδ0 (sub_pos.2 hα1)
  have hne : (1 : ℝ) - α ≠ 0 := (sub_pos.2 hα1).ne'
  have key : ρ * varpi α δ ρ - ρ = δ * (1 - α) * (ρ - 1) * (ρ - rhoAut α δ) := by
    rw [mul_varpi α δ hρ.ne', rhoAut]
    field_simp
    ring
  constructor
  · intro h
    rw [h, mul_one, sub_self] at key
    rcases mul_eq_zero.mp key.symm with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hD.ne'
      · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · intro h
    have : ρ * varpi α δ ρ - ρ = 0 := by
      rcases h with h | h <;> rw [key, h] <;> ring
    have h2 : ρ * (varpi α δ ρ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hρ.ne'
    · linarith

/-- Nosal and Rocheteau (2011), p. 241: with `Δ = 0` and `ρ < 1`, "from (9.15), `ϖ = 1`":
`varpi α δ (rhoAut α δ) = 1`. -/
theorem varpi_rhoAut {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    varpi α δ (rhoAut α δ) = 1 := by
  have hpos : 0 < rhoAut α δ :=
    div_pos (mul_pos (sub_pos.2 hδ1) hα0) (mul_pos hδ0 (sub_pos.2 hα1))
  exact (varpi_eq_one_iff hα1 hδ0 hpos).mpr (Or.inr rfl)

/-! ### The late buyer, eqs. (9.13)–(9.17) -/

/-- Nosal and Rocheteau (2011), eqs. (9.13)–(9.16), pp. 238–239: the late buyer's problem
`max u(q^b) − φ₂ b` subject to `−c(q^b) + ϖφ₁ b = 0` is solved at `q^b > 0` iff
`u'(q^b)/c'(q^b) = φ₂/(ϖφ₁)`. -/
theorem eq_916_of_problem {P : DMPrefs} (hS : P.Smooth) {φ1 φ2 ϖ qb : ℝ} (hφ1 : 0 < φ1)
    (hφ2 : 0 < φ2) (hϖ : 0 < ϖ) (hqb : 0 < qb) :
    IsMaxOn (fun x => P.u x - φ2 * (P.c x / (ϖ * φ1))) (Set.Ici 0) qb ↔
      mrs P qb = φ2 / (ϖ * φ1) :=
  late_isMaxOn_iff hS hφ2 (mul_pos hϖ hφ1) hqb

/-- Nosal and Rocheteau (2011), eqs. (9.14), (9.17), pp. 238–239: the participation constraint
`−c(q^b) + ϖφ₁ b = 0` gives the debt `b = c(q^b)/(ϖφ₁)`. -/
theorem eq_917_iff {c : ℝ → ℝ} {φ1 ϖ qb b : ℝ} (hφ1 : 0 < φ1) (hϖ : 0 < ϖ) :
    -c qb + ϖ * φ1 * b = 0 ↔ b = c qb / (ϖ * φ1) :=
  late_constraint_iff (mul_pos hϖ hφ1).ne'

/-! ### The resale market, eq. (9.20), and CM2, eqs. (9.18)–(9.19) -/

/-- Nosal and Rocheteau (2011), p. 239–240: "`ρ > 1` implies that anyone who purchases the IOU
will get a strictly negative net payoff": a dollar buys `1/ρ` dollars of face value. -/
theorem resale_payoff_neg {ρ : ℝ} (hρ : 1 < ρ) : 1 / ρ - 1 < 0 := by
  have : 1 / ρ < 1 := by rw [div_lt_one (by linarith)]; exact hρ
  linarith

/-- Nosal and Rocheteau (2011), eq. (9.20), p. 240: the market-clearing price of second-hand debt,
`ρ = 1` if `(1 − δ)αb/2 + Δ/2 ≥ δ(1 − α)b/2`, and `ρ = ((1 − δ)αb + Δ)/(δ(1 − α)b)` otherwise. -/
noncomputable def rho920 (α δ b Δ : ℝ) : ℝ :=
  if δ * (1 - α) * b / 2 ≤ (1 - δ) * α * b / 2 + Δ / 2 then 1
  else ((1 - δ) * α * b + Δ) / (δ * (1 - α) * b)

/-- Nosal and Rocheteau (2011), p. 240: "Therefore `ρ ≤ 1`": the price (9.20) is at most one. -/
theorem rho920_le_one {α δ b Δ : ℝ} (hα1 : α < 1) (hδ0 : 0 < δ) (hb : 0 < b) :
    rho920 α δ b Δ ≤ 1 := by
  unfold rho920
  split_ifs with h
  · exact le_rfl
  · rw [div_le_one (by positivity)]
    linarith

/-- Nosal and Rocheteau (2011), eq. (9.20), p. 240: `ρ < 1` iff there is a shortage of funds,
`(1 − δ)αb + Δ < δ(1 − α)b`. -/
theorem rho920_lt_one_iff {α δ b Δ : ℝ} (hα1 : α < 1) (hδ0 : 0 < δ) (hb : 0 < b) :
    rho920 α δ b Δ < 1 ↔ (1 - δ) * α * b + Δ < δ * (1 - α) * b := by
  have hD : 0 < δ * (1 - α) * b := mul_pos (mul_pos hδ0 (sub_pos.2 hα1)) hb
  unfold rho920
  split_ifs with h
  · constructor
    · intro h1
      exact absurd h1 (lt_irrefl 1)
    · intro h1
      linarith
  · rw [div_lt_one hD]

/-- Nosal and Rocheteau (2011), eq. (9.20), p. 240: the price is positive when `α > 0`, `δ < 1`,
`Δ ≥ 0` and `b > 0`. -/
theorem rho920_pos {α δ b Δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hb : 0 < b) (hΔ : 0 ≤ Δ) : 0 < rho920 α δ b Δ := by
  unfold rho920
  split_ifs
  · exact one_pos
  · have : 0 < (1 - δ) * α * b := mul_pos (mul_pos (sub_pos.2 hδ1) hα0) hb
    exact div_pos (by linarith) (mul_pos (mul_pos hδ0 (sub_pos.2 hα1)) hb)

/-- Nosal and Rocheteau (2011), eq. (9.20), p. 240: (9.20) is the clearing of the resale market:
the price is at most one, the funds `(1 − δ)αb + Δ` cover the purchases `ρ δ(1 − α)b`, with
equality when `ρ < 1` (when `ρ = 1` the buyers of IOUs are indifferent). -/
theorem eq_920_iff_clearing {α δ b Δ ρ : ℝ} (hα1 : α < 1) (hδ0 : 0 < δ) (hb : 0 < b) :
    ρ = rho920 α δ b Δ ↔
      ρ ≤ 1 ∧ ρ * (δ * (1 - α) * b) ≤ (1 - δ) * α * b + Δ ∧
        (ρ < 1 → ρ * (δ * (1 - α) * b) = (1 - δ) * α * b + Δ) := by
  have hD : 0 < δ * (1 - α) * b := mul_pos (mul_pos hδ0 (sub_pos.2 hα1)) hb
  have hne : (1 : ℝ) - α ≠ 0 := (sub_pos.2 hα1).ne'
  constructor
  · rintro rfl
    refine ⟨rho920_le_one hα1 hδ0 hb, ?_, ?_⟩
    · unfold rho920
      split_ifs with h
      · linarith
      · rw [div_mul_cancel₀ _ hD.ne']
    · intro hlt
      have hs := (rho920_lt_one_iff hα1 hδ0 hb).mp hlt
      unfold rho920
      have hn : ¬ δ * (1 - α) * b / 2 ≤ (1 - δ) * α * b / 2 + Δ / 2 := by
        intro h
        linarith
      simp only [hn, ↓reduceIte]
      rw [div_mul_cancel₀ _ hD.ne']
  · rintro ⟨h1, h2, h3⟩
    unfold rho920
    rcases h1.lt_or_eq with hlt | heq
    · have he := h3 hlt
      have hn : ¬ δ * (1 - α) * b / 2 ≤ (1 - δ) * α * b / 2 + Δ / 2 := by
        intro h
        nlinarith
      simp only [hn, ↓reduceIte]
      rw [← he]
      field_simp
    · have hy : δ * (1 - α) * b / 2 ≤ (1 - δ) * α * b / 2 + Δ / 2 := by
        rw [heq, one_mul] at h2
        linarith
      simp only [hy, ↓reduceIte]
      exact heq

/-- Nosal and Rocheteau (2011), eqs. (9.18)–(9.19), p. 239: a seller holding `2M` spends `s` in
CM2 (value `φ₂` per dollar) and keeps `Δ = 2M − s` to buy IOUs (value `φ₁/ρ` per dollar). If the
choice is optimal and CM2 clears (9.18) with `b > 0`, then `φ₂ ≥ φ₁/ρ` and (9.19) holds. -/
theorem eq_919_of_choice {φ1 φ2 ρ M b s Δ : ℝ} (hM : 0 < M) (hs : s ∈ Set.Icc 0 (2 * M))
    (hmax : IsMaxOn (fun x => φ2 * x + φ1 / ρ * (2 * M - x)) (Set.Icc 0 (2 * M)) s)
    (hΔ : Δ = 2 * M - s) (hclear : b / 2 + Δ / 2 = M) (hb : 0 < b) :
    (φ1 / ρ < φ2 ∧ Δ = 0) ∨ (φ2 = φ1 / ρ ∧ 0 ≤ Δ) := by
  rcases (seller_choice_iff (by linarith) hs).mp hmax with ⟨h, h'⟩ | ⟨_, h'⟩ | h
  · exact Or.inl ⟨h, by linarith⟩
  · linarith
  · exact Or.inr ⟨h, by linarith [hs.2]⟩

/-! ### The equilibrium -/

variable (R c : ℝ → ℝ) (α δ M φ1 φ2 ρ qm qb b Δ ϖ : ℝ)

/-- Nosal and Rocheteau (2011), p. 240: a steady-state equilibrium with settlement frictions is a
list `(φ₁, φ₂, ρ, q^m, q^b, b, Δ)` satisfying (9.5)–(9.7) and (9.16)–(9.20), with `ϖ` given by
(9.15); `R` stands for `u'/c'`. -/
structure FrictionsEqm : Prop where
  phi1_pos : 0 < φ1
  phi2_pos : 0 < φ2
  rho_pos : 0 < ρ
  qm_pos : 0 < qm
  qb_pos : 0 < qb
  eq_95 : R qm = φ1 / φ2
  eq_97 : c qm = 2 * M * φ2
  eq_915 : ϖ = varpi α δ ρ
  eq_916 : R qb = φ2 / (ϖ * φ1)
  eq_917 : b = c qb / (ϖ * φ1)
  eq_918 : b / 2 + Δ / 2 = M
  eq_919 : (φ1 / ρ < φ2 ∧ Δ = 0) ∨ (φ2 = φ1 / ρ ∧ 0 ≤ Δ)
  eq_920 : ρ = rho920 α δ b Δ

variable {R c α δ M φ1 φ2 ρ qm qb b Δ ϖ}

/-- Nosal and Rocheteau (2011), p. 240: the equilibrium conditions only involve `R` and `c` at
positive quantities. -/
theorem frictionsEqm_congr {R' c' : ℝ → ℝ} (hR : ∀ q, 0 < q → R q = R' q)
    (hc : ∀ q, 0 < q → c q = c' q) :
    FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ ↔ FrictionsEqm R' c' α δ M φ1 φ2 ρ qm qb b Δ ϖ := by
  constructor
  · intro h
    exact ⟨h.phi1_pos, h.phi2_pos, h.rho_pos, h.qm_pos, h.qb_pos,
      by rw [← hR _ h.qm_pos, h.eq_95], by rw [← hc _ h.qm_pos, h.eq_97], h.eq_915,
      by rw [← hR _ h.qb_pos, h.eq_916], by rw [← hc _ h.qb_pos, h.eq_917], h.eq_918, h.eq_919,
      h.eq_920⟩
  · intro h
    exact ⟨h.phi1_pos, h.phi2_pos, h.rho_pos, h.qm_pos, h.qb_pos,
      by rw [hR _ h.qm_pos, h.eq_95], by rw [hc _ h.qm_pos, h.eq_97], h.eq_915,
      by rw [hR _ h.qb_pos, h.eq_916], by rw [hc _ h.qb_pos, h.eq_917], h.eq_918, h.eq_919,
      h.eq_920⟩

/-- Nosal and Rocheteau (2011), eq. (9.19), p. 239: in equilibrium `Δ ≥ 0`. -/
theorem FrictionsEqm.delta_nonneg (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ) : 0 ≤ Δ := by
  rcases h.eq_919 with ⟨_, h0⟩ | ⟨_, h0⟩
  · exact h0.ge
  · exact h0

/-- Nosal and Rocheteau (2011), p. 237: "`φ₂ ≥ φ₁/ρ` is required for equilibrium in the CM2". -/
theorem FrictionsEqm.phi1_div_le (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ) :
    φ1 / ρ ≤ φ2 := by
  rcases h.eq_919 with ⟨h0, _⟩ | ⟨h0, _⟩
  · exact h0.le
  · exact h0.ge

/-- Nosal and Rocheteau (2011), eq. (9.15): in equilibrium `ϖ > 0`. -/
theorem FrictionsEqm.varpi_pos (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α)
    (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < ϖ := by
  rw [h.eq_915]
  exact Frictions.varpi_pos hα0 hα1 hδ0 hδ1 h.rho_pos

/-- Nosal and Rocheteau (2011), eq. (9.17): in equilibrium `b > 0` when `c > 0` on `(0, ∞)`. -/
theorem FrictionsEqm.b_pos (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α)
    (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc : ∀ q, 0 < q → 0 < c q) : 0 < b := by
  rw [h.eq_917]
  exact div_pos (hc _ h.qb_pos) (mul_pos (h.varpi_pos hα0 hα1 hδ0 hδ1) h.phi1_pos)

/-- Nosal and Rocheteau (2011), p. 240: "Therefore `ρ ≤ 1`." -/
theorem FrictionsEqm.rho_le_one (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hb : 0 < b) : ρ ≤ 1 := by
  rw [h.eq_920]
  exact rho920_le_one hα1 hδ0 hb

/-- Nosal and Rocheteau (2011), eq. (9.16), p. 239: "The quantities traded in the DM in exchange
for IOUs are efficient if `φ₂ = ϖφ₁`" (and only then). -/
theorem qb_eq_qstar_iff_frictions {P : DMPrefs} (hS : P.Smooth)
    (h : FrictionsEqm (mrs P) P.c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hϖ : 0 < ϖ) :
    qb = P.qstar ↔ φ2 = ϖ * φ1 := by
  rw [← mrs_eq_one_iff hS h.qb_pos, h.eq_916, div_eq_one_iff_eq (mul_pos hϖ h.phi1_pos).ne']

/-! ### `ρ = 1`: no liquidity shortage -/

/-- Nosal and Rocheteau (2011), p. 240: "If `ρ = 1` ... `ϖ = 1`. As a result the equilibrium
conditions are identical to those of the economy without any frictions". -/
theorem frictionless_of_rho_eq_one (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ)
    (hρ : ρ = 1) : ϖ = 1 ∧ FrictionlessEqm R c M qm qb φ1 φ2 b := by
  have hϖ : ϖ = 1 := by rw [h.eq_915, hρ, varpi_one]
  refine ⟨hϖ, h.phi1_pos, h.phi2_pos, h.qm_pos, h.qb_pos, h.eq_95, h.eq_97, ?_, ?_, ?_⟩
  · rw [h.eq_916, hϖ, one_mul]
  · rw [h.eq_917, hϖ, one_mul]
  · have h18 := h.eq_918
    rcases h.eq_919 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hρ, div_one] at h1
      exact Or.inl ⟨h1, by linarith⟩
    · rw [hρ, div_one] at h1
      exact Or.inr ⟨h1, by linarith⟩

/-- Nosal and Rocheteau (2011), p. 240: if `ρ = 1` then `Δ = 0` and `b = 2M`. -/
theorem delta_eq_zero_of_rho_eq_one {P : DMPrefs} (hS : P.Smooth)
    (h : FrictionsEqm (mrs P) P.c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hρ : ρ = 1) :
    Δ = 0 ∧ b = 2 * M := by
  obtain ⟨_, hF⟩ := frictionless_of_rho_eq_one h hρ
  have h18 := h.eq_918
  rcases h.eq_919 with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact ⟨h2, by linarith⟩
  · rw [hρ, div_one] at h1
    obtain ⟨-, -, -, -, hb⟩ := eqm_of_phi_eq hS hF h1.symm
    exact ⟨by linarith, hb⟩

/-- Nosal and Rocheteau (2011), p. 240: "from (9.20), `ρ = 1` requires that
`(1 − δ)α/δ(1 − α) ≥ 1` or, equivalently, `α ≥ δ`". -/
theorem delta_le_alpha_of_rho_eq_one {P : DMPrefs} (hS : P.Smooth)
    (h : FrictionsEqm (mrs P) P.c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hρ : ρ = 1) (hα0 : 0 < α)
    (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) : δ ≤ α := by
  obtain ⟨hΔ, -⟩ := delta_eq_zero_of_rho_eq_one hS h hρ
  have hb := h.b_pos hα0 hα1 hδ0 hδ1 (fun _ hq => P.c_pos hq)
  have h20 := h.eq_920
  rw [hρ] at h20
  have hnot : ¬ rho920 α δ b Δ < 1 := by rw [← h20]; exact lt_irrefl 1
  rw [rho920_lt_one_iff hα1 hδ0 hb, hΔ, add_zero, not_lt] at hnot
  nlinarith

/-- Nosal and Rocheteau (2011), p. 240: if `α < δ` then every equilibrium has `ρ < 1`. -/
theorem rho_lt_one_of_alpha_lt_delta {P : DMPrefs} (hS : P.Smooth)
    (h : FrictionsEqm (mrs P) P.c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hαδ : α < δ) : ρ < 1 := by
  rcases (h.rho_le_one hα1 hδ0 (h.b_pos hα0 hα1 hδ0 hδ1 (fun _ hq => P.c_pos hq))).lt_or_eq
    with h1 | h1
  · exact h1
  · exact absurd (delta_le_alpha_of_rho_eq_one hS h h1 hα0 hα1 hδ0 hδ1) (not_le.mpr hαδ)

/-- Nosal and Rocheteau (2011), p. 240 ("there is no liquidity shortage if ... `α` is larger
than ... `δ`"): if `α ≥ δ`, every equilibrium has `ρ = 1` (no equilibrium with `ρ < 1`). -/
theorem rho_eq_one_of_delta_le_alpha (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc : ∀ q, 0 < q → 0 < c q)
    (hδα : δ ≤ α) : ρ = 1 := by
  have hb := h.b_pos hα0 hα1 hδ0 hδ1 hc
  rcases (h.rho_le_one hα1 hδ0 hb).lt_or_eq with h1 | h1
  · rw [h.eq_920, rho920_lt_one_iff hα1 hδ0 hb] at h1
    have hΔ := h.delta_nonneg
    nlinarith
  · exact h1

/-- Nosal and Rocheteau (2011), p. 240: `ρ = 1` iff `α ≥ δ`. -/
theorem rho_eq_one_iff {P : DMPrefs} (hS : P.Smooth)
    (h : FrictionsEqm (mrs P) P.c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : ρ = 1 ↔ δ ≤ α :=
  ⟨fun hρ => delta_le_alpha_of_rho_eq_one hS h hρ hα0 hα1 hδ0 hδ1,
    rho_eq_one_of_delta_le_alpha h hα0 hα1 hδ0 hδ1 (fun _ hq => P.c_pos hq)⟩

/-- Nosal and Rocheteau (2011), p. 240: if `α ≥ δ`, the efficient list with `ρ = 1`, `Δ = 0`,
`ϖ = 1`, `q^m = q^b = q*`, `φ₁ = φ₂ = c(q*)/2M`, `b = 2M` is an equilibrium. -/
theorem efficient_isFrictionsEqm {P : DMPrefs} (hS : P.Smooth) (hM : 0 < M) (hδα : δ ≤ α) :
    FrictionsEqm (mrs P) P.c α δ M (P.c P.qstar / (2 * M)) (P.c P.qstar / (2 * M)) 1 P.qstar
      P.qstar (2 * M) 0 1 := by
  have hE := efficient_isEqm hS hM
  refine ⟨hE.phi1_pos, hE.phi2_pos, one_pos, hE.qm_pos, hE.qb_pos, hE.eq_95, hE.eq_97,
    (varpi_one α δ).symm, by rw [one_mul]; exact hE.eq_910, by rw [one_mul]; exact hE.eq_911,
    by ring, Or.inr ⟨by rw [div_one], le_rfl⟩, ?_⟩
  unfold rho920
  have : δ * (1 - α) * (2 * M) / 2 ≤ (1 - δ) * α * (2 * M) / 2 + 0 / 2 := by nlinarith
  simp only [this, ↓reduceIte]

/-- Nosal and Rocheteau (2011), p. 240: under (H) and `α ≥ δ`, the equilibria are exactly the
efficient list with `ρ = 1`. -/
theorem frictionsEqm_iff_of_le {P : DMPrefs} (hS : P.Smooth)
    (hU : FrictionlessUnique (mrs P) P.c M) (hM : 0 < M) (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδα : δ ≤ α) :
    FrictionsEqm (mrs P) P.c α δ M φ1 φ2 ρ qm qb b Δ ϖ ↔
      φ1 = P.c P.qstar / (2 * M) ∧ φ2 = P.c P.qstar / (2 * M) ∧ ρ = 1 ∧ qm = P.qstar ∧
        qb = P.qstar ∧ b = 2 * M ∧ Δ = 0 ∧ ϖ = 1 := by
  constructor
  · intro h
    have hρ := rho_eq_one_of_delta_le_alpha h hα0 hα1 hδ0 hδ1 (fun _ hq => P.c_pos hq) hδα
    obtain ⟨hϖ, hF⟩ := frictionless_of_rho_eq_one h hρ
    obtain ⟨h1, h2, h3, h4, h5⟩ := eqm_unique_of hS hU hF
    obtain ⟨hΔ, -⟩ := delta_eq_zero_of_rho_eq_one hS h hρ
    exact ⟨h3, h4, hρ, h1, h2, h5, hΔ, hϖ⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact efficient_isFrictionsEqm hS hM hδα

/-! ### `ρ < 1`: liquidity shortage -/

/-- Nosal and Rocheteau (2011), p. 241: with `ρ < 1`, `u'(q^m)/c'(q^m) < 1 < u'(q^b)/c'(q^b)`.
This holds in every equilibrium, without the uniqueness hypothesis (H). -/
theorem R_qm_lt_one_lt_R_qb (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α)
    (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ : ρ < 1) : R qm < 1 ∧ 1 < R qb := by
  have h1 := h.phi1_pos
  have h2 := h.phi2_pos
  have hρ0 := h.rho_pos
  have hle := h.phi1_div_le
  have hϖ := h.varpi_pos hα0 hα1 hδ0 hδ1
  have hlt : φ1 < φ1 / ρ := by rw [lt_div_iff₀ hρ0]; nlinarith
  have hv : ϖ < 1 / ρ := by rw [h.eq_915]; exact varpi_lt_inv hα1 hδ0 hδ1 hρ0 hρ
  have hv' : ϖ * φ1 < φ1 / ρ := by
    rw [lt_div_iff₀ hρ0]
    rw [lt_div_iff₀ hρ0] at hv
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [h.eq_95, div_lt_one h2]
    linarith
  · rw [h.eq_916, one_lt_div (mul_pos hϖ h1)]
    linarith

/-- Nosal and Rocheteau (2011), p. 241: "The quantities traded in the DM must satisfy
`q^b < q* < q^m`" whenever `ρ < 1` (no uniqueness hypothesis is needed). -/
theorem qb_lt_qstar_lt_qm {P : DMPrefs} (hS : P.Smooth)
    (h : FrictionsEqm (mrs P) P.c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ : ρ < 1) : qb < P.qstar ∧ P.qstar < qm := by
  obtain ⟨h1, h2⟩ := R_qm_lt_one_lt_R_qb h hα0 hα1 hδ0 hδ1 hρ
  exact ⟨(one_lt_mrs_iff hS h.qb_pos).mp h2, (mrs_lt_one_iff hS h.qm_pos).mp h1⟩

/-- Nosal and Rocheteau (2011), p. 241: "if `ρ < 1`, then `Δ > 0`", under the uniqueness
hypothesis (H) of the frictionless equilibrium, which the book's proof invokes. -/
theorem delta_pos_of_rho_lt_one (hU : FrictionlessUnique R c M)
    (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hρ : ρ < 1) : 0 < Δ := by
  rcases h.delta_nonneg.lt_or_eq with hΔ | hΔ
  · exact hΔ
  · exfalso
    have hD : 0 < δ * (1 - α) := mul_pos hδ0 (sub_pos.2 hα1)
    have h20 := h.eq_920
    have hb0 : b ≠ 0 := by
      intro hb
      rw [hb, ← hΔ] at h20
      simp [rho920] at h20
      linarith
    have hshort : ¬ δ * (1 - α) * b / 2 ≤ (1 - δ) * α * b / 2 + Δ / 2 := by
      intro hc
      rw [h20] at hρ
      simp only [rho920, hc, ↓reduceIte] at hρ
      exact lt_irrefl 1 hρ
    simp only [rho920, hshort, ↓reduceIte] at h20
    rw [← hΔ, add_zero] at h20
    have hρa : ρ = rhoAut α δ := by
      rw [h20, rhoAut]
      field_simp
    have hϖ : ϖ = 1 := by rw [h.eq_915, hρa]; exact varpi_rhoAut hα0 hα1 hδ0 hδ1
    have hle := h.phi1_div_le
    have h1 := h.phi1_pos
    have hlt : φ1 < φ2 := by
      have : φ1 < φ1 / ρ := by rw [lt_div_iff₀ h.rho_pos]; nlinarith
      linarith
    have h18 := h.eq_918
    have hF : FrictionlessEqm R c M qm qb φ1 φ2 b :=
      ⟨h.phi1_pos, h.phi2_pos, h.qm_pos, h.qb_pos, h.eq_95, h.eq_97,
        by rw [h.eq_916, hϖ, one_mul], by rw [h.eq_917, hϖ, one_mul],
        Or.inl ⟨hlt, by rw [← hΔ] at h18; linarith⟩⟩
    have := hU _ _ _ _ _ hF
    linarith

/-- Nosal and Rocheteau (2011), p. 241: "When `ρ < 1` and `Δ > 0`, condition (9.19) implies that
`φ₂ = φ₁/ρ`" (under (H)). -/
theorem phi2_eq_of_rho_lt_one (hU : FrictionlessUnique R c M)
    (h : FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hρ : ρ < 1) : φ2 = φ1 / ρ := by
  have hΔ := delta_pos_of_rho_lt_one hU h hα0 hα1 hδ0 hδ1 hρ
  rcases h.eq_919 with ⟨_, h0⟩ | ⟨h0, _⟩
  · linarith
  · exact h0

/-- Nosal and Rocheteau (2011), p. 241: the claim "`ρ < 1` implies `Δ > 0`" needs (H). With
`c(q) = q`, `u'(q) = q^(−2)`, `α = 1/4`, `δ = 1/2`, `M = 1/2`, the list `φ₁ = 1/3`, `φ₂ = 3`,
`ρ = 1/3`, `q^m = 3`, `q^b = 1/3`, `b = 1`, `Δ = 0`, `ϖ = 1` is an equilibrium with `ρ < 1` and
`Δ = 0`. -/
theorem delta_pos_needs_uniqueness :
    FrictionsEqm (fun q => q ^ (-(2 : ℝ))) (fun q => q) (1 / 4) (1 / 2) (1 / 2) (1 / 3) 3 (1 / 3)
      3 (1 / 3) 1 0 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_,
    ?_, by norm_num, by norm_num, Or.inl ⟨by norm_num, rfl⟩, ?_⟩
  · rw [Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  · simp only [varpi]
    norm_num
  · rw [Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  · simp only [rho920]
    norm_num

/-! ### Existence and uniqueness for `u = 2√q`, `c = q` (not in the book) -/

/-- Nosal and Rocheteau (2011), eq. (9.15): `w(ρ) = ρϖ(ρ)`, a polynomial in `ρ`. -/
def wpoly (α δ ρ : ℝ) : ℝ :=
  δ * α * ρ + δ * (1 - α) * ρ ^ 2 + (1 - δ) * α + (1 - δ) * (1 - α) * ρ

/-- Nosal and Rocheteau (2011), §9.3 (new): for `u = 2√q`, `c = q` a liquidity-constrained
equilibrium has `ρ` solving `G(ρ) = w(ρ) ρ² (δ(1 − α)ρ + 1 − (1 − δ)α) − 1 = 0`. -/
def gpoly (α δ ρ : ℝ) : ℝ := wpoly α δ ρ * ρ ^ 2 * (δ * (1 - α) * ρ + 1 - (1 - δ) * α) - 1

/-- Nosal and Rocheteau (2011), eq. (9.15): `ρϖ(ρ) = w(ρ)`. -/
theorem mul_varpi_eq_wpoly (α δ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) : ρ * varpi α δ ρ = wpoly α δ ρ := by
  rw [mul_varpi α δ hρ, wpoly]

/-- Nosal and Rocheteau (2011), p. 241: `w(ρ) − 1 = (ρ − 1)(δ(1 − α)ρ + 1 − (1 − δ)α)`. -/
theorem wpoly_sub_one (α δ ρ : ℝ) :
    wpoly α δ ρ - 1 = (ρ - 1) * (δ * (1 - α) * ρ + 1 - (1 - δ) * α) := by
  unfold wpoly
  ring

/-- Nosal and Rocheteau (2011), §9.3 (new): `G(0) = −1`. -/
theorem gpoly_zero (α δ : ℝ) : gpoly α δ 0 = -1 := by
  simp [gpoly]

/-- Nosal and Rocheteau (2011), §9.3 (new): `G(1) = δ − α`. -/
theorem gpoly_one (α δ : ℝ) : gpoly α δ 1 = δ - α := by
  simp only [gpoly, wpoly]
  ring

/-- Nosal and Rocheteau (2011), §9.3 (new): `G` is strictly increasing on `[0, 1]`. -/
theorem gpoly_strictMonoOn {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    StrictMonoOn (gpoly α δ) (Set.Icc 0 1) := by
  intro x ⟨hx0, _⟩ y ⟨_, _⟩ hxy
  have hd : 0 < δ * (1 - α) := mul_pos hδ0 (sub_pos.2 hα1)
  have hk : 0 < 1 - (1 - δ) * α := by nlinarith [mul_lt_mul_of_pos_left hα1 (sub_pos.2 hδ1)]
  have hw0 : 0 < (1 - δ) * α := mul_pos (sub_pos.2 hδ1) hα0
  have hy0 : 0 < y := lt_of_le_of_lt hx0 hxy
  have hwx : 0 < wpoly α δ x := by
    unfold wpoly
    have := mul_pos (sub_pos.2 hδ1) (sub_pos.2 hα1)
    nlinarith [mul_nonneg (mul_pos hδ0 hα0).le hx0, mul_nonneg hd.le (sq_nonneg x),
      mul_nonneg this.le hx0]
  have hwle : wpoly α δ x ≤ wpoly α δ y := by
    unfold wpoly
    have := mul_pos (sub_pos.2 hδ1) (sub_pos.2 hα1)
    nlinarith [mul_le_mul_of_nonneg_left hxy.le (mul_pos hδ0 hα0).le,
      mul_le_mul_of_nonneg_left hxy.le this.le, mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx0 hxy.le 2) hd.le]
  have hbx : 0 < δ * (1 - α) * x + 1 - (1 - δ) * α := by nlinarith [mul_nonneg hd.le hx0]
  have hble : δ * (1 - α) * x + 1 - (1 - δ) * α ≤ δ * (1 - α) * y + 1 - (1 - δ) * α := by
    nlinarith [mul_le_mul_of_nonneg_left hxy.le hd.le]
  have hsq : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx0 (by norm_num)
  have hA : wpoly α δ x * (δ * (1 - α) * x + 1 - (1 - δ) * α) ≤
      wpoly α δ y * (δ * (1 - α) * y + 1 - (1 - δ) * α) :=
    mul_le_mul hwle hble hbx.le (hwx.le.trans hwle)
  have hApos : 0 < wpoly α δ y * (δ * (1 - α) * y + 1 - (1 - δ) * α) :=
    lt_of_lt_of_le (mul_pos hwx hbx) hA
  unfold gpoly
  nlinarith [mul_le_mul_of_nonneg_left hA (sq_nonneg x), mul_lt_mul_of_pos_left hsq hApos]

/-- Nosal and Rocheteau (2011), §9.3 (new): `G` is continuous. -/
theorem gpoly_continuous (α δ : ℝ) : Continuous (gpoly α δ) := by
  unfold gpoly wpoly
  fun_prop

/-- Nosal and Rocheteau (2011), §9.3 (new): if `α < δ`, `G` has a unique root in `(0, 1)`
(intermediate value theorem and strict monotonicity). -/
theorem existsUnique_gpoly_root {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hαδ : α < δ) : ∃! ρ, ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ gpoly α δ ρ = 0 := by
  have hivt := intermediate_value_Icc (zero_le_one' ℝ) (gpoly_continuous α δ).continuousOn
  rw [gpoly_zero, gpoly_one] at hivt
  have hmem : (0 : ℝ) ∈ Set.Icc (-1) (δ - α) := ⟨by norm_num, by linarith⟩
  obtain ⟨ρ, ⟨h0, h1⟩, hG⟩ := hivt hmem
  have hne0 : ρ ≠ 0 := by
    rintro rfl
    rw [gpoly_zero] at hG
    norm_num at hG
  have hne1 : ρ ≠ 1 := by
    rintro rfl
    rw [gpoly_one] at hG
    linarith
  refine ⟨ρ, ⟨⟨lt_of_le_of_ne h0 (Ne.symm hne0), lt_of_le_of_ne h1 hne1⟩, hG⟩, ?_⟩
  rintro y ⟨⟨hy0, hy1⟩, hGy⟩
  exact (gpoly_strictMonoOn hα0 hα1 hδ0 hδ1).injOn ⟨hy0.le, hy1.le⟩ ⟨h0, h1⟩ (hGy.trans hG.symm)

/-- Nosal and Rocheteau (2011), §9.3 (new): for `u = 2√q`, `c = q`, a root `ρ ∈ (0, 1)` of `G`
gives the equilibrium `φ₁ = 1/(2Mρ)`, `φ₂ = 1/(2Mρ²)`, `q^m = 1/ρ²`, `q^b = w²`, `b = 2Mwρ²`,
`Δ = 2M(1 − wρ²) > 0`, `ϖ = w/ρ`, with `w = w(ρ)`. -/
theorem sqrt_eqm_of_root {α δ ρ : ℝ} (hM : 0 < M) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hG : gpoly α δ ρ = 0) :
    FrictionsEqm (fun q => (Real.sqrt q)⁻¹) (fun q => q) α δ M (1 / (2 * M * ρ))
      (1 / (2 * M * ρ ^ 2)) ρ (1 / ρ ^ 2) (wpoly α δ ρ ^ 2) (2 * M * wpoly α δ ρ * ρ ^ 2)
      (2 * M * (1 - wpoly α δ ρ * ρ ^ 2)) (wpoly α δ ρ / ρ) := by
  obtain ⟨hρ0, hρ1⟩ := hρ
  set w := wpoly α δ ρ with hw
  have hd : 0 < δ * (1 - α) := mul_pos hδ0 (sub_pos.2 hα1)
  have hne : (1 : ℝ) - α ≠ 0 := (sub_pos.2 hα1).ne'
  have hwpos : 0 < w := by
    rw [hw]
    unfold wpoly
    have := mul_pos (sub_pos.2 hδ1) (sub_pos.2 hα1)
    nlinarith [mul_pos (mul_pos hδ0 hα0) hρ0, mul_pos hd (pow_pos hρ0 2), mul_pos this hρ0,
      mul_pos (sub_pos.2 hδ1) hα0]
  have hw1 : w < 1 := by
    have h := wpoly_sub_one α δ ρ
    rw [← hw] at h
    have hk : 0 < δ * (1 - α) * ρ + 1 - (1 - δ) * α := by
      nlinarith [mul_pos hd hρ0, mul_lt_mul_of_pos_left hα1 (sub_pos.2 hδ1)]
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 hρ1) hk]
  have hwr : w * ρ ^ 2 < 1 := by
    have : ρ ^ 2 < 1 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left this hwpos]
  have hM2 : 0 < 2 * M := by linarith
  refine ⟨by positivity, by positivity, hρ0, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [show (1 : ℝ) / ρ ^ 2 = (1 / ρ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    field_simp
  · field_simp
  · rw [varpi, hw, wpoly]
    field_simp
    ring
  · rw [Real.sqrt_sq hwpos.le]
    field_simp
  · field_simp
  · ring
  · refine Or.inr ⟨by field_simp, ?_⟩
    nlinarith
  · have hG' := hG
    unfold gpoly at hG'
    rw [← hw] at hG'
    have key : (1 - δ) * α * (2 * M * w * ρ ^ 2) + 2 * M * (1 - w * ρ ^ 2) =
        ρ * (δ * (1 - α) * (2 * M * w * ρ ^ 2)) := by
      linear_combination (-2 * M) * hG'
    have hDpos : 0 < δ * (1 - α) * (2 * M * w * ρ ^ 2) := by positivity
    have hn : ¬ δ * (1 - α) * (2 * M * w * ρ ^ 2) / 2 ≤
        (1 - δ) * α * (2 * M * w * ρ ^ 2) / 2 + 2 * M * (1 - w * ρ ^ 2) / 2 := by
      intro h
      nlinarith
    simp only [rho920, hn, ↓reduceIte]
    rw [key]
    field_simp

/-- Nosal and Rocheteau (2011), §9.3 (new): in an equilibrium of the `u = 2√q`, `c = q` economy
with `φ₂ = φ₁/ρ`, every variable is the function of `ρ` given in `sqrt_eqm_of_root`. -/
theorem sqrt_values_of_phi2_eq
    (h : FrictionsEqm (fun q => (Real.sqrt q)⁻¹) (fun q => q) α δ M φ1 φ2 ρ qm qb b Δ ϖ)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hφ : φ2 = φ1 / ρ) :
    φ1 = 1 / (2 * M * ρ) ∧ φ2 = 1 / (2 * M * ρ ^ 2) ∧ qm = 1 / ρ ^ 2 ∧
      qb = wpoly α δ ρ ^ 2 ∧ b = 2 * M * wpoly α δ ρ * ρ ^ 2 ∧
        Δ = 2 * M * (1 - wpoly α δ ρ * ρ ^ 2) ∧ ϖ = wpoly α δ ρ / ρ := by
  have h1 := h.phi1_pos
  have h2 := h.phi2_pos
  have hρ0 := h.rho_pos
  have hϖ := h.varpi_pos hα0 hα1 hδ0 hδ1
  have e95 : (Real.sqrt qm)⁻¹ = φ1 / φ2 := h.eq_95
  have e97 : qm = 2 * M * φ2 := h.eq_97
  have e916 : (Real.sqrt qb)⁻¹ = φ2 / (ϖ * φ1) := h.eq_916
  have e917 : b = qb / (ϖ * φ1) := h.eq_917
  have h18 := h.eq_918
  have hϖw : ϖ = wpoly α δ ρ / ρ := by
    rw [h.eq_915, ← mul_varpi_eq_wpoly α δ hρ0.ne']
    field_simp
  have hwpos : 0 < wpoly α δ ρ := by
    rw [← mul_varpi_eq_wpoly α δ hρ0.ne', ← h.eq_915]
    exact mul_pos hρ0 hϖ
  have hM : M ≠ 0 := by
    intro hM
    have hq := h.qm_pos
    rw [e97, hM, mul_zero, zero_mul] at hq
    exact lt_irrefl 0 hq
  have hr : φ1 / φ2 = ρ := by rw [hφ]; field_simp
  have hqm : qm = 1 / ρ ^ 2 := by
    rw [hr] at e95
    have hs : Real.sqrt qm = 1 / ρ := by rw [← e95, one_div, inv_inv]
    rw [← Real.sq_sqrt h.qm_pos.le, hs]
    ring
  have hφ2 : φ2 = 1 / (2 * M * ρ ^ 2) := by
    rw [hqm] at e97
    field_simp
    field_simp at e97
    linarith
  have hφ1 : φ1 = 1 / (2 * M * ρ) := by
    rw [hφ2] at hφ
    have : φ1 = ρ * (1 / (2 * M * ρ ^ 2)) := by
      rw [hφ]
      field_simp
    rw [this]
    field_simp
  have hratio : φ2 / (ϖ * φ1) = 1 / wpoly α δ ρ := by
    rw [hφ2, hφ1, hϖw]
    field_simp
  have hqb : qb = wpoly α δ ρ ^ 2 := by
    rw [hratio] at e916
    have hs : Real.sqrt qb = wpoly α δ ρ := by
      rw [← inv_inv (Real.sqrt qb), e916]
      field_simp
    rw [← Real.sq_sqrt h.qb_pos.le, hs]
  have hb : b = 2 * M * wpoly α δ ρ * ρ ^ 2 := by
    rw [e917, hqb, hϖw, hφ1]
    field_simp
  refine ⟨hφ1, hφ2, hqm, hqb, hb, ?_, hϖw⟩
  rw [hb] at h18
  linarith

/-- Nosal and Rocheteau (2011), §9.3 (new): for `u = 2√q`, `c = q` and `α < δ` there is exactly one
equilibrium: `ρ` is the unique root of `G` in `(0, 1)` and all other variables are as in
`sqrt_eqm_of_root`. -/
theorem sqrtLinear_existsUnique_of_lt (hM : 0 < M) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hαδ : α < δ) :
    ∃ ρ0, ρ0 ∈ Set.Ioo (0 : ℝ) 1 ∧ gpoly α δ ρ0 = 0 ∧
      FrictionsEqm (mrs sqrtLinear) sqrtLinear.c α δ M (1 / (2 * M * ρ0))
        (1 / (2 * M * ρ0 ^ 2)) ρ0 (1 / ρ0 ^ 2) (wpoly α δ ρ0 ^ 2)
        (2 * M * wpoly α δ ρ0 * ρ0 ^ 2) (2 * M * (1 - wpoly α δ ρ0 * ρ0 ^ 2))
        (wpoly α δ ρ0 / ρ0) ∧
      ∀ φ1 φ2 ρ qm qb b Δ ϖ,
        FrictionsEqm (mrs sqrtLinear) sqrtLinear.c α δ M φ1 φ2 ρ qm qb b Δ ϖ →
          ρ = ρ0 ∧ φ1 = 1 / (2 * M * ρ0) ∧ φ2 = 1 / (2 * M * ρ0 ^ 2) ∧ qm = 1 / ρ0 ^ 2 ∧
            qb = wpoly α δ ρ0 ^ 2 ∧ b = 2 * M * wpoly α δ ρ0 * ρ0 ^ 2 ∧
              Δ = 2 * M * (1 - wpoly α δ ρ0 * ρ0 ^ 2) ∧ ϖ = wpoly α δ ρ0 / ρ0 := by
  have hcongr : ∀ {φ1 φ2 ρ qm qb b Δ ϖ : ℝ},
      FrictionsEqm (mrs sqrtLinear) sqrtLinear.c α δ M φ1 φ2 ρ qm qb b Δ ϖ ↔
        FrictionsEqm (fun q => (Real.sqrt q)⁻¹) (fun q => q) α δ M φ1 φ2 ρ qm qb b Δ ϖ :=
    frictionsEqm_congr (fun _ hq => sqrtLinear_mrs hq) (fun _ _ => rfl)
  obtain ⟨ρ0, ⟨hρ0, hG0⟩, huniq⟩ := existsUnique_gpoly_root hα0 hα1 hδ0 hδ1 hαδ
  refine ⟨ρ0, hρ0, hG0, hcongr.mpr (sqrt_eqm_of_root hM hα0 hα1 hδ0 hδ1 hρ0 hG0), ?_⟩
  intro φ1 φ2 ρ qm qb b Δ ϖ h
  have hρ := rho_lt_one_of_alpha_lt_delta sqrtLinear_smooth h hα0 hα1 hδ0 hδ1 hαδ
  have hφ := phi2_eq_of_rho_lt_one sqrtLinear_frictionlessUnique h hα0 hα1 hδ0 hδ1 hρ
  have h' := hcongr.mp h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := sqrt_values_of_phi2_eq h' hα0 hα1 hδ0 hδ1 hφ
  have hρ0' : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨h.rho_pos, hρ⟩
  have hG : gpoly α δ ρ = 0 := by
    have h20 := h'.eq_920
    have hb := h'.b_pos hα0 hα1 hδ0 hδ1 (fun _ hq => hq)
    have hshort := (rho920_lt_one_iff hα1 hδ0 hb).mp (by rw [← h20]; exact hρ)
    have hn : ¬ δ * (1 - α) * b / 2 ≤ (1 - δ) * α * b / 2 + Δ / 2 := by
      intro hc
      linarith
    simp only [rho920, hn, ↓reduceIte] at h20
    have hD : 0 < δ * (1 - α) * b := mul_pos (mul_pos hδ0 (sub_pos.2 hα1)) hb
    rw [eq_div_iff hD.ne', e5, e6] at h20
    unfold gpoly
    have hM2 : (2 * M) ≠ 0 := by positivity
    apply mul_left_cancel₀ hM2
    linear_combination h20
  have hρeq : ρ = ρ0 := huniq ρ ⟨hρ0', hG⟩
  subst hρeq
  exact ⟨rfl, e1, e2, e3, e4, e5, e6, e7⟩

/-- Nosal and Rocheteau (2011), p. 240 and §9.3 (new): for `u = 2√q`, `c = q` and `α ≥ δ` the
unique equilibrium is the efficient one: `φ₁ = φ₂ = 1/2M`, `ρ = 1`, `q^m = q^b = 1`, `b = 2M`,
`Δ = 0`, `ϖ = 1`. -/
theorem sqrtLinear_eqm_iff_of_le (hM : 0 < M) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hδα : δ ≤ α) :
    FrictionsEqm (mrs sqrtLinear) sqrtLinear.c α δ M φ1 φ2 ρ qm qb b Δ ϖ ↔
      φ1 = 1 / (2 * M) ∧ φ2 = 1 / (2 * M) ∧ ρ = 1 ∧ qm = 1 ∧ qb = 1 ∧ b = 2 * M ∧ Δ = 0 ∧
        ϖ = 1 := by
  rw [frictionsEqm_iff_of_le sqrtLinear_smooth sqrtLinear_frictionlessUnique hM hα0 hα1 hδ0
    hδ1 hδα, sqrtLinear_qstar]
  rfl

end NosalRocheteau.Settlement.Frictions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Settlement and default risk

Nosal and Rocheteau (2011), Chapter 9 "Money, Negotiable Debt, and Settlement", Section 9.4
"Settlement and Default Risk", eqs. (9.21)–(9.30), pp. 242–246, and the second part of the
appendix, pp. 249–250.

A debtor repays with probability `ϱ ∈ (0, 1]`. The actuarial price of a resold IOU is the
conditional probability of repayment given no early arrival, `ρ* = ϱ(1 − α)/(1 − ϱα)` (9.24)
(`rhoStar_eq_cond`, by Bayes' rule on three outcomes). The expected value `ϖ` of a dollar of debt
is the expectation of Table 9.2 (`varpi925_eq_expectation`), and (9.25) ⇔ (9.26)
(`varpi925_eq_926`). The resale price (9.29) is (9.30) (`eq_929_iff_930`).

The invariance theorem: `(b, ρ, ϖ, …)` solves the default system (`DefaultEqm`) iff
`(ϱb, ρ/ρ*, ϖ/ϱ, …)` solves the no-default system of §9.3 (`invariance_iff`), a bijection of
solution sets (`invariance_bijOn`); hence `(φ₁, φ₂, q^m, q^b, Δ)` do not depend on `ϱ`
(`allocation_indep`). There is no liquidity shortage iff `α ≥ δ`, for every `ϱ`
(`noShortage_iff`, `default_rho_eq_rhoStar_iff`).

Printed error (p. 250): the re-expressed (9.28) reads "`Δ = 0` if `φ₂ > ρ̃φ₁`; `Δ ∈ [0, 2M]` if
`φ₂ = ρ̃φ₁`"; it must be `φ₂ > φ₁/ρ̃` and `φ₂ = φ₁/ρ̃`, since `(ρ*/ρ)φ₁ = φ₁/ρ̃`. As printed, the
claimed identity with (9.19) fails (`printed928_ne_corrected`), and the printed system excludes a
genuine equilibrium (`printed_appendix_excludes_eqm`). The book's list of equilibrium conditions
(p. 245) omits the definition of `ϖ`, (9.25)–(9.26); `DefaultEqm` includes it, as the appendix does.
-/

namespace NosalRocheteau.Settlement.Default

open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.Settlement.Frictionless NosalRocheteau.Settlement.Frictions

/-! ### The actuarial price (9.24) -/

/-- Nosal and Rocheteau (2011), eq. (9.24), p. 243: the actuarial price `ρ* = ϱ(1 − α)/(1 − ϱα)`. -/
noncomputable def rhoStar (ϱ α : ℝ) : ℝ := ϱ * (1 - α) / (1 - ϱ * α)

/-- Nosal and Rocheteau (2011), p. 243: the three outcomes of an IOU: not repaid (`0`, probability
`1 − ϱ`), repaid early (`1`, `ϱα`), repaid late (`2`, `ϱ(1 − α)`). -/
def outcomeProb (ϱ α : ℝ) : Fin 3 → ℝ := ![1 - ϱ, ϱ * α, ϱ * (1 - α)]

/-- Nosal and Rocheteau (2011), p. 243: the outcome probabilities sum to one. -/
theorem outcomeProb_sum (ϱ α : ℝ) : ∑ i, outcomeProb ϱ α i = 1 := by
  simp only [Fin.sum_univ_three, outcomeProb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Nosal and Rocheteau (2011), p. 243: `Pr[no early arrival] = 1 − ϱ + ϱ(1 − α) = 1 − ϱα`. -/
theorem prob_noEarly (ϱ α : ℝ) :
    ∑ i ∈ ({0, 2} : Finset (Fin 3)), outcomeProb ϱ α i = 1 - ϱ * α := by
  rw [Finset.sum_pair (by decide)]
  simp only [outcomeProb, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Nosal and Rocheteau (2011), eq. (9.24), p. 243 (Bayes' rule): `ρ*` is
`Pr[no default | no early arrival] = Pr[no default ∩ no early arrival]/Pr[no early arrival]`. -/
theorem rhoStar_eq_cond (ϱ α : ℝ) :
    rhoStar ϱ α = (∑ i ∈ ({2} : Finset (Fin 3)), outcomeProb ϱ α i) /
      ∑ i ∈ ({0, 2} : Finset (Fin 3)), outcomeProb ϱ α i := by
  rw [prob_noEarly, Finset.sum_singleton, rhoStar]
  simp only [outcomeProb, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- Nosal and Rocheteau (2011), p. 243: `1 − ϱα > 0` for `ϱ ≤ 1`, `α < 1`, `0 ≤ α`. -/
theorem one_sub_mul_pos {ϱ α : ℝ} (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) : 0 < 1 - ϱ * α := by
  nlinarith [mul_le_mul_of_nonneg_right hϱ1 hα0]

/-- Nosal and Rocheteau (2011), eq. (9.24): `ρ* > 0`. -/
theorem rhoStar_pos {ϱ α : ℝ} (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    0 < rhoStar ϱ α :=
  div_pos (mul_pos hϱ0 (sub_pos.2 hα1)) (one_sub_mul_pos hϱ1 hα0 hα1)

/-- Nosal and Rocheteau (2011), eq. (9.24): `ρ* ≤ 1`, with `ρ* = 1` when `ϱ = 1`. -/
theorem rhoStar_le_one {ϱ α : ℝ} (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    rhoStar ϱ α ≤ 1 := by
  rw [rhoStar, div_le_one (one_sub_mul_pos hϱ1 hα0 hα1)]
  linarith

/-- Nosal and Rocheteau (2011), eq. (9.24): without default risk, `ρ* = 1`. -/
theorem rhoStar_one {α : ℝ} (hα1 : α < 1) : rhoStar 1 α = 1 := by
  simp only [rhoStar, one_mul]
  exact div_self (sub_pos.2 hα1).ne'

/-- Nosal and Rocheteau (2011), eq. (9.24), pp. 243–245: `(1 − ϱα)ρ* = ϱ(1 − α)`, the
substitution behind (9.26) and (9.30). -/
theorem one_sub_mul_rhoStar {ϱ α : ℝ} (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (1 - ϱ * α) * rhoStar ϱ α = ϱ * (1 - α) := by
  rw [rhoStar, mul_div_cancel₀ _ (one_sub_mul_pos hϱ1 hα0 hα1).ne']

/-! ### The value of debt (9.25)–(9.26) and Table 9.2 -/

/-- Nosal and Rocheteau (2011), eq. (9.25), p. 243:
`ϖ = ϱα(δ + (1 − δ)ρ*/ρ) + ϱ(1 − α)(1 − δ) + δ(1 − ϱα)ρ`. -/
noncomputable def varpi925 (ϱ α δ ρ ρs : ℝ) : ℝ :=
  ϱ * α * (δ + (1 - δ) * ρs / ρ) + ϱ * (1 - α) * (1 - δ) + δ * (1 - ϱ * α) * ρ

/-- Nosal and Rocheteau (2011), Table 9.2, p. 244: the value of a one-dollar IOU when the
creditor leaves early (`true`) or late and the debtor never arrives (`0`), arrives early (`1`)
or late (`2`). -/
noncomputable def table92 (ρ ρs : ℝ) (leaveEarly : Bool) : Fin 3 → ℝ :=
  if leaveEarly then ![ρ, 1, ρ] else ![0, ρs / ρ, 1]

/-- Nosal and Rocheteau (2011), eq. (9.25) and Table 9.2, pp. 243–244: `ϖ` is the expectation of
Table 9.2. -/
theorem varpi925_eq_expectation (ϱ α δ ρ ρs : ℝ) :
    ∑ l : Bool, ∑ i : Fin 3, (if l then δ else 1 - δ) * outcomeProb ϱ α i * table92 ρ ρs l i =
      varpi925 ϱ α δ ρ ρs := by
  simp only [Fintype.sum_bool, Fin.sum_univ_three, ↓reduceIte, Bool.false_eq_true, table92,
    outcomeProb, varpi925, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Nosal and Rocheteau (2011), eq. (9.26), p. 243: the bracket of (9.26). -/
noncomputable def bracket926 (α δ ρ ρs : ℝ) : ℝ :=
  δ * α + (1 - δ) * α * (ρs / ρ) + (1 - δ) * (1 - α) + δ * (1 - α) * (ρ / ρs)

/-- Nosal and Rocheteau (2011), eqs. (9.25)–(9.26), p. 243: "or, equivalently from (9.24)",
`ϖ = ϱ[δα + (1 − δ)αρ*/ρ + (1 − δ)(1 − α) + δ(1 − α)ρ/ρ*]`. -/
theorem varpi925_eq_926 {ϱ α δ ρ : ℝ} (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hρ : ρ ≠ 0) : varpi925 ϱ α δ ρ (rhoStar ϱ α) = ϱ * bracket926 α δ ρ (rhoStar ϱ α) := by
  have hs := (rhoStar_pos hϱ0 hϱ1 hα0 hα1).ne'
  have key : δ * (1 - ϱ * α) * ρ = ϱ * (δ * (1 - α) * (ρ / rhoStar ϱ α)) := by
    rw [show ϱ * (δ * (1 - α) * (ρ / rhoStar ϱ α)) = δ * ρ * (ϱ * (1 - α)) / rhoStar ϱ α by ring,
      ← one_sub_mul_rhoStar hϱ1 hα0 hα1]
    field_simp
  rw [varpi925, bracket926, key]
  ring

/-- Nosal and Rocheteau (2011), eq. (9.26) and appendix p. 250: the bracket of (9.26) is the
no-default value (9.15) at the price `ρ̃ = ρ/ρ*`. -/
theorem bracket926_eq_varpi (α δ : ℝ) {ρ ρs : ℝ} (hρ : ρ ≠ 0) (hρs : ρs ≠ 0) :
    bracket926 α δ ρ ρs = varpi α δ (ρ / ρs) := by
  rw [bracket926, varpi]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 242: "In the absence of any settlement frictions, it will be
the case that `ϖ = ϱ`": at the actuarial price `ρ = ρ*`, (9.25) gives `ϖ = ϱ`. -/
theorem varpi925_at_rhoStar {ϱ α δ : ℝ} (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α)
    (hα1 : α < 1) : varpi925 ϱ α δ (rhoStar ϱ α) (rhoStar ϱ α) = ϱ := by
  rw [varpi925_eq_926 hϱ0 hϱ1 hα0 hα1 (rhoStar_pos hϱ0 hϱ1 hα0 hα1).ne',
    bracket926_eq_varpi α δ (rhoStar_pos hϱ0 hϱ1 hα0 hα1).ne'
      (rhoStar_pos hϱ0 hϱ1 hα0 hα1).ne', div_self (rhoStar_pos hϱ0 hϱ1 hα0 hα1).ne',
    varpi_one, mul_one]

/-- Nosal and Rocheteau (2011), p. 242: with `ϖ = ϱ`, (9.23) is identical to (9.10). -/
theorem eq_923_no_friction {ϱ φ1 φ2 : ℝ} (hϱ : ϱ ≠ 0) : ϱ * φ2 / (ϱ * φ1) = φ2 / φ1 :=
  mul_div_mul_left φ2 φ1 hϱ

/-- Nosal and Rocheteau (2011), eqs. (9.21)–(9.23), p. 242: the late buyer's problem
`max u(q^b) − ϱφ₂ b` subject to `−c(q^b) + ϖφ₁ b = 0` is solved at `q^b > 0` iff
`u'(q^b)/c'(q^b) = ϱφ₂/(ϖφ₁)`. -/
theorem eq_923_of_problem {P : DMPrefs} (hS : P.Smooth) {ϱ φ1 φ2 ϖ qb : ℝ} (hϱ : 0 < ϱ)
    (hφ1 : 0 < φ1) (hφ2 : 0 < φ2) (hϖ : 0 < ϖ) (hqb : 0 < qb) :
    IsMaxOn (fun x => P.u x - ϱ * φ2 * (P.c x / (ϖ * φ1))) (Set.Ici 0) qb ↔
      mrs P qb = ϱ * φ2 / (ϖ * φ1) :=
  late_isMaxOn_iff hS (mul_pos hϱ hφ2) (mul_pos hϖ hφ1) hqb

/-! ### The resale price (9.29)–(9.30) -/

/-- Nosal and Rocheteau (2011), eq. (9.29), p. 245: `ρ = ρ*` if
`(1 − δ)αϱb/2 + Δ/2 ≥ δ(1 − ϱα)bρ*/2`, and `ρ = ((1 − δ)αϱb + Δ)/(δ(1 − ϱα)b)` otherwise. -/
noncomputable def rho929 (ϱ α δ b Δ : ℝ) : ℝ :=
  if δ * (1 - ϱ * α) * b * rhoStar ϱ α / 2 ≤ (1 - δ) * α * (ϱ * b) / 2 + Δ / 2 then rhoStar ϱ α
  else ((1 - δ) * α * (ϱ * b) + Δ) / (δ * (1 - ϱ * α) * b)

/-- Nosal and Rocheteau (2011), eqs. (9.29)–(9.30), p. 245: "Substituting `1 − ϱα` by its
expression given by (9.24) into (9.29)": `ρ` solves (9.29) iff `ρ/ρ*` is given by (9.30), which is
(9.20) with `b` replaced by `ϱb`. -/
theorem eq_929_iff_930 {ϱ α δ b Δ ρ : ℝ} (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ρ = rho929 ϱ α δ b Δ ↔ ρ / rhoStar ϱ α = rho920 α δ (ϱ * b) Δ := by
  have hs := rhoStar_pos hϱ0 hϱ1 hα0 hα1
  have e := one_sub_mul_rhoStar hϱ1 hα0 hα1
  have hD : δ * (1 - ϱ * α) * b * rhoStar ϱ α = δ * (1 - α) * (ϱ * b) := by
    rw [show δ * (1 - ϱ * α) * b * rhoStar ϱ α = δ * b * ((1 - ϱ * α) * rhoStar ϱ α) by ring, e]
    ring
  unfold rho929 rho920
  rw [hD]
  split_ifs with h
  · rw [div_eq_one_iff_eq hs.ne']
  · rw [← hD, ← div_div ((1 - δ) * α * (ϱ * b) + Δ) (δ * (1 - ϱ * α) * b) (rhoStar ϱ α),
      div_left_inj' hs.ne']

/-! ### The equilibrium and the invariance theorem -/

variable (R c : ℝ → ℝ) (α δ ϱ M φ1 φ2 ρ qm qb b Δ ϖ : ℝ)

/-- Nosal and Rocheteau (2011), p. 245: an equilibrium with default risk is a list
`(φ₁, φ₂, ρ, q^m, q^b, b, Δ)` satisfying (9.2)–(9.4) (as (9.5), (9.7)), (9.22), (9.23), (9.27),
(9.28), (9.30), with `ϖ` given by (9.26). -/
structure DefaultEqm : Prop where
  phi1_pos : 0 < φ1
  phi2_pos : 0 < φ2
  rho_pos : 0 < ρ
  qm_pos : 0 < qm
  qb_pos : 0 < qb
  eq_95 : R qm = φ1 / φ2
  eq_97 : c qm = 2 * M * φ2
  eq_922 : -c qb + ϖ * φ1 * b = 0
  eq_923 : R qb = ϱ * φ2 / (ϖ * φ1)
  eq_926 : ϖ = ϱ * bracket926 α δ ρ (rhoStar ϱ α)
  eq_927 : Δ / 2 + ϱ * b / 2 = M
  eq_928 : (rhoStar ϱ α / ρ * φ1 < φ2 ∧ Δ = 0) ∨
    (φ2 = rhoStar ϱ α / ρ * φ1 ∧ 0 ≤ Δ ∧ Δ ≤ 2 * M)
  eq_930 : ρ / rhoStar ϱ α = rho920 α δ (ϱ * b) Δ

variable {R c α δ ϱ M φ1 φ2 ρ qm qb b Δ ϖ}

/-- Nosal and Rocheteau (2011), appendix pp. 249–250 (with the corrected (9.28)): `(b, ρ, ϖ, …)`
is an equilibrium with default risk iff `(ϱb, ρ/ρ*, ϖ/ϱ, …)` is an equilibrium of the no-default
economy of §9.3. -/
theorem invariance_iff (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hc : ∀ q, 0 < q → 0 < c q) :
    DefaultEqm R c α δ ϱ M φ1 φ2 ρ qm qb b Δ ϖ ↔
      FrictionsEqm R c α δ M φ1 φ2 (ρ / rhoStar ϱ α) qm qb (ϱ * b) Δ (ϖ / ϱ) := by
  have hs := rhoStar_pos hϱ0 hϱ1 hα0.le hα1
  constructor
  · intro h
    have h1 := h.phi1_pos
    have hρt : 0 < ρ / rhoStar ϱ α := div_pos h.rho_pos hs
    have hϖt : ϖ / ϱ = varpi α δ (ρ / rhoStar ϱ α) := by
      rw [h.eq_926, mul_div_cancel_left₀ _ hϱ0.ne', bracket926_eq_varpi α δ h.rho_pos.ne' hs.ne']
    have hϖ : 0 < ϖ := by
      have := varpi_pos hα0 hα1 hδ0 hδ1 hρt
      rw [← hϖt] at this
      exact (div_pos_iff_of_pos_right hϱ0).mp this
    have h27 := h.eq_927
    refine ⟨h1, h.phi2_pos, hρt, h.qm_pos, h.qb_pos, h.eq_95, h.eq_97, hϖt, ?_, ?_, by linarith,
      ?_, h.eq_930⟩
    · rw [h.eq_923]
      field_simp
    · have h22 := h.eq_922
      field_simp
      linarith
    · have e : φ1 / (ρ / rhoStar ϱ α) = rhoStar ϱ α / ρ * φ1 := by
        field_simp
      rw [e]
      rcases h.eq_928 with ⟨h3, h4⟩ | ⟨h3, h4, _⟩
      · exact Or.inl ⟨h3, h4⟩
      · exact Or.inr ⟨h3, h4⟩
  · intro h
    have h1 := h.phi1_pos
    have hρ : 0 < ρ := by
      have := h.rho_pos
      rwa [div_pos_iff_of_pos_right hs] at this
    have hϖt := h.varpi_pos hα0 hα1 hδ0 hδ1
    have hϖ : 0 < ϖ := (div_pos_iff_of_pos_right hϱ0).mp hϖt
    have hb := h.b_pos hα0 hα1 hδ0 hδ1 hc
    have h18 := h.eq_918
    refine ⟨h1, h.phi2_pos, hρ, h.qm_pos, h.qb_pos, h.eq_95, h.eq_97, ?_, ?_, ?_, by linarith,
      ?_, h.eq_920⟩
    · have h17 := h.eq_917
      rw [eq_div_iff (mul_pos hϖt h1).ne'] at h17
      field_simp at h17
      linarith
    · rw [h.eq_916]
      field_simp
    · have h15 := h.eq_915
      rw [← bracket926_eq_varpi α δ hρ.ne' hs.ne'] at h15
      rw [← h15]
      field_simp
    · have e : φ1 / (ρ / rhoStar ϱ α) = rhoStar ϱ α / ρ * φ1 := by
        field_simp
      have h19 := h.eq_919
      rw [e] at h19
      rcases h19 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨h3, h4⟩
      · exact Or.inr ⟨h3, h4, by nlinarith [mul_pos hϱ0 hb]⟩

/-- Nosal and Rocheteau (2011), appendix pp. 249–250: the change of variables
`(b, ρ, ϖ) ↦ (ϱb, ρ/ρ*, ϖ/ϱ)` is a bijection from the default equilibria onto the no-default
equilibria with the same `(φ₁, φ₂, q^m, q^b, Δ)`. -/
theorem invariance_bijOn (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hc : ∀ q, 0 < q → 0 < c q) :
    Set.BijOn (fun x : ℝ × ℝ × ℝ => (ϱ * x.1, x.2.1 / rhoStar ϱ α, x.2.2 / ϱ))
      {x | DefaultEqm R c α δ ϱ M φ1 φ2 x.2.1 qm qb x.1 Δ x.2.2}
      {y | FrictionsEqm R c α δ M φ1 φ2 y.2.1 qm qb y.1 Δ y.2.2} := by
  have hs := (rhoStar_pos hϱ0 hϱ1 hα0.le hα1).ne'
  refine ⟨fun x hx => (invariance_iff hϱ0 hϱ1 hα0 hα1 hδ0 hδ1 hc).mp hx, ?_, ?_⟩
  · rintro ⟨x1, x2, x3⟩ _ ⟨y1, y2, y3⟩ _ hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨e1, e2, e3⟩ := hxy
    refine Prod.ext (mul_left_cancel₀ hϱ0.ne' e1) (Prod.ext ?_ ?_)
    · exact (div_left_inj' hs).mp e2
    · exact (div_left_inj' hϱ0.ne').mp e3
  · rintro ⟨y1, y2, y3⟩ hy
    refine ⟨(y1 / ϱ, y2 * rhoStar ϱ α, y3 * ϱ), ?_, ?_⟩
    · change DefaultEqm R c α δ ϱ M φ1 φ2 (y2 * rhoStar ϱ α) qm qb (y1 / ϱ) Δ (y3 * ϱ)
      rw [invariance_iff hϱ0 hϱ1 hα0 hα1 hδ0 hδ1 hc]
      have e1 : ϱ * (y1 / ϱ) = y1 := by field_simp
      have e2 : y2 * rhoStar ϱ α / rhoStar ϱ α = y2 := by field_simp
      have e3 : y3 * ϱ / ϱ = y3 := by field_simp
      rw [e1, e2, e3]
      exact hy
    · simp only [Prod.mk.injEq]
      refine ⟨by field_simp, by field_simp, by field_simp⟩

/-- Nosal and Rocheteau (2011), p. 245: "Hence `(φ₁, φ₂, q^m, q^b, Δ)` coincide with their values
in the no-default economy": they are supported by a default equilibrium iff by a no-default one. -/
theorem allocation_indep (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hc : ∀ q, 0 < q → 0 < c q) :
    (∃ b ρ ϖ, DefaultEqm R c α δ ϱ M φ1 φ2 ρ qm qb b Δ ϖ) ↔
      ∃ b ρ ϖ, FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ := by
  constructor
  · rintro ⟨b, ρ, ϖ, h⟩
    exact ⟨_, _, _, (invariance_iff hϱ0 hϱ1 hα0 hα1 hδ0 hδ1 hc).mp h⟩
  · rintro ⟨b, ρ, ϖ, h⟩
    obtain ⟨x, hx, _⟩ := (invariance_bijOn (R := R) (M := M) (φ1 := φ1) (φ2 := φ2) (qm := qm)
      (qb := qb) (Δ := Δ) hϱ0 hϱ1 hα0 hα1 hδ0 hδ1 hc).surjOn (show (b, ρ, ϖ) ∈ _ from h)
    exact ⟨x.1, x.2.1, x.2.2, hx⟩

/-- Nosal and Rocheteau (2011), p. 245: "The value of money and the quantities traded in the DM
are not affected by the probability of default": the supported `(φ₁, φ₂, q^m, q^b, Δ)` are the
same for any two repayment probabilities `ϱ, ϱ'`. -/
theorem allocation_indep_of_two {ϱ' : ℝ} (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hϱ0' : 0 < ϱ')
    (hϱ1' : ϱ' ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hc : ∀ q, 0 < q → 0 < c q) :
    (∃ b ρ ϖ, DefaultEqm R c α δ ϱ M φ1 φ2 ρ qm qb b Δ ϖ) ↔
      ∃ b ρ ϖ, DefaultEqm R c α δ ϱ' M φ1 φ2 ρ qm qb b Δ ϖ := by
  rw [allocation_indep hϱ0 hϱ1 hα0 hα1 hδ0 hδ1 hc, allocation_indep hϱ0' hϱ1' hα0 hα1 hδ0 hδ1 hc]

/-! ### Liquidity shortage -/

/-- Nosal and Rocheteau (2011), p. 245: "the condition `ϱα(1 − δ) ≥ δ(1 − αϱ)ρ*` is equivalent to
`α ≥ δ`", for every `ϱ ∈ (0, 1]`. -/
theorem noShortage_iff {ϱ α δ : ℝ} (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    δ * (1 - α * ϱ) * rhoStar ϱ α ≤ ϱ * α * (1 - δ) ↔ δ ≤ α := by
  have e := one_sub_mul_rhoStar hϱ1 hα0 hα1
  rw [mul_comm α ϱ, mul_assoc, e]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Nosal and Rocheteau (2011), p. 245: the demand for liquidity
`δρ*(1 − αϱ)b/2 = δϱ(1 − α)b/2`. -/
theorem liquidity_demand_eq {ϱ α δ b : ℝ} (hϱ1 : ϱ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    δ * rhoStar ϱ α * (1 - α * ϱ) * b / 2 = δ * ϱ * (1 - α) * b / 2 := by
  have e := one_sub_mul_rhoStar hϱ1 hα0 hα1
  rw [mul_comm α ϱ, show δ * rhoStar ϱ α * (1 - ϱ * α) * b / 2 =
    δ * ((1 - ϱ * α) * rhoStar ϱ α) * b / 2 by ring, e]
  ring

/-- Nosal and Rocheteau (2011), p. 245: with default risk, the resale price is actuarial
(`ρ = ρ*`, no liquidity shortage) iff `α ≥ δ`, whatever `ϱ`. -/
theorem default_rho_eq_rhoStar_iff {P : DMPrefs} (hS : P.Smooth)
    (h : DefaultEqm (mrs P) P.c α δ ϱ M φ1 φ2 ρ qm qb b Δ ϖ) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ρ = rhoStar ϱ α ↔ δ ≤ α := by
  have hs := rhoStar_pos hϱ0 hϱ1 hα0.le hα1
  have h' := (invariance_iff hϱ0 hϱ1 hα0 hα1 hδ0 hδ1 (fun _ hq => P.c_pos hq)).mp h
  rw [← rho_eq_one_iff hS h' hα0 hα1 hδ0 hδ1, div_eq_one_iff_eq hs.ne']

/-- Nosal and Rocheteau (2011), pp. 245–246: with default risk and `α < δ`, `q^b < q* < q^m`:
"the presence of an idiosyncratic default risk does not make it more likely that the settlement
frictions will generate a shortage of liquidity", nor less. -/
theorem default_qb_lt_qstar_lt_qm {P : DMPrefs} (hS : P.Smooth)
    (h : DefaultEqm (mrs P) P.c α δ ϱ M φ1 φ2 ρ qm qb b Δ ϖ) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hαδ : α < δ) :
    qb < P.qstar ∧ P.qstar < qm := by
  have h' := (invariance_iff hϱ0 hϱ1 hα0 hα1 hδ0 hδ1 (fun _ hq => P.c_pos hq)).mp h
  exact qb_lt_qstar_lt_qm hS h' hα0 hα1 hδ0 hδ1
    (rho_lt_one_of_alpha_lt_delta hS h' hα0 hα1 hδ0 hδ1 hαδ)

/-- Nosal and Rocheteau (2011), pp. 242 and 246: with default risk, `α ≥ δ` and (H), the
equilibrium allocation is efficient; the default risk is priced into the debt: `b = 2M/ϱ`,
`ρ = ρ*`, `ϖ = ϱ`. -/
theorem default_eqm_iff_of_le {P : DMPrefs} (hS : P.Smooth)
    (hU : FrictionlessUnique (mrs P) P.c M) (hM : 0 < M) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδα : δ ≤ α) :
    DefaultEqm (mrs P) P.c α δ ϱ M φ1 φ2 ρ qm qb b Δ ϖ ↔
      φ1 = P.c P.qstar / (2 * M) ∧ φ2 = P.c P.qstar / (2 * M) ∧ ρ = rhoStar ϱ α ∧
        qm = P.qstar ∧ qb = P.qstar ∧ b = 2 * M / ϱ ∧ Δ = 0 ∧ ϖ = ϱ := by
  have hs := rhoStar_pos hϱ0 hϱ1 hα0.le hα1
  rw [invariance_iff hϱ0 hϱ1 hα0 hα1 hδ0 hδ1 (fun _ hq => P.c_pos hq),
    frictionsEqm_iff_of_le hS hU hM hα0 hα1 hδ0 hδ1 hδα, div_eq_one_iff_eq hs.ne',
    div_eq_one_iff_eq hϱ0.ne', eq_div_iff hϱ0.ne', mul_comm ϱ b]

/-! ### The printed error on p. 250 -/

/-- Nosal and Rocheteau (2011), appendix p. 250: the re-expressed (9.28) AS PRINTED,
"`Δ = 0` if `φ₂ > ρ̃φ₁`; `Δ ∈ [0, 2M]` if `φ₂ = ρ̃φ₁`". -/
def printed928 (ρt φ1 φ2 Δ M : ℝ) : Prop :=
  (ρt * φ1 < φ2 ∧ Δ = 0) ∨ (φ2 = ρt * φ1 ∧ 0 ≤ Δ ∧ Δ ≤ 2 * M)

/-- Nosal and Rocheteau (2011), appendix p. 250 (corrected): `Δ = 0` if `φ₂ > φ₁/ρ̃`,
`Δ ∈ [0, 2M]` if `φ₂ = φ₁/ρ̃`, which is (9.28) since `(ρ*/ρ)φ₁ = φ₁/ρ̃`. -/
def corrected928 (ρt φ1 φ2 Δ M : ℝ) : Prop :=
  (φ1 / ρt < φ2 ∧ Δ = 0) ∨ (φ2 = φ1 / ρt ∧ 0 ≤ Δ ∧ Δ ≤ 2 * M)

/-- Nosal and Rocheteau (2011), appendix p. 250: the corrected re-expression is (9.28):
with `ρ̃ = ρ/ρ*`, `corrected928` is exactly the condition of (9.28). -/
theorem corrected928_iff {ρ ρs φ1 φ2 Δ M : ℝ} (hρ : ρ ≠ 0) (hρs : ρs ≠ 0) :
    corrected928 (ρ / ρs) φ1 φ2 Δ M ↔
      (ρs / ρ * φ1 < φ2 ∧ Δ = 0) ∨ (φ2 = ρs / ρ * φ1 ∧ 0 ≤ Δ ∧ Δ ≤ 2 * M) := by
  have e : φ1 / (ρ / ρs) = ρs / ρ * φ1 := by field_simp
  rw [corrected928, e]

/-- Nosal and Rocheteau (2011), appendix p. 250, counterexample to the printed re-expression of
(9.28): at `ρ̃ = 1/2`, `φ₁ = 1`, `φ₂ = 2`, `Δ = 1`, `M = 1` the true condition holds and the
printed one fails. -/
theorem printed928_ne_corrected :
    corrected928 (1 / 2) 1 2 1 1 ∧ ¬ printed928 (1 / 2) 1 2 1 1 := by
  refine ⟨Or.inr ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rintro (⟨_, h⟩ | ⟨h, _⟩) <;> norm_num at h

/-- Nosal and Rocheteau (2011), appendix p. 250: the printed system excludes genuine equilibria.
For `u = 2√q`, `c = q`, `α = 1/4`, `δ = 1/2`, `M = 1/2`, `ϱ = 1` there is an equilibrium with
default risk (Section 9.4) whose `(ρ̃, φ₁, φ₂, Δ)` violate the printed condition. -/
theorem printed_appendix_excludes_eqm :
    ∃ φ1 φ2 ρ qm qb b Δ ϖ : ℝ,
      DefaultEqm (mrs sqrtLinear) sqrtLinear.c (1 / 4) (1 / 2) 1 (1 / 2) φ1 φ2 ρ qm qb b Δ ϖ ∧
        ¬ printed928 (ρ / rhoStar 1 (1 / 4)) φ1 φ2 Δ (1 / 2) := by
  have hα0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hα1 : (1 : ℝ) / 4 < 1 := by norm_num
  have hδ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hδ1 : (1 : ℝ) / 2 < 1 := by norm_num
  obtain ⟨ρ0, hρ0, -, hE, -⟩ := sqrtLinear_existsUnique_of_lt (M := 1 / 2) (by norm_num) hα0 hα1
    hδ0 hδ1 (by norm_num)
  have hs : rhoStar 1 (1 / 4) = 1 := rhoStar_one hα1
  have hc : ∀ q, 0 < q → 0 < sqrtLinear.c q := fun _ hq => hq
  refine ⟨1 / (2 * (1 / 2) * ρ0), 1 / (2 * (1 / 2) * ρ0 ^ 2), ρ0, 1 / ρ0 ^ 2,
    wpoly (1 / 4) (1 / 2) ρ0 ^ 2, 2 * (1 / 2) * wpoly (1 / 4) (1 / 2) ρ0 * ρ0 ^ 2,
    2 * (1 / 2) * (1 - wpoly (1 / 4) (1 / 2) ρ0 * ρ0 ^ 2), wpoly (1 / 4) (1 / 2) ρ0 / ρ0, ?_, ?_⟩
  · rw [invariance_iff one_pos le_rfl hα0 hα1 hδ0 hδ1 hc, hs, div_one, one_mul, div_one]
    exact hE
  · rw [hs, div_one]
    have hΔ := delta_pos_of_rho_lt_one sqrtLinear_frictionlessUnique hE hα0 hα1 hδ0 hδ1 hρ0.2
    have hφ := phi2_eq_of_rho_lt_one sqrtLinear_frictionlessUnique hE hα0 hα1 hδ0 hδ1 hρ0.2
    have h1 := hE.phi1_pos
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · rw [hφ, div_eq_iff hρ0.1.ne'] at h
      have : ρ0 * ρ0 = 1 := by nlinarith
      nlinarith [hρ0.1, hρ0.2]

end NosalRocheteau.Settlement.Default

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Settlement and monetary policy

Nosal and Rocheteau (2011), Chapter 9 "Money, Negotiable Debt, and Settlement", Section 9.5
"Settlement and Monetary Policy", pp. 246–247 (no default risk, `ϱ = 1`).

The central bank buys `c_b ≤ δ(1 − α)b/2` of IOUs from early-leaving creditors with newly
created money and is repaid by the late-arriving debtors. The resale price becomes `rhoCB`
((9.20) with the central bank's funds added to the supply; `rhoCB_zero` recovers (9.20)). The
equilibrium is `PolicyEqm`. Results:
* inside the window `(δ − α)M ≤ c_b ≤ δ(1 − α)M` the efficient list (`ρ = 1`, `Δ = 0`, `b = 2M`,
  `q^m = q^b = q*`) is an equilibrium (`policy_efficient_isEqm`), every equilibrium has `ρ = 1`
  (`policy_rho_eq_one`), and under (H) the efficient list is the only one
  (`policyEqm_iff_of_window`); the money stock at the end of the period is again `M`
  (`endStock_eq_iff`);
* below the window, under (H), every equilibrium has `ρ < 1` and `q^b < q* < q^m`
  (`policy_rho_lt_one_of_lt`, `policy_inefficient_of_lt`); above it there is no equilibrium at all
  (`policy_no_eqm_above`), since the bank cannot buy more IOUs than early-leaving creditors hold.

The clearinghouse alternative (p. 247) is narrative (it enforces repayment of its own IOUs in the
next period, outside the model) and is not formalised.
-/

namespace NosalRocheteau.Settlement.Policy

open NosalRocheteau.Environment.Prefs
open NosalRocheteau.Settlement.Frictionless NosalRocheteau.Settlement.Frictions

/-- Nosal and Rocheteau (2011), pp. 246–247: the resale price with central-bank purchases c_b:
`ρ = 1` if `(1 − δ)αb/2 + Δ/2 + c_b ≥ δ(1 − α)b/2`, and otherwise the funds clear the market,
`ρ = ((1 − δ)αb + Δ + 2c_b)/(δ(1 − α)b)`. -/
noncomputable def rhoCB (α δ b Δ cb : ℝ) : ℝ :=
  if δ * (1 - α) * b / 2 ≤ (1 - δ) * α * b / 2 + Δ / 2 + cb then 1
  else ((1 - δ) * α * b + Δ + 2 * cb) / (δ * (1 - α) * b)

/-- Nosal and Rocheteau (2011), p. 246: without intervention (`c_b = 0`) the price is (9.20). -/
theorem rhoCB_zero (α δ b Δ : ℝ) : rhoCB α δ b Δ 0 = rho920 α δ b Δ := by
  simp only [rhoCB, rho920, add_zero, mul_zero]

/-- Nosal and Rocheteau (2011), p. 246: the central bank's funds enter like the sellers' funds:
`rhoCB α δ b Δ c_b = rho920 α δ b (Δ + 2c_b)`. -/
theorem rhoCB_eq (α δ b Δ cb : ℝ) : rhoCB α δ b Δ cb = rho920 α δ b (Δ + 2 * cb) := by
  simp only [rhoCB, rho920]
  have e1 : (1 - δ) * α * b / 2 + Δ / 2 + cb = (1 - δ) * α * b / 2 + (Δ + 2 * cb) / 2 := by ring
  have e2 : (1 - δ) * α * b + Δ + 2 * cb = (1 - δ) * α * b + (Δ + 2 * cb) := by ring
  rw [e1, e2]

/-- Nosal and Rocheteau (2011), p. 246: with central-bank purchases, `ρ < 1` iff
`(1 − δ)αb + Δ + 2c_b < δ(1 − α)b`. -/
theorem rhoCB_lt_one_iff {α δ b Δ cb : ℝ} (hα1 : α < 1) (hδ0 : 0 < δ) (hb : 0 < b) :
    rhoCB α δ b Δ cb < 1 ↔ (1 - δ) * α * b + Δ + 2 * cb < δ * (1 - α) * b := by
  rw [rhoCB_eq, rho920_lt_one_iff hα1 hδ0 hb, ← add_assoc]

/-- Nosal and Rocheteau (2011), p. 246: with central-bank purchases, `ρ ≤ 1`. -/
theorem rhoCB_le_one {α δ b Δ cb : ℝ} (hα1 : α < 1) (hδ0 : 0 < δ) (hb : 0 < b) :
    rhoCB α δ b Δ cb ≤ 1 := by
  rw [rhoCB_eq]
  exact rho920_le_one hα1 hδ0 hb

/-- Nosal and Rocheteau (2011), p. 247: the money stock at the end of the period when the bank
pays c_b dollars for `c_b/ρ` dollars of IOUs and withdraws the `c_b/ρ` dollars it is repaid. -/
noncomputable def endStock (M cb ρ : ℝ) : ℝ := M + cb - cb / ρ

/-- Nosal and Rocheteau (2011), p. 246: "Provided that the IOUs are sold at the price `ρ = 1`,
this operation is neutral for the stock of fiat money", and only then (for `c_b > 0`). -/
theorem endStock_eq_iff {M cb ρ : ℝ} (hcb : 0 < cb) (hρ : 0 < ρ) : endStock M cb ρ = M ↔ ρ = 1 := by
  rw [endStock]
  constructor
  · intro h
    have h1 : cb / ρ = cb := by linarith
    rw [div_eq_iff hρ.ne'] at h1
    nlinarith
  · rintro rfl
    rw [div_one]
    ring

variable (R c : ℝ → ℝ) (α δ M cb φ1 φ2 ρ qm qb b Δ ϖ : ℝ)

/-- Nosal and Rocheteau (2011), pp. 246–247: an equilibrium of the economy with central-bank
purchases c_b: (9.5)–(9.7), (9.15)–(9.19), the resale price `rhoCB`, and
`0 ≤ c_b ≤ δ(1 − α)b/2` (the bank buys only IOUs of early-leaving creditors). -/
structure PolicyEqm : Prop where
  phi1_pos : 0 < φ1
  phi2_pos : 0 < φ2
  rho_pos : 0 < ρ
  qm_pos : 0 < qm
  qb_pos : 0 < qb
  eq_95 : R qm = φ1 / φ2
  eq_97 : c qm = 2 * M * φ2
  eq_915 : ϖ = varpi α δ ρ
  eq_916 : R qb = φ2 / (ϖ * φ1)
  eq_917 : b = c qb / (ϖ * φ1)
  eq_918 : b / 2 + Δ / 2 = M
  eq_919 : (φ1 / ρ < φ2 ∧ Δ = 0) ∨ (φ2 = φ1 / ρ ∧ 0 ≤ Δ)
  eq_920cb : ρ = rhoCB α δ b Δ cb
  cb_nonneg : 0 ≤ cb
  cb_le : cb ≤ δ * (1 - α) * b / 2

variable {R c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ}

/-- Nosal and Rocheteau (2011), p. 246: without intervention the policy economy is the economy
of §9.3. -/
theorem policyEqm_zero_iff (hα1 : α < 1) (hδ0 : 0 < δ) (hb : 0 ≤ b) :
    PolicyEqm R c α δ M 0 φ1 φ2 ρ qm qb b Δ ϖ ↔ FrictionsEqm R c α δ M φ1 φ2 ρ qm qb b Δ ϖ := by
  have hD : 0 ≤ δ * (1 - α) * b / 2 := by
    have := mul_nonneg (mul_pos hδ0 (sub_pos.2 hα1)).le hb
    linarith
  constructor
  · intro h
    exact ⟨h.phi1_pos, h.phi2_pos, h.rho_pos, h.qm_pos, h.qb_pos, h.eq_95, h.eq_97, h.eq_915,
      h.eq_916, h.eq_917, h.eq_918, h.eq_919, by rw [h.eq_920cb, rhoCB_zero]⟩
  · intro h
    exact ⟨h.phi1_pos, h.phi2_pos, h.rho_pos, h.qm_pos, h.qb_pos, h.eq_95, h.eq_97, h.eq_915,
      h.eq_916, h.eq_917, h.eq_918, h.eq_919, by rw [rhoCB_zero]; exact h.eq_920, le_rfl, hD⟩

/-- Nosal and Rocheteau (2011), eq. (9.19): in a policy equilibrium `Δ ≥ 0`, hence `b ≤ 2M`. -/
theorem PolicyEqm.delta_nonneg (h : PolicyEqm R c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ) : 0 ≤ Δ := by
  rcases h.eq_919 with ⟨_, h0⟩ | ⟨_, h0⟩
  · exact h0.ge
  · exact h0

/-- Nosal and Rocheteau (2011), pp. 246–247: in the window `(δ − α)M ≤ c_b ≤ δ(1 − α)M`, the
efficient list `ρ = 1`, `Δ = 0`, `ϖ = 1`, `q^m = q^b = q*`, `φ₁ = φ₂ = c(q*)/2M`, `b = 2M` is an
equilibrium of the policy economy. -/
theorem policy_efficient_isEqm {P : DMPrefs} (hS : P.Smooth) (hM : 0 < M)
    (hcb0 : 0 ≤ cb) (hlo : (δ - α) * M ≤ cb) (hhi : cb ≤ δ * (1 - α) * M) :
    PolicyEqm (mrs P) P.c α δ M cb (P.c P.qstar / (2 * M)) (P.c P.qstar / (2 * M)) 1 P.qstar
      P.qstar (2 * M) 0 1 := by
  have hE := efficient_isEqm hS hM
  refine ⟨hE.phi1_pos, hE.phi2_pos, one_pos, hE.qm_pos, hE.qb_pos, hE.eq_95, hE.eq_97,
    (varpi_one α δ).symm, by rw [one_mul]; exact hE.eq_910, by rw [one_mul]; exact hE.eq_911,
    by ring, Or.inr ⟨by rw [div_one], le_rfl⟩, ?_, hcb0, by linarith⟩
  have : δ * (1 - α) * (2 * M) / 2 ≤ (1 - δ) * α * (2 * M) / 2 + 0 / 2 + cb := by nlinarith
  simp only [rhoCB, this, ↓reduceIte]

/-- Nosal and Rocheteau (2011), p. 246: if `c_b ≥ (δ − α)M`, every equilibrium of the policy
economy has `ρ = 1`: "the liquidity problem is solved". -/
theorem policy_rho_eq_one (h : PolicyEqm R c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hb : 0 < b) (hlo : (δ - α) * M ≤ cb) : ρ = 1 := by
  rcases (show ρ ≤ 1 by rw [h.eq_920cb]; exact rhoCB_le_one hα1 hδ0 hb).lt_or_eq with h1 | h1
  · exfalso
    rw [h.eq_920cb, rhoCB_lt_one_iff hα1 hδ0 hb] at h1
    have hΔ := h.delta_nonneg
    have h18 := h.eq_918
    have hM : M = (b + Δ) / 2 := by linarith
    rw [hM] at hlo
    nlinarith
  · exact h1

/-- Nosal and Rocheteau (2011), p. 246: a policy equilibrium with `ρ = 1` is a frictionless
equilibrium with `ϖ = 1`. -/
theorem policy_frictionless_of_rho_eq_one (h : PolicyEqm R c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ)
    (hρ : ρ = 1) : ϖ = 1 ∧ FrictionlessEqm R c M qm qb φ1 φ2 b := by
  have hϖ : ϖ = 1 := by rw [h.eq_915, hρ, varpi_one]
  refine ⟨hϖ, h.phi1_pos, h.phi2_pos, h.qm_pos, h.qb_pos, h.eq_95, h.eq_97, ?_, ?_, ?_⟩
  · rw [h.eq_916, hϖ, one_mul]
  · rw [h.eq_917, hϖ, one_mul]
  · have h18 := h.eq_918
    rcases h.eq_919 with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [hρ, div_one] at h1
      exact Or.inl ⟨h1, by linarith⟩
    · rw [hρ, div_one] at h1
      exact Or.inr ⟨h1, by linarith⟩

/-- Nosal and Rocheteau (2011), pp. 246–247: under (H), in the window
`(δ − α)M ≤ c_b ≤ δ(1 − α)M` the equilibria of the policy economy are exactly the efficient list:
"in order to implement an efficient outcome as an equilibrium ... the supply of liquidity by the
central bank must satisfy `(δ − α)M ≤ c_b ≤ δ(1 − α)M`". -/
theorem policyEqm_iff_of_window {P : DMPrefs} (hS : P.Smooth)
    (hU : FrictionlessUnique (mrs P) P.c M) (hM : 0 < M) (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hcb0 : 0 ≤ cb) (hlo : (δ - α) * M ≤ cb)
    (hhi : cb ≤ δ * (1 - α) * M) :
    PolicyEqm (mrs P) P.c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ ↔
      φ1 = P.c P.qstar / (2 * M) ∧ φ2 = P.c P.qstar / (2 * M) ∧ ρ = 1 ∧ qm = P.qstar ∧
        qb = P.qstar ∧ b = 2 * M ∧ Δ = 0 ∧ ϖ = 1 := by
  constructor
  · intro h
    have hϖpos : 0 < ϖ := by rw [h.eq_915]; exact varpi_pos hα0 hα1 hδ0 hδ1 h.rho_pos
    have hb : 0 < b := by
      rw [h.eq_917]
      exact div_pos (P.c_pos h.qb_pos) (mul_pos hϖpos h.phi1_pos)
    have hρ := policy_rho_eq_one h hα1 hδ0 hb hlo
    obtain ⟨hϖ, hF⟩ := policy_frictionless_of_rho_eq_one h hρ
    obtain ⟨h1, h2, h3, h4, h5⟩ := eqm_unique_of hS hU hF
    have h18 := h.eq_918
    exact ⟨h3, h4, hρ, h1, h2, h5, by linarith, hϖ⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact policy_efficient_isEqm hS hM hcb0 hlo hhi

/-- Nosal and Rocheteau (2011), p. 247: "the stock of money remains constant across periods":
in the window, the end-of-period money stock is `M`. -/
theorem policy_endStock {P : DMPrefs}
    (h : PolicyEqm (mrs P) P.c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ) (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlo : (δ - α) * M ≤ cb) : endStock M cb ρ = M := by
  have hϖpos : 0 < ϖ := by rw [h.eq_915]; exact varpi_pos hα0 hα1 hδ0 hδ1 h.rho_pos
  have hb : 0 < b := by
    rw [h.eq_917]
    exact div_pos (P.c_pos h.qb_pos) (mul_pos hϖpos h.phi1_pos)
  rw [policy_rho_eq_one h hα1 hδ0 hb hlo, endStock, div_one]
  ring

/-- Nosal and Rocheteau (2011), p. 246, outside the window from below: under (H), if
`c_b < (δ − α)M` then every equilibrium of the policy economy has `ρ < 1`. -/
theorem policy_rho_lt_one_of_lt {P : DMPrefs} (hS : P.Smooth)
    (hU : FrictionlessUnique (mrs P) P.c M) (h : PolicyEqm (mrs P) P.c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hcb : cb < (δ - α) * M) : ρ < 1 := by
  have hϖpos : 0 < ϖ := by rw [h.eq_915]; exact varpi_pos hα0 hα1 hδ0 hδ1 h.rho_pos
  have hb : 0 < b := by
    rw [h.eq_917]
    exact div_pos (P.c_pos h.qb_pos) (mul_pos hϖpos h.phi1_pos)
  rcases (show ρ ≤ 1 by rw [h.eq_920cb]; exact rhoCB_le_one hα1 hδ0 hb).lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    obtain ⟨-, hF⟩ := policy_frictionless_of_rho_eq_one h h1
    obtain ⟨-, -, -, -, hb2⟩ := eqm_unique_of hS hU hF
    have h18 := h.eq_918
    have hΔ : Δ = 0 := by linarith
    have hnot : ¬ rhoCB α δ b Δ cb < 1 := by rw [← h.eq_920cb, h1]; exact lt_irrefl 1
    rw [rhoCB_lt_one_iff hα1 hδ0 hb, not_lt, hΔ, hb2] at hnot
    nlinarith

/-- Nosal and Rocheteau (2011), p. 246, outside the window from below: under (H), if
`c_b < (δ − α)M` the allocation is inefficient, `q^b < q* < q^m`. -/
theorem policy_inefficient_of_lt {P : DMPrefs} (hS : P.Smooth)
    (hU : FrictionlessUnique (mrs P) P.c M) (h : PolicyEqm (mrs P) P.c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hcb : cb < (δ - α) * M) :
    qb < P.qstar ∧ P.qstar < qm := by
  have hρ := policy_rho_lt_one_of_lt hS hU h hα0 hα1 hδ0 hδ1 hcb
  have h1 := h.phi1_pos
  have h2 := h.phi2_pos
  have hρ0 := h.rho_pos
  have hle : φ1 / ρ ≤ φ2 := by
    rcases h.eq_919 with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact h0.le
    · exact h0.ge
  have hϖ : 0 < ϖ := by rw [h.eq_915]; exact varpi_pos hα0 hα1 hδ0 hδ1 hρ0
  have hlt : φ1 < φ1 / ρ := by rw [lt_div_iff₀ hρ0]; nlinarith
  have hv : ϖ < 1 / ρ := by rw [h.eq_915]; exact varpi_lt_inv hα1 hδ0 hδ1 hρ0 hρ
  have hv' : ϖ * φ1 < φ1 / ρ := by
    rw [lt_div_iff₀ hρ0]
    rw [lt_div_iff₀ hρ0] at hv
    nlinarith
  refine ⟨(one_lt_mrs_iff hS h.qb_pos).mp ?_, (mrs_lt_one_iff hS h.qm_pos).mp ?_⟩
  · rw [h.eq_916, one_lt_div (mul_pos hϖ h1)]
    linarith
  · rw [h.eq_95, div_lt_one h2]
    linarith

/-- Nosal and Rocheteau (2011), p. 247, outside the window from above: if `c_b > δ(1 − α)M` there
is no equilibrium, since `c_b ≤ δ(1 − α)b/2` and `b ≤ 2M`. -/
theorem policy_no_eqm_above (hα1 : α < 1) (hδ0 : 0 < δ) (hcb : δ * (1 - α) * M < cb) :
    ¬ PolicyEqm R c α δ M cb φ1 φ2 ρ qm qb b Δ ϖ := by
  intro h
  have hΔ := h.delta_nonneg
  have h18 := h.eq_918
  have hle := h.cb_le
  have hd : 0 < δ * (1 - α) := mul_pos hδ0 (sub_pos.2 hα1)
  nlinarith

end NosalRocheteau.Settlement.Policy

set_option linter.style.longLine false
#print axioms NosalRocheteau.Settlement.Frictionless.mrs
#print axioms NosalRocheteau.Settlement.Frictionless.isMaxOn_iff_hasDerivAt_zero
#print axioms NosalRocheteau.Settlement.Frictionless.deriv_u_lt_deriv_c
#print axioms NosalRocheteau.Settlement.Frictionless.deriv_c_lt_deriv_u
#print axioms NosalRocheteau.Settlement.Frictionless.mrs_eq_one_iff
#print axioms NosalRocheteau.Settlement.Frictionless.mrs_lt_one_iff
#print axioms NosalRocheteau.Settlement.Frictionless.one_lt_mrs_iff
#print axioms NosalRocheteau.Settlement.Frictionless.early_offer_isMaxOn
#print axioms NosalRocheteau.Settlement.Frictionless.early_offer_unique
#print axioms NosalRocheteau.Settlement.Frictionless.seller_choice_iff
#print axioms NosalRocheteau.Settlement.Frictionless.phi1_le_phi2_of_choice
#print axioms NosalRocheteau.Settlement.Frictionless.eq_91_iff
#print axioms NosalRocheteau.Settlement.Frictionless.eq_912_of_choice
#print axioms NosalRocheteau.Settlement.Frictionless.cm1_isMaxOn_iff
#print axioms NosalRocheteau.Settlement.Frictionless.eq_96
#print axioms NosalRocheteau.Settlement.Frictionless.eq_97
#print axioms NosalRocheteau.Settlement.Frictionless.qm_eq_qstar_iff
#print axioms NosalRocheteau.Settlement.Frictionless.qstar_lt_qm
#print axioms NosalRocheteau.Settlement.Frictionless.late_constraint_iff
#print axioms NosalRocheteau.Settlement.Frictionless.late_isMaxOn_iff
#print axioms NosalRocheteau.Settlement.Frictionless.qb_eq_qstar_iff
#print axioms NosalRocheteau.Settlement.Frictionless.qb_lt_qstar
#print axioms NosalRocheteau.Settlement.Frictionless.FrictionlessEqm
#print axioms NosalRocheteau.Settlement.Frictionless.FrictionlessEqm.mk
#print axioms NosalRocheteau.Settlement.Frictionless.FrictionlessEqm.phi1_pos
#print axioms NosalRocheteau.Settlement.Frictionless.FrictionlessEqm.phi2_pos
#print axioms NosalRocheteau.Settlement.Frictionless.FrictionlessEqm.qm_pos
#print axioms NosalRocheteau.Settlement.Frictionless.FrictionlessEqm.qb_pos
#print axioms NosalRocheteau.Settlement.Frictionless.FrictionlessEqm.eq_95
#print axioms NosalRocheteau.Settlement.Frictionless.FrictionlessEqm.eq_97
#print axioms NosalRocheteau.Settlement.Frictionless.FrictionlessEqm.eq_910
#print axioms NosalRocheteau.Settlement.Frictionless.FrictionlessEqm.eq_911
#print axioms NosalRocheteau.Settlement.Frictionless.FrictionlessEqm.eq_912
#print axioms NosalRocheteau.Settlement.Frictionless.FrictionlessUnique
#print axioms NosalRocheteau.Settlement.Frictionless.eqm_congr
#print axioms NosalRocheteau.Settlement.Frictionless.FrictionlessEqm.phi1_le_phi2
#print axioms NosalRocheteau.Settlement.Frictionless.efficient_isEqm
#print axioms NosalRocheteau.Settlement.Frictionless.eqm_of_phi_eq
#print axioms NosalRocheteau.Settlement.Frictionless.eqm_unique_of
#print axioms NosalRocheteau.Settlement.Frictionless.eqm_iff_of_unique
#print axioms NosalRocheteau.Settlement.Frictionless.sqrtLinear_mrs
#print axioms NosalRocheteau.Settlement.Frictionless.sqrtLinear_eqm_iff
#print axioms NosalRocheteau.Settlement.Frictionless.sqrt_eq_931_934
#print axioms NosalRocheteau.Settlement.Frictionless.sqrt_eq_935_936
#print axioms NosalRocheteau.Settlement.Frictionless.rpow_div_three_pow_three
#print axioms NosalRocheteau.Settlement.Frictionless.sqrt_closed_form_iff
#print axioms NosalRocheteau.Settlement.Frictionless.sqrt_eq_937_cube
#print axioms NosalRocheteau.Settlement.Frictionless.sqrt_eq_937
#print axioms NosalRocheteau.Settlement.Frictionless.sqrt_frictionlessUnique
#print axioms NosalRocheteau.Settlement.Frictionless.sqrtLinear_frictionlessUnique
#print axioms NosalRocheteau.Settlement.Frictionless.sqrtLinear_eqm_iff_efficient
#print axioms NosalRocheteau.Settlement.Frictionless.crra_frictionlessUnique
#print axioms NosalRocheteau.Settlement.Frictionless.powerPrefs_mrs
#print axioms NosalRocheteau.Settlement.Frictionless.powerPrefs_c
#print axioms NosalRocheteau.Settlement.Frictionless.powerPrefs_frictionlessUnique
#print axioms NosalRocheteau.Settlement.Frictionless.powerPrefs_eqm_iff
#print axioms NosalRocheteau.Settlement.Frictionless.crra_two_eqm
#print axioms NosalRocheteau.Settlement.Frictionless.crra_two_not_unique
#print axioms NosalRocheteau.Settlement.Frictionless.crra_two_eqm_infinite
#print axioms NosalRocheteau.Settlement.Frictions.varpi
#print axioms NosalRocheteau.Settlement.Frictions.table91
#print axioms NosalRocheteau.Settlement.Frictions.prob91
#print axioms NosalRocheteau.Settlement.Frictions.prob91_sum
#print axioms NosalRocheteau.Settlement.Frictions.varpi_eq_expectation
#print axioms NosalRocheteau.Settlement.Frictions.varpi_one
#print axioms NosalRocheteau.Settlement.Frictions.mul_varpi
#print axioms NosalRocheteau.Settlement.Frictions.varpi_pos
#print axioms NosalRocheteau.Settlement.Frictions.mul_varpi_sub_one
#print axioms NosalRocheteau.Settlement.Frictions.varpi_lt_inv
#print axioms NosalRocheteau.Settlement.Frictions.rhoAut
#print axioms NosalRocheteau.Settlement.Frictions.varpi_eq_one_iff
#print axioms NosalRocheteau.Settlement.Frictions.varpi_rhoAut
#print axioms NosalRocheteau.Settlement.Frictions.eq_916_of_problem
#print axioms NosalRocheteau.Settlement.Frictions.eq_917_iff
#print axioms NosalRocheteau.Settlement.Frictions.resale_payoff_neg
#print axioms NosalRocheteau.Settlement.Frictions.rho920
#print axioms NosalRocheteau.Settlement.Frictions.rho920_le_one
#print axioms NosalRocheteau.Settlement.Frictions.rho920_lt_one_iff
#print axioms NosalRocheteau.Settlement.Frictions.rho920_pos
#print axioms NosalRocheteau.Settlement.Frictions.eq_920_iff_clearing
#print axioms NosalRocheteau.Settlement.Frictions.eq_919_of_choice
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.mk
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.phi1_pos
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.phi2_pos
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.rho_pos
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.qm_pos
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.qb_pos
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.eq_95
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.eq_97
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.eq_915
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.eq_916
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.eq_917
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.eq_918
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.eq_919
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.eq_920
#print axioms NosalRocheteau.Settlement.Frictions.frictionsEqm_congr
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.delta_nonneg
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.phi1_div_le
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.varpi_pos
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.b_pos
#print axioms NosalRocheteau.Settlement.Frictions.FrictionsEqm.rho_le_one
#print axioms NosalRocheteau.Settlement.Frictions.qb_eq_qstar_iff_frictions
#print axioms NosalRocheteau.Settlement.Frictions.frictionless_of_rho_eq_one
#print axioms NosalRocheteau.Settlement.Frictions.delta_eq_zero_of_rho_eq_one
#print axioms NosalRocheteau.Settlement.Frictions.delta_le_alpha_of_rho_eq_one
#print axioms NosalRocheteau.Settlement.Frictions.rho_lt_one_of_alpha_lt_delta
#print axioms NosalRocheteau.Settlement.Frictions.rho_eq_one_of_delta_le_alpha
#print axioms NosalRocheteau.Settlement.Frictions.rho_eq_one_iff
#print axioms NosalRocheteau.Settlement.Frictions.efficient_isFrictionsEqm
#print axioms NosalRocheteau.Settlement.Frictions.frictionsEqm_iff_of_le
#print axioms NosalRocheteau.Settlement.Frictions.R_qm_lt_one_lt_R_qb
#print axioms NosalRocheteau.Settlement.Frictions.qb_lt_qstar_lt_qm
#print axioms NosalRocheteau.Settlement.Frictions.delta_pos_of_rho_lt_one
#print axioms NosalRocheteau.Settlement.Frictions.phi2_eq_of_rho_lt_one
#print axioms NosalRocheteau.Settlement.Frictions.delta_pos_needs_uniqueness
#print axioms NosalRocheteau.Settlement.Frictions.wpoly
#print axioms NosalRocheteau.Settlement.Frictions.gpoly
#print axioms NosalRocheteau.Settlement.Frictions.mul_varpi_eq_wpoly
#print axioms NosalRocheteau.Settlement.Frictions.wpoly_sub_one
#print axioms NosalRocheteau.Settlement.Frictions.gpoly_zero
#print axioms NosalRocheteau.Settlement.Frictions.gpoly_one
#print axioms NosalRocheteau.Settlement.Frictions.gpoly_strictMonoOn
#print axioms NosalRocheteau.Settlement.Frictions.gpoly_continuous
#print axioms NosalRocheteau.Settlement.Frictions.existsUnique_gpoly_root
#print axioms NosalRocheteau.Settlement.Frictions.sqrt_eqm_of_root
#print axioms NosalRocheteau.Settlement.Frictions.sqrt_values_of_phi2_eq
#print axioms NosalRocheteau.Settlement.Frictions.sqrtLinear_existsUnique_of_lt
#print axioms NosalRocheteau.Settlement.Frictions.sqrtLinear_eqm_iff_of_le
#print axioms NosalRocheteau.Settlement.Default.rhoStar
#print axioms NosalRocheteau.Settlement.Default.outcomeProb
#print axioms NosalRocheteau.Settlement.Default.outcomeProb_sum
#print axioms NosalRocheteau.Settlement.Default.prob_noEarly
#print axioms NosalRocheteau.Settlement.Default.rhoStar_eq_cond
#print axioms NosalRocheteau.Settlement.Default.one_sub_mul_pos
#print axioms NosalRocheteau.Settlement.Default.rhoStar_pos
#print axioms NosalRocheteau.Settlement.Default.rhoStar_le_one
#print axioms NosalRocheteau.Settlement.Default.rhoStar_one
#print axioms NosalRocheteau.Settlement.Default.one_sub_mul_rhoStar
#print axioms NosalRocheteau.Settlement.Default.varpi925
#print axioms NosalRocheteau.Settlement.Default.table92
#print axioms NosalRocheteau.Settlement.Default.varpi925_eq_expectation
#print axioms NosalRocheteau.Settlement.Default.bracket926
#print axioms NosalRocheteau.Settlement.Default.varpi925_eq_926
#print axioms NosalRocheteau.Settlement.Default.bracket926_eq_varpi
#print axioms NosalRocheteau.Settlement.Default.varpi925_at_rhoStar
#print axioms NosalRocheteau.Settlement.Default.eq_923_no_friction
#print axioms NosalRocheteau.Settlement.Default.eq_923_of_problem
#print axioms NosalRocheteau.Settlement.Default.rho929
#print axioms NosalRocheteau.Settlement.Default.eq_929_iff_930
#print axioms NosalRocheteau.Settlement.Default.DefaultEqm
#print axioms NosalRocheteau.Settlement.Default.DefaultEqm.mk
#print axioms NosalRocheteau.Settlement.Default.DefaultEqm.phi1_pos
#print axioms NosalRocheteau.Settlement.Default.DefaultEqm.phi2_pos
#print axioms NosalRocheteau.Settlement.Default.DefaultEqm.rho_pos
#print axioms NosalRocheteau.Settlement.Default.DefaultEqm.qm_pos
#print axioms NosalRocheteau.Settlement.Default.DefaultEqm.qb_pos
#print axioms NosalRocheteau.Settlement.Default.DefaultEqm.eq_95
#print axioms NosalRocheteau.Settlement.Default.DefaultEqm.eq_97
#print axioms NosalRocheteau.Settlement.Default.DefaultEqm.eq_922
#print axioms NosalRocheteau.Settlement.Default.DefaultEqm.eq_923
#print axioms NosalRocheteau.Settlement.Default.DefaultEqm.eq_926
#print axioms NosalRocheteau.Settlement.Default.DefaultEqm.eq_927
#print axioms NosalRocheteau.Settlement.Default.DefaultEqm.eq_928
#print axioms NosalRocheteau.Settlement.Default.DefaultEqm.eq_930
#print axioms NosalRocheteau.Settlement.Default.invariance_iff
#print axioms NosalRocheteau.Settlement.Default.invariance_bijOn
#print axioms NosalRocheteau.Settlement.Default.allocation_indep
#print axioms NosalRocheteau.Settlement.Default.allocation_indep_of_two
#print axioms NosalRocheteau.Settlement.Default.noShortage_iff
#print axioms NosalRocheteau.Settlement.Default.liquidity_demand_eq
#print axioms NosalRocheteau.Settlement.Default.default_rho_eq_rhoStar_iff
#print axioms NosalRocheteau.Settlement.Default.default_qb_lt_qstar_lt_qm
#print axioms NosalRocheteau.Settlement.Default.default_eqm_iff_of_le
#print axioms NosalRocheteau.Settlement.Default.printed928
#print axioms NosalRocheteau.Settlement.Default.corrected928
#print axioms NosalRocheteau.Settlement.Default.corrected928_iff
#print axioms NosalRocheteau.Settlement.Default.printed928_ne_corrected
#print axioms NosalRocheteau.Settlement.Default.printed_appendix_excludes_eqm
#print axioms NosalRocheteau.Settlement.Policy.rhoCB
#print axioms NosalRocheteau.Settlement.Policy.rhoCB_zero
#print axioms NosalRocheteau.Settlement.Policy.rhoCB_eq
#print axioms NosalRocheteau.Settlement.Policy.rhoCB_lt_one_iff
#print axioms NosalRocheteau.Settlement.Policy.rhoCB_le_one
#print axioms NosalRocheteau.Settlement.Policy.endStock
#print axioms NosalRocheteau.Settlement.Policy.endStock_eq_iff
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm.mk
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm.phi1_pos
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm.phi2_pos
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm.rho_pos
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm.qm_pos
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm.qb_pos
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm.eq_95
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm.eq_97
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm.eq_915
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm.eq_916
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm.eq_917
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm.eq_918
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm.eq_919
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm.eq_920cb
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm.cb_nonneg
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm.cb_le
#print axioms NosalRocheteau.Settlement.Policy.policyEqm_zero_iff
#print axioms NosalRocheteau.Settlement.Policy.PolicyEqm.delta_nonneg
#print axioms NosalRocheteau.Settlement.Policy.policy_efficient_isEqm
#print axioms NosalRocheteau.Settlement.Policy.policy_rho_eq_one
#print axioms NosalRocheteau.Settlement.Policy.policy_frictionless_of_rho_eq_one
#print axioms NosalRocheteau.Settlement.Policy.policyEqm_iff_of_window
#print axioms NosalRocheteau.Settlement.Policy.policy_endStock
#print axioms NosalRocheteau.Settlement.Policy.policy_rho_lt_one_of_lt
#print axioms NosalRocheteau.Settlement.Policy.policy_inefficient_of_lt
#print axioms NosalRocheteau.Settlement.Policy.policy_no_eqm_above
