/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NREnvironment.Prefs
import NREnvironment.Examples
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Set.Infinite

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
