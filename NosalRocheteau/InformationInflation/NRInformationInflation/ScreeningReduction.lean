/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRInformationInflation.Screening
import NRMoneyInEquilibrium.MoneyDemand

/-!
# Informed sellers: the two-step reduction of the screening problem

Nosal and Rocheteau (2011), Chapter 7, appendix "Informed Sellers and Uninformed Buyers",
pp. 190–192, eqs. (7.50)–(7.59).

The buyer's problem of `Screening` is solved in two steps.

**Step 1, the `H`-state (7.50)–(7.53).** Given `d_L`, the buyer chooses `(q_H, d_H)` with
`−c(q_H) + φ_H d_H = (φ_H − φ_L) d_L` and `d_H ≤ m`. This is the Ch 4 take-it-or-leave-it problem
with real balances `φ_H m − (φ_H − φ_L) d_L` (`budgetH`): `q_H = q(φ_H m − (φ_H − φ_L) d_L)`
(`qHof`), `S_H^b(d_L) = S(φ_H m − (φ_H − φ_L) d_L) − (φ_H − φ_L) d_L` (`SHb`; `SHb_attained`,
`le_SHb`, `SHb_unique`), which is (7.52) or (7.53) (`SHb_eq_752`, `SHb_eq_753`). `S_H^b` is
strictly decreasing (`SHb_strictAntiOn`), concave (`SHb_concaveOn`, the book's "easy to check"),
and differentiable wherever the budget is positive, including the kink `c(q*) + (φ_H − φ_L) d_L =
φ_H m`, with `S_H^b'(d_L) = −(φ_H − φ_L) u'(q_H)/c'(q_H)` (`hasDerivAt_SHb`, `hasDerivAt_SHb_752`,
`hasDerivAt_SHb_753`; at the kink both lines agree because `u'(q*) = c'(q*)`,
`hasDerivAt_tS_ratio`); `q_H(d_L)` is nonincreasing (`qHof_antitoneOn`).

**Step 2, the `L`-state (7.54)–(7.56).** With `d_L = c(q_L)/φ_L` the buyer maximises
`F(q_L) = (1 − α) S_H^b(c(q_L)/φ_L) + α [u(q_L) − c(q_L)]` (`Fobj`) over `[0, c⁻¹(φ_L m)]`
(`Qmax`). A menu is optimal iff it is generated in this way from a maximiser of `F`
(`isOptimal_iff`); an optimal menu exists (`exists_isMaxOn_Fobj`, `exists_isOptimal`: the
existence the book omits). `F` is strictly concave (`Fobj_strictConcaveOn`), so its maximiser is
unique (`isMaxOn_unique`), positive (`pos_of_isMaxOn`; so the rent (7.38) is positive,
`rent_pos_of_isOptimal`) and at most `q*` (`le_qstar_of_isMaxOn`);
its derivative is the left side of (7.57) (`Fderiv`, `hasDerivAt_Fobj`), which vanishes at an
interior optimum (`foc_757`) and characterises it (`isMaxOn_of_foc`).

**The three cases.** Case 1 (7.58): if `c(q*) + ((φ_H − φ_L)/φ_L) c(q̃_L) ≤ φ_H m` (equivalently the
book's `m ≥ c(q̃_L)/φ_L + [c(q*) − c(q̃_L)]/φ_H`, `case1_condition_iff`), then `q_L = q̃_L < q*`
(`qtilde`, `qtilde_mem`, `ratio_qtilde`, `eq_qtilde_iff`) and `q_H = q*` (`case1`), and conversely
(`case1_converse`). Case 2 (7.59): an interior optimum with `d_H ≤ m` binding solves (7.59)
(`case2_759`); (7.59) has at most one root (`root_759_unique`), below `q*` (`root_759_lt_qstar`);
`d_L ≤ m` iff `q_L ≤ q_H` (`case2_dL_iff`); the ratio of (7.59) (`ratio_quotient_759`). Case 3:
`q_L = q_H = c⁻¹(φ_L m)` is optimal iff `α φ_L ≤ (u'/c')(c⁻¹(φ_L m)) (φ_L − (1 − α) φ_H)`
(`case3_iff`).

**The threshold (corrected).** The book says the case-2/3 threshold "exists if
`φ_L > (1 − α) φ_H`". It exists *iff* `φ_L > (1 − α) φ_H` (`threshold_exists_iff`); then `d_L ≤ m`
binds iff `φ_L m ≤ c(q̄)` with `q̄` the root of the book's threshold equation (`qbar3`,
`threshold_eq`, `case3_iff_threshold`); if `φ_L ≤ (1 − α) φ_H`, `d_L ≤ m` never binds
(`never_case3`), a case the book does not treat. Both optimal quantities are nondecreasing in
`m` (`qL_mono_m`, `qH_mono_m`).

Instances with `u = 2√q`, `c = q`: `q̃_L` in closed form (`sqrtLinear_qtilde`); with `α = 3/4`,
`φ_L = 1`, `φ_H = 2`, `q̃_L = 9/16`, `q̄ = 4/9`, case 1 for `m ≥ 25/32`, case 3 iff `m ≤ 4/9`
(`sqrtLinear_qtilde_num`, `sqrtLinear_qbar3_num`, `sqrtLinear_case1`, `sqrtLinear_case3_iff`);
with `α = 1/2` case 3 never occurs (`sqrtLinear_never_case3`).
-/

namespace NosalRocheteau.InformationInflation.ScreeningReduction

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand

/-! ## Calculus tools -/

/-- Nosal and Rocheteau (2011), p. 191 (concavity used for the first-order conditions): a concave
function lies below its tangent, `f(y) ≤ f(x) + f'(x)(y − x)`. -/
theorem concave_le_tangent {s : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ s f) {x y d : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) (hd : HasDerivAt f d x) : f y ≤ f x + d * (y - x) := by
  rcases lt_trichotomy y x with h | h | h
  · have hs := hf.le_slope_of_hasDerivAt hy hx h hd
    rw [slope_def_field] at hs
    have := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    linarith
  · rw [h, sub_self, mul_zero, add_zero]
  · have hs := hf.slope_le_of_hasDerivAt hx hy h hd
    rw [slope_def_field] at hs
    have := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    linarith

/-- Nosal and Rocheteau (2011), p. 192 (corner of the `q_L` problem): if `f'(x) < 0`, then
`f(y) > f(x)` at some `y ∈ (a, x)`, for any `a < x`. -/
theorem exists_left_gt_of_deriv_neg {f : ℝ → ℝ} {x d a : ℝ} (hd : HasDerivAt f d x)
    (hneg : d < 0) (ha : a < x) : ∃ y, a < y ∧ y < x ∧ f x < f y := by
  have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ • (f (x + t) - f x) < 0 :=
    hd.tendsto_slope_zero_left.eventually (gt_mem_nhds hneg)
  obtain ⟨t, ht1, ht2⟩ := (hev.and (Ioo_mem_nhdsLT (show a - x < 0 by linarith))).exists
  refine ⟨x + t, by linarith [ht2.1], by linarith [ht2.2], ?_⟩
  rw [smul_eq_mul] at ht1
  by_contra hc
  have : 0 ≤ t⁻¹ * (f (x + t) - f x) :=
    mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht2.2.le) (by linarith [not_lt.mp hc])
  linarith

/-- Nosal and Rocheteau (2011), p. 192 (interior of the `q_L` problem): if `f'(x) > 0`, then
`f(y) > f(x)` at some `y ∈ (x, b)`, for any `b > x`. -/
theorem exists_right_gt_of_deriv_pos {f : ℝ → ℝ} {x d b : ℝ} (hd : HasDerivAt f d x)
    (hpos : 0 < d) (hb : x < b) : ∃ y, x < y ∧ y < b ∧ f x < f y := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (f (x + t) - f x) :=
    hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)
  obtain ⟨t, ht1, ht2⟩ := (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < b - x by linarith))).exists
  refine ⟨x + t, by linarith [ht2.1], by linarith [ht2.2], ?_⟩
  rw [smul_eq_mul] at ht1
  by_contra hc
  have : t⁻¹ * (f (x + t) - f x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht2.1.le) (by linarith [not_lt.mp hc])
  linarith

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), p. 192 ("the left side of (7.59) is decreasing from `∞`"): under
`DMPrefs.Smooth`, `u'(q)/c'(q) → ∞` as `q → 0⁺`. -/
theorem tendsto_ratio (hS : P.Smooth) : Tendsto (ratio P) (𝓝[>] 0) atTop := by
  have hc1 := hS.deriv_c_pos (by norm_num : (0 : ℝ) < 1)
  refine tendsto_atTop_mono' _ ?_ (hS.deriv_u_tendsto.atTop_div_const hc1)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1),
    hS.deriv_u_tendsto.eventually_gt_atTop 0] with q hq hu
  exact div_le_div_of_nonneg_left hu.le (hS.deriv_c_pos hq.1) (hS.deriv_c_mono hq.1 hq.2.le)

/-- Nosal and Rocheteau (2011), p. 17: under `DMPrefs.Smooth`, `u'(q*)/c'(q*) = 1`. -/
theorem ratio_qstar (hS : P.Smooth) : ratio P P.qstar = 1 := by
  rw [ratio, hS.deriv_u_qstar, div_self (hS.deriv_c_pos P.qstar_pos).ne']

/-- Nosal and Rocheteau (2011), (7.57): under `DMPrefs.Smooth`, `u'(q) = (u'(q)/c'(q)) c'(q)` for
`q > 0`. -/
theorem deriv_u_eq_ratio_mul (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    deriv P.u q = ratio P q * deriv P.c q := by
  rw [ratio, div_mul_cancel₀ _ (hS.deriv_c_pos hq).ne']

/-- Nosal and Rocheteau (2011), Ch 4, Fig. 4.2: the take-it-or-leave-it surplus is nondecreasing
in real balances on `[0, ∞)`. -/
theorem tS_monotoneOn : MonotoneOn (tS P) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rw [tS_eq_surplus, tS_eq_surplus]
  have hq := tioli_qMonotone (P := P) (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) hxy
  exact P.surplus_strictMonoOn.monotoneOn ⟨tq_nonneg x, tq_le_qstar hx⟩
    ⟨tq_nonneg y, tq_le_qstar hy⟩ hq

/-- Nosal and Rocheteau (2011), (7.52)–(7.53) (differentiability at the kink): under
`DMPrefs.Smooth`, the take-it-or-leave-it surplus has derivative `u'(q(z))/c'(q(z)) − 1` at every
`z > 0`, including the satiation point `z = c(q*)`, where it is `0`. -/
theorem hasDerivAt_tS_ratio (hS : P.Smooth) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (tS P) (ratio P (tq P z) - 1) z := by
  rcases lt_trichotomy z (P.c P.qstar) with h | h | h
  · rw [tq_of_lt h]
    exact hasDerivAt_tS hS hz h
  · subst h
    rw [tq_of_le le_rfl, ratio_qstar hS, sub_self]
    have hL : HasDerivWithinAt (tS P) 0 (Set.Iic (P.c P.qstar)) (P.c P.qstar) := by
      refine (hasDerivAt_g_zbar hS).hasDerivWithinAt.congr_of_eventuallyEq ?_
        (tS_eq_g (zbar_pos P).le le_rfl)
      filter_upwards [Ioc_mem_nhdsLE (zbar_pos P)] with y hy
      exact tS_eq_g hy.1.le hy.2
    have hR : HasDerivWithinAt (tS P) 0 (Set.Ici (P.c P.qstar)) (P.c P.qstar) :=
      (hasDerivWithinAt_const (P.c P.qstar) (Set.Ici (P.c P.qstar)) (P.surplus P.qstar)).congr
        (fun y hy => tS_of_le hy) (tS_of_le le_rfl)
    have hU := hL.union hR
    rw [Set.Iic_union_Ici] at hU
    exact hasDerivWithinAt_univ.mp hU
  · rw [tq_of_le h.le, ratio_qstar hS, sub_self]
    refine (hasDerivAt_const z (P.surplus P.qstar)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact tS_of_le (le_of_lt hy)

/-! ## The `H`-state problem (7.50)–(7.53) -/

variable (P) (α φL φH m : ℝ)

/-- Nosal and Rocheteau (2011), p. 190, (7.50)–(7.51): the real resources left for the `H`-seller's
production, `φ_H m − (φ_H − φ_L) d_L`, once his informational rent is paid. -/
def budgetH (dL : ℝ) : ℝ := φH * m - (φH - φL) * dL

/-- Nosal and Rocheteau (2011), p. 191: the `H`-state quantity `q_H(d_L)`: `q*` if
`c(q*) + (φ_H − φ_L) d_L ≤ φ_H m`, `c⁻¹(φ_H m − (φ_H − φ_L) d_L)` otherwise. -/
noncomputable def qHof (dL : ℝ) : ℝ := tq P (budgetH φL φH m dL)

/-- Nosal and Rocheteau (2011), p. 191: the `H`-state payment, `φ_H d_H = c(q_H) + (φ_H − φ_L) d_L`
from (7.50). -/
noncomputable def dHof (dL : ℝ) : ℝ := (P.c (qHof P φL φH m dL) + (φH - φL) * dL) / φH

/-- Nosal and Rocheteau (2011), p. 190, (7.50)–(7.53): the buyer's surplus in the `H`-state,
`S_H^b(d_L) = S(φ_H m − (φ_H − φ_L) d_L) − (φ_H − φ_L) d_L` with `S` the take-it-or-leave-it
surplus of Ch 4. -/
noncomputable def SHb (dL : ℝ) : ℝ := tS P (budgetH φL φH m dL) - (φH - φL) * dL

variable {P α φL φH m}

/-- Nosal and Rocheteau (2011), p. 190: for `d_L ∈ [0, m]`, the `H`-budget is at least `φ_L m`. -/
theorem budgetH_ge (hφ : φL ≤ φH) {dL : ℝ} (hdL : dL ≤ m) :
    φL * m ≤ budgetH φL φH m dL := by
  unfold budgetH
  nlinarith

/-- Nosal and Rocheteau (2011), p. 190: `budgetH` at `d_L = c(q)/φ_L` rewritten. -/
theorem budgetH_c_div (hφL : 0 < φL) (q : ℝ) :
    budgetH φL φH m (P.c q / φL) = φH * m - (φH - φL) / φL * P.c q := by
  unfold budgetH
  field_simp

/-- Nosal and Rocheteau (2011), p. 191, (7.50)–(7.51): the terms `(q_H(d_L), d_H(d_L))` satisfy
(7.50), `d_H ∈ [0, m]`, and attain `S_H^b(d_L)`. -/
theorem SHb_attained (hφL : 0 ≤ φL) (hφ : φL < φH) {dL : ℝ} (hdL0 : 0 ≤ dL) (hdL : dL ≤ m) :
    0 ≤ qHof P φL φH m dL ∧
      -P.c (qHof P φL φH m dL) + φH * dHof P φL φH m dL = (φH - φL) * dL ∧
      0 ≤ dHof P φL φH m dL ∧ dHof P φL φH m dL ≤ m ∧
      P.u (qHof P φL φH m dL) - φH * dHof P φL φH m dL = SHb P φL φH m dL := by
  have hφH : 0 < φH := lt_of_le_of_lt hφL hφ
  have hB : 0 ≤ budgetH φL φH m dL := le_trans (by nlinarith [hdL0.trans hdL])
    (budgetH_ge hφ.le hdL)
  have hctq := c_tq_le (P := P) hB
  have hc0 := P.c_nonneg (tq_nonneg (P := P) (budgetH φL φH m dL))
  have hmul : φH * dHof P φL φH m dL = P.c (qHof P φL φH m dL) + (φH - φL) * dL := by
    unfold dHof; field_simp
  refine ⟨tq_nonneg _, by linarith, ?_, ?_, ?_⟩
  · unfold dHof
    exact div_nonneg (by unfold qHof; nlinarith) hφH.le
  · have hq : P.c (qHof P φL φH m dL) ≤ budgetH φL φH m dL := hctq
    have hBe : budgetH φL φH m dL = φH * m - (φH - φL) * dL := rfl
    have : φH * dHof P φL φH m dL ≤ φH * m := by
      rw [hmul]; linarith
    exact le_of_mul_le_mul_left this hφH
  · rw [hmul, SHb, tS_eq_surplus]
    unfold qHof DMPrefs.surplus
    ring

/-- Nosal and Rocheteau (2011), p. 190, (7.50)–(7.51): `S_H^b(d_L)` is an upper bound of the
`H`-state problem: every `(q_H, d_H)` with `q_H ≥ 0`, `d_H ≤ m` and (7.50) gives
`u(q_H) − φ_H d_H ≤ S_H^b(d_L)`. -/
theorem le_SHb {dL qH dH : ℝ} (hqH : 0 ≤ qH) (hdH : dH ≤ m) (hφH : 0 ≤ φH)
    (h750 : -P.c qH + φH * dH = (φH - φL) * dL) :
    P.u qH - φH * dH ≤ SHb P φL φH m dL := by
  have hcB : P.c qH ≤ budgetH φL φH m dL := by
    unfold budgetH; nlinarith
  have hB : 0 ≤ budgetH φL φH m dL := (P.c_nonneg hqH).trans hcB
  have hmax := (tioli_isMaxOn (P := P) hB).2
    (show MoneyInEquilibrium.TakeItOrLeaveIt.Feasible (P := P) (budgetH φL φH m dL)
      (qH, P.c qH) from ⟨hqH, le_rfl, hcB⟩)
  simp only [Set.mem_ofPred_eq] at hmax
  have hS : tS P (budgetH φL φH m dL) = P.u (tq P (budgetH φL φH m dL)) -
      P.c (tq P (budgetH φL φH m dL)) := rfl
  rw [SHb, hS]
  linarith

/-- Nosal and Rocheteau (2011), p. 191: the solution of the `H`-state problem is unique: if
`(q_H, d_H)` satisfies (7.50), `q_H ≥ 0`, `d_H ≤ m` and attains `S_H^b(d_L)`, then
`q_H = q_H(d_L)` and `d_H = d_H(d_L)`. -/
theorem SHb_unique (hφ : φL < φH) (hφL : 0 ≤ φL) {dL qH dH : ℝ} (hqH : 0 ≤ qH) (hdH : dH ≤ m)
    (h750 : -P.c qH + φH * dH = (φH - φL) * dL) (hge : SHb P φL φH m dL ≤ P.u qH - φH * dH) :
    qH = qHof P φL φH m dL ∧ dH = dHof P φL φH m dL := by
  have hφH : 0 < φH := lt_of_le_of_lt hφL hφ
  have hcB : P.c qH ≤ budgetH φL φH m dL := by
    unfold budgetH; nlinarith
  have hB : 0 ≤ budgetH φL φH m dL := (P.c_nonneg hqH).trans hcB
  have hS : tS P (budgetH φL φH m dL) = P.u (tq P (budgetH φL φH m dL)) -
      P.c (tq P (budgetH φL φH m dL)) := rfl
  have hp := tioli_unique (P := P) hB (p := (qH, P.c qH)) ⟨hqH, le_rfl, hcB⟩
    (by rw [SHb, hS] at hge; dsimp only; linarith)
  have hq : qH = qHof P φL φH m dL := (Prod.mk.inj hp).1
  refine ⟨hq, ?_⟩
  unfold dHof
  rw [← hq]
  field_simp
  linarith

/-- Nosal and Rocheteau (2011), p. 191, eq. (7.52): if `c(q*) + (φ_H − φ_L) d_L ≤ φ_H m`, then
`q_H = q*` and `S_H^b(d_L) = u(q*) − c(q*) − (φ_H − φ_L) d_L`. -/
theorem SHb_eq_752 {dL : ℝ} (h : P.c P.qstar + (φH - φL) * dL ≤ φH * m) :
    qHof P φL φH m dL = P.qstar ∧
      SHb P φL φH m dL = P.u P.qstar - P.c P.qstar - (φH - φL) * dL := by
  have hB : P.c P.qstar ≤ budgetH φL φH m dL := by unfold budgetH; linarith
  refine ⟨tq_of_le hB, ?_⟩
  rw [SHb, tS_of_le hB]
  rfl

/-- Nosal and Rocheteau (2011), p. 191, eq. (7.53): if `c(q*) + (φ_H − φ_L) d_L > φ_H m` (and the
budget is nonnegative), then `q_H = c⁻¹(φ_H m − (φ_H − φ_L) d_L)` and
`S_H^b(d_L) = u ∘ c⁻¹(φ_H m − (φ_H − φ_L) d_L) − φ_H m`. -/
theorem SHb_eq_753 {dL : ℝ} (h : φH * m < P.c P.qstar + (φH - φL) * dL)
    (hB : 0 ≤ budgetH φL φH m dL) :
    qHof P φL φH m dL = P.cinv (φH * m - (φH - φL) * dL) ∧
      SHb P φL φH m dL = P.u (P.cinv (φH * m - (φH - φL) * dL)) - φH * m := by
  have hlt : budgetH φL φH m dL < P.c P.qstar := by unfold budgetH; linarith
  refine ⟨tq_of_lt hlt, ?_⟩
  rw [SHb, tS_eq_g hB hlt.le, g]
  unfold budgetH
  ring

/-- Nosal and Rocheteau (2011), p. 191 ("`q_H` is a decreasing function of `d_L`"): `q_H(d_L)` is
nonincreasing on `[0, m]`, constant (`= q*`) where (7.52) applies. -/
theorem qHof_antitoneOn (hφL : 0 ≤ φL) (hφ : φL ≤ φH) :
    AntitoneOn (qHof P φL φH m) (Set.Icc 0 m) := by
  intro x hx y hy hxy
  have hBx : 0 ≤ budgetH φL φH m x := le_trans (by nlinarith [hx.1.trans hx.2])
    (budgetH_ge hφ hx.2)
  have hBy : 0 ≤ budgetH φL φH m y := le_trans (by nlinarith [hy.1.trans hy.2])
    (budgetH_ge hφ hy.2)
  have hle : budgetH φL φH m y ≤ budgetH φL φH m x := by unfold budgetH; nlinarith
  exact tioli_qMonotone (P := P) (Set.mem_Ici.mpr hBy) (Set.mem_Ici.mpr hBx) hle

/-- Nosal and Rocheteau (2011), p. 191 ("`S_H^b(d_L)` is a decreasing function of `d_L`"):
`S_H^b` is strictly decreasing on `[0, m]` when `φ_L < φ_H`. -/
theorem SHb_strictAntiOn (hφL : 0 ≤ φL) (hφ : φL < φH) :
    StrictAntiOn (SHb P φL φH m) (Set.Icc 0 m) := by
  intro x hx y hy hxy
  have hBx : 0 ≤ budgetH φL φH m x := le_trans (by nlinarith [hx.1.trans hx.2])
    (budgetH_ge hφ.le hx.2)
  have hBy : 0 ≤ budgetH φL φH m y := le_trans (by nlinarith [hy.1.trans hy.2])
    (budgetH_ge hφ.le hy.2)
  have hle : budgetH φL φH m y ≤ budgetH φL φH m x := by unfold budgetH; nlinarith
  have hmono := tS_monotoneOn (P := P) (Set.mem_Ici.mpr hBy) (Set.mem_Ici.mpr hBx) hle
  have : (φH - φL) * x < (φH - φL) * y := mul_lt_mul_of_pos_left hxy (by linarith)
  unfold SHb
  linarith

/-- Nosal and Rocheteau (2011), p. 191 ("it is easy to check that `S_H^b(d_L)` is a concave function
of `d_L`", not proved in the book): `S_H^b` is concave on `[0, m]`. -/
theorem SHb_concaveOn (hφL : 0 ≤ φL) (hφ : φL ≤ φH) :
    ConcaveOn ℝ (Set.Icc 0 m) (SHb P φL φH m) := by
  refine ⟨convex_Icc 0 m, fun x hx y hy a b ha hb hab => ?_⟩
  have hBx : 0 ≤ budgetH φL φH m x := le_trans (by nlinarith [hx.1.trans hx.2])
    (budgetH_ge hφ hx.2)
  have hBy : 0 ≤ budgetH φL φH m y := le_trans (by nlinarith [hy.1.trans hy.2])
    (budgetH_ge hφ hy.2)
  have hc := (tS_concaveOn (P := P)).2 (Set.mem_Ici.mpr hBx) (Set.mem_Ici.mpr hBy) ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  have hlin : budgetH φL φH m (a * x + b * y) =
      a * budgetH φL φH m x + b * budgetH φL φH m y := by
    unfold budgetH
    have : b = 1 - a := by linarith
    subst this
    ring
  unfold SHb
  rw [hlin]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 191 (`S_H^b` "is differentiable"): under `DMPrefs.Smooth`, at
every `d_L` with a positive `H`-budget, `S_H^b'(d_L) = −(φ_H − φ_L) u'(q_H)/c'(q_H)` with
`q_H = q_H(d_L)` (which is `−(φ_H − φ_L)` when `q_H = q*`). -/
theorem hasDerivAt_SHb (hS : P.Smooth) {dL : ℝ} (hB : 0 < budgetH φL φH m dL) :
    HasDerivAt (SHb P φL φH m) (-(φH - φL) * ratio P (qHof P φL φH m dL)) dL := by
  have hb : HasDerivAt (budgetH φL φH m) (-(φH - φL)) dL := by
    have h := ((hasDerivAt_id dL).const_mul (φH - φL)).const_sub (φH * m)
    rw [mul_one] at h
    exact h
  have h1 := (hasDerivAt_tS_ratio hS hB).comp dL hb
  have h2 := h1.sub ((hasDerivAt_id dL).const_mul (φH - φL))
  convert h2 using 1
  · rfl
  · unfold qHof
    ring

/-- Nosal and Rocheteau (2011), p. 191, first line of the derivative of (7.52): if
`c(q*) + (φ_H − φ_L) d_L ≤ φ_H m`, then `S_H^b'(d_L) = −(φ_H − φ_L)`. -/
theorem hasDerivAt_SHb_752 (hS : P.Smooth) {dL : ℝ}
    (h : P.c P.qstar + (φH - φL) * dL ≤ φH * m) :
    HasDerivAt (SHb P φL φH m) (-(φH - φL)) dL := by
  have hB : 0 < budgetH φL φH m dL := by unfold budgetH; linarith [zbar_pos P]
  have := hasDerivAt_SHb hS hB
  rwa [(SHb_eq_752 h).1, ratio_qstar hS, mul_one] at this

/-- Nosal and Rocheteau (2011), p. 191, second line of the derivative of (7.53): if
`c(q*) + (φ_H − φ_L) d_L > φ_H m` and the budget is positive, then
`S_H^b'(d_L) = −(u'(q_H)/c'(q_H)) (φ_H − φ_L)` with `q_H = c⁻¹(φ_H m − (φ_H − φ_L) d_L)`. -/
theorem hasDerivAt_SHb_753 (hS : P.Smooth) {dL : ℝ}
    (h : φH * m < P.c P.qstar + (φH - φL) * dL) (hB : 0 < budgetH φL φH m dL) :
    HasDerivAt (SHb P φL φH m)
      (-(deriv P.u (P.cinv (φH * m - (φH - φL) * dL)) /
        deriv P.c (P.cinv (φH * m - (φH - φL) * dL))) * (φH - φL)) dL := by
  have := hasDerivAt_SHb hS hB
  rw [(SHb_eq_753 h hB.le).1, ratio] at this
  convert this using 1
  ring

/-! ## The `L`-state problem (7.54)–(7.56) -/

variable (P α φL φH m)

/-- Nosal and Rocheteau (2011), p. 191, eq. (7.54) with (7.55) substituted: the buyer's expected
surplus as a function of `q_L`, `(1 − α) S_H^b(c(q_L)/φ_L) + α [u(q_L) − c(q_L)]`. -/
noncomputable def Fobj (qL : ℝ) : ℝ := (1 - α) * SHb P φL φH m (P.c qL / φL) + α * P.surplus qL

/-- Nosal and Rocheteau (2011), p. 191, (7.56): the largest feasible `q_L`, `c⁻¹(φ_L m)`; the
constraint `c(q_L) ∈ [0, φ_L m]` is `q_L ∈ [0, c⁻¹(φ_L m)]` (`mem_Icc_Qmax_iff`). -/
noncomputable def Qmax : ℝ := P.cinv (φL * m)

/-- Nosal and Rocheteau (2011), pp. 190–191: the menu generated by `q_L`: `d_L = c(q_L)/φ_L` from
(7.55) and the solution `(q_H(d_L), d_H(d_L))` of the `H`-state problem. -/
noncomputable def menuOf (qL : ℝ) : Screening.Menu :=
  ⟨qL, P.c qL / φL, qHof P φL φH m (P.c qL / φL), dHof P φL φH m (P.c qL / φL)⟩

/-- Nosal and Rocheteau (2011), p. 192, eq. (7.57): the left side of the first-order condition,
`−(1 − α) (u'(q_H)/c'(q_H)) ((φ_H − φ_L)/φ_L) c'(q_L) + α [u'(q_L) − c'(q_L)]`, with
`q_H = q_H(c(q_L)/φ_L)`. -/
noncomputable def Fderiv (q : ℝ) : ℝ :=
  -(1 - α) * ratio P (qHof P φL φH m (P.c q / φL)) * ((φH - φL) / φL) * deriv P.c q +
    α * (deriv P.u q - deriv P.c q)

variable {P α φL φH m}

/-- Nosal and Rocheteau (2011), p. 191, (7.56): for `q ≥ 0`, `c(q) ≤ φ_L m` iff
`q ≤ c⁻¹(φ_L m)`. -/
theorem mem_Icc_Qmax_iff (hφL : 0 ≤ φL) (hm : 0 ≤ m) {q : ℝ} :
    q ∈ Set.Icc 0 (Qmax P φL m) ↔ 0 ≤ q ∧ P.c q ≤ φL * m := by
  have hy : 0 ≤ φL * m := mul_nonneg hφL hm
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, not_lt.mp (fun h => (not_lt.mpr h1) ((P.cinv_lt_iff hy h0).mpr h))⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0, not_lt.mp (fun h => (not_lt.mpr h1) ((P.cinv_lt_iff hy h0).mp h))⟩

/-- Nosal and Rocheteau (2011), p. 191: for `q_L ∈ [0, c⁻¹(φ_L m)]`, `d_L = c(q_L)/φ_L ∈ [0, m]`. -/
theorem c_div_mem (hφL : 0 < φL) (hm : 0 ≤ m) {q : ℝ} (hq : q ∈ Set.Icc 0 (Qmax P φL m)) :
    P.c q / φL ∈ Set.Icc 0 m := by
  obtain ⟨h0, h1⟩ := (mem_Icc_Qmax_iff hφL.le hm).mp hq
  exact ⟨div_nonneg (P.c_nonneg h0) hφL.le, by rw [div_le_iff₀ hφL]; linarith⟩

/-- Nosal and Rocheteau (2011), p. 191: `c⁻¹(φ_L m) > 0` when `m > 0`. -/
theorem Qmax_pos (hφL : 0 < φL) (hm : 0 < m) : 0 < Qmax P φL m :=
  P.cinv_pos (mul_pos hφL hm)

/-- Nosal and Rocheteau (2011), p. 191: `c(c⁻¹(φ_L m))/φ_L = m`. -/
theorem c_Qmax_div (hφL : 0 < φL) (hm : 0 ≤ m) : P.c (Qmax P φL m) / φL = m := by
  rw [Qmax, P.c_cinv (mul_nonneg hφL.le hm)]
  field_simp

/-- Nosal and Rocheteau (2011), p. 191: `q(c(q)) = q` for the take-it-or-leave-it quantity when
`0 ≤ q ≤ q*`. -/
theorem tq_c_of_le {q : ℝ} (hq : 0 ≤ q) (hqs : q ≤ P.qstar) : tq P (P.c q) = q := by
  rcases hqs.lt_or_eq with h | h
  · rw [tq_of_lt (P.c_strictMonoOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr P.qstar_pos.le) h),
      P.cinv_c hq]
  · rw [h, tq_of_le le_rfl]

/-- Nosal and Rocheteau (2011), p. 191: the reduced objective is continuous on the feasible set. -/
theorem Fobj_continuousOn (hφL : 0 < φL) (hφ : φL < φH) (hm : 0 ≤ m) :
    ContinuousOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) := by
  have hc : ContinuousOn P.c (Set.Icc 0 (Qmax P φL m)) :=
    P.c_continuousOn.mono Set.Icc_subset_Ici_self
  have hcd : ContinuousOn (fun q => P.c q / φL) (Set.Icc 0 (Qmax P φL m)) := hc.div_const φL
  have hB : ContinuousOn (fun q => budgetH φL φH m (P.c q / φL)) (Set.Icc 0 (Qmax P φL m)) :=
    continuousOn_const.sub (continuousOn_const.mul hcd)
  have hmaps : Set.MapsTo (fun q => budgetH φL φH m (P.c q / φL)) (Set.Icc 0 (Qmax P φL m))
      (Set.Ici 0) := fun q hq => Set.mem_Ici.mpr
    (le_trans (mul_nonneg hφL.le hm) (budgetH_ge hφ.le (c_div_mem hφL hm hq).2))
  have hT := (tS_demandShape (P := P)).continuousOn_Ici.comp hB hmaps
  have hsur : ContinuousOn P.surplus (Set.Icc 0 (Qmax P φL m)) :=
    P.surplus_continuousOn.mono Set.Icc_subset_Ici_self
  exact (continuousOn_const.mul (hT.sub (continuousOn_const.mul hcd))).add
    (continuousOn_const.mul hsur)

/-- Nosal and Rocheteau (2011), p. 191 (omitted in the book): the reduced problem has a solution:
`F` attains its maximum on `[0, c⁻¹(φ_L m)]` (a continuous function on a compact interval). -/
theorem exists_isMaxOn_Fobj (hφL : 0 < φL) (hφ : φL < φH) (hm : 0 ≤ m) :
    ∃ q ∈ Set.Icc 0 (Qmax P φL m), IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (P.cinv_nonneg _))
    (Fobj_continuousOn hφL hφ hm)

/-- Nosal and Rocheteau (2011), p. 191: the reduced objective is strictly concave in `q_L` on
the feasible set (`S_H^b` is concave and decreasing, `c` convex, `u − c` strictly concave). -/
theorem Fobj_strictConcaveOn (hα0 : 0 < α) (hα1 : α ≤ 1) (hφL : 0 < φL) (hφ : φL < φH)
    (hm : 0 ≤ m) : StrictConcaveOn ℝ (Set.Icc 0 (Qmax P φL m)) (Fobj P α φL φH m) := by
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hx' := c_div_mem hφL hm hx
  have hy' := c_div_mem hφL hm hy
  have hxy' : a • x + b • y ∈ Set.Icc 0 (Qmax P φL m) := (convex_Icc _ _) hx hy ha.le hb.le hab
  have hz' := c_div_mem hφL hm hxy'
  have hcv := P.c_convexOn.2 (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) ha.le hb.le hab
  have hcomb : a • (P.c x / φL) + b • (P.c y / φL) ∈ Set.Icc 0 m :=
    (convex_Icc 0 m) hx' hy' ha.le hb.le hab
  have hle : P.c (a • x + b • y) / φL ≤ a • (P.c x / φL) + b • (P.c y / φL) := by
    simp only [smul_eq_mul] at hcv ⊢
    have : a * (P.c x / φL) + b * (P.c y / φL) = (a * P.c x + b * P.c y) / φL := by ring
    rw [this]
    exact div_le_div_of_nonneg_right hcv hφL.le
  have hanti := (SHb_strictAntiOn (P := P) (m := m) hφL.le hφ).antitoneOn hz' hcomb hle
  have hconc := (SHb_concaveOn (P := P) (m := m) hφL.le hφ.le).2 hx' hy' ha.le hb.le hab
  have hsur := P.surplus_strictConcaveOn.2 (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) hxy
    ha hb hab
  simp only [smul_eq_mul] at hanti hconc hsur ⊢
  unfold Fobj
  have key : a * ((1 - α) * SHb P φL φH m (P.c x / φL) + α * P.surplus x) +
      b * ((1 - α) * SHb P φL φH m (P.c y / φL) + α * P.surplus y) =
      (1 - α) * (a * SHb P φL φH m (P.c x / φL) + b * SHb P φL φH m (P.c y / φL)) +
        α * (a * P.surplus x + b * P.surplus y) := by ring
  rw [key]
  have h1 := mul_le_mul_of_nonneg_left (hconc.trans hanti) (by linarith : (0 : ℝ) ≤ 1 - α)
  have h2 := mul_lt_mul_of_pos_left hsur hα0
  linarith

/-- Nosal and Rocheteau (2011), p. 192 (`q̂_L ∈ [0, q*]`): a `q_L > q*` is never optimal: if
`q* < q ≤ c⁻¹(φ_L m)`, then `q*` is feasible and `F(q) < F(q*)`. -/
theorem Fobj_lt_qstar (hα0 : 0 < α) (hα1 : α ≤ 1) (hφL : 0 < φL) (hφ : φL < φH) (hm : 0 ≤ m)
    {q : ℝ} (hq : q ∈ Set.Icc 0 (Qmax P φL m)) (hlt : P.qstar < q) :
    P.qstar ∈ Set.Icc 0 (Qmax P φL m) ∧ Fobj P α φL φH m q < Fobj P α φL φH m P.qstar := by
  obtain ⟨hq0, hcq⟩ := (mem_Icc_Qmax_iff hφL.le hm).mp hq
  have hc : P.c P.qstar < P.c q :=
    P.c_strictMonoOn (Set.mem_Ici.mpr P.qstar_pos.le) (Set.mem_Ici.mpr hq0) hlt
  have hqs : P.qstar ∈ Set.Icc 0 (Qmax P φL m) :=
    (mem_Icc_Qmax_iff hφL.le hm).mpr ⟨P.qstar_pos.le, by linarith⟩
  refine ⟨hqs, ?_⟩
  have hS := SHb_strictAntiOn (P := P) (m := m) hφL.le hφ (c_div_mem hφL hm hqs)
    (c_div_mem hφL hm hq) (div_lt_div_of_pos_right hc hφL)
  have hs := P.surplus_lt_qstar hq0 hlt.ne'
  unfold Fobj
  have h1 := mul_le_mul_of_nonneg_left hS.le (by linarith : (0 : ℝ) ≤ 1 - α)
  have h2 := mul_lt_mul_of_pos_left hs hα0
  linarith

/-- Nosal and Rocheteau (2011), pp. 190–191: for `q_L ∈ [0, min(q*, c⁻¹(φ_L m))]`, the menu
generated by `q_L` is feasible and its expected surplus is `F(q_L)`. -/
theorem menuOf_feasible (hφL : 0 < φL) (hφ : φL < φH) (hm : 0 ≤ m) {q : ℝ}
    (hq : q ∈ Set.Icc 0 (Qmax P φL m)) (hqs : q ≤ P.qstar) :
    Screening.Feasible P φL φH m (menuOf P φL φH m q) ∧
      Screening.buyerObj P α φL φH (menuOf P φL φH m q) = Fobj P α φL φH m q := by
  have hφH : 0 < φH := hφL.trans hφ
  have hd := c_div_mem hφL hm hq
  obtain ⟨hq0, hcq⟩ := (mem_Icc_Qmax_iff hφL.le hm).mp hq
  obtain ⟨hqH0, h750, _, hdHm, hval⟩ := SHb_attained (P := P) hφL.le hφ hd.1 hd.2
  have h747 : P.c q = φL * (P.c q / φL) := by field_simp
  have hB : P.c q ≤ budgetH φL φH m (P.c q / φL) := hcq.trans (budgetH_ge hφ.le hd.2)
  have hqqH : q ≤ qHof P φL φH m (P.c q / φL) := by
    have := tioli_qMonotone (P := P) (Set.mem_Ici.mpr (P.c_nonneg hq0))
      (Set.mem_Ici.mpr ((P.c_nonneg hq0).trans hB)) hB
    change tq P (P.c q) ≤ tq P _ at this
    rwa [tq_c_of_le hq0 hqs] at this
  have hcqH : P.c q ≤ P.c (qHof P φL φH m (P.c q / φL)) :=
    P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq0) (Set.mem_Ici.mpr hqH0) hqqH
  have hdLdH : P.c q / φL ≤ dHof P φL φH m (P.c q / φL) := by
    unfold dHof
    rw [le_div_iff₀ hφH]
    have : φL * (P.c q / φL) = P.c q := by field_simp
    nlinarith
  refine ⟨Screening.feasible_of_binding hφ.le hq0 hqH0 hd.1 hd.2 hdHm h747 h750 hdLdH, ?_⟩
  unfold Screening.buyerObj Fobj menuOf
  dsimp only
  rw [← hval]
  unfold DMPrefs.surplus
  rw [← h747]
  ring

/-- Nosal and Rocheteau (2011), pp. 190–191: every feasible menu gives the buyer at most
`F(q_L)`: `buyerObj ≤ (1 − α) S_H^b(c(q_L)/φ_L) + α [u(q_L) − c(q_L)]`. -/
theorem buyerObj_le_Fobj (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hφL : 0 < φL) (hφ : φL < φH)
    {x : Screening.Menu} (hf : Screening.Feasible P φL φH m x) :
    Screening.buyerObj P α φL φH x ≤ Fobj P α φL φH m x.qL := by
  have hφH : 0 < φH := hφL.trans hφ
  set d' := P.c x.qL / φL with hd'
  have hφd' : φL * d' = P.c x.qL := by rw [hd']; field_simp
  have hd'le : d' ≤ x.dL := by
    rw [hd', div_le_iff₀ hφL]; have := hf.ir_L; linarith
  set dH' := (P.c x.qH + (φH - φL) * d') / φH with hdH'
  have hφdH' : φH * dH' = P.c x.qH + (φH - φL) * d' := by rw [hdH']; field_simp
  have hdH'le : dH' ≤ x.dH := by
    have h46 := hf.ic_H
    have : φH * dH' ≤ φH * x.dH := by nlinarith
    exact le_of_mul_le_mul_left this hφH
  have hH := le_SHb (P := P) (φL := φL) (m := m) (dL := d') hf.qH_nonneg
    (hdH'le.trans hf.dH_le) hφH.le
    (by linarith)
  have hL : P.u x.qL - φL * x.dL ≤ P.surplus x.qL := by
    unfold DMPrefs.surplus; have := hf.ir_L; linarith
  have hHH : P.u x.qH - φH * x.dH ≤ SHb P φL φH m d' := by nlinarith
  unfold Screening.buyerObj Fobj
  have h1 := mul_le_mul_of_nonneg_left hL hα0
  have h2 := mul_le_mul_of_nonneg_left hHH (by linarith : (0 : ℝ) ≤ 1 - α)
  linarith

/-- Nosal and Rocheteau (2011), pp. 190–192 (the two-step reduction): a menu is optimal iff `q_L`
maximises `F` on `[0, c⁻¹(φ_L m)]`, `d_L = c(q_L)/φ_L` (7.55), and `(q_H, d_H)` solves the
`H`-state problem (7.50)–(7.51) at `d_L`. -/
theorem isOptimal_iff (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) (hm : 0 ≤ m)
    {x : Screening.Menu} :
    Screening.IsOptimal P α φL φH m x ↔
      (x.qL ∈ Set.Icc 0 (Qmax P φL m) ∧
        IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) x.qL) ∧
        x.dL = P.c x.qL / φL ∧ x.qH = qHof P φL φH m x.dL ∧ x.dH = dHof P φL φH m x.dL := by
  constructor
  · intro hx
    have hf := hx.1
    have h43 := Screening.ir_L_eq hα0 hα1 hφL hφ hx
    have hdL : x.dL = P.c x.qL / φL := by field_simp; linarith
    have hqL : x.qL ∈ Set.Icc 0 (Qmax P φL m) :=
      (mem_Icc_Qmax_iff hφL.le hm).mpr ⟨hf.qL_nonneg, by
        rw [h43]; exact mul_le_mul_of_nonneg_left hf.dL_le hφL.le⟩
    have hup := buyerObj_le_Fobj hα0.le hα1.le hφL hφ hf
    have hlow : ∀ q ∈ Set.Icc 0 (Qmax P φL m),
        Fobj P α φL φH m q ≤ Screening.buyerObj P α φL φH x := by
      intro q hq
      by_cases hqs : q ≤ P.qstar
      · obtain ⟨hfq, hvq⟩ := menuOf_feasible (α := α) hφL hφ hm hq hqs
        rw [← hvq]
        exact hx.2 _ hfq
      · obtain ⟨hqs', hlt⟩ := Fobj_lt_qstar hα0 hα1.le hφL hφ hm hq (not_le.mp hqs)
        obtain ⟨hfq, hvq⟩ := menuOf_feasible (α := α) hφL hφ hm hqs' le_rfl
        rw [← hvq] at hlt
        exact hlt.le.trans (hx.2 _ hfq)
    have hmax : IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) x.qL :=
      fun q hq => (hlow q hq).trans hup
    refine ⟨⟨hqL, hmax⟩, hdL, ?_⟩
    have hge : SHb P φL φH m x.dL ≤ P.u x.qH - φH * x.dH := by
      have h1 := hlow x.qL hqL
      unfold Fobj Screening.buyerObj DMPrefs.surplus at h1
      rw [← hdL, ← h43] at h1
      have h2 : (1 - α) * SHb P φL φH m x.dL ≤ (1 - α) * (P.u x.qH - φH * x.dH) := by linarith
      exact le_of_mul_le_mul_left h2 (by linarith)
    exact SHb_unique hφ hφL.le hf.qH_nonneg hf.dH_le (Screening.rent_739 hα0 hα1 hφL hφ hx) hge
  · rintro ⟨⟨hqL, hmax⟩, hdL, hqH, hdH⟩
    have hqs : x.qL ≤ P.qstar := by
      by_contra h
      obtain ⟨hqs', hlt⟩ := Fobj_lt_qstar hα0 hα1.le hφL hφ hm hqL (not_le.mp h)
      exact absurd (hmax hqs') (not_le.mpr hlt)
    obtain ⟨hfx, hvx⟩ := menuOf_feasible (α := α) hφL hφ hm hqL hqs
    have hx : x = menuOf P φL φH m x.qL := by
      obtain ⟨qL, dL, qH, dH⟩ := x
      dsimp only at hdL hqH hdH ⊢
      subst hqH hdH hdL
      rfl
    rw [hx]
    refine ⟨hfx, fun y hy => ?_⟩
    rw [hvx]
    have hyq : y.qL ∈ Set.Icc 0 (Qmax P φL m) :=
      (mem_Icc_Qmax_iff hφL.le hm).mpr ⟨hy.qL_nonneg,
        hy.ir_L.trans (mul_le_mul_of_nonneg_left hy.dL_le hφL.le)⟩
    exact (buyerObj_le_Fobj hα0.le hα1.le hφL hφ hy).trans (hmax hyq)

/-- Nosal and Rocheteau (2011), pp. 189–190 (omitted in the book): an optimal menu exists. -/
theorem exists_isOptimal (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    (hm : 0 ≤ m) : ∃ x, Screening.IsOptimal P α φL φH m x := by
  obtain ⟨q, hq, hmax⟩ := exists_isMaxOn_Fobj (α := α) hφL hφ hm
  exact ⟨menuOf P φL φH m q, (isOptimal_iff hα0 hα1 hφL hφ hm).mpr ⟨⟨hq, hmax⟩, rfl, rfl, rfl⟩⟩

/-! ## The first-order condition (7.57) -/

/-- Nosal and Rocheteau (2011), p. 192, eq. (7.57): under `DMPrefs.Smooth`, at `q_L > 0` with a
positive `H`-budget, `F` is differentiable with derivative the left side of (7.57). -/
theorem hasDerivAt_Fobj (hS : P.Smooth) {q : ℝ} (hq : 0 < q)
    (hB : 0 < budgetH φL φH m (P.c q / φL)) :
    HasDerivAt (Fobj P α φL φH m) (Fderiv P α φL φH m q) q := by
  have hc := (hS.c_differentiableAt q hq).hasDerivAt
  have hu := (hS.u_differentiableAt q hq).hasDerivAt
  have h1 : HasDerivAt (fun x => P.c x / φL) (deriv P.c q / φL) q := hc.div_const φL
  have h2 := (hasDerivAt_SHb hS hB).comp q h1
  have h3 := (h2.const_mul (1 - α)).add ((hu.sub hc).const_mul α)
  convert h3 using 1
  · rfl
  · unfold Fderiv
    ring

/-- Nosal and Rocheteau (2011), p. 192, (7.57) divided by `c'(q_L)`: under `DMPrefs.Smooth`, for
`q > 0`, `F'(q) = c'(q) [α (u'(q)/c'(q) − 1) − (1 − α) ((φ_H − φ_L)/φ_L) u'(q_H)/c'(q_H)]`. -/
theorem Fderiv_eq (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    Fderiv P α φL φH m q = deriv P.c q * (α * (ratio P q - 1) -
      (1 - α) * ((φH - φL) / φL) * ratio P (qHof P φL φH m (P.c q / φL))) := by
  unfold Fderiv
  rw [deriv_u_eq_ratio_mul hS hq]
  ring

/-- Nosal and Rocheteau (2011), p. 192: on the feasible set with `m > 0` the `H`-budget is
positive (at least `φ_L m`). -/
theorem budgetH_pos_of_mem (hφL : 0 < φL) (hφ : φL < φH) (hm : 0 < m) {q : ℝ}
    (hq : q ∈ Set.Icc 0 (Qmax P φL m)) : 0 < budgetH φL φH m (P.c q / φL) :=
  lt_of_lt_of_le (mul_pos hφL hm) (budgetH_ge hφ.le (c_div_mem hφL hm.le hq).2)

/-- Nosal and Rocheteau (2011), Ch 4: under `DMPrefs.Smooth`, `u'(q)/c'(q) > 0` for `q > 0`. -/
theorem ratio_pos (hS : P.Smooth) {q : ℝ} (hq : 0 < q) : 0 < ratio P q :=
  div_pos (hS.deriv_u_pos hq) (hS.deriv_c_pos hq)

/-- Nosal and Rocheteau (2011), p. 192: with `m > 0`, the optimal `q_L` is positive (the left side
of (7.59) tends to `∞` as `q_L → 0`, while `u'(q_H)/c'(q_H)` stays bounded). -/
theorem pos_of_isMaxOn (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) (hm : 0 < m) {q : ℝ} (hq : q ∈ Set.Icc 0 (Qmax P φL m))
    (hmax : IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q) : 0 < q := by
  rcases hq.1.lt_or_eq with h | h
  · exact h
  exfalso
  subst h
  have hQ := Qmax_pos (P := P) hφL hm
  have hκ : 0 < (φH - φL) / φL := div_pos (by linarith) hφL
  set rbar := ratio P (tq P (φL * m)) with hrbar
  have htq : 0 < tq P (φL * m) := by
    rw [tq_eq_min (mul_nonneg hφL.le hm.le)]
    exact lt_min P.qstar_pos (P.cinv_pos (mul_pos hφL hm))
  have hev := (tendsto_ratio hS).eventually_gt_atTop (1 + (1 - α) * ((φH - φL) / φL) * rbar / α)
  obtain ⟨x, hx1, hx2⟩ := (hev.and (Ioo_mem_nhdsGT hQ)).exists
  have hxI : x ∈ Set.Icc 0 (Qmax P φL m) := ⟨hx2.1.le, hx2.2.le⟩
  have hxd := c_div_mem hφL hm.le hxI
  have hanti := qHof_antitoneOn (P := P) (m := m) hφL.le hφ.le hxd ⟨hm.le, le_rfl⟩ hxd.2
  have hbm : budgetH φL φH m m = φL * m := by unfold budgetH; ring
  have hqHm : qHof P φL φH m m = tq P (φL * m) := by rw [qHof, hbm]
  rw [hqHm] at hanti
  have hr : ratio P (qHof P φL φH m (P.c x / φL)) ≤ rbar :=
    (ratio_strictAntiOn hS).antitoneOn htq (htq.trans_le hanti) hanti
  have hbr : 0 < α * (ratio P x - 1) - (1 - α) * ((φH - φL) / φL) *
      ratio P (qHof P φL φH m (P.c x / φL)) := by
    have h1 : (1 - α) * ((φH - φL) / φL) * ratio P (qHof P φL φH m (P.c x / φL)) ≤
        (1 - α) * ((φH - φL) / φL) * rbar :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg (by linarith) hκ.le)
    have h2 : (1 - α) * ((φH - φL) / φL) * rbar < α * (ratio P x - 1) := by
      have := (div_lt_iff₀ hα0).mp (by linarith : (1 - α) * ((φH - φL) / φL) * rbar / α <
        ratio P x - 1)
      linarith
    linarith
  have hd := hasDerivAt_Fobj (α := α) hS hx2.1 (budgetH_pos_of_mem hφL hφ hm hxI)
  have hpos : 0 < Fderiv P α φL φH m x := by
    rw [Fderiv_eq hS hx2.1]
    exact mul_pos (hS.deriv_c_pos hx2.1) hbr
  have ht := concave_le_tangent (Fobj_strictConcaveOn hα0 hα1.le hφL hφ hm.le).concaveOn hxI
    ⟨le_rfl, hQ.le⟩ hd
  have := hmax hxI
  simp only [Set.mem_ofPred_eq] at this
  nlinarith

/-- Nosal and Rocheteau (2011), p. 192, eq. (7.57): if the optimal `q_L` is interior,
`q_L < c⁻¹(φ_L m)` (the constraint `d_L ≤ m` does not bind), the first-order condition (7.57)
holds. -/
theorem foc_757 (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    (hm : 0 < m) {q : ℝ} (hq : q ∈ Set.Icc 0 (Qmax P φL m)) (hqQ : q < Qmax P φL m)
    (hmax : IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q) :
    -(1 - α) * (deriv P.u (qHof P φL φH m (P.c q / φL)) /
        deriv P.c (qHof P φL φH m (P.c q / φL))) * ((φH - φL) / φL) * deriv P.c q +
      α * (deriv P.u q - deriv P.c q) = 0 := by
  have hq0 := pos_of_isMaxOn hS hα0 hα1 hφL hφ hm hq hmax
  have hd := hasDerivAt_Fobj (α := α) hS hq0 (budgetH_pos_of_mem hφL hφ hm hq)
  exact (hmax.isLocalMax (Icc_mem_nhds hq0 hqQ)).hasDerivAt_eq_zero hd

/-- Nosal and Rocheteau (2011), p. 192 (sufficiency of (7.57), from concavity): an interior root
of (7.57) maximises `F`. -/
theorem isMaxOn_of_foc (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) (hm : 0 < m) {q : ℝ} (hq0 : 0 < q) (hq : q ∈ Set.Icc 0 (Qmax P φL m))
    (hfoc : Fderiv P α φL φH m q = 0) :
    IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q := by
  intro y hy
  have hd := hasDerivAt_Fobj (α := α) hS hq0 (budgetH_pos_of_mem hφL hφ hm hq)
  have := concave_le_tangent (Fobj_strictConcaveOn hα0 hα1.le hφL hφ hm.le).concaveOn hq hy hd
  rw [hfoc, zero_mul, add_zero] at this
  exact this

/-- Nosal and Rocheteau (2011), p. 191: the maximiser of `F` is unique (strict concavity). -/
theorem isMaxOn_unique (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) (hm : 0 ≤ m)
    {q₁ q₂ : ℝ} (h₁ : q₁ ∈ Set.Icc 0 (Qmax P φL m)) (h₂ : q₂ ∈ Set.Icc 0 (Qmax P φL m))
    (hm₁ : IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q₁)
    (hm₂ : IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q₂) : q₁ = q₂ := by
  by_contra hne
  have := lt_of_isMaxOn_strictConcave (Fobj_strictConcaveOn hα0 hα1.le hφL hφ hm) hm₂ h₂ h₁ hne
  exact absurd (hm₁ h₂) (not_le.mpr this)

/-- Nosal and Rocheteau (2011), p. 192: at `q_L = c⁻¹(φ_L m)` the `H`-quantity is
`q(φ_L m) = min(q*, c⁻¹(φ_L m))` and (7.57) reads
`c'(Q) [α (u'(Q)/c'(Q) − 1) − (1 − α) ((φ_H − φ_L)/φ_L) u'(q_H)/c'(q_H)]`. -/
theorem Fderiv_Qmax (hS : P.Smooth) (hφL : 0 < φL) (hm : 0 < m) :
    Fderiv P α φL φH m (Qmax P φL m) = deriv P.c (Qmax P φL m) * (α * (ratio P (Qmax P φL m) - 1) -
      (1 - α) * ((φH - φL) / φL) * ratio P (tq P (φL * m))) := by
  rw [Fderiv_eq hS (Qmax_pos hφL hm), c_Qmax_div hφL hm.le]
  have hbm : budgetH φL φH m m = φL * m := by unfold budgetH; ring
  rw [qHof, hbm]

/-- Nosal and Rocheteau (2011), p. 192, case 3: `q_L = c⁻¹(φ_L m)` (the constraint `d_L ≤ m`
binds) is optimal iff `F'` is nonnegative there. -/
theorem isMaxOn_Qmax_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) (hm : 0 < m) :
    IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) (Qmax P φL m) ↔
      0 ≤ Fderiv P α φL φH m (Qmax P φL m) := by
  have hQ := Qmax_pos (P := P) hφL hm
  have hQI : Qmax P φL m ∈ Set.Icc 0 (Qmax P φL m) := ⟨hQ.le, le_rfl⟩
  have hd := hasDerivAt_Fobj (α := α) hS hQ (budgetH_pos_of_mem hφL hφ hm hQI)
  constructor
  · intro hmax
    by_contra hneg
    obtain ⟨y, hy0, hyQ, hlt⟩ := exists_left_gt_of_deriv_neg hd (not_le.mp hneg) hQ
    exact absurd (hmax ⟨hy0.le, hyQ.le⟩) (not_le.mpr hlt)
  · intro hnn y hy
    have := concave_le_tangent (Fobj_strictConcaveOn hα0 hα1.le hφL hφ hm.le).concaveOn hQI hy hd
    have : Fderiv P α φL φH m (Qmax P φL m) * (y - Qmax P φL m) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnn (by linarith [hy.2])
    simp only [Set.mem_ofPred_eq]
    linarith

/-- Nosal and Rocheteau (2011), p. 192, case 3: when `c⁻¹(φ_L m) ≥ q*` the condition
`α φ_L ≤ (u'/c')(c⁻¹(φ_L m)) (φ_L − (1 − α) φ_H)` fails. -/
theorem not_case3_of_qstar_le (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) (hm : 0 < m) (hQ : P.qstar ≤ Qmax P φL m) :
    ¬ α * φL ≤ ratio P (Qmax P φL m) * (φL - (1 - α) * φH) := by
  intro h
  have hr1 := ratio_le_one hS hQ
  have hr0 := ratio_pos hS (Qmax_pos (P := P) hφL hm)
  have hD : φL - (1 - α) * φH < α * φL := by nlinarith
  rcases le_or_gt (φL - (1 - α) * φH) 0 with hD0 | hD0
  · have : ratio P (Qmax P φL m) * (φL - (1 - α) * φH) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr0.le hD0
    nlinarith
  · have : ratio P (Qmax P φL m) * (φL - (1 - α) * φH) ≤ φL - (1 - α) * φH := by nlinarith
    linarith

/-- Nosal and Rocheteau (2011), p. 192, case 3 (corrected and completed): `q_L = q_H = c⁻¹(φ_L m)`
is optimal iff `α φ_L ≤ (u'/c')(c⁻¹(φ_L m)) (φ_L − (1 − α) φ_H)`, i.e. the book's threshold
expression `(u'(q)/c'(q)) (φ_L − (1 − α) φ_H)/(α φ_L)` is at least `1` at `q = c⁻¹(φ_L m)`. -/
theorem case3_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    (hm : 0 < m) :
    IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) (Qmax P φL m) ↔
      α * φL ≤ ratio P (Qmax P φL m) * (φL - (1 - α) * φH) := by
  rw [isMaxOn_Qmax_iff hS hα0 hα1 hφL hφ hm, Fderiv_Qmax hS hφL hm]
  have hQ := Qmax_pos (P := P) hφL hm
  have hc := hS.deriv_c_pos hQ
  have hκ : (φH - φL) / φL * φL = φH - φL := by field_simp
  by_cases hs : P.c P.qstar ≤ φL * m
  · have hQs : P.qstar ≤ Qmax P φL m := by
      rw [Qmax, ← P.cinv_c P.qstar_pos.le]
      exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg P.qstar_pos.le))
        (Set.mem_Ici.mpr (mul_nonneg hφL.le hm.le)) hs
    rw [tq_of_le hs, ratio_qstar hS, mul_one]
    have hr1 := ratio_le_one hS hQs
    have hκ0 : 0 < (φH - φL) / φL := div_pos (by linarith) hφL
    refine iff_of_false ?_ (not_case3_of_qstar_le hS hα0 hα1 hφL hφ hm hQs)
    intro h
    have h2 := (mul_nonneg_iff_of_pos_left hc).mp h
    nlinarith
  · have hlt : φL * m < P.c P.qstar := not_le.mp hs
    rw [tq_of_lt hlt, ← Qmax, mul_nonneg_iff_of_pos_left hc]
    have key : φL * (α * (ratio P (Qmax P φL m) - 1) -
        (1 - α) * ((φH - φL) / φL) * ratio P (Qmax P φL m)) =
        ratio P (Qmax P φL m) * (φL - (1 - α) * φH) - α * φL := by
      field_simp
      ring
    constructor
    · intro h
      have := mul_nonneg hφL.le h
      linarith
    · intro h
      have : 0 ≤ φL * (α * (ratio P (Qmax P φL m) - 1) -
          (1 - α) * ((φH - φL) / φL) * ratio P (Qmax P φL m)) := by linarith
      exact (mul_nonneg_iff_of_pos_left hφL).mp this

/-! ## The three cases (7.58)–(7.59) and the case-2/3 threshold -/

variable (P α φL φH)

/-- Nosal and Rocheteau (2011), p. 192, eq. (7.58): `q̃_L`, the solution of
`u'(q)/c'(q) = 1 + ((1 − α)/α) (φ_H − φ_L)/φ_L` (the Ch 4 money-demand quantity `q(i)` with
`σ = 1` and `i = ((1 − α)/α) (φ_H − φ_L)/φ_L`). -/
noncomputable def qtilde : ℝ := qD P 1 ((1 - α) / α * ((φH - φL) / φL))

/-- Nosal and Rocheteau (2011), p. 192, the case-2/3 threshold quantity: the root `q̄` of
`(u'(q)/c'(q)) (φ_L − (1 − α) φ_H)/(α φ_L) = 1`, i.e. `q(i)` with `σ = 1` and
`i = α φ_L/(φ_L − (1 − α) φ_H) − 1`. -/
noncomputable def qbar3 : ℝ := qD P 1 (α * φL / (φL - (1 - α) * φH) - 1)

variable {P α φL φH}

/-- Nosal and Rocheteau (2011), p. 192, eq. (7.58): `0 < q̃_L < q*`. -/
theorem qtilde_mem (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) :
    qtilde P α φL φH ∈ Set.Ioo 0 P.qstar :=
  (qD_mem hS one_pos (mul_pos (div_pos (by linarith) hα0) (div_pos (by linarith) hφL))).1

/-- Nosal and Rocheteau (2011), p. 192, eq. (7.58): `q̃_L` solves (7.58). -/
theorem ratio_qtilde (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) :
    ratio P (qtilde P α φL φH) = 1 + (1 - α) / α * ((φH - φL) / φL) := by
  rw [qtilde, ratio_qD hS one_pos (mul_pos (div_pos (by linarith) hα0) (div_pos (by linarith) hφL)),
    div_one]

/-- Nosal and Rocheteau (2011), p. 192, eq. (7.58): `q̃_L` is the unique positive solution of
(7.58). -/
theorem eq_qtilde_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    {q : ℝ} (hq : 0 < q) :
    ratio P q = 1 + (1 - α) / α * ((φH - φL) / φL) ↔ q = qtilde P α φL φH := by
  have h := eq_qD_iff (σ := 1) (i := (1 - α) / α * ((φH - φL) / φL)) hS one_pos
    (mul_pos (div_pos (by linarith) hα0) (div_pos (by linarith) hφL)) hq
  rw [div_one] at h
  rw [qtilde]
  exact h

/-- Nosal and Rocheteau (2011), p. 192, case 1: the condition `d_H ≤ m` at `q_H = q*`,
`q_L = q̃_L`, `c(q*) + ((φ_H − φ_L)/φ_L) c(q̃_L) ≤ φ_H m`, is the book's
`m ≥ c(q̃_L)/φ_L + [c(q*) − c(q̃_L)]/φ_H`. -/
theorem case1_condition_iff (hφL : 0 < φL) (hφ : φL < φH) :
    P.c P.qstar + (φH - φL) / φL * P.c (qtilde P α φL φH) ≤ φH * m ↔
      P.c (qtilde P α φL φH) / φL + (P.c P.qstar - P.c (qtilde P α φL φH)) / φH ≤ m := by
  have hφH : 0 < φH := hφL.trans hφ
  have : P.c (qtilde P α φL φH) / φL + (P.c P.qstar - P.c (qtilde P α φL φH)) / φH =
      (P.c P.qstar + (φH - φL) / φL * P.c (qtilde P α φL φH)) / φH := by
    field_simp
    ring
  rw [this, div_le_iff₀ hφH, mul_comm m]

/-- Nosal and Rocheteau (2011), p. 192, case 1 (`d_H ≤ m` and `d_L ≤ m` not binding): if
`c(q*) + ((φ_H − φ_L)/φ_L) c(q̃_L) ≤ φ_H m`, the optimal `q_L` is `q̃_L` of (7.58), `q_H = q*`
by (7.52), and `d_H = d_L + [c(q*) − c(q̃_L)]/φ_H` with `d_L = c(q̃_L)/φ_L`. -/
theorem case1 (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    (h : P.c P.qstar + (φH - φL) / φL * P.c (qtilde P α φL φH) ≤ φH * m) :
    (qtilde P α φL φH ∈ Set.Icc 0 (Qmax P φL m) ∧
      IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) (qtilde P α φL φH)) ∧
      qHof P φL φH m (P.c (qtilde P α φL φH) / φL) = P.qstar ∧
      dHof P φL φH m (P.c (qtilde P α φL φH) / φL) =
        P.c (qtilde P α φL φH) / φL + (P.c P.qstar - P.c (qtilde P α φL φH)) / φH := by
  have hφH : 0 < φH := hφL.trans hφ
  obtain ⟨hq0, hqs⟩ := qtilde_mem hS hα0 hα1 hφL hφ
  have hκ : 0 < (φH - φL) / φL := div_pos (by linarith) hφL
  have hcq : P.c (qtilde P α φL φH) < P.c P.qstar :=
    P.c_strictMonoOn (Set.mem_Ici.mpr hq0.le) (Set.mem_Ici.mpr P.qstar_pos.le) hqs
  have hc0 := P.c_pos hq0
  have hm : 0 < m := by
    have : 0 < φH * m := by nlinarith [zbar_pos P]
    exact pos_of_mul_pos_right this hφH.le
  have hcL : P.c (qtilde P α φL φH) < φL * m := by
    have h1 : φH / φL * P.c (qtilde P α φL φH) < φH * m := by
      have : φH / φL = 1 + (φH - φL) / φL := by field_simp; ring
      rw [this]
      nlinarith
    have h2 : φH / φL * P.c (qtilde P α φL φH) = φH * (P.c (qtilde P α φL φH) / φL) := by ring
    rw [h2] at h1
    have h3 := lt_of_mul_lt_mul_left h1 hφH.le
    rwa [div_lt_iff₀ hφL, mul_comm] at h3
  have hI : qtilde P α φL φH ∈ Set.Icc 0 (Qmax P φL m) :=
    (mem_Icc_Qmax_iff hφL.le hm.le).mpr ⟨hq0.le, hcL.le⟩
  have hB : P.c P.qstar ≤ budgetH φL φH m (P.c (qtilde P α φL φH) / φL) := by
    rw [budgetH_c_div hφL]; linarith
  have hqH : qHof P φL φH m (P.c (qtilde P α φL φH) / φL) = P.qstar := tq_of_le hB
  refine ⟨⟨hI, isMaxOn_of_foc hS hα0 hα1 hφL hφ hm hq0 hI ?_⟩, hqH, ?_⟩
  · rw [Fderiv_eq hS hq0, hqH, ratio_qstar hS, ratio_qtilde hS hα0 hα1 hφL hφ]
    field_simp
    ring
  · unfold dHof
    rw [hqH]
    field_simp
    ring

/-- Nosal and Rocheteau (2011), p. 192, case 1 (converse): if at the optimal `q_L` the
`H`-quantity is `q*` (`c(q*) ≤ φ_H m − (φ_H − φ_L) d_L`), then `q_L = q̃_L` and the case-1
condition holds. -/
theorem case1_converse (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) (hm : 0 < m) {q : ℝ} (hq : q ∈ Set.Icc 0 (Qmax P φL m))
    (hmax : IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q)
    (hB : P.c P.qstar ≤ budgetH φL φH m (P.c q / φL)) :
    q = qtilde P α φL φH ∧ P.c P.qstar + (φH - φL) / φL * P.c (qtilde P α φL φH) ≤ φH * m := by
  have hq0 := pos_of_isMaxOn hS hα0 hα1 hφL hφ hm hq hmax
  have hqQ : q < Qmax P φL m := by
    rcases hq.2.lt_or_eq with h | h
    · exact h
    exfalso
    have h3 := (case3_iff hS hα0 hα1 hφL hφ hm).mp (h ▸ hmax)
    refine not_case3_of_qstar_le hS hα0 hα1 hφL hφ hm ?_ h3
    rw [h, c_Qmax_div hφL hm.le] at hB
    have hbm : budgetH φL φH m m = φL * m := by unfold budgetH; ring
    rw [hbm] at hB
    rw [Qmax, ← P.cinv_c P.qstar_pos.le]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg P.qstar_pos.le))
      (Set.mem_Ici.mpr (mul_nonneg hφL.le hm.le)) hB
  have hfoc := (hmax.isLocalMax (Icc_mem_nhds hq0 hqQ)).hasDerivAt_eq_zero
    (hasDerivAt_Fobj (α := α) hS hq0 (budgetH_pos_of_mem hφL hφ hm hq))
  rw [Fderiv_eq hS hq0, qHof, tq_of_le hB, ratio_qstar hS, mul_one] at hfoc
  have hbr := (mul_eq_zero.mp hfoc).resolve_left (hS.deriv_c_pos hq0).ne'
  have hr : ratio P q = 1 + (1 - α) / α * ((φH - φL) / φL) := by
    have : ratio P q - 1 = (1 - α) / α * ((φH - φL) / φL) := by
      rw [div_mul_eq_mul_div, eq_div_iff hα0.ne']
      linarith
    linarith
  have heq := (eq_qtilde_iff hS hα0 hα1 hφL hφ hq0).mp hr
  refine ⟨heq, ?_⟩
  rw [budgetH_c_div hφL, heq] at hB
  linarith

/-- Nosal and Rocheteau (2011), p. 192, case 2, eq. (7.59): if at the optimal `q_L` the constraint
`d_L ≤ m` does not bind and `d_H ≤ m` binds (the `H`-budget is below `c(q*)`), then
`q_H = c⁻¹(φ_H m − ((φ_H − φ_L)/φ_L) c(q_L))` and
`u'(q_L)/c'(q_L) = 1 + ((1 − α)/α) (u'(q_H)/c'(q_H)) (φ_H − φ_L)/φ_L`. -/
theorem case2_759 (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    (hm : 0 < m) {q : ℝ} (hq : q ∈ Set.Icc 0 (Qmax P φL m)) (hqQ : q < Qmax P φL m)
    (hmax : IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q)
    (hB : budgetH φL φH m (P.c q / φL) < P.c P.qstar) :
    qHof P φL φH m (P.c q / φL) = P.cinv (φH * m - (φH - φL) / φL * P.c q) ∧
      ratio P q = 1 + (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c q)) *
        ((φH - φL) / φL) := by
  have hq0 := pos_of_isMaxOn hS hα0 hα1 hφL hφ hm hq hmax
  have hqH : qHof P φL φH m (P.c q / φL) = P.cinv (φH * m - (φH - φL) / φL * P.c q) := by
    rw [qHof, tq_of_lt hB, budgetH_c_div hφL]
  refine ⟨hqH, ?_⟩
  have hfoc := (hmax.isLocalMax (Icc_mem_nhds hq0 hqQ)).hasDerivAt_eq_zero
    (hasDerivAt_Fobj (α := α) hS hq0 (budgetH_pos_of_mem hφL hφ hm hq))
  rw [Fderiv_eq hS hq0, hqH] at hfoc
  have hbr := (mul_eq_zero.mp hfoc).resolve_left (hS.deriv_c_pos hq0).ne'
  have e : (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c q)) * ((φH - φL) / φL) =
      (1 - α) * ((φH - φL) / φL) * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c q)) / α := by
    ring
  have : ratio P q - 1 =
      (1 - α) * ((φH - φL) / φL) * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c q)) / α := by
    rw [eq_div_iff hα0.ne']
    linarith
  rw [e]
  linarith

/-- Nosal and Rocheteau (2011), p. 192, case 2: (7.59) has at most one root `q_L > 0` with
`φ_H m − ((φ_H − φ_L)/φ_L) c(q_L) > 0` (its left side is strictly decreasing and its right side
strictly increasing in `q_L`). -/
theorem root_759_unique (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) {q₁ q₂ : ℝ} (h₁ : 0 < q₁) (h₂ : 0 < q₂)
    (hB₁ : 0 < φH * m - (φH - φL) / φL * P.c q₁) (hB₂ : 0 < φH * m - (φH - φL) / φL * P.c q₂)
    (e₁ : ratio P q₁ = 1 + (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c q₁)) *
      ((φH - φL) / φL))
    (e₂ : ratio P q₂ = 1 + (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c q₂)) *
      ((φH - φL) / φL)) : q₁ = q₂ := by
  have hk : 0 < (1 - α) / α * ((φH - φL) / φL) := mul_pos (div_pos (by linarith) hα0)
    (div_pos (by linarith) hφL)
  have key : ∀ x y : ℝ, 0 < x → 0 < y → x < y →
      0 < φH * m - (φH - φL) / φL * P.c x → 0 < φH * m - (φH - φL) / φL * P.c y →
      ratio P x = 1 + (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c x)) *
        ((φH - φL) / φL) →
      ratio P y = 1 + (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c y)) *
        ((φH - φL) / φL) → False := by
    intro x y hx hy hxy hBx hBy ex ey
    have hc : P.c x < P.c y := P.c_strictMonoOn (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hy.le) hxy
    have hBlt : φH * m - (φH - φL) / φL * P.c y < φH * m - (φH - φL) / φL * P.c x := by
      have : (φH - φL) / φL * P.c x < (φH - φL) / φL * P.c y :=
        mul_lt_mul_of_pos_left hc (div_pos (by linarith) hφL)
      linarith
    have hci := P.cinv_strictMonoOn (Set.mem_Ici.mpr hBy.le) (Set.mem_Ici.mpr hBx.le) hBlt
    have hrH := ratio_strictAntiOn hS (P.cinv_pos hBy) (P.cinv_pos hBx) hci
    have hrL := ratio_strictAntiOn hS hx hy hxy
    have : (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c x)) * ((φH - φL) / φL) <
        (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c y)) * ((φH - φL) / φL) := by
      have := mul_lt_mul_of_pos_left hrH hk
      linarith
    linarith
  rcases lt_trichotomy q₁ q₂ with h | h | h
  · exact (key q₁ q₂ h₁ h₂ h hB₁ hB₂ e₁ e₂).elim
  · exact h
  · exact (key q₂ q₁ h₂ h₁ h hB₂ hB₁ e₂ e₁).elim

/-- Nosal and Rocheteau (2011), p. 192, case 2 (`q̂_L ∈ [0, q*]`): every positive root of (7.59)
lies below `q*`. -/
theorem root_759_lt_qstar (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) {q : ℝ} (hB : 0 < φH * m - (φH - φL) / φL * P.c q)
    (e : ratio P q = 1 + (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c q)) *
      ((φH - φL) / φL)) : q < P.qstar := by
  by_contra h
  have h1 := ratio_le_one hS (not_lt.mp h)
  have h2 := ratio_pos hS (P.cinv_pos hB)
  have : 0 < (1 - α) / α * ratio P (P.cinv (φH * m - (φH - φL) / φL * P.c q)) *
      ((φH - φL) / φL) :=
    mul_pos (mul_pos (div_pos (by linarith) hα0) h2) (div_pos (by linarith) hφL)
  linarith

/-- Nosal and Rocheteau (2011), p. 192, case 2: "the condition `d_L ≤ m` is equivalent to
`c(q_L) ≤ φ_L m`, which can be rearranged as `q_L ≤ q_H`" with
`q_H = c⁻¹(φ_H m − ((φ_H − φ_L)/φ_L) c(q_L))`. -/
theorem case2_dL_iff (hφL : 0 < φL) (hφ : φL < φH) {q : ℝ} (hq : 0 ≤ q)
    (hB : 0 ≤ φH * m - (φH - φL) / φL * P.c q) :
    P.c q ≤ φL * m ↔ q ≤ P.cinv (φH * m - (φH - φL) / φL * P.c q) := by
  have hφH : 0 < φH := hφL.trans hφ
  have h1 : q ≤ P.cinv (φH * m - (φH - φL) / φL * P.c q) ↔
      P.c q ≤ φH * m - (φH - φL) / φL * P.c q :=
    ⟨fun h => not_lt.mp (fun h' => (not_lt.mpr h) ((P.cinv_lt_iff hB hq).mpr h')),
      fun h => not_lt.mp (fun h' => (not_lt.mpr h) ((P.cinv_lt_iff hB hq).mp h'))⟩
  rw [h1]
  have h2 : P.c q + (φH - φL) / φL * P.c q = φH / φL * P.c q := by field_simp; ring
  constructor
  · intro h
    have : φH / φL * P.c q ≤ φH * m := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hφL]; nlinarith
    linarith
  · intro h
    have : φH / φL * P.c q ≤ φH * m := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hφL] at this
    nlinarith

/-- Nosal and Rocheteau (2011), p. 192, case 2: under (7.59),
`(u'(q_L)/c'(q_L)) / (u'(q_H)/c'(q_H)) = 1/(u'(q_H)/c'(q_H)) + ((1 − α)/α)(φ_H − φ_L)/φ_L`, which
rises with `q_H`. -/
theorem ratio_quotient_759 (hS : P.Smooth) {q qH : ℝ} (hqH : 0 < qH)
    (e : ratio P q = 1 + (1 - α) / α * ratio P qH * ((φH - φL) / φL)) :
    ratio P q / ratio P qH = 1 / ratio P qH + (1 - α) / α * ((φH - φL) / φL) := by
  have := (ratio_pos hS hqH).ne'
  rw [e]
  field_simp

/-- Nosal and Rocheteau (2011), p. 192, case 3 never occurs when `φ_L ≤ (1 − α) φ_H` (what the
book leaves out): then for every `m > 0` the constraint `d_L ≤ m` does not bind. -/
theorem never_case3 (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    (hm : 0 < m) (hle : φL ≤ (1 - α) * φH) :
    ¬ IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) (Qmax P φL m) := by
  rw [case3_iff hS hα0 hα1 hφL hφ hm]
  intro h
  have : ratio P (Qmax P φL m) * (φL - (1 - α) * φH) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (ratio_pos hS (Qmax_pos hφL hm)).le (by linarith)
  nlinarith

/-- Nosal and Rocheteau (2011), p. 192: when `φ_L > (1 − α) φ_H`,
`α φ_L/(φ_L − (1 − α) φ_H) − 1 > 0`. -/
theorem threshold_rate_pos (hα1 : α < 1) (hφ : φL < φH)
    (hD : (1 - α) * φH < φL) : 0 < α * φL / (φL - (1 - α) * φH) - 1 := by
  have hD0 : 0 < φL - (1 - α) * φH := by linarith
  rw [sub_pos, one_lt_div hD0]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 192: the threshold quantity `q̄` solves the book's equation
`(u'(q)/c'(q)) (φ_L − (1 − α) φ_H)/(α φ_L) = 1`, and `0 < q̄ < q*`. -/
theorem threshold_eq (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    (hD : (1 - α) * φH < φL) :
    ratio P (qbar3 P α φL φH) * (φL - (1 - α) * φH) / (α * φL) = 1 ∧
      qbar3 P α φL φH ∈ Set.Ioo 0 P.qstar := by
  have hi := threshold_rate_pos hα1 hφ hD
  refine ⟨?_, (qD_mem hS one_pos hi).1⟩
  rw [qbar3, ratio_qD hS one_pos hi, div_one]
  have hD0 : 0 < φL - (1 - α) * φH := by linarith
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 192, the threshold: when `φ_L > (1 − α) φ_H`, the constraint
`d_L ≤ m` binds (case 3) iff `φ_L m ≤ c(q̄)`, i.e. `m ≤ c(q̄)/φ_L`. -/
theorem case3_iff_threshold (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) (hm : 0 < m) (hD : (1 - α) * φH < φL) :
    IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) (Qmax P φL m) ↔
      φL * m ≤ P.c (qbar3 P α φL φH) := by
  rw [case3_iff hS hα0 hα1 hφL hφ hm]
  have hi := threshold_rate_pos hα1 hφ hD
  have hD0 : 0 < φL - (1 - α) * φH := by linarith
  have hr : ratio P (qbar3 P α φL φH) = α * φL / (φL - (1 - α) * φH) := by
    rw [qbar3, ratio_qD hS one_pos hi, div_one]
    ring
  have hqb : 0 < qbar3 P α φL φH := (qD_mem hS one_pos hi).1.1
  have hQ := Qmax_pos (P := P) hφL hm
  have h1 : α * φL ≤ ratio P (Qmax P φL m) * (φL - (1 - α) * φH) ↔
      ratio P (qbar3 P α φL φH) ≤ ratio P (Qmax P φL m) := by
    rw [hr, div_le_iff₀ hD0]
  rw [h1, StrictAntiOn.le_iff_ge (ratio_strictAntiOn hS) hqb hQ]
  have hy : 0 ≤ φL * m := mul_nonneg hφL.le hm.le
  exact ⟨fun h => not_lt.mp (fun h' => (not_lt.mpr h) ((P.lt_cinv_iff hy hqb.le).mpr h')),
    fun h => not_lt.mp (fun h' => (not_lt.mpr h) ((P.lt_cinv_iff hy hqb.le).mp h'))⟩

/-- Nosal and Rocheteau (2011), p. 192 ("This threshold exists if `φ_L > (1 − α) φ_H`", corrected
to an equivalence): there is `m̄ > 0` such that, for every `m > 0`, `d_L ≤ m` binds iff `m ≤ m̄`,
if and only if `φ_L > (1 − α) φ_H`; then `m̄ = c(q̄)/φ_L`. -/
theorem threshold_exists_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) :
    (∃ mbar, 0 < mbar ∧ ∀ m, 0 < m →
      (IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) (Qmax P φL m) ↔ m ≤ mbar)) ↔
      (1 - α) * φH < φL := by
  constructor
  · rintro ⟨mbar, hmbar, h⟩
    by_contra hD
    exact never_case3 hS hα0 hα1 hφL hφ hmbar (not_lt.mp hD) ((h mbar hmbar).mpr le_rfl)
  · intro hD
    have hqb := (threshold_eq hS hα0 hα1 hφL hφ hD).2.1
    refine ⟨P.c (qbar3 P α φL φH) / φL, div_pos (P.c_pos hqb) hφL, fun m hm => ?_⟩
    rw [case3_iff_threshold hS hα0 hα1 hφL hφ hm hD, le_div_iff₀ hφL, mul_comm]

/-! ## Comparative statics in `m` -/

/-- Nosal and Rocheteau (2011), p. 191: at `q_L ∈ [0, min(q*, c⁻¹(φ_L m))]`,
`q_L ≤ q_H(c(q_L)/φ_L)`. -/
theorem le_qHof (hφL : 0 < φL) (hφ : φL < φH) (hm : 0 ≤ m) {q : ℝ}
    (hq : q ∈ Set.Icc 0 (Qmax P φL m)) (hqs : q ≤ P.qstar) : q ≤ qHof P φL φH m (P.c q / φL) := by
  have hd := c_div_mem hφL hm hq
  obtain ⟨hq0, hcq⟩ := (mem_Icc_Qmax_iff hφL.le hm).mp hq
  have hB : P.c q ≤ budgetH φL φH m (P.c q / φL) := hcq.trans (budgetH_ge hφ.le hd.2)
  have := tioli_qMonotone (P := P) (Set.mem_Ici.mpr (P.c_nonneg hq0))
    (Set.mem_Ici.mpr ((P.c_nonneg hq0).trans hB)) hB
  change tq P (P.c q) ≤ tq P _ at this
  rwa [tq_c_of_le hq0 hqs] at this

/-- Nosal and Rocheteau (2011), p. 192: the optimal `q_L` is at most `q*`. -/
theorem le_qstar_of_isMaxOn (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    (hm : 0 ≤ m) {q : ℝ} (hq : q ∈ Set.Icc 0 (Qmax P φL m))
    (hmax : IsMaxOn (Fobj P α φL φH m) (Set.Icc 0 (Qmax P φL m)) q) : q ≤ P.qstar := by
  by_contra h
  obtain ⟨hqs', hlt⟩ := Fobj_lt_qstar hα0 hα1.le hφL hφ hm hq (not_le.mp h)
  exact absurd (hmax hqs') (not_le.mpr hlt)

/-- Nosal and Rocheteau (2011), p. 192 ("It can be checked that `q_L` ... [is] increasing in
`m`"): the optimal `q_L` is nondecreasing in the buyer's money holdings (constant, `= q̃_L`, in
case 1). -/
theorem qL_mono_m (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    {m₁ m₂ q₁ q₂ : ℝ} (hm₁ : 0 < m₁) (hm : m₁ < m₂) (h₁ : q₁ ∈ Set.Icc 0 (Qmax P φL m₁))
    (hmax₁ : IsMaxOn (Fobj P α φL φH m₁) (Set.Icc 0 (Qmax P φL m₁)) q₁)
    (h₂ : q₂ ∈ Set.Icc 0 (Qmax P φL m₂))
    (hmax₂ : IsMaxOn (Fobj P α φL φH m₂) (Set.Icc 0 (Qmax P φL m₂)) q₂) : q₁ ≤ q₂ := by
  by_contra hlt
  push Not at hlt
  have hm₂ : 0 < m₂ := hm₁.trans hm
  have hq₂0 := pos_of_isMaxOn hS hα0 hα1 hφL hφ hm₂ h₂ hmax₂
  have hQ : Qmax P φL m₁ ≤ Qmax P φL m₂ :=
    P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (mul_nonneg hφL.le hm₁.le))
      (Set.mem_Ici.mpr (mul_nonneg hφL.le hm₂.le)) (by nlinarith)
  have hq₂1 : q₂ ∈ Set.Icc 0 (Qmax P φL m₁) := ⟨hq₂0.le, hlt.le.trans h₁.2⟩
  have hfoc₂ := (hmax₂.isLocalMax (Icc_mem_nhds hq₂0 ((hlt.trans_le h₁.2).trans_le hQ))
    ).hasDerivAt_eq_zero (hasDerivAt_Fobj (α := α) hS hq₂0 (budgetH_pos_of_mem hφL hφ hm₂ h₂))
  have hd₁ := hasDerivAt_Fobj (α := α) hS hq₂0 (budgetH_pos_of_mem hφL hφ hm₁ hq₂1)
  have ht := concave_le_tangent (Fobj_strictConcaveOn hα0 hα1.le hφL hφ hm₁.le).concaveOn hq₂1
    h₁ hd₁
  have hge := hmax₁ hq₂1
  simp only [Set.mem_ofPred_eq] at hge
  have hF₁ : 0 < Fderiv P α φL φH m₁ q₂ := by
    rcases lt_trichotomy (Fderiv P α φL φH m₁ q₂) 0 with h | h | h
    · nlinarith
    · exact absurd (isMaxOn_unique hα0 hα1 hφL hφ hm₁.le h₁ hq₂1 hmax₁
        (isMaxOn_of_foc hS hα0 hα1 hφL hφ hm₁ hq₂0 hq₂1 h)) hlt.ne'
    · exact h
  have hd₁m := c_div_mem hφL hm₁.le hq₂1
  have hB : budgetH φL φH m₁ (P.c q₂ / φL) ≤ budgetH φL φH m₂ (P.c q₂ / φL) := by
    unfold budgetH; nlinarith
  have hB₁ : 0 ≤ budgetH φL φH m₁ (P.c q₂ / φL) :=
    (budgetH_pos_of_mem hφL hφ hm₁ hq₂1).le
  have hqH := tioli_qMonotone (P := P) (Set.mem_Ici.mpr hB₁) (Set.mem_Ici.mpr (hB₁.trans hB)) hB
  change qHof P φL φH m₁ (P.c q₂ / φL) ≤ qHof P φL φH m₂ (P.c q₂ / φL) at hqH
  have hqH0 : 0 < qHof P φL φH m₁ (P.c q₂ / φL) := by
    rw [qHof, tq_eq_min hB₁]
    exact lt_min P.qstar_pos (P.cinv_pos (budgetH_pos_of_mem hφL hφ hm₁ hq₂1))
  have hr := (ratio_strictAntiOn hS).antitoneOn hqH0 (hqH0.trans_le hqH) hqH
  rw [Fderiv_eq hS hq₂0] at hF₁ hfoc₂
  have hc := hS.deriv_c_pos hq₂0
  have hk : 0 ≤ (1 - α) * ((φH - φL) / φL) :=
    mul_nonneg (by linarith) (div_pos (by linarith) hφL).le
  have h3 := mul_le_mul_of_nonneg_left hr hk
  have h4 := (mul_pos_iff_of_pos_left hc).mp hF₁
  have h5 := (mul_eq_zero.mp hfoc₂).resolve_left hc.ne'
  nlinarith

/-- Nosal and Rocheteau (2011), p. 192 ("It can be checked that `q_L` and `q_H` are increasing in
`m`"): the optimal `q_H` is nondecreasing in the buyer's money holdings. -/
theorem qH_mono_m (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH)
    {m₁ m₂ q₁ q₂ : ℝ} (hm₁ : 0 < m₁) (hm : m₁ < m₂) (h₁ : q₁ ∈ Set.Icc 0 (Qmax P φL m₁))
    (hmax₁ : IsMaxOn (Fobj P α φL φH m₁) (Set.Icc 0 (Qmax P φL m₁)) q₁)
    (h₂ : q₂ ∈ Set.Icc 0 (Qmax P φL m₂))
    (hmax₂ : IsMaxOn (Fobj P α φL φH m₂) (Set.Icc 0 (Qmax P φL m₂)) q₂) :
    qHof P φL φH m₁ (P.c q₁ / φL) ≤ qHof P φL φH m₂ (P.c q₂ / φL) := by
  have hq12 := qL_mono_m hS hα0 hα1 hφL hφ hm₁ hm h₁ hmax₁ h₂ hmax₂
  have hm₂ : 0 < m₂ := hm₁.trans hm
  by_contra hlt
  push Not at hlt
  have hB₁ := budgetH_pos_of_mem hφL hφ hm₁ h₁
  have hB₂ := budgetH_pos_of_mem hφL hφ hm₂ h₂
  have hqH₂0 : 0 < qHof P φL φH m₂ (P.c q₂ / φL) := by
    rw [qHof, tq_eq_min hB₂.le]
    exact lt_min P.qstar_pos (P.cinv_pos hB₂)
  have hq₂s := le_qstar_of_isMaxOn hα0 hα1 hφL hφ hm₂.le h₂ hmax₂
  have hq₂H := le_qHof hφL hφ hm₂.le h₂ hq₂s
  have hq₁0 := pos_of_isMaxOn hS hα0 hα1 hφL hφ hm₁ h₁ hmax₁
  have hq₂0 := pos_of_isMaxOn hS hα0 hα1 hφL hφ hm₂ h₂ hmax₂
  rcases h₁.2.lt_or_eq with hQ₁ | hQ₁
  · have hfoc₁ := (hmax₁.isLocalMax (Icc_mem_nhds hq₁0 hQ₁)).hasDerivAt_eq_zero
      (hasDerivAt_Fobj (α := α) hS hq₁0 hB₁)
    have hF₂ : 0 ≤ Fderiv P α φL φH m₂ q₂ := by
      rcases h₂.2.lt_or_eq with hQ₂ | hQ₂
      · exact ((hmax₂.isLocalMax (Icc_mem_nhds hq₂0 hQ₂)).hasDerivAt_eq_zero
          (hasDerivAt_Fobj (α := α) hS hq₂0 hB₂)).ge
      · rw [hQ₂] at hmax₂ ⊢
        exact (isMaxOn_Qmax_iff hS hα0 hα1 hφL hφ hm₂).mp hmax₂
    rw [Fderiv_eq hS hq₁0] at hfoc₁
    rw [Fderiv_eq hS hq₂0] at hF₂
    have e₁ := (mul_eq_zero.mp hfoc₁).resolve_left (hS.deriv_c_pos hq₁0).ne'
    have e₂ := (mul_nonneg_iff_of_pos_left (hS.deriv_c_pos hq₂0)).mp hF₂
    have hr := ratio_strictAntiOn hS hqH₂0 (hqH₂0.trans hlt) hlt
    have hk : 0 < (1 - α) * ((φH - φL) / φL) := mul_pos (by linarith) (div_pos (by linarith) hφL)
    have h3 := mul_lt_mul_of_pos_left hr hk
    have h4 : ratio P q₁ < ratio P q₂ := by nlinarith
    exact absurd hq12 (not_le.mpr ((ratio_strictAntiOn hS).lt_iff_gt hq₁0 hq₂0 |>.mp h4))
  · have hqH₁ : qHof P φL φH m₁ (P.c q₁ / φL) ≤ q₁ := by
      have hbm : budgetH φL φH m₁ m₁ = φL * m₁ := by unfold budgetH; ring
      rw [hQ₁, c_Qmax_div hφL hm₁.le, qHof, hbm, tq_eq_min (mul_nonneg hφL.le hm₁.le)]
      exact min_le_right _ _
    linarith

/-- Nosal and Rocheteau (2011), p. 186, eq. (7.38), "`> 0`": under `DMPrefs.Smooth`, with
`m > 0` the `H`-seller's informational rent at an optimal menu is positive (the optimal `q_L`,
hence `d_L`, is positive). -/
theorem rent_pos_of_isOptimal (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL)
    (hφ : φL < φH) (hm : 0 < m) {x : Screening.Menu} (hx : Screening.IsOptimal P α φL φH m x) :
    0 < -P.c x.qH + φH * x.dH := by
  obtain ⟨⟨hqL, hmax⟩, hdL, _, _⟩ := (isOptimal_iff hα0 hα1 hφL hφ hm.le).mp hx
  have hq0 := pos_of_isMaxOn hS hα0 hα1 hφL hφ hm hqL hmax
  refine (Screening.rent_pos_iff hα0 hα1 hφL hφ hx).mpr ?_
  rw [hdL]
  exact div_pos (P.c_pos hq0) hφL

/-! ## Instances: `u = 2√q`, `c = q` -/

/-- Nosal and Rocheteau (2011), p. 192, (7.58) with `u = 2√q`, `c = q`:
`q̃_L = (1/(1 + ((1 − α)/α)(φ_H − φ_L)/φ_L))²`. -/
theorem sqrtLinear_qtilde (hα0 : 0 < α) (hα1 : α < 1) (hφL : 0 < φL) (hφ : φL < φH) :
    qtilde Examples.sqrtLinear α φL φH = (1 / (1 + (1 - α) / α * ((φH - φL) / φL))) ^ 2 :=
  sqrtLinear_qD one_pos (mul_pos (div_pos (by linarith) hα0) (div_pos (by linarith) hφL))

/-- Nosal and Rocheteau (2011), p. 192, with `u = 2√q`, `c = q`, `α = 3/4`, `φ_L = 1`, `φ_H = 2`:
`q̃_L = 9/16`. -/
theorem sqrtLinear_qtilde_num : qtilde Examples.sqrtLinear (3 / 4) 1 2 = 9 / 16 := by
  rw [sqrtLinear_qtilde (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Nosal and Rocheteau (2011), p. 192, with `u = 2√q`, `c = q`, `α = 3/4`, `φ_L = 1`, `φ_H = 2`
(so `φ_L > (1 − α) φ_H`): the threshold quantity is `q̄ = 4/9`. -/
theorem sqrtLinear_qbar3_num : qbar3 Examples.sqrtLinear (3 / 4) 1 2 = 4 / 9 := by
  rw [qbar3, sqrtLinear_qD one_pos (by norm_num)]
  norm_num

/-- Nosal and Rocheteau (2011), p. 192, case 1 with `u = 2√q`, `c = q`, `α = 3/4`, `φ_L = 1`,
`φ_H = 2`: for `m ≥ 25/32` the optimal `q_L` is `9/16` and `q_H = q* = 1`. -/
theorem sqrtLinear_case1 {m : ℝ} (hm : 25 / 32 ≤ m) :
    IsMaxOn (Fobj Examples.sqrtLinear (3 / 4) 1 2 m) (Set.Icc 0 (Qmax Examples.sqrtLinear 1 m))
      (9 / 16) ∧ qHof Examples.sqrtLinear 1 2 m (Examples.sqrtLinear.c (9 / 16) / 1) = 1 := by
  have h := case1 (m := m) Examples.sqrtLinear_smooth (α := 3 / 4) (φL := 1) (φH := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      rw [sqrtLinear_qtilde_num, Examples.sqrtLinear_qstar]
      change (1 : ℝ) + (2 - 1) / 1 * (9 / 16) ≤ 2 * m
      linarith)
  rw [sqrtLinear_qtilde_num, Examples.sqrtLinear_qstar] at h
  exact ⟨h.1.2, h.2.1⟩

/-- Nosal and Rocheteau (2011), p. 192, the threshold with `u = 2√q`, `c = q`, `α = 3/4`,
`φ_L = 1`, `φ_H = 2`: for `m > 0`, `d_L ≤ m` binds iff `m ≤ 4/9`. -/
theorem sqrtLinear_case3_iff {m : ℝ} (hm : 0 < m) :
    IsMaxOn (Fobj Examples.sqrtLinear (3 / 4) 1 2 m) (Set.Icc 0 (Qmax Examples.sqrtLinear 1 m))
      (Qmax Examples.sqrtLinear 1 m) ↔ m ≤ 4 / 9 := by
  rw [case3_iff_threshold Examples.sqrtLinear_smooth (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hm (by norm_num), sqrtLinear_qbar3_num]
  change 1 * m ≤ 4 / 9 ↔ m ≤ 4 / 9
  rw [one_mul]

/-- Nosal and Rocheteau (2011), p. 192, the threshold fails with `u = 2√q`, `c = q`, `α = 1/2`,
`φ_L = 1`, `φ_H = 2` (`φ_L = (1 − α) φ_H`): `d_L ≤ m` never binds. -/
theorem sqrtLinear_never_case3 {m : ℝ} (hm : 0 < m) :
    ¬ IsMaxOn (Fobj Examples.sqrtLinear (1 / 2) 1 2 m) (Set.Icc 0 (Qmax Examples.sqrtLinear 1 m))
      (Qmax Examples.sqrtLinear 1 m) :=
  never_case3 Examples.sqrtLinear_smooth (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hm (by norm_num)

end NosalRocheteau.InformationInflation.ScreeningReduction
