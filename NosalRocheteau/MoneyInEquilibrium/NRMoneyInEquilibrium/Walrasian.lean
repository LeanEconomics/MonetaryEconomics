/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.SteadyState
import Mathlib.Analysis.Convex.Deriv

/-!
# Walrasian price taking

Nosal and Rocheteau (2011), Chapter 4, Section 4.3, pp. 84–86, eqs. (4.44)–(4.48) (T4.18).

In the DM buyers and sellers meet in a competitive market at the real price `p` (in CM goods); a
fraction `σ` of buyers wants to consume and a fraction `σ` of sellers can produce. An active seller
solves (4.44), `max_q {−c(q) + p q}` (`supplyObj`); for `q > 0` its solutions are exactly
`p = c'(q)` (4.45) (`supply_isMaxOn_iff`). The buyer chooses in the CM, before his shock, the
quantity he will be able to buy, (4.46), `max_q {−r p q + σ [u(q) − p q]}` (`buyerObjW`); every
solution is positive (`buyer_pos_of_isMaxOn`, by the Inada condition) and for `q > 0` the
solutions are exactly `u'(q) = (1 + r/σ) p` (4.47) (`buyer_isMaxOn_iff`).

With `q^b = q^s = q` (the measures of active buyers and sellers are both `σ`) and the money
market condition `p q = φ M`, a Walrasian equilibrium (`IsWalrasEq`) exists and is unique
(`isWalrasEq_iff`): `q` is the take-it-or-leave-it steady-state quantity `q^ss` of (4.17),
since (4.45) and (4.47) give (4.48), `u'(q)/c'(q) = 1 + r/σ` (`ratio_of_isWalrasEq`); the
price is `p = c'(q^ss)` and the value of money is `φ_W = c'(q^ss) q^ss / M` (`phiW`).
Hence `q → q*` as `r → 0` (`SteadyState.tendsto_qss`).

Value of money (marginal-cost versus average-cost pricing). For convex `c`,
`φ^ss = c(q^ss)/M ≤ φ_W` (`phiss_le_phiW`); the inequality is strict when `c` is strictly convex
(`phiss_lt_phiW`, the book's hypothesis), and in general `φ_W = φ^ss` holds iff `c` is linear on
`[0, q^ss]` (`phiW_eq_phiss_iff`), e.g. for `c(q) = κ q` (`phiW_eq_phiss_of_linear`). Instances:
`u = 2√q`, `c = q` gives `φ_W = φ^ss = (σ/(σ + r))²/M` (`sqrtLinear_phiW`,
`sqrtLinear_isWalrasEq`); the power family with `b > 0` gives `φ^ss < φ_W`
(`powerPrefs_phiss_lt_phiW`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.Walrasian

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand NosalRocheteau.MoneyInEquilibrium.SteadyState

/-- Nosal and Rocheteau (2011), Ch 4, (4.44), p. 85: the active seller's objective
`−c(q) + p q` at the real price `p`. -/
def supplyObj (P : DMPrefs) (p q : ℝ) : ℝ := -P.c q + p * q

/-- Nosal and Rocheteau (2011), Ch 4, (4.46), p. 85: the buyer's CM objective
`−r p q + σ [u(q) − p q]` (real balances `p q` held at cost `r`, spent with probability `σ`). -/
def buyerObjW (P : DMPrefs) (σ r p q : ℝ) : ℝ := -r * p * q + σ * (P.u q - p * q)

/-- Nosal and Rocheteau (2011), Ch 4, (4.44)–(4.48), pp. 85–86: a Walrasian equilibrium with
money stock `M`: the seller's supply `q^s` solves (4.44), the buyer's demand `q^b` solves (4.46),
the DM goods market clears, `q^b = q^s` (equal measures `σ` of active buyers and sellers), and
the money market clears, `p q^b = φ M`. -/
def IsWalrasEq (P : DMPrefs) (σ r M p qb qs φ : ℝ) : Prop :=
  0 ≤ qs ∧ 0 ≤ qb ∧ IsMaxOn (supplyObj P p) (Set.Ici 0) qs ∧
    IsMaxOn (buyerObjW P σ r p) (Set.Ici 0) qb ∧ qb = qs ∧ p * qb = φ * M

/-- Nosal and Rocheteau (2011), Ch 4, p. 86: the Walrasian value of money
`φ_W = c'(q^ss) q^ss / M`. -/
noncomputable def phiW (P : DMPrefs) (σ r M : ℝ) : ℝ := deriv P.c (qss P σ r) * qss P σ r / M

variable {P : DMPrefs} {σ r : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, (4.45) and (4.47), pp. 85–86 (sufficiency of the
first-order conditions): a concave function on `[0, ∞)` with zero derivative at a point of
`[0, ∞)` is maximised there. -/
theorem isMaxOn_of_hasDerivAt_zero {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Ici 0) g) {q : ℝ}
    (hq : 0 ≤ q) (hd : HasDerivAt g 0 q) : IsMaxOn g (Set.Ici 0) q := by
  intro y (hy : 0 ≤ y)
  change g y ≤ g q
  rcases lt_trichotomy y q with h | h | h
  · have hs := hg.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hq) h hd
    rw [slope_def_field] at hs
    have := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    linarith
  · rw [h]
  · have hs := hg.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr hy) h hd
    rw [slope_def_field] at hs
    have := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.44), p. 85: the seller's objective is concave
(`c` convex). -/
theorem supplyObj_concaveOn (p : ℝ) : ConcaveOn ℝ (Set.Ici 0) (supplyObj P p) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have h := P.c_convexOn.2 hx hy ha hb hab
  simp only [smul_eq_mul, supplyObj] at h ⊢
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.46), p. 85: for `σ ≥ 0` the buyer's objective is
concave. -/
theorem buyerObjW_concaveOn (hσ : 0 ≤ σ) (p : ℝ) : ConcaveOn ℝ (Set.Ici 0) (buyerObjW P σ r p) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have h := P.u_strictConcaveOn.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul, buyerObjW] at h ⊢
  have h2 := mul_le_mul_of_nonneg_left h hσ
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.44)–(4.45), p. 85: for `q > 0`, `q` solves the seller's
problem (4.44) iff `p = c'(q)`. -/
theorem supply_isMaxOn_iff (hS : P.Smooth) {p q : ℝ} (hq : 0 < q) :
    IsMaxOn (supplyObj P p) (Set.Ici 0) q ↔ p = deriv P.c q := by
  have hd : HasDerivAt (supplyObj P p) (-deriv P.c q + p * 1) q :=
    (hS.c_differentiableAt q hq).hasDerivAt.neg.add ((hasDerivAt_id q).const_mul p)
  constructor
  · intro hmax
    have := (hmax.isLocalMax (Ici_mem_nhds hq)).hasDerivAt_eq_zero hd
    linarith
  · intro hp
    have h0 : -deriv P.c q + p * 1 = 0 := by rw [hp]; ring
    rw [h0] at hd
    exact isMaxOn_of_hasDerivAt_zero (supplyObj_concaveOn p) hq.le hd

/-- Nosal and Rocheteau (2011), Ch 4, (4.46)–(4.47), pp. 85–86: for `σ > 0` and `q > 0`, `q`
solves the buyer's problem (4.46) iff `u'(q) = (1 + r/σ) p`. -/
theorem buyer_isMaxOn_iff (hS : P.Smooth) (hσ : 0 < σ) {p q : ℝ} (hq : 0 < q) :
    IsMaxOn (buyerObjW P σ r p) (Set.Ici 0) q ↔ deriv P.u q = (1 + r / σ) * p := by
  have hd : HasDerivAt (buyerObjW P σ r p) (-r * p * 1 + σ * (deriv P.u q - p * 1)) q :=
    ((hasDerivAt_id q).const_mul (-r * p)).add
      (((hS.u_differentiableAt q hq).hasDerivAt.sub ((hasDerivAt_id q).const_mul p)).const_mul σ)
  have key : -r * p * 1 + σ * (deriv P.u q - p * 1) = σ * (deriv P.u q - (1 + r / σ) * p) := by
    field_simp
    ring
  rw [key] at hd
  constructor
  · intro hmax
    have := (hmax.isLocalMax (Ici_mem_nhds hq)).hasDerivAt_eq_zero hd
    have h2 : deriv P.u q - (1 + r / σ) * p = 0 :=
      (mul_eq_zero.mp this).resolve_left hσ.ne'
    linarith
  · intro hfoc
    rw [hfoc, sub_self, mul_zero] at hd
    exact isMaxOn_of_hasDerivAt_zero (buyerObjW_concaveOn hσ.le p) hq.le hd

/-- Nosal and Rocheteau (2011), Ch 4, (4.46), p. 85: for `σ > 0`, `q = 0` never solves the buyer's
problem (Inada: `σ u(q) > (r + σ) p q` for small `q > 0`), so every solution is positive. -/
theorem buyer_pos_of_isMaxOn (hσ : 0 < σ) {p q : ℝ} (hq : 0 ≤ q)
    (hmax : IsMaxOn (buyerObjW P σ r p) (Set.Ici 0) q) : 0 < q := by
  rcases hq.lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨x, hx, hx0⟩ :=
      ((P.u_inada.eventually_gt_atTop ((r + σ) * p / σ)).and self_mem_nhdsWithin).exists
    have hx0' : (0 : ℝ) < x := hx0
    have h1 : (r + σ) * p / σ * x < P.u x := by rwa [lt_div_iff₀ hx0'] at hx
    have h2 : (r + σ) * p * x < σ * P.u x := by
      have := mul_lt_mul_of_pos_left h1 hσ
      have he : σ * ((r + σ) * p / σ * x) = (r + σ) * p * x := by field_simp
      linarith
    have hle : buyerObjW P σ r p x ≤ buyerObjW P σ r p q := hmax (Set.mem_Ici.mpr hx0'.le)
    rw [← h] at hle
    simp only [buyerObjW, mul_zero, P.u_zero, sub_zero, add_zero] at hle
    nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.48), p. 86: in a Walrasian equilibrium the quantity is
positive and satisfies `u'(q)/c'(q) = 1 + r/σ`, the take-it-or-leave-it condition (4.17). -/
theorem ratio_of_isWalrasEq (hS : P.Smooth) (hσ : 0 < σ) {M p qb qs φ : ℝ}
    (h : IsWalrasEq P σ r M p qb qs φ) : 0 < qb ∧ ratio P qb = 1 + r / σ := by
  obtain ⟨_, hqb, hsup, hbuy, hbs, _⟩ := h
  have hpos := buyer_pos_of_isMaxOn hσ hqb hbuy
  have hp := (supply_isMaxOn_iff hS (hbs ▸ hpos)).mp hsup
  have hu := (buyer_isMaxOn_iff hS hσ hpos).mp hbuy
  rw [← hbs] at hp
  refine ⟨hpos, ?_⟩
  rw [ratio, hu, hp, mul_div_assoc, div_self (hS.deriv_c_pos hpos).ne', mul_one]

/-- Nosal and Rocheteau (2011), Ch 4, (4.44)–(4.48), pp. 85–86 (T4.18): for `σ, r, M > 0` the
Walrasian equilibrium exists and is unique: `q^b = q^s = q^ss` (the take-it-or-leave-it
steady-state quantity of (4.17)), `p = c'(q^ss)` and `φ = c'(q^ss) q^ss / M`. -/
theorem isWalrasEq_iff (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {M p qb qs φ : ℝ}
    (hM : 0 < M) :
    IsWalrasEq P σ r M p qb qs φ ↔
      qb = qss P σ r ∧ qs = qss P σ r ∧ p = deriv P.c (qss P σ r) ∧ φ = phiW P σ r M := by
  constructor
  · intro h
    obtain ⟨hpos, hrat⟩ := ratio_of_isWalrasEq hS hσ h
    obtain ⟨_, _, hsup, _, hbs, hcl⟩ := h
    have hq : qb = qss P σ r := (eq_qD_iff hS hσ hr hpos).mp hrat
    have hp := (supply_isMaxOn_iff hS (hbs ▸ hpos)).mp hsup
    rw [← hbs, hq] at hp
    refine ⟨hq, hbs ▸ hq, hp, ?_⟩
    rw [phiW, ← hp, ← hq, hcl, mul_div_cancel_right₀ _ hM.ne']
  · rintro ⟨hb, hs, hp, hφ⟩
    have hq := (qss_mem (P := P) hS hσ hr).1
    have hrat := ratio_qss (P := P) hS hσ hr
    rw [ratio, div_eq_iff (hS.deriv_c_pos hq).ne'] at hrat
    refine ⟨hs ▸ hq.le, hb ▸ hq.le, ?_, ?_, hb.trans hs.symm, ?_⟩
    · rw [hs]
      exact (supply_isMaxOn_iff hS hq).mpr hp
    · rw [hb]
      exact (buyer_isMaxOn_iff hS hσ hq).mpr (by rw [hrat, hp])
    · rw [hφ, phiW, hb, hp, div_mul_cancel₀ _ hM.ne']

/-- Nosal and Rocheteau (2011), Ch 4, p. 86 (T4.18, existence): a Walrasian equilibrium exists. -/
theorem exists_isWalrasEq (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {M : ℝ} (hM : 0 < M) :
    ∃ p q φ, IsWalrasEq P σ r M p q q φ :=
  ⟨_, _, _, (isWalrasEq_iff hS hσ hr hM).mpr ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 86: `φ_W M = c'(q^ss) q^ss`, i.e. `p q = φ M`. -/
theorem phiW_mul {M : ℝ} (hM : 0 < M) :
    phiW P σ r M * M = deriv P.c (qss P σ r) * qss P σ r := by
  rw [phiW, div_mul_cancel₀ _ hM.ne']

/-- Nosal and Rocheteau (2011), Ch 4, p. 86: for convex `c`, the value of money under
take-it-or-leave-it offers (average-cost pricing) is at most the Walrasian one (marginal-cost
pricing): `φ^ss = c(q^ss)/M ≤ c'(q^ss) q^ss / M = φ_W`. -/
theorem phiss_le_phiW (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {M : ℝ} (hM : 0 < M) :
    phiss P σ r M ≤ phiW P σ r M := by
  have hq := (qss_mem (P := P) hS hσ hr).1
  have hs := P.c_convexOn.slope_le_of_hasDerivAt (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hq.le) hq (hS.c_differentiableAt _ hq).hasDerivAt
  rw [slope_def_field, P.c_zero, sub_zero, sub_zero, div_le_iff₀ hq] at hs
  exact div_le_div_of_nonneg_right hs hM.le

/-- Nosal and Rocheteau (2011), Ch 4, p. 86 (T4.18): if `c` is strictly convex, the value of
money is strictly larger under Walrasian pricing than under take-it-or-leave-it offers:
`φ^ss < φ_W`. -/
theorem phiss_lt_phiW (hS : P.Smooth) (hB : P.BookCost) (hσ : 0 < σ) (hr : 0 < r) {M : ℝ}
    (hM : 0 < M) : phiss P σ r M < phiW P σ r M := by
  have hq := (qss_mem (P := P) hS hσ hr).1
  have hs := hB.c_strictConvexOn.slope_lt_deriv (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hq.le) hq (hS.c_differentiableAt _ hq)
  rw [slope_def_field, P.c_zero, sub_zero, sub_zero, div_lt_iff₀ hq] at hs
  exact div_lt_div_of_pos_right hs hM

/-- Nosal and Rocheteau (2011), Ch 4, p. 86 (which hypotheses): `φ_W = φ^ss` iff `c` is linear on
`[0, q^ss]`, i.e. `c(x) = c'(q^ss) x` there. So strict convexity on `[0, q^ss]` is what the
strict inequality needs, and linear costs give equality. -/
theorem phiW_eq_phiss_iff (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {M : ℝ} (hM : 0 < M) :
    phiW P σ r M = phiss P σ r M ↔
      ∀ x ∈ Set.Icc 0 (qss P σ r), P.c x = deriv P.c (qss P σ r) * x := by
  have hq := (qss_mem (P := P) hS hσ hr).1
  set q := qss P σ r with hqdef
  constructor
  · intro h
    have hcq : P.c q = deriv P.c q * q := by
      rw [phiW, phiss, ← hqdef] at h
      exact ((div_left_inj' hM.ne').mp h).symm
    intro x hx
    rcases hx.1.lt_or_eq with hx0 | hx0
    · rcases hx.2.lt_or_eq with hxq | hxq
      · have hup := P.c_div_le_div hx0 hx.2
        rw [div_le_div_iff₀ hx0 hq, hcq] at hup
        have hlo := P.c_convexOn.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hx.1)
          (Set.mem_Ici.mpr hq.le) hxq (hS.c_differentiableAt _ hq).hasDerivAt
        rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxq), hcq] at hlo
        have hup' : P.c x * q ≤ deriv P.c q * x * q := by linarith
        have hup'' : P.c x ≤ deriv P.c q * x := le_of_mul_le_mul_right hup' hq
        linarith
      · rw [hxq, hcq]
    · rw [← hx0, P.c_zero, mul_zero]
  · intro h
    rw [phiW, phiss, ← hqdef, ← h q ⟨hq.le, le_rfl⟩]

/-- Nosal and Rocheteau (2011), Ch 4, p. 86: with linear costs `c(q) = κ q`, the Walrasian and
take-it-or-leave-it values of money coincide, `φ_W = φ^ss`. -/
theorem phiW_eq_phiss_of_linear (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {M κ : ℝ}
    (hc : ∀ q, 0 ≤ q → P.c q = κ * q) : phiW P σ r M = phiss P σ r M := by
  have hq := (qss_mem (P := P) hS hσ hr).1
  have hd : HasDerivAt P.c κ (qss P σ r) := by
    have h1 : HasDerivAt (fun q => κ * q) (κ * 1) (qss P σ r) := (hasDerivAt_id _).const_mul κ
    rw [mul_one] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hq] with x (hx : 0 < x)
    exact hc x hx.le
  rw [phiW, phiss, hd.deriv, hc _ hq.le]

/-- Nosal and Rocheteau (2011), Ch 4, p. 86, example `u = 2√q`, `c = q` (non-vacuity, linear
cost): `φ_W = φ^ss = (σ/(σ + r))²/M`. -/
theorem sqrtLinear_phiW (hσ : 0 < σ) (hr : 0 < r) {M : ℝ} :
    phiW Examples.sqrtLinear σ r M = phiss Examples.sqrtLinear σ r M ∧
      phiW Examples.sqrtLinear σ r M = (σ / (σ + r)) ^ 2 / M := by
  have h := phiW_eq_phiss_of_linear (M := M) (κ := 1) Examples.sqrtLinear_smooth hσ hr
    (fun q _ => (one_mul q).symm)
  exact ⟨h, by rw [h, (sqrtLinear_qss hσ hr).2]⟩

/-- Nosal and Rocheteau (2011), Ch 4, pp. 85–86, example `u = 2√q`, `c = q` (non-vacuity): the
Walrasian equilibrium is `p = 1`, `q = (σ/(σ + r))²`, `φ = (σ/(σ + r))²/M`. -/
theorem sqrtLinear_isWalrasEq (hσ : 0 < σ) (hr : 0 < r) {M : ℝ} (hM : 0 < M) :
    IsWalrasEq Examples.sqrtLinear σ r M 1 ((σ / (σ + r)) ^ 2) ((σ / (σ + r)) ^ 2)
      ((σ / (σ + r)) ^ 2 / M) := by
  have hq := (sqrtLinear_qss hσ hr (M := M)).1
  have hd : deriv Examples.sqrtLinear.c (qss Examples.sqrtLinear σ r) = 1 :=
    (hasDerivAt_id (qss Examples.sqrtLinear σ r)).deriv
  refine (isWalrasEq_iff Examples.sqrtLinear_smooth hσ hr hM).mpr ⟨hq.symm, hq.symm, hd.symm, ?_⟩
  rw [(sqrtLinear_phiW hσ hr).2]

/-- Nosal and Rocheteau (2011), Ch 4, p. 86, power family `u = q^(1−a)/(1−a)`,
`c = q^(1+b)/(1+b)` with `b > 0` (non-vacuity, strictly convex cost): `φ^ss < φ_W`. -/
theorem powerPrefs_phiss_lt_phiW {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hσ : 0 < σ) (hr : 0 < r) {M : ℝ} (hM : 0 < M) :
    phiss (Examples.powerPrefs a b ha0 ha1 hb.le) σ r M <
      phiW (Examples.powerPrefs a b ha0 ha1 hb.le) σ r M :=
  phiss_lt_phiW (Examples.powerPrefs_smooth a b ha0 ha1 hb.le)
    (Examples.powerPrefs_bookCost a b ha0 ha1 hb) hσ hr hM

end NosalRocheteau.MoneyInEquilibrium.Walrasian
