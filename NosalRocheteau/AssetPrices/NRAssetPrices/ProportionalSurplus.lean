/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.Proportional
import NRMoneyInEquilibrium.PhaseLine
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The proportional surplus of liquid wealth and the concavity of the buyer's problem (11.40)

Nosal and Rocheteau (2011), Chapter 11, Section 11.5.1, pp. 306–308, eqs. (11.37)–(11.40), and
the appendix "Concavity of the Problem (11.40)", pp. 315–316.

**The surplus of liquid wealth.** With proportional bargaining (buyer share `θ ∈ (0, 1]`) a buyer
who can transfer liquid wealth `Ω` buys `q(Ω)` with `ω(q(Ω)) = min(ω(q*), Ω)`, where
`ω(q) = θ c(q) + (1 − θ) u(q)` ((11.37)–(11.38), `zP_qP_eq_min`, `eq_qP_iff`); the match surplus is
`S(Ω) = u(q(Ω)) − c(q(Ω))` (`S`, p. 311). `S` is concave on `[0, ∞)`, strictly concave and strictly
increasing on `[0, ω(q*)]`, constant beyond (`S_concaveOn`, `S_strictConcaveOn`,
`S_strictMonoOn`, `S_of_le`), so not strictly concave on `[0, ∞)` (`S_not_strictConcaveOn`).
Its derivative is `S'(Ω) = (u' − c')/(θ c' + (1 − θ) u')` at `q(Ω)` for every `Ω > 0`, including
the kink `ω(q*)` where it is `0` (`hasDerivAt_S`); with second derivatives (`C2Prefs`),
`S''(Ω) = Δ(q(Ω))` with `Δ = (u''c' − u'c'')/(θ c' + (1 − θ) u')³` (`hasDerivAt_liq_qP`).
The curvature hypothesis the book uses, `Δ < 0` (i.e. `u''c' − u'c'' < 0`), is not an extra
assumption: it follows from `u'' < 0`, `c'' ≥ 0`, `u', c' > 0` (`curv_neg`), and `u = 2√q`,
`c = q` is an instance (`sqrtLinear_curv`). The strict concavity itself is derivative-free.

**The buyer's problem (11.40).** `Ψ(a, z) = −iz − a r(p − p*) + σνθ S(z + (p + κ)a) +
σ(1 − ν)θ S(z)` (`Psi`) is jointly concave on `[0, ∞)²` (`Psi_concaveOn`) and strictly jointly
concave on `{z + (p + κ)a ≤ ω(q*)}` when `ν ∈ (0, 1)` (`Psi_strictConcaveOn`). Its partial
derivatives are the book's (`hasDerivAt_Psi_z`, `hasDerivAt_Psi_a`), its second partials
`Ψ_zz = σθ(νΔ + (1 − ν)Δᵘ)`, `Ψ_za = σνθ(p + κ)Δ`, `Ψ_aa = σνθ(p + κ)²Δ` (`hasDerivAt_PsiZ_z`,
`hasDerivAt_PsiZ_a`, `hasDerivAt_PsiA_a`), and `det H = (σθ)² ν (1 − ν)(p + κ)² Δ Δᵘ`
(`det_hessian`), positive iff `ν ∈ (0, 1)` (`det_hessian_pos_iff`). `Ψ_za < 0` and `Ψ_aa < 0`
need `ν > 0` (`hessian_za_neg_iff`, `hessian_aa_neg_iff`).

**Corrections (p. 316).** "If `p > p*`, then the buyer's problem has a unique solution" is false
at `ν = 1`: then `det H = 0` and, at `p = (1 + i)κ/(r − i) > p*`, `Ψ` depends on the portfolio
only through `z + (p + κ)a` (`Psi_nu_one_eq`), so every portfolio with `z + (p + κ)a = ω(q₁)` is
optimal (`isMaxOn_Psi_nu_one_iff`); with `u = 2√q`, `c = q`, `θ = 1/2`, `σ = 1`, `i = 1/2`,
`r = κ = 1`, `p = 3` both `(a, z) = (0, 7/18)` and `(7/72, 0)` are optimal
(`buyer_not_unique_nu_one`). The corrected statement: for `ν ∈ [0, 1)`, `i > 0` and `p > p*`
the solution is unique (`buyer_unique`; every solution has `z + (p + κ)a ≤ ω(q*)`,
`le_sat_of_isMaxOn_Psi`). **p. 315:** at `p = p*` (with `ν ∈ (0, 1)`, `i > 0`) the solutions are
exactly `z = ω(q^u)` with `q^u` given by the money-demand condition at rate `σ(1 − ν)` and
`a ≥ (ω(q*) − z)/(p* + κ)` — the printed "`z ∈ [θc(q*) + (1 − θ)u(q*) − z, +∞)`" is a misprint
for this set of `a` (`isMaxOn_Psi_pstar_iff`).
-/

namespace NosalRocheteau.AssetPrices.ProportionalSurplus

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Proportional
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PhaseLine NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.Proportional.Inverse

variable (P : DMPrefs)

/-- Nosal and Rocheteau (2011), Ch 11, p. 311 (and (11.37)–(11.38), p. 306): the match surplus
as a function of the buyer's liquid wealth, `S(Ω) = u(q(Ω)) − c(q(Ω))`, with
`ω(q(Ω)) = min(ω(q*), Ω)`. -/
noncomputable def S (θ Ω : ℝ) : ℝ := P.surplus (qP P θ Ω)

/-- Nosal and Rocheteau (2011), Ch 11, (11.41)–(11.42), p. 307: the marginal value of liquid
wealth in a match, `(u'(q) − c'(q))/(θ c'(q) + (1 − θ) u'(q))`. -/
noncomputable def liq (θ q : ℝ) : ℝ :=
  (deriv P.u q - deriv P.c q) / (θ * deriv P.c q + (1 - θ) * deriv P.u q)

/-- Nosal and Rocheteau (2011), Ch 11, appendix, p. 316: `ω'(q) = θ c'(q) + (1 − θ) u'(q)`. -/
noncomputable def zP' (θ q : ℝ) : ℝ := θ * deriv P.c q + (1 - θ) * deriv P.u q

/-- Nosal and Rocheteau (2011), Ch 11, appendix, p. 316: the curvature
`Δ(q) = (u''(q)c'(q) − u'(q)c''(q))/(θ c'(q) + (1 − θ) u'(q))³`. -/
noncomputable def curv (hC : C2Prefs P) (θ q : ℝ) : ℝ :=
  (hC.u2 q * deriv P.c q - deriv P.u q * hC.c2 q) / zP' P θ q ^ 3

/-- Nosal and Rocheteau (2011), Ch 11, p. 307 and appendix p. 315: the buyer's objective (11.40),
`Ψ(a, z) = −iz − a r(p − p*) + σνθ S(z + (p + κ)a) + σ(1 − ν)θ S(z)`, `p* = κ/r`. -/
noncomputable def Psi (θ σ i r κ p ν a z : ℝ) : ℝ :=
  -i * z - a * (r * (p - κ / r)) + σ * ν * θ * S P θ (z + (p + κ) * a) +
    σ * (1 - ν) * θ * S P θ z

variable {P} {θ : ℝ}

/-! ### The surplus of liquid wealth -/

/-- Nosal and Rocheteau (2011), Ch 11, p. 307 (the buyer's share): `θ S(Ω)` is the buyer's
proportional surplus `propSb` of Ch 4. -/
theorem theta_mul_S (θ Ω : ℝ) : θ * S P θ Ω = propSb P θ Ω := rfl

/-- Nosal and Rocheteau (2011), Ch 11, (11.37)–(11.38), p. 306: `ω(q(Ω)) = min(ω(q*), Ω)` for
liquid wealth `Ω ≥ 0`. -/
theorem zP_qP_eq_min (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    zP P θ (qP P θ Ω) = min (zP P θ P.qstar) Ω := by
  rw [zP_qP h0 h1 hΩ, min_comm]

/-- Nosal and Rocheteau (2011), Ch 11, (11.37)–(11.38), p. 306: for `Ω ≥ 0`, a quantity
`q ∈ [0, q*]` solves `ω(q) = min(ω(q*), Ω)` iff `q = q(Ω)`. -/
theorem eq_qP_iff (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Ω q : ℝ} (hΩ : 0 ≤ Ω)
    (hq : q ∈ Set.Icc 0 P.qstar) : q = qP P θ Ω ↔ zP P θ q = min (zP P θ P.qstar) Ω := by
  constructor
  · rintro rfl
    exact zP_qP_eq_min h0 h1 hΩ
  · intro h
    rw [← zP_qP_eq_min h0 h1 hΩ] at h
    exact (zP_strictMonoOn_Icc h0 h1).injOn hq (qP_mem θ Ω) h

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: `S(Ω) = u(q*) − c(q*)` for `Ω ≥ ω(q*)`. -/
theorem S_of_le (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Ω : ℝ} (hΩ : zP P θ P.qstar ≤ Ω) :
    S P θ Ω = P.surplus P.qstar := by
  rw [S, qP_of_le h0 h1 hΩ]

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: `S(Ω) ≤ u(q*) − c(q*)`. -/
theorem S_le (θ Ω : ℝ) : S P θ Ω ≤ P.surplus P.qstar :=
  P.qstar_isMaxOn (Set.mem_Ici.mpr (qP_mem θ Ω).1)

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: `S(0) = 0`. -/
theorem S_zero (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : S P θ 0 = 0 := by
  have h := qP_zP (P := P) h0 h1 (q := 0) ⟨le_rfl, P.qstar_pos.le⟩
  rw [zP_zero] at h
  rw [S, h, P.surplus_zero]

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: `S` has the `SurplusShape` of the Ch 4/10 core,
with satiation at `ω(q*)`. -/
theorem S_surplusShape (h0 : 0 < θ) (h1 : θ ≤ 1) : SurplusShape (S P θ) (zP P θ P.qstar) where
  sat_pos := zP_qstar_pos h0.le h1
  strictConcaveOn := by
    refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have h := (propSb_strictConcaveOn (P := P) h0 h1).2 hx hy hxy ha hb hab
    simp only [smul_eq_mul, ← theta_mul_S] at h ⊢
    have h' : θ * (a * S P θ x + b * S P θ y) < θ * S P θ (a * x + b * y) := by linarith
    exact lt_of_mul_lt_mul_left h' h0.le
  monotoneOn := fun x hx y hy hxy =>
    P.surplus_strictMonoOn.monotoneOn (qP_mem θ x) (qP_mem θ y) (qP_monotone h0.le h1 hxy)
  continuousOn := (P.surplus_continuousOn.comp_continuous (qP_continuous h0.le h1)
    fun z => Set.mem_Ici.mpr (qP_mem θ z).1).continuousOn
  const z hz := by rw [S_of_le h0.le h1 hz, S_of_le h0.le h1 le_rfl]

/-- Nosal and Rocheteau (2011), Ch 11, p. 311 (T11.10): "the surplus `S(Ω)` … is concave". -/
theorem S_concaveOn (h0 : 0 < θ) (h1 : θ ≤ 1) : ConcaveOn ℝ (Set.Ici 0) (S P θ) :=
  (S_surplusShape h0 h1).concaveOn_Ici

/-- Nosal and Rocheteau (2011), Ch 11, p. 311 (T11.10): "and strictly concave if
`Ω < θ c(q*) + (1 − θ) u(q*)`" (on the closed interval `[0, ω(q*)]`). -/
theorem S_strictConcaveOn (h0 : 0 < θ) (h1 : θ ≤ 1) :
    StrictConcaveOn ℝ (Set.Icc 0 (zP P θ P.qstar)) (S P θ) :=
  (S_surplusShape h0 h1).strictConcaveOn

/-- Nosal and Rocheteau (2011), Ch 11, p. 311: `S` is strictly increasing on `[0, ω(q*)]`. -/
theorem S_strictMonoOn (h0 : 0 < θ) (h1 : θ ≤ 1) :
    StrictMonoOn (S P θ) (Set.Icc 0 (zP P θ P.qstar)) :=
  (S_surplusShape h0 h1).strictMonoOn

/-- Nosal and Rocheteau (2011), Ch 11, p. 311 and appendix p. 315: `S` is concave but not
strictly concave on `[0, ∞)` (it is constant beyond `ω(q*)`). -/
theorem S_not_strictConcaveOn (h0 : 0 < θ) (h1 : θ ≤ 1) :
    ¬ StrictConcaveOn ℝ (Set.Ici 0) (S P θ) := by
  intro h
  set w := zP P θ P.qstar
  have hw := zP_qstar_pos (P := P) h0.le h1
  have hx : w ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hw.le
  have hy : w + 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
  have := h.2 hx hy (by linarith) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at this
  rw [S_of_le h0.le h1 le_rfl, S_of_le h0.le h1 (by linarith),
    S_of_le h0.le h1 (by linarith)] at this
  linarith

/-! ### The marginal value of liquid wealth -/

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `ω'(q) = θ c'(q) + (1 − θ) u'(q) > 0` for `q > 0`
and `θ ∈ (0, 1]`. -/
theorem zP'_pos (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    0 < zP' P θ q := by
  have hc := hS.deriv_c_pos hq
  have hu := hS.deriv_u_pos hq
  unfold zP'
  have : 0 ≤ (1 - θ) * deriv P.u q := mul_nonneg (by linarith) hu.le
  have : 0 < θ * deriv P.c q := mul_pos h0 hc
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `ω(q) = θ c(q) + (1 − θ) u(q)` has derivative
`ω'(q)` at `q > 0`. -/
theorem hasDerivAt_zP (hS : P.Smooth) (θ : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (zP P θ) (zP' P θ q) q :=
  ((hS.c_differentiableAt q hq).hasDerivAt.const_mul θ).add
    ((hS.u_differentiableAt q hq).hasDerivAt.const_mul (1 - θ))

/-- Nosal and Rocheteau (2011), Ch 11, p. 307 (and p. 17): at `q*` the marginal value of
liquidity is `0` (`u'(q*) = c'(q*)`). -/
theorem liq_qstar (hS : P.Smooth) (θ : ℝ) : liq P θ P.qstar = 0 := by
  rw [liq, hS.deriv_u_qstar, sub_self, zero_div]

/-- Nosal and Rocheteau (2011), Ch 11, (11.41)–(11.42), p. 307: in terms of `u'/c'`,
`(u' − c')/(θ c' + (1 − θ) u') = (u'/c' − 1)/(θ + (1 − θ) u'/c')`. -/
theorem liq_eq_ratio (hS : P.Smooth) (θ : ℝ) {q : ℝ} (hq : 0 < q) :
    liq P θ q = (ratio P q - 1) / (θ + (1 - θ) * ratio P q) := by
  have hc := (hS.deriv_c_pos hq).ne'
  rw [liq, ratio]
  rw [show deriv P.u q / deriv P.c q - 1 = (deriv P.u q - deriv P.c q) / deriv P.c q by
      field_simp,
    show θ + (1 - θ) * (deriv P.u q / deriv P.c q) =
      (θ * deriv P.c q + (1 - θ) * deriv P.u q) / deriv P.c q by field_simp,
    div_div_div_cancel_right₀ hc]

/-- Nosal and Rocheteau (2011), Ch 11, (11.41), (11.45), p. 309: the marginal value of liquidity
is strictly decreasing in `q > 0` (`u'/c'` is strictly decreasing). -/
theorem liq_strictAntiOn (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    StrictAntiOn (liq P θ) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [liq_eq_ratio hS θ hx, liq_eq_ratio hS θ hy]
  have hR := ratio_strictAntiOn (P := P) hS hx hy hxy
  have hRy : 0 < ratio P y := div_pos (hS.deriv_u_pos hy) (hS.deriv_c_pos hy)
  have hdx : 0 < θ + (1 - θ) * ratio P x := by
    have : 0 ≤ (1 - θ) * ratio P x := mul_nonneg (by linarith) (hRy.le.trans hR.le)
    linarith
  have hdy : 0 < θ + (1 - θ) * ratio P y := by
    have : 0 ≤ (1 - θ) * ratio P y := mul_nonneg (by linarith) hRy.le
    linarith
  rw [div_lt_div_iff₀ hdy hdx]
  have : (ratio P x - 1) * (θ + (1 - θ) * ratio P y) - (ratio P y - 1) * (θ + (1 - θ) *
    ratio P x) = ratio P x - ratio P y := by ring
  linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: the marginal value of liquidity is positive below
`q*`. -/
theorem liq_pos (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q)
    (hqs : q < P.qstar) : 0 < liq P θ q := by
  have := liq_strictAntiOn hS h0 h1 (Set.mem_Ioi.mpr hq) (Set.mem_Ioi.mpr P.qstar_pos) hqs
  rwa [liq_qstar hS] at this

/-- Nosal and Rocheteau (2011), Ch 11, (11.45), (11.48), p. 309–310 (= (4.43)): the Ch 4
proportional money-demand quantity solves `(u' − c')/(θ c' + (1 − θ) u') = i/(σθ)`. -/
theorem liq_qProp (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i : ℝ} (hσ : 0 < σ)
    (hi : 0 < i) (hA : 0 < σ * θ - i * (1 - θ)) :
    liq P θ (qProp P θ σ i) = i / (σ * θ) := by
  rw [liq, prop_foc_443 hS h0 h1 hσ hi hA, mul_comm θ σ]

/-- Nosal and Rocheteau (2011), Ch 11, (11.45), (11.48), pp. 309–310: the solution `q > 0` of
`(u' − c')/(θ c' + (1 − θ) u') = i/(σθ)` is unique, the Ch 4 quantity `qProp`. -/
theorem eq_qProp_of_liq (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i q : ℝ} (hσ : 0 < σ)
    (hi : 0 < i) (hA : 0 < σ * θ - i * (1 - θ)) (hq : 0 < q) (h : liq P θ q = i / (σ * θ)) :
    q = qProp P θ σ i :=
  (liq_strictAntiOn hS h0 h1).injOn (Set.mem_Ioi.mpr hq)
    (Set.mem_Ioi.mpr (qProp_mem hS hi hA).1) (by rw [h, liq_qProp hS h0 h1 hσ hi hA])

/-! ### The derivative of `S` -/

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: an inverse of `ω` on `[0, 2q*]`, which agrees
with `q(Ω)` up to `ω(q*)` and is differentiable across `ω(q*)` (used for the kink of `S`). -/
noncomputable def qE (P : DMPrefs) (θ Ω : ℝ) : ℝ := invQ (zP P θ) (2 * P.qstar) Ω

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `qE` lies in `[0, 2q*]`. -/
theorem qE_mem (θ Ω : ℝ) : qE P θ Ω ∈ Set.Icc 0 (2 * P.qstar) :=
  invQ_mem (by linarith [P.qstar_pos]) ((zP_continuousOn θ).mono Set.Icc_subset_Ici_self)
    (zP_zero θ) Ω

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `ω(qE(Ω)) = Ω` for `Ω ∈ [0, ω(2q*)]`. -/
theorem zP_qE (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Ω : ℝ} (hΩ : Ω ∈ Set.Icc 0 (zP P θ (2 * P.qstar))) :
    zP P θ (qE P θ Ω) = Ω :=
  f_invQ_of_mem (by linarith [P.qstar_pos]) ((zP_strictMonoOn h0 h1).mono Set.Icc_subset_Ici_self)
    ((zP_continuousOn θ).mono Set.Icc_subset_Ici_self) (zP_zero θ) hΩ

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `ω(q*) < ω(2q*)`. -/
theorem zP_qstar_lt (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : zP P θ P.qstar < zP P θ (2 * P.qstar) :=
  zP_strictMonoOn h0 h1 (Set.mem_Ici.mpr P.qstar_pos.le)
    (Set.mem_Ici.mpr (by linarith [P.qstar_pos])) (by linarith [P.qstar_pos])

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `qE = q(·)` on `(−∞, ω(q*)]`. -/
theorem qE_eq_qP (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Ω : ℝ} (hΩ : Ω ≤ zP P θ P.qstar) :
    qE P θ Ω = qP P θ Ω := by
  rcases le_or_gt Ω 0 with h | h
  · simp only [qE, qP, invQ, h, ↓reduceIte]
  · have hE := zP_qE (P := P) h0 h1 ⟨h.le, hΩ.trans (zP_qstar_lt h0 h1).le⟩
    have hP := zP_qP_of_le (P := P) h0 h1 h.le hΩ
    exact (zP_strictMonoOn h0 h1).injOn (Set.mem_Ici.mpr (qE_mem θ Ω).1)
      (Set.mem_Ici.mpr (qP_mem θ Ω).1) (by rw [hE, hP])

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: `q(Ω) > 0` for `Ω > 0`. -/
theorem qP_pos (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Ω : ℝ} (hΩ : 0 < Ω) : 0 < qP P θ Ω := by
  rcases (qP_mem (P := P) θ Ω).1.lt_or_eq with h | h
  · exact h
  · have h2 := zP_qP (P := P) h0 h1 hΩ.le
    rw [← h, zP_zero] at h2
    have h3 : 0 < min Ω (zP P θ P.qstar) := lt_min hΩ (zP_qstar_pos (P := P) h0 h1)
    linarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 307 ("`dq/dz = 1/ω'(q)`"): `qE` has derivative
`1/ω'(qE(Ω))` at `Ω ∈ (0, ω(2q*))`. -/
theorem hasDerivAt_qE (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {Ω : ℝ}
    (hΩ : Ω ∈ Set.Ioo 0 (zP P θ (2 * P.qstar))) :
    HasDerivAt (qE P θ) (zP' P θ (qE P θ Ω))⁻¹ Ω := by
  have hE := zP_qE (P := P) h0.le h1 ⟨hΩ.1.le, hΩ.2.le⟩
  have hpos : 0 < qE P θ Ω := by
    rcases (qE_mem (P := P) θ Ω).1.lt_or_eq with h | h
    · exact h
    · rw [← h, zP_zero] at hE
      linarith [hΩ.1]
  refine HasDerivAt.of_local_left_inverse
    ((invQ_continuous (by linarith [P.qstar_pos])
      ((zP_strictMonoOn h0.le h1).mono Set.Icc_subset_Ici_self)
      ((zP_continuousOn θ).mono Set.Icc_subset_Ici_self) (zP_zero θ)).continuousAt)
    (hasDerivAt_zP hS θ hpos) (zP'_pos hS h0 h1 hpos).ne' ?_
  filter_upwards [Ioo_mem_nhds hΩ.1 hΩ.2] with y hy
  exact zP_qE h0.le h1 ⟨hy.1.le, hy.2.le⟩

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: for `Ω ∈ (0, ω(q*))`, `q(·)` has derivative
`1/ω'(q(Ω))`. -/
theorem hasDerivAt_qP (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {Ω : ℝ}
    (hΩ : Ω ∈ Set.Ioo 0 (zP P θ P.qstar)) :
    HasDerivAt (qP P θ) (zP' P θ (qP P θ Ω))⁻¹ Ω := by
  have h := hasDerivAt_qE hS h0 h1 ⟨hΩ.1, hΩ.2.trans (zP_qstar_lt h0.le h1)⟩
  rw [qE_eq_qP h0.le h1 hΩ.2.le] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Iic_mem_nhds hΩ.2] with y (hy : y ≤ _)
  exact (qE_eq_qP h0.le h1 hy).symm

/-- Nosal and Rocheteau (2011), Ch 11, p. 307: from the left of `ω(q*)` (inclusive), `S` has
derivative `(u' − c')/ω'` at `q(Ω)`. -/
theorem hasDerivWithinAt_S_Iic (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {Ω : ℝ}
    (hΩ : Ω ∈ Set.Ioc 0 (zP P θ P.qstar)) :
    HasDerivWithinAt (S P θ) (liq P θ (qP P θ Ω)) (Set.Iic (zP P θ P.qstar)) Ω := by
  have hE := hasDerivAt_qE hS h0 h1 ⟨hΩ.1, hΩ.2.trans_lt (zP_qstar_lt h0.le h1)⟩
  have heq := qE_eq_qP (P := P) h0.le h1 hΩ.2
  have hq := qP_pos (P := P) h0.le h1 hΩ.1
  rw [heq] at hE
  have hsur : HasDerivAt P.surplus (deriv P.u (qE P θ Ω) - deriv P.c (qE P θ Ω))
      (qE P θ Ω) := by
    rw [heq]
    exact (hS.u_differentiableAt _ hq).hasDerivAt.sub (hS.c_differentiableAt _ hq).hasDerivAt
  have hc := hsur.comp Ω hE
  rw [heq, ← div_eq_mul_inv] at hc
  exact hc.hasDerivWithinAt.congr_of_mem (fun y (hy : y ≤ _) => by
    simp only [S, Function.comp_apply, qE_eq_qP h0.le h1 hy]) hΩ.2

/-- Nosal and Rocheteau (2011), Ch 11, p. 307 and appendix p. 315: for every `Ω > 0`,
`S'(Ω) = (u'(q) − c'(q))/(θ c'(q) + (1 − θ) u'(q))` at `q = q(Ω)` (the book's `[·]⁺`: it is `0`
from `ω(q*)` on, and `S` is differentiable at the kink `ω(q*)`). -/
theorem hasDerivAt_S (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {Ω : ℝ} (hΩ : 0 < Ω) :
    HasDerivAt (S P θ) (liq P θ (qP P θ Ω)) Ω := by
  rcases lt_trichotomy Ω (zP P θ P.qstar) with hlt | heq | hgt
  · exact (hasDerivWithinAt_S_Iic hS h0 h1 ⟨hΩ, hlt.le⟩).hasDerivAt (Iic_mem_nhds hlt)
  · have hL := hasDerivWithinAt_S_Iic hS h0 h1 ⟨hΩ, heq.le⟩
    rw [qP_of_le h0.le h1 heq.ge, liq_qstar hS] at hL ⊢
    have hR : HasDerivWithinAt (S P θ) 0 (Set.Ici (zP P θ P.qstar)) Ω :=
      (hasDerivWithinAt_const Ω _ (P.surplus P.qstar)).congr_of_mem
        (fun y (hy : _ ≤ y) => S_of_le h0.le h1 hy) (Set.mem_Ici.mpr heq.ge)
    have hU := hL.union hR
    rw [Set.Iic_union_Ici] at hU
    exact hasDerivWithinAt_univ.mp hU
  · rw [qP_of_le h0.le h1 hgt.le, liq_qstar hS]
    refine (hasDerivAt_const Ω (P.surplus P.qstar)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with y (hy : _ < y)
    exact S_of_le h0.le h1 hy.le

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315 (concavity, supergradient form): for
`Ω > 0` and `Ω' ≥ 0`, `S(Ω') ≤ S(Ω) + S'(Ω)(Ω' − Ω)`. -/
theorem S_le_tangent (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {Ω Ω' : ℝ} (hΩ : 0 < Ω)
    (hΩ' : 0 ≤ Ω') : S P θ Ω' ≤ S P θ Ω + liq P θ (qP P θ Ω) * (Ω' - Ω) := by
  have hd := hasDerivAt_S hS h0 h1 hΩ
  have hc := S_concaveOn (P := P) h0 h1
  rcases lt_trichotomy Ω' Ω with h | h | h
  · have hs := hc.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hΩ') (Set.mem_Ici.mpr hΩ.le) h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    nlinarith
  · rw [h]; simp
  · have hs := hc.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hΩ.le) (Set.mem_Ici.mpr hΩ') h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    nlinarith

/-- Nosal and Rocheteau (2011), Ch 11, p. 311 (strict concavity, tangent form): for
`Ω ∈ (0, ω(q*)]` and `Ω' ∈ [0, ω(q*)]`, `Ω' ≠ Ω`, `S(Ω') < S(Ω) + S'(Ω)(Ω' − Ω)`. -/
theorem S_lt_tangent (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {Ω Ω' : ℝ}
    (hΩ : Ω ∈ Set.Ioc 0 (zP P θ P.qstar)) (hΩ' : Ω' ∈ Set.Icc 0 (zP P θ P.qstar))
    (hne : Ω' ≠ Ω) : S P θ Ω' < S P θ Ω + liq P θ (qP P θ Ω) * (Ω' - Ω) := by
  have hd := hasDerivAt_S hS h0 h1 hΩ.1
  have hc := S_strictConcaveOn (P := P) h0 h1
  have hm : Ω ∈ Set.Icc 0 (zP P θ P.qstar) := ⟨hΩ.1.le, hΩ.2⟩
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := hc.lt_slope_of_hasDerivAt hΩ' hm h hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h)] at hs
    nlinarith
  · have hs := hc.slope_lt_of_hasDerivAt hm hΩ' h hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h)] at hs
    nlinarith

/-! ### Second derivatives and the curvature `Δ` -/

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316: with second derivatives (`C2Prefs`),
the marginal value of liquidity `(u' − c')/ω'` has derivative
`((u'' − c'')ω' − (u' − c')ω'')/ω'²` at `q > 0`. -/
theorem hasDerivAt_liq (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : 0 < q) :
    HasDerivAt (liq P θ) (((hC.u2 q - hC.c2 q) * zP' P θ q - (deriv P.u q - deriv P.c q) *
      (θ * hC.c2 q + (1 - θ) * hC.u2 q)) / zP' P θ q ^ 2) q := by
  have hn := (hC.hasDerivAt_deriv_u q hq).sub (hC.hasDerivAt_deriv_c q hq)
  have hd := ((hC.hasDerivAt_deriv_c q hq).const_mul θ).add
    ((hC.hasDerivAt_deriv_u q hq).const_mul (1 - θ))
  exact hn.div hd (zP'_pos hS h0 h1 hq).ne'

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316: under `C2Prefs`, the marginal value of
liquidity is continuous on `(0, ∞)`. -/
theorem liq_continuousOn (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    ContinuousOn (liq P θ) (Set.Ioi 0) := fun _ hq =>
  (hasDerivAt_liq hS hC h0 h1 hq).continuousAt.continuousWithinAt

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316: `S''(Ω) = Δ(q(Ω))` for
`Ω ∈ (0, ω(q*))`, with `Δ = (u''c' − u'c'')/(θ c' + (1 − θ) u')³`. -/
theorem hasDerivAt_liq_qP (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {Ω : ℝ}
    (hΩ : Ω ∈ Set.Ioo 0 (zP P θ P.qstar)) :
    HasDerivAt (fun Ω => liq P θ (qP P θ Ω)) (curv P hC θ (qP P θ Ω)) Ω := by
  have hq := qP_pos (P := P) h0.le h1 hΩ.1
  have h := (hasDerivAt_liq hS hC h0 h1 hq).comp Ω (hasDerivAt_qP hS h0 h1 hΩ)
  refine h.congr_deriv ?_
  have hz := (zP'_pos hS h0 h1 hq).ne'
  rw [curv]
  unfold zP' at hz ⊢
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316: the curvature `Δ` is negative. The book
uses `Δ < 0`; it is not an extra hypothesis: `u'' < 0`, `c'' ≥ 0` and `u', c' > 0` give
`u''c' − u'c'' < 0`. -/
theorem curv_neg (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : 0 < q) : curv P hC θ q < 0 := by
  have hc := hS.deriv_c_pos hq
  have hu := hS.deriv_u_pos hq
  have hu2 := hC.u2_neg q hq
  have hc2 := hC.c2_nonneg hS hq
  have hz := zP'_pos hS h0 h1 hq
  rw [curv]
  refine div_neg_of_neg_of_pos ?_ (pow_pos hz 3)
  nlinarith [mul_nonneg hu.le hc2]

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316 (non-vacuity): for `u = 2√q`, `c = q`
the curvature is negative. -/
theorem sqrtLinear_curv (h0 : 0 < θ) (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) :
    curv Examples.sqrtLinear sqrtLinear_C2 θ q < 0 :=
  curv_neg Examples.sqrtLinear_smooth sqrtLinear_C2 h0 h1 hq

/-! ### The buyer's objective (11.40): concavity -/

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: the region
`{(a, z) : a, z ≥ 0, z + (p + κ)a ≤ ω(q*)}` where `q < q*` (closed version). -/
def region (P : DMPrefs) (θ p κ : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 + (p + κ) * x.1 ≤ zP P θ P.qstar}

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: "the objective function `Ψ(a, z)` is
concave" on `[0, ∞)²` (for `ν ∈ [0, 1]`, `σ ≥ 0`, `p + κ ≥ 0`). -/
theorem Psi_concaveOn (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν : ℝ} (hσ : 0 ≤ σ) (hν0 : 0 ≤ ν)
    (hν1 : ν ≤ 1) (hpk : 0 ≤ p + κ) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2) := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), ?_⟩
  rintro ⟨a₁, z₁⟩ ⟨ha₁, hz₁⟩ ⟨a₂, z₂⟩ ⟨ha₂, hz₂⟩ s t hs ht hst
  simp only [Set.mem_Ici] at ha₁ hz₁ ha₂ hz₂
  simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
  have hc := S_concaveOn (P := P) h0 h1
  have hΩ := hc.2 (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ z₁ + (p + κ) * a₁))
    (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ z₂ + (p + κ) * a₂)) hs ht hst
  have hz := hc.2 (Set.mem_Ici.mpr hz₁) (Set.mem_Ici.mpr hz₂) hs ht hst
  simp only [smul_eq_mul] at hΩ hz
  rw [show s * (z₁ + (p + κ) * a₁) + t * (z₂ + (p + κ) * a₂) =
    s * z₁ + t * z₂ + (p + κ) * (s * a₁ + t * a₂) by ring] at hΩ
  have hA : 0 ≤ σ * ν * θ := by positivity
  have hB : 0 ≤ σ * (1 - ν) * θ := mul_nonneg (mul_nonneg hσ (by linarith)) h0.le
  have e1 := mul_le_mul_of_nonneg_left hΩ hA
  have e2 := mul_le_mul_of_nonneg_left hz hB
  simp only [Psi]
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: the region `z + (p + κ)a ≤ ω(q*)` is
convex. -/
theorem convex_region (θ p κ : ℝ) : Convex ℝ (region P θ p κ) := by
  rintro ⟨a₁, z₁⟩ ⟨ha₁, hz₁, h₁⟩ ⟨a₂, z₂⟩ ⟨ha₂, hz₂, h₂⟩ s t hs ht hst
  simp only at ha₁ hz₁ h₁ ha₂ hz₂ h₂
  refine ⟨?_, ?_, ?_⟩ <;> simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
  · positivity
  · positivity
  · have e1 := mul_le_mul_of_nonneg_left h₁ hs
    have e2 := mul_le_mul_of_nonneg_left h₂ ht
    have : s * zP P θ P.qstar + t * zP P θ P.qstar = zP P θ P.qstar := by
      rw [← add_mul, hst, one_mul]
    nlinarith

/-- Nosal and Rocheteau (2011), Ch 11, appendix pp. 315–316 (corrected): for `ν ∈ (0, 1)`,
`σ > 0` and `p + κ > 0`, `Ψ` is strictly jointly concave on `{z + (p + κ)a ≤ ω(q*)}`. The
proof is derivative-free (strict concavity of `S` below `ω(q*)`). -/
theorem Psi_strictConcaveOn (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν : ℝ} (hσ : 0 < σ)
    (hν0 : 0 < ν) (hν1 : ν < 1) (hpk : 0 < p + κ) :
    StrictConcaveOn ℝ (region P θ p κ) (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2) := by
  refine ⟨convex_region θ p κ, ?_⟩
  rintro ⟨a₁, z₁⟩ ⟨ha₁, hz₁, h₁⟩ ⟨a₂, z₂⟩ ⟨ha₂, hz₂, h₂⟩ hxy s t hs ht hst
  simp only at ha₁ hz₁ h₁ ha₂ hz₂ h₂
  simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
  have hc := S_strictConcaveOn (P := P) h0 h1
  have m₁ : z₁ + (p + κ) * a₁ ∈ Set.Icc 0 (zP P θ P.qstar) := ⟨by positivity, h₁⟩
  have m₂ : z₂ + (p + κ) * a₂ ∈ Set.Icc 0 (zP P θ P.qstar) := ⟨by positivity, h₂⟩
  have n₁ : z₁ ∈ Set.Icc 0 (zP P θ P.qstar) := ⟨hz₁, by nlinarith⟩
  have n₂ : z₂ ∈ Set.Icc 0 (zP P θ P.qstar) := ⟨hz₂, by nlinarith⟩
  have hΩ := hc.concaveOn.2 m₁ m₂ hs.le ht.le hst
  have hz := hc.concaveOn.2 n₁ n₂ hs.le ht.le hst
  simp only [smul_eq_mul] at hΩ hz
  have harg : s * (z₁ + (p + κ) * a₁) + t * (z₂ + (p + κ) * a₂) =
      s * z₁ + t * z₂ + (p + κ) * (s * a₁ + t * a₂) := by ring
  rw [harg] at hΩ
  have hA : 0 < σ * ν * θ := by positivity
  have hB : 0 < σ * (1 - ν) * θ := mul_pos (mul_pos hσ (by linarith)) h0
  have e1 := mul_le_mul_of_nonneg_left hΩ hA.le
  have e2 := mul_le_mul_of_nonneg_left hz hB.le
  simp only [Psi]
  by_cases hzz : z₁ = z₂
  · subst hzz
    have hne : z₁ + (p + κ) * a₁ ≠ z₁ + (p + κ) * a₂ := by
      intro h
      apply hxy
      have : a₁ = a₂ := by
        have := mul_left_cancel₀ hpk.ne' (add_left_cancel h)
        exact this
      rw [this]
    have hs' := hc.2 m₁ m₂ hne hs ht hst
    simp only [smul_eq_mul] at hs'
    rw [harg] at hs'
    have e3 := mul_lt_mul_of_pos_left hs' hA
    nlinarith
  · have hs' := hc.2 n₁ n₂ hzz hs ht hst
    simp only [smul_eq_mul] at hs'
    have e3 := mul_lt_mul_of_pos_left hs' hB
    nlinarith

/-! ### Partial derivatives and the Hessian -/

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: the partial derivative
`Ψ_z = −i + σνθ S'(z + (p + κ)a) + σ(1 − ν)θ S'(z)`. -/
noncomputable def PsiZ (P : DMPrefs) (θ σ i κ p ν a z : ℝ) : ℝ :=
  -i + σ * ν * θ * liq P θ (qP P θ (z + (p + κ) * a)) + σ * (1 - ν) * θ * liq P θ (qP P θ z)

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: the partial derivative
`Ψ_a = −r(p − p*) + σνθ S'(z + (p + κ)a)(p + κ)`. -/
noncomputable def PsiA (P : DMPrefs) (θ σ r κ p ν a z : ℝ) : ℝ :=
  -(r * (p - κ / r)) + σ * ν * θ * liq P θ (qP P θ (z + (p + κ) * a)) * (p + κ)

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: `Ψ_z` is the derivative of `Ψ` in `z`
(at `z > 0`, `z + (p + κ)a > 0`). -/
theorem hasDerivAt_Psi_z (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν a z : ℝ}
    (hz : 0 < z) (hΩ : 0 < z + (p + κ) * a) :
    HasDerivAt (fun z' => Psi P θ σ i r κ p ν a z') (PsiZ P θ σ i κ p ν a z) z := by
  have hA := (hasDerivAt_S hS h0 h1 hΩ).comp_add_const z ((p + κ) * a)
  have h := ((((hasDerivAt_id z).const_mul (-i)).sub_const (a * (r * (p - κ / r)))).add
    (hA.const_mul (σ * ν * θ))).add ((hasDerivAt_S hS h0 h1 hz).const_mul (σ * (1 - ν) * θ))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · simp only [PsiZ]
    ring
  · simp only [Psi, id, Pi.add_apply]

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: `Ψ_a` is the derivative of `Ψ` in `a`
(at `z + (p + κ)a > 0`). -/
theorem hasDerivAt_Psi_a (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν a z : ℝ}
    (hΩ : 0 < z + (p + κ) * a) :
    HasDerivAt (fun a' => Psi P θ σ i r κ p ν a' z) (PsiA P θ σ r κ p ν a z) a := by
  have hl : HasDerivAt (fun a' => z + (p + κ) * a') ((p + κ) * 1) a :=
    ((hasDerivAt_id a).const_mul (p + κ)).const_add z
  have hA := (hasDerivAt_S hS h0 h1 hΩ).comp a hl
  have h := ((((hasDerivAt_id a).mul_const (r * (p - κ / r))).const_sub (-i * z)).add
    (hA.const_mul (σ * ν * θ))).add_const (σ * (1 - ν) * θ * S P θ z)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · simp only [PsiA]
    ring
  · simp only [Psi, Function.comp_apply, id, Pi.add_apply]

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315:
`Ψ_zz = σνθΔ + σ(1 − ν)θΔᵘ` (`Δ` at `q`, `Δᵘ` at `qᵘ`), for `z` and `z + (p + κ)a` in
`(0, ω(q*))`. -/
theorem hasDerivAt_PsiZ_z (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1)
    {σ i κ p ν a z : ℝ} (hz : z ∈ Set.Ioo 0 (zP P θ P.qstar))
    (hΩ : z + (p + κ) * a ∈ Set.Ioo 0 (zP P θ P.qstar)) :
    HasDerivAt (fun z' => PsiZ P θ σ i κ p ν a z')
      (σ * ν * θ * curv P hC θ (qP P θ (z + (p + κ) * a)) +
        σ * (1 - ν) * θ * curv P hC θ (qP P θ z)) z := by
  have hA := (hasDerivAt_liq_qP hS hC h0 h1 hΩ).comp_add_const z ((p + κ) * a)
  have h := (((hA.const_mul (σ * ν * θ)).const_add (-i)).add
    ((hasDerivAt_liq_qP hS hC h0 h1 hz).const_mul (σ * (1 - ν) * θ)))
  exact h

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: `Ψ_za = σνθ(p + κ)Δ`. -/
theorem hasDerivAt_PsiZ_a (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1)
    {σ i κ p ν a z : ℝ} (hΩ : z + (p + κ) * a ∈ Set.Ioo 0 (zP P θ P.qstar)) :
    HasDerivAt (fun a' => PsiZ P θ σ i κ p ν a' z)
      (σ * ν * θ * (p + κ) * curv P hC θ (qP P θ (z + (p + κ) * a))) a := by
  have hl : HasDerivAt (fun a' => z + (p + κ) * a') ((p + κ) * 1) a :=
    ((hasDerivAt_id a).const_mul (p + κ)).const_add z
  have hA := (hasDerivAt_liq_qP hS hC h0 h1 hΩ).comp a hl
  have h := ((hA.const_mul (σ * ν * θ)).const_add (-i)).add_const
    (σ * (1 - ν) * θ * liq P θ (qP P θ z))
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only [PsiZ, Function.comp_apply]

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: `Ψ_az = σνθ(p + κ)Δ = Ψ_za`. -/
theorem hasDerivAt_PsiA_z (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1)
    {σ r κ p ν a z : ℝ} (hΩ : z + (p + κ) * a ∈ Set.Ioo 0 (zP P θ P.qstar)) :
    HasDerivAt (fun z' => PsiA P θ σ r κ p ν a z')
      (σ * ν * θ * (p + κ) * curv P hC θ (qP P θ (z + (p + κ) * a))) z := by
  have hA := (hasDerivAt_liq_qP hS hC h0 h1 hΩ).comp_add_const z ((p + κ) * a)
  have h := ((hA.const_mul (σ * ν * θ)).mul_const (p + κ)).const_add (-(r * (p - κ / r)))
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only [PsiA]

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: `Ψ_aa = σνθ(p + κ)²Δ`. -/
theorem hasDerivAt_PsiA_a (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1)
    {σ r κ p ν a z : ℝ} (hΩ : z + (p + κ) * a ∈ Set.Ioo 0 (zP P θ P.qstar)) :
    HasDerivAt (fun a' => PsiA P θ σ r κ p ν a' z)
      (σ * ν * θ * (p + κ) ^ 2 * curv P hC θ (qP P θ (z + (p + κ) * a))) a := by
  have hl : HasDerivAt (fun a' => z + (p + κ) * a') ((p + κ) * 1) a :=
    ((hasDerivAt_id a).const_mul (p + κ)).const_add z
  have hA := (hasDerivAt_liq_qP hS hC h0 h1 hΩ).comp a hl
  have h := ((hA.const_mul (σ * ν * θ)).mul_const (p + κ)).const_add (-(r * (p - κ / r)))
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only [PsiA, Function.comp_apply]

/-- Nosal and Rocheteau (2011), Ch 11, appendix pp. 315–316: the Hessian of `Ψ` in `(a, z)`,
`[[Ψ_aa, Ψ_az], [Ψ_za, Ψ_zz]]`, in terms of `Δ` (informed match) and `Δᵘ` (uninformed). -/
def hessian (θ σ ν p κ Δ Δu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![σ * ν * θ * (p + κ) ^ 2 * Δ, σ * ν * θ * (p + κ) * Δ;
    σ * ν * θ * (p + κ) * Δ, σ * ν * θ * Δ + σ * (1 - ν) * θ * Δu]

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316: "`det H = (σθ)² ν(1 − ν)(p + κ)² Δ Δᵘ`". -/
theorem det_hessian (θ σ ν p κ Δ Δu : ℝ) :
    (hessian θ σ ν p κ Δ Δu).det = (σ * θ) ^ 2 * ν * (1 - ν) * (p + κ) ^ 2 * Δ * Δu := by
  rw [hessian, Matrix.det_fin_two_of]
  ring

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316 (corrected): with `Δ, Δᵘ < 0`,
`σθ ≠ 0` and `p + κ ≠ 0`, `det H > 0` iff `ν ∈ (0, 1)`; the printed "`det H > 0`" fails at
`ν ∈ {0, 1}`. -/
theorem det_hessian_pos_iff {θ σ ν p κ Δ Δu : ℝ} (hσθ : σ * θ ≠ 0) (hpk : p + κ ≠ 0)
    (hΔ : Δ < 0) (hΔu : Δu < 0) :
    0 < (hessian θ σ ν p κ Δ Δu).det ↔ 0 < ν ∧ ν < 1 := by
  rw [det_hessian]
  have hK : 0 < (σ * θ) ^ 2 * (p + κ) ^ 2 * (Δ * Δu) := by
    have := mul_pos_of_neg_of_neg hΔ hΔu
    positivity
  rw [show (σ * θ) ^ 2 * ν * (1 - ν) * (p + κ) ^ 2 * Δ * Δu =
    ((σ * θ) ^ 2 * (p + κ) ^ 2 * (Δ * Δu)) * (ν * (1 - ν)) by ring]
  rw [mul_pos_iff_of_pos_left hK]
  constructor
  · intro h
    rcases lt_or_ge 0 ν with hν | hν
    · exact ⟨hν, by nlinarith⟩
    · nlinarith
  · rintro ⟨h0, h1⟩
    exact mul_pos h0 (by linarith)

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316: at `ν = 1`, `det H = 0`. -/
theorem det_hessian_nu_one (θ σ p κ Δ Δu : ℝ) : (hessian θ σ 1 p κ Δ Δu).det = 0 := by
  rw [det_hessian]
  ring

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315 (corrected): with `σθ(p + κ) > 0` and
`Δ < 0`, `Ψ_za = σνθ(p + κ)Δ < 0` iff `ν > 0` (the printed "`Ψ_za < 0`" needs `ν > 0`). -/
theorem hessian_za_neg_iff {θ σ ν p κ Δ Δu : ℝ} (hk : 0 < σ * θ * (p + κ)) (hΔ : Δ < 0) :
    hessian θ σ ν p κ Δ Δu 1 0 < 0 ↔ 0 < ν := by
  simp only [hessian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [show σ * ν * θ * (p + κ) * Δ = ν * (σ * θ * (p + κ) * (-Δ)) * (-1) by ring]
  have hk' : 0 < σ * θ * (p + κ) * (-Δ) := mul_pos hk (by linarith)
  constructor
  · intro h
    by_contra hν
    have : ν * (σ * θ * (p + κ) * (-Δ)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hν) hk'.le
    linarith
  · intro hν
    have := mul_pos hν hk'
    linarith

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315 (corrected): with `σθ > 0`,
`p + κ ≠ 0` and `Δ < 0`, `Ψ_aa = σνθ(p + κ)²Δ < 0` iff `ν > 0`. -/
theorem hessian_aa_neg_iff {θ σ ν p κ Δ Δu : ℝ} (hk : 0 < σ * θ) (hpk : p + κ ≠ 0)
    (hΔ : Δ < 0) : hessian θ σ ν p κ Δ Δu 0 0 < 0 ↔ 0 < ν := by
  simp only [hessian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  have hp2 : 0 < (p + κ) ^ 2 := by positivity
  rw [show σ * ν * θ * (p + κ) ^ 2 * Δ = ν * (σ * θ * (p + κ) ^ 2 * (-Δ)) * (-1) by ring]
  have hk' : 0 < σ * θ * (p + κ) ^ 2 * (-Δ) := mul_pos (mul_pos hk hp2) (by linarith)
  constructor
  · intro h
    by_contra hν
    have : ν * (σ * θ * (p + κ) ^ 2 * (-Δ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hν) hk'.le
    linarith
  · intro hν
    have := mul_pos hν hk'
    linarith

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: `Ψ_zz < 0` for every `ν ∈ [0, 1]`
(with `σθ > 0`, `Δ, Δᵘ < 0`). -/
theorem hessian_zz_neg {θ σ ν p κ Δ Δu : ℝ} (hk : 0 < σ * θ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hΔ : Δ < 0) (hΔu : Δu < 0) : hessian θ σ ν p κ Δ Δu 1 1 < 0 := by
  simp only [hessian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases hν0.lt_or_eq with h | h
  · have e1 : σ * ν * θ * Δ < 0 := by
      have := mul_pos hk h
      nlinarith
    have e2 : σ * (1 - ν) * θ * Δu ≤ 0 := by
      have := mul_nonneg hk.le (by linarith : (0 : ℝ) ≤ 1 - ν)
      nlinarith
    linarith
  · subst h
    nlinarith

/-! ### The buyer's problem: optimal portfolios -/

/-- Nosal and Rocheteau (2011), Ch 11, (11.40), p. 307: an optimal portfolio on `[0, ∞)²` is
optimal in `z` for its `a`. -/
theorem isMaxOn_snd {F : ℝ → ℝ → ℝ} {a z : ℝ} (ha : 0 ≤ a)
    (h : IsMaxOn (fun x : ℝ × ℝ => F x.1 x.2) (Set.Ici 0 ×ˢ Set.Ici 0) (a, z)) :
    IsMaxOn (fun z' => F a z') (Set.Ici 0) z :=
  isMaxOn_iff.mpr fun z' hz' => isMaxOn_iff.mp h (a, z') ⟨Set.mem_Ici.mpr ha, hz'⟩

/-- Nosal and Rocheteau (2011), Ch 11, (11.40), p. 307: an optimal portfolio on `[0, ∞)²` is
optimal in `a` for its `z`. -/
theorem isMaxOn_fst {F : ℝ → ℝ → ℝ} {a z : ℝ} (hz : 0 ≤ z)
    (h : IsMaxOn (fun x : ℝ × ℝ => F x.1 x.2) (Set.Ici 0 ×ˢ Set.Ici 0) (a, z)) :
    IsMaxOn (fun a' => F a' z) (Set.Ici 0) a :=
  isMaxOn_iff.mpr fun a' ha' => isMaxOn_iff.mp h (a', z) ⟨ha', Set.mem_Ici.mpr hz⟩

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315 ("we can restrict our attention to
portfolios such that `z + (p + κ)a < θc(q*) + (1 − θ)u(q*)`", closed form): for `i > 0` and
`p > p*` every optimal portfolio has `z + (p + κ)a ≤ ω(q*)`. -/
theorem le_sat_of_isMaxOn_Psi (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν a z : ℝ}
    (hi : 0 < i) (hp : 0 < r * (p - κ / r)) (hpk : 0 < p + κ) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hmax : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (a, z)) :
    z + (p + κ) * a ≤ zP P θ P.qstar := by
  by_contra hgt
  push Not at hgt
  set w := zP P θ P.qstar with hw_def
  have hw := zP_qstar_pos (P := P) h0.le h1
  have hm := isMaxOn_iff.mp hmax
  rcases ha.lt_or_eq with ha' | ha'
  · set ε := min a ((z + (p + κ) * a - w) / (p + κ))
    have hε : 0 < ε := lt_min ha' (div_pos (by linarith) hpk)
    have hεa : ε ≤ a := min_le_left _ _
    have hεb : (p + κ) * ε ≤ z + (p + κ) * a - w := by
      have := min_le_right a ((z + (p + κ) * a - w) / (p + κ))
      rw [le_div_iff₀ hpk] at this
      linarith
    have h2 := hm (a - ε, z) ⟨Set.mem_Ici.mpr (by linarith), Set.mem_Ici.mpr hz⟩
    simp only [Psi] at h2
    rw [S_of_le h0.le h1 (show w ≤ z + (p + κ) * (a - ε) by nlinarith),
      S_of_le h0.le h1 hgt.le] at h2
    nlinarith [mul_pos hε hp]
  · subst ha'
    simp only [mul_zero, add_zero] at hgt
    have h2 := hm (0, w) ⟨Set.mem_Ici.mpr le_rfl, Set.mem_Ici.mpr hw.le⟩
    simp only [Psi, mul_zero, add_zero, zero_mul, sub_zero] at h2
    rw [S_of_le h0.le h1 le_rfl, S_of_le h0.le h1 hgt.le] at h2
    nlinarith [mul_pos hi (sub_pos.mpr hgt)]

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316 (`ν = 0`, "uniqueness holds trivially"):
with `ν = 0`, `i > 0` and `p > p*`, an optimal portfolio holds no asset and its real balances
solve the money-demand problem `max −iz + σθ S(z)`. -/
theorem isMaxOn_Psi_nu_zero {σ i r κ p a z : ℝ}
    (hp : 0 < r * (p - κ / r)) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hmax : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p 0 x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (a, z)) :
    a = 0 ∧ IsMaxOn (reduced i σ (propSb P θ)) (Set.Ici 0) z := by
  have hm := isMaxOn_iff.mp hmax
  have hPsi : ∀ a' z', Psi P θ σ i r κ p 0 a' z' =
      reduced i σ (propSb P θ) z' - a' * (r * (p - κ / r)) := by
    intro a' z'
    simp only [Psi, reduced, ← theta_mul_S]
    ring
  refine ⟨?_, isMaxOn_iff.mpr fun z' hz' => ?_⟩
  · by_contra hne
    have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
    have h2 := hm (0, z) ⟨Set.mem_Ici.mpr le_rfl, Set.mem_Ici.mpr hz⟩
    simp only [hPsi] at h2
    nlinarith [mul_pos ha' hp]
  · have h2 := hm (0, z') ⟨Set.mem_Ici.mpr le_rfl, hz'⟩
    have h3 := hm (a, z) ⟨Set.mem_Ici.mpr ha, Set.mem_Ici.mpr hz⟩
    simp only [hPsi] at h2 h3
    have h4 : 0 ≤ a * (r * (p - κ / r)) := mul_nonneg ha hp.le
    linarith

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316 (corrected): for `ν ∈ [0, 1)`, `i > 0`,
`σ > 0` and `p > p*` the buyer's problem (11.40) has at most one solution. -/
theorem buyer_unique (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν : ℝ} (hσ : 0 < σ) (hν0 : 0 ≤ ν)
    (hν1 : ν < 1) (hi : 0 < i) (hp : 0 < r * (p - κ / r)) (hpk : 0 < p + κ) {x y : ℝ × ℝ}
    (hx : x ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (hy : y ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
    (hmx : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2) (Set.Ici 0 ×ˢ Set.Ici 0) x)
    (hmy : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2) (Set.Ici 0 ×ˢ Set.Ici 0) y) :
    x = y := by
  obtain ⟨a₁, z₁⟩ := x
  obtain ⟨a₂, z₂⟩ := y
  obtain ⟨ha₁, hz₁⟩ := hx
  obtain ⟨ha₂, hz₂⟩ := hy
  simp only [Set.mem_Ici] at ha₁ hz₁ ha₂ hz₂
  rcases hν0.lt_or_eq with hν | hν
  · have hsub : region P θ p κ ⊆ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) :=
      fun x hx => ⟨Set.mem_Ici.mpr hx.1, Set.mem_Ici.mpr hx.2.1⟩
    have m₁ : ((a₁, z₁) : ℝ × ℝ) ∈ region P θ p κ :=
      ⟨ha₁, hz₁, le_sat_of_isMaxOn_Psi h0 h1 hi hp hpk ha₁ hz₁ hmx⟩
    have m₂ : ((a₂, z₂) : ℝ × ℝ) ∈ region P θ p κ :=
      ⟨ha₂, hz₂, le_sat_of_isMaxOn_Psi h0 h1 hi hp hpk ha₂ hz₂ hmy⟩
    exact (Psi_strictConcaveOn h0 h1 hσ hν hν1 hpk).eq_of_isMaxOn (hmx.on_subset hsub)
      (hmy.on_subset hsub) m₁ m₂
  · subst hν
    obtain ⟨e₁, r₁⟩ := isMaxOn_Psi_nu_zero hp ha₁ hz₁ hmx
    obtain ⟨e₂, r₂⟩ := isMaxOn_Psi_nu_zero hp ha₂ hz₂ hmy
    rw [e₁, e₂, isMaxOn_reduced_unique (propSb_surplusShape h0 h1) hi hσ hz₁ hz₂ r₁ r₂]

/-- Nosal and Rocheteau (2011), Ch 11, (11.40) and p. 309: with `ν = 1` and the asset price
`p` that equalises the costs of holding the asset and money, `r(p − p*) = i(p + κ)`, the
objective depends on the portfolio only through liquid wealth `z + (p + κ)a`. -/
theorem Psi_nu_one_eq {σ i r κ p : ℝ} (hpr : r * (p - κ / r) = i * (p + κ)) (a z : ℝ) :
    Psi P θ σ i r κ p 1 a z = demandObj (propSb P θ) σ i (z + (p + κ) * a) := by
  simp only [Psi, demandObj, ← theta_mul_S, hpr]
  ring

/-- Nosal and Rocheteau (2011), Ch 11, p. 309 and appendix p. 316: with `ν = 1` and
`r(p − p*) = i(p + κ)`, a portfolio is optimal iff its liquid wealth is `ω(q₁)`, `q₁` the
solution of (11.45): optimal portfolios are not unique. -/
theorem isMaxOn_Psi_nu_one_iff (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p a z : ℝ}
    (hσ : 0 < σ) (hi : 0 < i) (hA : 0 < σ * θ - i * (1 - θ))
    (hpr : r * (p - κ / r) = i * (p + κ)) (hpk : 0 ≤ p + κ) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p 1 x.1 x.2) (Set.Ici 0 ×ˢ Set.Ici 0) (a, z) ↔
      z + (p + κ) * a = zP P θ (qProp P θ σ i) := by
  have hΩ : 0 ≤ z + (p + κ) * a := by positivity
  rw [← prop_isMaxOn_demand_iff hS h0 h1 hσ hi hA hΩ]
  constructor
  · intro h
    refine isMaxOn_iff.mpr fun Ω' hΩ' => ?_
    have := isMaxOn_iff.mp h (0, Ω') ⟨Set.mem_Ici.mpr le_rfl, hΩ'⟩
    simp only [Psi_nu_one_eq hpr, mul_zero, add_zero] at this
    exact this
  · intro h
    refine isMaxOn_iff.mpr fun x hx => ?_
    have h₁ : 0 ≤ x.1 := hx.1
    have h₂ : 0 ≤ x.2 := hx.2
    simp only [Psi_nu_one_eq hpr]
    exact isMaxOn_iff.mp h _ (Set.mem_Ici.mpr (by positivity))

/-- Nosal and Rocheteau (2011), Ch 11, p. 309: `√(1/9) = 1/3`. -/
theorem sqrt_one_ninth : Real.sqrt (1 / 9) = 1 / 3 := by
  rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 316 (**printed error**: "if `p > p*`, then the
buyer's problem has a unique solution"): counterexample with `ν = 1`. For `u = 2√q`, `c = q`,
`θ = 1/2`, `σ = 1`, `i = 1/2`, `r = κ = 1` and `p = 3 > p* = 1` (the price `(1 + i)κ/(r − i)`),
both `(a, z) = (0, 7/18)` and `(7/72, 0)` solve (11.40). -/
theorem buyer_not_unique_nu_one :
    (1 : ℝ) / 1 < 3 ∧
    IsMaxOn (fun x : ℝ × ℝ => Psi Examples.sqrtLinear (1 / 2) 1 (1 / 2) 1 1 3 1 x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (0, 7 / 18) ∧
    IsMaxOn (fun x : ℝ × ℝ => Psi Examples.sqrtLinear (1 / 2) 1 (1 / 2) 1 1 3 1 x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (7 / 72, 0) ∧
    ((0 : ℝ), (7 : ℝ) / 18) ≠ (7 / 72, 0) := by
  have hq : zP Examples.sqrtLinear (1 / 2) (qProp Examples.sqrtLinear (1 / 2) 1 (1 / 2)) =
      7 / 18 := by
    rw [qProp_sqrtLinear_half]
    change (1 / 2 : ℝ) * (1 / 9) + (1 - 1 / 2) * (2 * Real.sqrt (1 / 9)) = 7 / 18
    rw [sqrt_one_ninth]
    norm_num
  have key := fun (a z : ℝ) (ha : 0 ≤ a) (hz : 0 ≤ z) =>
    isMaxOn_Psi_nu_one_iff (P := Examples.sqrtLinear) (θ := 1 / 2) (σ := 1) (i := 1 / 2)
      (r := 1) (κ := 1) (p := 3) Examples.sqrtLinear_smooth (by norm_num) (by norm_num)
      one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hz
  refine ⟨by norm_num, (key 0 (7 / 18) le_rfl (by norm_num)).mpr ?_,
    (key (7 / 72) 0 (by norm_num) le_rfl).mpr ?_, ?_⟩
  · rw [hq]; norm_num
  · rw [hq]; norm_num
  · intro h
    have := congrArg Prod.fst h
    norm_num at this

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315 (**misprint corrected**): at `p = p*`,
with `ν ∈ (0, 1)`, `i > 0` and money valued in uninformed matches
(`σ(1 − ν)θ − i(1 − θ) > 0`), a portfolio solves (11.40) iff `z = ω(qᵘ)`, `qᵘ` given by
`(u' − c')/ω' = i/(σ(1 − ν)θ)`, and `a ∈ [(ω(q*) − z)/(p* + κ), +∞)` (printed:
"`z ∈ [θc(q*) + (1 − θ)u(q*) − z, +∞)`"). -/
theorem isMaxOn_Psi_pstar_iff (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ ν a z : ℝ}
    (hσ : 0 < σ) (hν0 : 0 < ν) (hν1 : ν < 1) (hi : 0 < i) (hpk : 0 < κ / r + κ)
    (hA : 0 < σ * (1 - ν) * θ - i * (1 - θ)) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ (κ / r) ν x.1 x.2) (Set.Ici 0 ×ˢ Set.Ici 0)
        (a, z) ↔
      z = zP P θ (qProp P θ (σ * (1 - ν)) i) ∧ (zP P θ P.qstar - z) / (κ / r + κ) ≤ a := by
  set σ' := σ * (1 - ν) with hσ'_def
  have hσ' : 0 < σ' := mul_pos hσ (by linarith)
  set g := demandObj (propSb P θ) σ' i with hg_def
  set zu := zP P θ (qProp P θ σ' i) with hzu_def
  set w := zP P θ P.qstar with hw_def
  have hw := zP_qstar_pos (P := P) h0.le h1
  have hm0 := qProp_mem (θ := θ) (σ := σ') hS hi hA
  have hzu : 0 ≤ zu := by
    rw [hzu_def, ← zP_zero (P := P) θ]
    exact (zP_strictMonoOn (P := P) h0.le h1).monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hm0.1.le) hm0.1.le
  have hgmax : IsMaxOn g (Set.Ici 0) zu := (prop_isMaxOn_demand_iff hS h0 h1 hσ' hi hA hzu).mpr rfl
  have hPsi : ∀ a' z', Psi P θ σ i r κ (κ / r) ν a' z' =
      g z' + σ * ν * θ * S P θ (z' + (κ / r + κ) * a') := by
    intro a' z'
    simp only [Psi, hg_def, demandObj, ← theta_mul_S, sub_self, mul_zero, hσ'_def]
    ring
  have hcoef : 0 < σ * ν * θ := by positivity
  have hiff : (w - z) / (κ / r + κ) ≤ a ↔ w ≤ z + (κ / r + κ) * a := by
    rw [div_le_iff₀ hpk]
    constructor <;> intro h <;> linarith
  rw [hiff]
  constructor
  · intro hmax
    have hm := isMaxOn_iff.mp hmax
    have ha0 : 0 ≤ w / (κ / r + κ) := div_nonneg hw.le hpk.le
    have h2 := hm (w / (κ / r + κ), zu) ⟨Set.mem_Ici.mpr ha0, Set.mem_Ici.mpr hzu⟩
    simp only [hPsi] at h2
    rw [S_of_le h0.le h1 (show w ≤ zu + (κ / r + κ) * (w / (κ / r + κ)) by
      rw [mul_div_cancel₀ _ hpk.ne']; linarith)] at h2
    have hS' := S_le (P := P) θ (z + (κ / r + κ) * a)
    have h3 := mul_le_mul_of_nonneg_left hS' hcoef.le
    have hgz : g zu ≤ g z := by linarith
    have hzmax : IsMaxOn g (Set.Ici 0) z :=
      isMaxOn_iff.mpr fun z' hz' => (isMaxOn_iff.mp hgmax z' hz').trans hgz
    have hzeq : z = zu := (prop_isMaxOn_demand_iff hS h0 h1 hσ' hi hA hz).mp hzmax
    refine ⟨hzeq, ?_⟩
    have hgeq : g z = g zu := by rw [hzeq]
    have h4 : P.surplus P.qstar ≤ S P θ (z + (κ / r + κ) * a) := by
      have : σ * ν * θ * P.surplus P.qstar ≤ σ * ν * θ * S P θ (z + (κ / r + κ) * a) := by
        linarith
      exact le_of_mul_le_mul_left this hcoef
    by_contra hlt
    push Not at hlt
    have hΩ0 : 0 ≤ z + (κ / r + κ) * a := by positivity
    have h5 := S_strictMonoOn (P := P) h0 h1 ⟨hΩ0, hlt.le⟩ ⟨hw.le, le_rfl⟩ hlt
    rw [S_of_le h0.le h1 le_rfl] at h5
    linarith
  · rintro ⟨rfl, hΩ⟩
    refine isMaxOn_iff.mpr fun x hx => ?_
    simp only [hPsi]
    rw [S_of_le h0.le h1 hΩ]
    have h₁ := isMaxOn_iff.mp hgmax x.2 hx.2
    have h₂ := mul_le_mul_of_nonneg_left (S_le (P := P) θ (x.2 + (κ / r + κ) * x.1)) hcoef.le
    linarith

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: for `p > p*` and `i > 0` (any `ν`),
every optimal portfolio has `z + (p + κ)a < ω(q*)` strictly ("which implies that `q < q*`"). -/
theorem lt_sat_of_isMaxOn_Psi (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν a z : ℝ}
    (hi : 0 < i) (hp : 0 < r * (p - κ / r)) (hpk : 0 < p + κ) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hmax : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (a, z)) :
    z + (p + κ) * a < zP P θ P.qstar := by
  have hle := le_sat_of_isMaxOn_Psi h0 h1 hi hp hpk ha hz hmax
  refine lt_of_le_of_ne hle fun heq => ?_
  have hw := zP_qstar_pos (P := P) h0.le h1
  have hΩ : 0 < z + (p + κ) * a := by rw [heq]; exact hw
  have hq : qP P θ (z + (p + κ) * a) = P.qstar := qP_of_le h0.le h1 heq.ge
  rcases ha.lt_or_eq with ha' | ha'
  · have hloc := (isMaxOn_fst hz hmax).isLocalMax (Ici_mem_nhds ha')
    have hd := hloc.hasDerivAt_eq_zero (hasDerivAt_Psi_a hS h0 h1 hΩ)
    simp only [PsiA, hq, liq_qstar hS] at hd
    linarith
  · subst ha'
    simp only [mul_zero, add_zero] at heq hq hΩ
    have hloc := (isMaxOn_snd le_rfl hmax).isLocalMax (Ici_mem_nhds hΩ)
    have hd := hloc.hasDerivAt_eq_zero (hasDerivAt_Psi_z hS h0 h1 (a := 0) hΩ (by simpa using hΩ))
    simp only [PsiZ, mul_zero, add_zero, hq, liq_qstar hS] at hd
    linarith

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: "If `i > 0`, then `q = q*` if and only if
`p = p*`" (at an optimal portfolio, `ν ∈ (0, 1)`, `p ≥ p*`, money valued in uninformed
matches). -/
theorem qP_eq_qstar_iff (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {σ i r κ p ν a z : ℝ}
    (hσ : 0 < σ) (hν0 : 0 < ν) (hν1 : ν < 1) (hi : 0 < i) (hr : 0 < r) (hκ : 0 < κ)
    (hpp : κ / r ≤ p) (hA : 0 < σ * (1 - ν) * θ - i * (1 - θ)) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hmax : IsMaxOn (fun x : ℝ × ℝ => Psi P θ σ i r κ p ν x.1 x.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (a, z)) :
    qP P θ (z + (p + κ) * a) = P.qstar ↔ p = κ / r := by
  have hpk : 0 < p + κ := by have := div_pos hκ hr; linarith
  constructor
  · intro hq
    by_contra hne
    have hp : 0 < r * (p - κ / r) := mul_pos hr (by
      have := lt_of_le_of_ne hpp (Ne.symm hne); linarith)
    have hlt := lt_sat_of_isMaxOn_Psi hS h0 h1 hi hp hpk ha hz hmax
    have h2 := qP_strictMonoOn (P := P) h0.le h1 ⟨by positivity, hlt.le⟩
      ⟨(zP_qstar_pos h0.le h1).le, le_rfl⟩ hlt
    rw [hq, qP_of_le h0.le h1 le_rfl] at h2
    exact lt_irrefl _ h2
  · intro hp
    subst hp
    obtain ⟨-, hΩ⟩ := (isMaxOn_Psi_pstar_iff hS h0 h1 hσ hν0 hν1 hi hpk hA ha hz).mp hmax
    rw [div_le_iff₀ hpk] at hΩ
    exact qP_of_le h0.le h1 (by linarith)

/-- Nosal and Rocheteau (2011), Ch 11, appendix p. 315: "for all `(a, z)` such that
`z + (p + κ)a ≥ θc(q*) + (1 − θ)u(q*)`, `q = q*` and `Ψ_a(a, z) = −r(p − p*)`". -/
theorem PsiA_of_le (hS : P.Smooth) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {σ r κ p ν a z : ℝ}
    (hΩ : zP P θ P.qstar ≤ z + (p + κ) * a) :
    qP P θ (z + (p + κ) * a) = P.qstar ∧ PsiA P θ σ r κ p ν a z = -(r * (p - κ / r)) := by
  have hq := qP_of_le h0 h1 hΩ
  refine ⟨hq, ?_⟩
  simp only [PsiA, hq, liq_qstar hS]
  ring

end NosalRocheteau.AssetPrices.ProportionalSurplus
