/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.MoneyDemand
import NREnvironment.Examples

/-!
# Risk and liquidity

Nosal and Rocheteau (2011), Chapter 11 "Liquidity, Monetary Policy, and Asset Prices",
Section 11.3 "Risk and Liquidity", pp. 295–300, eqs. (11.17)–(11.25), and the appendix
"Derivation of (11.23)", pp. 314–315, eqs. (11.52)–(11.54).

A Lucas tree in fixed supply `A` pays a dividend `κ_H` with probability `π_H` and `κ_L < κ_H`
with probability `π_L = 1 − π_H`, revealed before the DM opens (`RiskEnv`); buyers make
take-it-or-leave-it offers and hold money `z` and the tree `a`. Write `q_s = q(a(p + κ_s) + z)`
for the core take-it-or-leave-it quantity (`tq`), `M(q) = u'(q)/c'(q)` (the core `ratio`) and
`κ̄ = π_H κ_H + π_L κ_L`, `p* = κ̄/r`.

* (11.17) and the CM problem: with linear `W^b`, `V^b(a, z) = σ E[u(q_s) − c(q_s)] + a(p + κ̄) +
  z + E W^b(0, 0, κ)` (`Vb_eq_1117`), and the CM choice is `β` times the portfolio objective
  `−iz − ar(p − p*) + σ E S(a(p + κ_s) + z)` plus a constant (`cm_objective_eq`, `obj`).
* (11.18)–(11.19) are necessary and sufficient (`isOpt_iff_foc`): the surplus `S` has derivative
  `M(q(y)) − 1` at every `y > 0` (`hasDerivAt_tS_pos`), the objective is concave
  (`tS_le_add_mul`), and Kuhn–Tucker conditions characterise the optimum.
* (11.20): in equilibrium the asset is held, (11.19) binds (`price_eq_1120`).
* (11.21): `A(p* + κ_L) ≥ c(q*)` is sufficient for an equilibrium at `p = p*` with
  `q_H = q_L = q*` (`isOpt_of_1121`); efficiency forces `p = p*` and, for `i > 0`, `z = 0`
  (`efficient_price_eq`); so for `i > 0` (11.21) is also necessary (`necessary_1121`), but not
  for `i = 0` (`not_necessary_1121_at_zero`). If (11.21) fails and `i > 0`, `q_L < q*` and
  `p > p*` (`premium_of_not_1121`).
* p. 298: every monetary equilibrium has `i ≤ r(p − p*)/(p + κ_L) < r` (`monetary_rate_bound`),
  i.e. deflation `γ < 1`.
* (11.22)–(11.23), appendix (11.52)–(11.54): the covariance `ρ` (`rho`) equals
  `π_H(κ_H − κ̄)(M(q_H) − M(q_L)) = π_Hπ_L(κ_H − κ_L)(M(q_H) − M(q_L))` (`rho_eq`), the bracket
  of (11.54) (`rho_eq_bracket`); (11.53) (`eq_1153`), (11.54) (`eq_1154`); given (11.19), the
  price formula (11.23) holds iff (11.18) binds (`price_1123_iff`). `ρ < 0` iff `q_L < q_H`
  (`rho_neg_iff`); `q_L < q_H` when `a(p + κ_L) + z < c(q*)` (`tq_lt`).
* (11.24) as an identity (`return_eq_1124`), and (11.25): `R_a > γ⁻¹` iff `ρ < 0`
  (`return_gt_iff`); in every monetary equilibrium with `i > 0`, `ρ < 0`, (11.23) holds, and
  `R_a > γ⁻¹` (`monetary_eq_return_gt`); a riskless asset with dividend `κ̄` is dearer
  (`riskless_price_gt`).
* p. 300, as `i → 0`: `q_H, q_L → q*`, `ρ → 0`, `p → p*`, `R_a → 1 + r = β⁻¹`
  (`tendsto_of_foc`, `tendsto_eq_of_monetary`).
* Instance: `u = 2√q`, `c = q`, `r = 1`, `σ = 1/3`, `π_H = 1/2`, `κ_H = 7/36`, `κ_L = 0`,
  `A = 1`, `i = 1/4`: a monetary equilibrium with `p = 49/324`, `z = 8/81`, `q_L = 1/4`,
  `q_H = 4/9`, `ρ = −7/288` (`instance_isOpt`, `instance_rho`, `instance_return_gt`).

Implicit hypotheses made explicit: `(11.23)` uses (11.18) at equality (a monetary equilibrium);
the bound `i < r` uses `κ_L ≥ 0`; the sign of `ρ` uses `q_L, q_H ∈ (0, q*]`.
The p. 315 misprint "`z ∈ [θc(q*) + (1−θ)u(q*) − z, +∞)`" belongs to the concavity appendix of
§11.5 (problem (11.40)), not to the derivation of (11.23) formalised here.
-/

namespace NosalRocheteau.AssetPrices.RiskLiquidity

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand

/-- Nosal and Rocheteau (2011), §11.3, pp. 295–296: the environment with a risky dividend:
discount rate `r > 0`, matching probability `σ > 0`, probability `π_H ∈ (0, 1)` of the high
dividend `κ_H`, and the low dividend `0 ≤ κ_L < κ_H`. -/
structure RiskEnv where
  r : ℝ
  σ : ℝ
  πH : ℝ
  κH : ℝ
  κL : ℝ
  r_pos : 0 < r
  σ_pos : 0 < σ
  πH_pos : 0 < πH
  πH_lt_one : πH < 1
  κL_nonneg : 0 ≤ κL
  κL_lt_κH : κL < κH

namespace RiskEnv

variable (E : RiskEnv)

/-- Nosal and Rocheteau (2011), p. 296: the probability `π_L = 1 − π_H` of the low dividend. -/
def πL : ℝ := 1 - E.πH

/-- Nosal and Rocheteau (2011), p. 296: the expected dividend `κ̄ = π_H κ_H + π_L κ_L`. -/
def κbar : ℝ := E.πH * E.κH + E.πL * E.κL

/-- Nosal and Rocheteau (2011), p. 297: the fundamental value `p* = κ̄/r`. -/
noncomputable def pstar : ℝ := E.κbar / E.r

/-- Nosal and Rocheteau (2011), p. 296: `π_L > 0`. -/
theorem πL_pos : 0 < E.πL := by unfold πL; linarith [E.πH_lt_one]

/-- Nosal and Rocheteau (2011), p. 296: `κ_H − κ̄ = π_L(κ_H − κ_L)`. -/
theorem κH_sub_κbar : E.κH - E.κbar = E.πL * (E.κH - E.κL) := by
  unfold κbar πL; ring

/-- Nosal and Rocheteau (2011), p. 296: `κ_L − κ̄ = −π_H(κ_H − κ_L)`. -/
theorem κL_sub_κbar : E.κL - E.κbar = -(E.πH * (E.κH - E.κL)) := by
  unfold κbar πL; ring

/-- Nosal and Rocheteau (2011), p. 299: the deviations of the dividend from its mean average to
zero, `π_H(κ_H − κ̄) + π_L(κ_L − κ̄) = 0`. -/
theorem sum_dev_eq_zero : E.πH * (E.κH - E.κbar) + E.πL * (E.κL - E.κbar) = 0 := by
  unfold κbar πL; ring

/-- Nosal and Rocheteau (2011), p. 296: `κ_L < κ̄ < κ_H`. -/
theorem κL_lt_κbar : E.κL < E.κbar := by
  have := E.κL_sub_κbar
  nlinarith [E.πH_pos, E.κL_lt_κH]

/-- Nosal and Rocheteau (2011), p. 296: `κ̄ < κ_H`. -/
theorem κbar_lt_κH : E.κbar < E.κH := by
  have := E.κH_sub_κbar
  nlinarith [E.πL_pos, E.κL_lt_κH]

/-- Nosal and Rocheteau (2011), p. 296: `κ̄ > 0`. -/
theorem κbar_pos : 0 < E.κbar := lt_of_le_of_lt E.κL_nonneg E.κL_lt_κbar

/-- Nosal and Rocheteau (2011), p. 297: `p* > 0`. -/
theorem pstar_pos : 0 < E.pstar := div_pos E.κbar_pos E.r_pos

/-- Nosal and Rocheteau (2011), p. 297: `r p* = κ̄`. -/
theorem r_mul_pstar : E.r * E.pstar = E.κbar := by
  have := E.r_pos.ne'
  unfold pstar; field_simp

/-- Nosal and Rocheteau (2011), p. 297: `r(p − p*) = rp − κ̄`. -/
theorem r_mul_sub_pstar (p : ℝ) : E.r * (p - E.pstar) = E.r * p - E.κbar := by
  rw [mul_sub, E.r_mul_pstar]

end RiskEnv

variable (E : RiskEnv) (P : DMPrefs)

/-! ### The buyer's problem, (11.17)–(11.19) -/

/-- Nosal and Rocheteau (2011), (11.17) p. 297: with a linear CM value
`W^b(a, z, κ) = a(p + κ) + z + W^b(0, 0, κ)` and take-it-or-leave-it transfers that pay the
seller's cost, `d_{a,s}(p + κ_s) + d_{z,s} = c(q_s)`, the buyer's DM value is
`σ E[u(q_s) − c(q_s)] + a(p + κ̄) + z + E W^b(0, 0, κ)`. -/
theorem Vb_eq_1117 {W : ℝ → ℝ → ℝ → ℝ} {p a z qH qL daH dzH daL dzL : ℝ}
    (hW : ∀ a z κ, W a z κ = a * (p + κ) + z + W 0 0 κ)
    (hH : daH * (p + E.κH) + dzH = P.c qH) (hL : daL * (p + E.κL) + dzL = P.c qL) :
    E.σ * (E.πH * (P.u qH + W (a - daH) (z - dzH) E.κH) +
        E.πL * (P.u qL + W (a - daL) (z - dzL) E.κL)) +
      (1 - E.σ) * (E.πH * W a z E.κH + E.πL * W a z E.κL) =
    E.σ * (E.πH * (P.u qH - P.c qH) + E.πL * (P.u qL - P.c qL)) + a * (p + E.κbar) + z +
      E.πH * W 0 0 E.κH + E.πL * W 0 0 E.κL := by
  rw [hW (a - daH) (z - dzH) E.κH, hW (a - daL) (z - dzL) E.κL, hW a z E.κH, hW a z E.κL]
  unfold RiskEnv.κbar RiskEnv.πL
  linear_combination (-(E.σ * E.πH)) * hH + (-(E.σ * (1 - E.πH))) * hL

/-- Nosal and Rocheteau (2011), p. 297: the buyer's portfolio objective of the CM problem,
`−iz − ar(p − p*) + σ[π_H S(a(p + κ_H) + z) + π_L S(a(p + κ_L) + z)]`, with the
take-it-or-leave-it surplus `S = u(q) − c(q)` (`tS`). -/
noncomputable def obj (i p a z : ℝ) : ℝ :=
  -(i * z) - a * (E.r * (p - E.pstar)) +
    E.σ * (E.πH * tS P (a * (p + E.κH) + z) + E.πL * tS P (a * (p + E.κL) + z))

/-- Nosal and Rocheteau (2011), (11.9) and (11.17), pp. 291 and 297: substituting (11.17) into
the CM problem, `−pa − γz + βV^b(a, z) = β[−iz − ar(p − p*) + σ E S + C]` when
`β(1 + r) = 1` and `γ = β(1 + i)` (i.e. `i = (γ − β)/β`), for any constant `C`; so the CM
choice maximises `obj`. -/
theorem cm_objective_eq {β γ i p a z C : ℝ} (hβ : β * (1 + E.r) = 1) (hγ : γ = β * (1 + i)) :
    -(p * a) - γ * z + β * (E.σ * (E.πH * tS P (a * (p + E.κH) + z) +
      E.πL * tS P (a * (p + E.κL) + z)) + a * (p + E.κbar) + z + C) =
    β * (obj E P i p a z + C) := by
  unfold obj
  rw [E.r_mul_sub_pstar, hγ]
  linear_combination (p * a) * hβ

/-- Nosal and Rocheteau (2011), p. 297 (the problem `max_{a ≥ 0, z ≥ 0}`): `(a, z)` is an optimal
portfolio at nominal rate `i` and asset price `p`. -/
def IsOpt (i p a z : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ z ∧ ∀ a' z' : ℝ, 0 ≤ a' → 0 ≤ z' → obj E P i p a' z' ≤ obj E P i p a z

/-- Nosal and Rocheteau (2011), (11.18) p. 297: the left side of the first-order condition for
real balances, `−i + σ[π_H(M(q_H) − 1) + π_L(M(q_L) − 1)]`, `M = u'/c'`. -/
noncomputable def foc18 (i qH qL : ℝ) : ℝ :=
  -i + E.σ * (E.πH * (ratio P qH - 1) + E.πL * (ratio P qL - 1))

/-- Nosal and Rocheteau (2011), (11.19) p. 297: the left side of the first-order condition for the
asset, `−r(p − p*) + σ[π_H(p + κ_H)(M(q_H) − 1) + π_L(p + κ_L)(M(q_L) − 1)]`. -/
noncomputable def foc19 (p qH qL : ℝ) : ℝ :=
  -(E.r * (p - E.pstar)) +
    E.σ * (E.πH * ((p + E.κH) * (ratio P qH - 1)) + E.πL * ((p + E.κL) * (ratio P qL - 1)))

variable {E P}

/-- Nosal and Rocheteau (2011), p. 17: under `DMPrefs.Smooth`, `M(q*) = u'(q*)/c'(q*) = 1`. -/
theorem ratio_qstar (hS : P.Smooth) : ratio P P.qstar = 1 := by
  rw [ratio, hS.deriv_u_qstar, div_self (hS.deriv_c_pos P.qstar_pos).ne']

/-- Nosal and Rocheteau (2011), p. 298 ("`u'(q_H)/c'(q_H) − 1 ≥ 0`"): under `DMPrefs.Smooth`,
`M(q) ≥ 1` for `0 < q ≤ q*`. -/
theorem one_le_ratio (hS : P.Smooth) {q : ℝ} (hq0 : 0 < q) (hq : q ≤ P.qstar) :
    1 ≤ ratio P q := by
  rcases hq.lt_or_eq with h | h
  · exact (one_lt_ratio hS hq0 h).le
  · rw [h, ratio_qstar hS]

/-- Nosal and Rocheteau (2011), (4.9) p. 64, used on p. 297: the take-it-or-leave-it quantity is
positive for positive liquid wealth. -/
theorem tq_pos {y : ℝ} (hy : 0 < y) : 0 < tq P y := by
  rw [tq_eq_min hy.le]
  exact lt_min P.qstar_pos (P.cinv_pos hy)

/-- Nosal and Rocheteau (2011), (4.9) p. 64: the take-it-or-leave-it quantity is nondecreasing in
liquid wealth. -/
theorem tq_mono {y y' : ℝ} (hy : 0 ≤ y) (hyy : y ≤ y') : tq P y ≤ tq P y' := by
  rw [tq_eq_min hy, tq_eq_min (hy.trans hyy)]
  exact min_le_min le_rfl (P.cinv_strictMonoOn.monotoneOn hy (hy.trans hyy) hyy)

/-- Nosal and Rocheteau (2011), p. 297 ("if `a(p + κ_L) + z < c(q*)`, then `q_L < q_H`"): if
`0 ≤ y < y'` and `y < c(q*)`, then `q(y) < q(y')`. -/
theorem tq_lt {y y' : ℝ} (hy : 0 ≤ y) (hyy : y < y') (hys : y < P.c P.qstar) :
    tq P y < tq P y' := by
  rw [tq_of_lt hys]
  by_cases h : P.c P.qstar ≤ y'
  · rw [tq_of_le h]
    exact (P.cinv_lt_iff hy P.qstar_pos.le).mpr hys
  · push Not at h
    rw [tq_of_lt h]
    exact P.cinv_strictMonoOn hy (hy.trans hyy.le) hyy

/-- Nosal and Rocheteau (2011), (4.9) p. 64: `q(y) = q*` iff `y ≥ c(q*)` (for `y ≥ 0`). -/
theorem tq_eq_qstar_iff {y : ℝ} (hy : 0 ≤ y) : tq P y = P.qstar ↔ P.c P.qstar ≤ y := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rw [tq_of_lt hlt] at h
    have := (P.cinv_lt_iff hy P.qstar_pos.le).mpr hlt
    linarith
  · exact tq_of_le

/-- Nosal and Rocheteau (2011), (4.14) p. 67 extended to all `y > 0`: under `DMPrefs.Smooth`, the
take-it-or-leave-it surplus `S` has derivative `M(q(y)) − 1` at every `y > 0` (`0` from
`c(q*)` on, including the kink, since `u'(q*) = c'(q*)`). -/
theorem hasDerivAt_tS_pos (hS : P.Smooth) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (tS P) (ratio P (tq P y) - 1) y := by
  have hz := zbar_pos P
  rcases lt_trichotomy y (P.c P.qstar) with h | h | h
  · rw [tq_of_lt h, ratio]
    exact hasDerivAt_tS hS hy h
  · rw [tq_of_le h.ge, ratio_qstar hS, sub_self]
    have hL : HasDerivWithinAt (tS P) 0 (Set.Iic (P.c P.qstar)) (P.c P.qstar) := by
      refine (hasDerivAt_g_zbar hS).hasDerivWithinAt.congr_of_eventuallyEq ?_
        (tS_eq_g hz.le le_rfl)
      filter_upwards [Ioc_mem_nhdsLE hz] with x hx
      exact tS_eq_g hx.1.le hx.2
    have hR : HasDerivWithinAt (tS P) 0 (Set.Ici (P.c P.qstar)) (P.c P.qstar) := by
      refine (hasDerivAt_const (P.c P.qstar) (P.surplus P.qstar)).hasDerivWithinAt.congr
        (fun x hx => tS_of_le hx) (tS_of_le le_rfl)
    have hU := hL.union hR
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hU
    rw [h]; exact hU
  · rw [tq_of_le h.le, ratio_qstar hS, sub_self]
    refine (hasDerivAt_const y (P.surplus P.qstar)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact tS_of_le (le_of_lt hx)

/-- Nosal and Rocheteau (2011), p. 297 ("first-order (necessary and sufficient) conditions"),
the concavity behind sufficiency: under `DMPrefs.Smooth`, for `y > 0` and `y' ≥ 0`,
`S(y') ≤ S(y) + (M(q(y)) − 1)(y' − y)`. -/
theorem tS_le_add_mul (hS : P.Smooth) {y y' : ℝ} (hy : 0 < y) (hy' : 0 ≤ y') :
    tS P y' ≤ tS P y + (ratio P (tq P y) - 1) * (y' - y) := by
  have hd := hasDerivAt_tS_pos hS hy
  have hc := tS_concaveOn (P := P)
  rcases lt_trichotomy y' y with h | h | h
  · have hs := hc.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hy') (Set.mem_Ici.mpr hy.le) h hd
    rw [slope_def_field] at hs
    have := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    nlinarith
  · rw [h]; simp
  · have hs := hc.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hy.le) (Set.mem_Ici.mpr hy') h hd
    rw [slope_def_field] at hs
    have := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    nlinarith

/-- Nosal and Rocheteau (2011), p. 297 (necessity of the first-order conditions), one-dimensional
form: if `f` has derivative `d` at `x` and `f t ≤ f x` for all `t > x`, then `d ≤ 0`. -/
theorem deriv_nonpos_of_right_le {f : ℝ → ℝ} {x d : ℝ} (hd : HasDerivAt f d x)
    (h : ∀ t, x < t → f t ≤ f x) : d ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  have ht' : Tendsto (slope f x) (𝓝[>] x) (𝓝 d) :=
    ht.mono_left (nhdsWithin_mono _ fun t (htx : x < t) => ne_of_gt htx)
  obtain ⟨t, ht1, ht2⟩ := ((ht'.eventually (lt_mem_nhds hpos)).and self_mem_nhdsWithin).exists
  rw [slope_def_field] at ht1
  have hxt : 0 < t - x := sub_pos.mpr ht2
  have h1 : f t - f x ≤ 0 := by linarith [h t ht2]
  have h2 : (f t - f x) / (t - x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hxt.le
  linarith

/-- Nosal and Rocheteau (2011), (11.18) p. 297: the partial derivative of the objective in real
balances is the left side of (11.18), at every portfolio with positive liquid wealth. -/
theorem hasDerivAt_obj_z (hS : P.Smooth) {i p a z : ℝ} (hH : 0 < a * (p + E.κH) + z)
    (hL : 0 < a * (p + E.κL) + z) :
    HasDerivAt (fun z' => obj E P i p a z')
      (foc18 E P i (tq P (a * (p + E.κH) + z)) (tq P (a * (p + E.κL) + z))) z := by
  have h1 : HasDerivAt (fun z' => tS P (a * (p + E.κH) + z'))
      ((ratio P (tq P (a * (p + E.κH) + z)) - 1) * 1) z :=
    (hasDerivAt_tS_pos hS hH).comp z ((hasDerivAt_id z).const_add (a * (p + E.κH)))
  have h2 : HasDerivAt (fun z' => tS P (a * (p + E.κL) + z'))
      ((ratio P (tq P (a * (p + E.κL) + z)) - 1) * 1) z :=
    (hasDerivAt_tS_pos hS hL).comp z ((hasDerivAt_id z).const_add (a * (p + E.κL)))
  have key := (((hasDerivAt_id z).const_mul i).neg.sub_const (a * (E.r * (p - E.pstar)))).add
    (((h1.const_mul E.πH).add (h2.const_mul E.πL)).const_mul E.σ)
  convert key using 1
  · funext z'; simp only [obj, Pi.add_apply, Pi.neg_apply, id]
  · simp only [foc18]; ring

/-- Nosal and Rocheteau (2011), (11.19) p. 297: the partial derivative of the objective in asset
holdings is the left side of (11.19), at every portfolio with positive liquid wealth. -/
theorem hasDerivAt_obj_a (hS : P.Smooth) {i p a z : ℝ} (hH : 0 < a * (p + E.κH) + z)
    (hL : 0 < a * (p + E.κL) + z) :
    HasDerivAt (fun a' => obj E P i p a' z)
      (foc19 E P p (tq P (a * (p + E.κH) + z)) (tq P (a * (p + E.κL) + z))) a := by
  have h1 : HasDerivAt (fun a' => tS P (a' * (p + E.κH) + z))
      ((ratio P (tq P (a * (p + E.κH) + z)) - 1) * (1 * (p + E.κH))) a :=
    (hasDerivAt_tS_pos hS hH).comp a (((hasDerivAt_id a).mul_const (p + E.κH)).add_const z)
  have h2 : HasDerivAt (fun a' => tS P (a' * (p + E.κL) + z))
      ((ratio P (tq P (a * (p + E.κL) + z)) - 1) * (1 * (p + E.κL))) a :=
    (hasDerivAt_tS_pos hS hL).comp a (((hasDerivAt_id a).mul_const (p + E.κL)).add_const z)
  have key := (((hasDerivAt_id a).mul_const (E.r * (p - E.pstar))).const_sub (-(i * z))).add
    (((h1.const_mul E.πH).add (h2.const_mul E.πL)).const_mul E.σ)
  convert key using 1
  · funext a'; simp only [obj, Pi.add_apply, id]
  · simp only [foc19]; ring

/-- Nosal and Rocheteau (2011), (11.18)–(11.19) p. 297 ("The first-order (necessary and
sufficient) conditions"): under `DMPrefs.Smooth`, with `p + κ_L > 0` and positive liquid wealth,
a portfolio `(a, z) ≥ 0` is optimal iff (11.18) holds, with equality if `z > 0`, and (11.19)
holds, with equality if `a > 0`. -/
theorem isOpt_iff_foc (hS : P.Smooth) {i p a z : ℝ} (hp : 0 < p + E.κL) (ha : 0 ≤ a)
    (hz : 0 ≤ z) (hy : 0 < a * (p + E.κL) + z) :
    IsOpt E P i p a z ↔
      (foc18 E P i (tq P (a * (p + E.κH) + z)) (tq P (a * (p + E.κL) + z)) ≤ 0 ∧
        (0 < z → foc18 E P i (tq P (a * (p + E.κH) + z)) (tq P (a * (p + E.κL) + z)) = 0)) ∧
      (foc19 E P p (tq P (a * (p + E.κH) + z)) (tq P (a * (p + E.κL) + z)) ≤ 0 ∧
        (0 < a → foc19 E P p (tq P (a * (p + E.κH) + z)) (tq P (a * (p + E.κL) + z)) = 0)) := by
  have hκ := E.κL_lt_κH
  have hyH : 0 < a * (p + E.κH) + z := by nlinarith
  have hdz := hasDerivAt_obj_z (i := i) hS hyH hy
  have hda := hasDerivAt_obj_a (i := i) hS hyH hy
  constructor
  · rintro ⟨-, -, hopt⟩
    refine ⟨⟨deriv_nonpos_of_right_le hdz fun t ht => hopt a t ha (hz.trans ht.le), fun hz0 => ?_⟩,
      ⟨deriv_nonpos_of_right_le hda fun t ht => hopt t z (ha.trans ht.le) hz, fun ha0 => ?_⟩⟩
    · refine IsLocalMax.hasDerivAt_eq_zero ?_ hdz
      filter_upwards [Ioi_mem_nhds hz0] with t ht
      exact hopt a t ha (le_of_lt ht)
    · refine IsLocalMax.hasDerivAt_eq_zero ?_ hda
      filter_upwards [Ioi_mem_nhds ha0] with t ht
      exact hopt t z (le_of_lt ht) hz
  · rintro ⟨⟨h18, h18z⟩, ⟨h19, h19a⟩⟩
    refine ⟨ha, hz, fun a' z' ha' hz' => ?_⟩
    set F18 := foc18 E P i (tq P (a * (p + E.κH) + z)) (tq P (a * (p + E.κL) + z))
    set F19 := foc19 E P p (tq P (a * (p + E.κH) + z)) (tq P (a * (p + E.κL) + z))
    have hpH : 0 ≤ p + E.κH := by linarith
    have sH := tS_le_add_mul hS hyH (y' := a' * (p + E.κH) + z') (by positivity)
    have sL := tS_le_add_mul hS hy (y' := a' * (p + E.κL) + z') (by positivity)
    have e : obj E P i p a' z' - obj E P i p a z - ((z' - z) * F18 + (a' - a) * F19) =
        E.σ * E.πH * (tS P (a' * (p + E.κH) + z') - tS P (a * (p + E.κH) + z) -
          (ratio P (tq P (a * (p + E.κH) + z)) - 1) *
            (a' * (p + E.κH) + z' - (a * (p + E.κH) + z))) +
        E.σ * E.πL * (tS P (a' * (p + E.κL) + z') - tS P (a * (p + E.κL) + z) -
          (ratio P (tq P (a * (p + E.κL) + z)) - 1) *
            (a' * (p + E.κL) + z' - (a * (p + E.κL) + z))) := by
      simp only [F18, F19, obj, foc18, foc19]; ring
    have w1 : 0 ≤ E.σ * E.πH := mul_nonneg E.σ_pos.le E.πH_pos.le
    have w2 : 0 ≤ E.σ * E.πL := mul_nonneg E.σ_pos.le E.πL_pos.le
    have t1 := mul_nonpos_of_nonneg_of_nonpos w1 (by linarith : tS P (a' * (p + E.κH) + z') -
      tS P (a * (p + E.κH) + z) - (ratio P (tq P (a * (p + E.κH) + z)) - 1) *
        (a' * (p + E.κH) + z' - (a * (p + E.κH) + z)) ≤ 0)
    have t2 := mul_nonpos_of_nonneg_of_nonpos w2 (by linarith : tS P (a' * (p + E.κL) + z') -
      tS P (a * (p + E.κL) + z) - (ratio P (tq P (a * (p + E.κL) + z)) - 1) *
        (a' * (p + E.κL) + z' - (a * (p + E.κL) + z)) ≤ 0)
    have hzz : (z' - z) * F18 ≤ 0 := by
      rcases hz.lt_or_eq with h | h
      · rw [h18z h, mul_zero]
      · rw [← h, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos hz' h18
    have haa : (a' - a) * F19 ≤ 0 := by
      rcases ha.lt_or_eq with h | h
      · rw [h19a h, mul_zero]
      · rw [← h, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos ha' h19
    linarith

/-! ### Equilibrium: (11.20), (11.21) and the bound on `i` -/

/-- Nosal and Rocheteau (2011), p. 297 ("In any equilibrium ... (11.19) must hold at
equality"): if the supply `A > 0` is held optimally, (11.19) binds. -/
theorem foc19_eq_zero (hS : P.Smooth) {i p A z : ℝ} (hopt : IsOpt E P i p A z) (hA : 0 < A)
    (hp : 0 < p + E.κL) :
    foc19 E P p (tq P (A * (p + E.κH) + z)) (tq P (A * (p + E.κL) + z)) = 0 := by
  have hy : 0 < A * (p + E.κL) + z := by nlinarith [hopt.2.1]
  exact ((isOpt_iff_foc hS hp hA.le hopt.2.1 hy).mp hopt).2.2 hA

/-- Nosal and Rocheteau (2011), p. 297 ((11.18) "holds at equality if `z > 0`"): in a monetary
equilibrium, `i = σ[π_H(M(q_H) − 1) + π_L(M(q_L) − 1)]`. -/
theorem foc18_eq_zero (hS : P.Smooth) {i p A z : ℝ} (hopt : IsOpt E P i p A z) (hz : 0 < z)
    (hp : 0 < p + E.κL) :
    foc18 E P i (tq P (A * (p + E.κH) + z)) (tq P (A * (p + E.κL) + z)) = 0 := by
  have hy : 0 < A * (p + E.κL) + z := by nlinarith [hopt.1]
  exact ((isOpt_iff_foc hS hp hopt.1 hz.le hy).mp hopt).1.2 hz

/-- Nosal and Rocheteau (2011), (11.20) p. 297: in equilibrium (`A > 0` held),
`p = p* + (σ/r)[π_H(p + κ_H)(M(q_H) − 1) + π_L(p + κ_L)(M(q_L) − 1)]`. -/
theorem price_eq_1120 (hS : P.Smooth) {i p A z : ℝ} (hopt : IsOpt E P i p A z) (hA : 0 < A)
    (hp : 0 < p + E.κL) :
    p = E.pstar + E.σ / E.r *
      (E.πH * ((p + E.κH) * (ratio P (tq P (A * (p + E.κH) + z)) - 1)) +
        E.πL * ((p + E.κL) * (ratio P (tq P (A * (p + E.κL) + z)) - 1))) := by
  have h := foc19_eq_zero hS hopt hA hp
  unfold foc19 at h
  have hr := E.r_pos.ne'
  have hX : E.r * (p - E.pstar) = E.σ *
      (E.πH * ((p + E.κH) * (ratio P (tq P (A * (p + E.κH) + z)) - 1)) +
        E.πL * ((p + E.κL) * (ratio P (tq P (A * (p + E.κL) + z)) - 1))) := by linarith
  rw [div_mul_eq_mul_div, ← hX, mul_div_cancel_left₀ _ hr]
  ring

/-- Nosal and Rocheteau (2011), p. 298 ("From the pricing equation (11.20) this implies that
`p = p*`, and from (11.18) fiat money will not be valued for any `i > 0`"): in an equilibrium with
`q_H = q_L = q*`, `p = p*`, and `z = 0` if `i > 0`. -/
theorem efficient_price_eq (hS : P.Smooth) {i p A z : ℝ} (hopt : IsOpt E P i p A z)
    (hA : 0 < A) (hp : 0 < p + E.κL) (hH : tq P (A * (p + E.κH) + z) = P.qstar)
    (hL : tq P (A * (p + E.κL) + z) = P.qstar) : p = E.pstar ∧ (0 < i → z = 0) := by
  have h19 := foc19_eq_zero hS hopt hA hp
  unfold foc19 at h19
  rw [hH, hL, ratio_qstar hS] at h19
  refine ⟨?_, fun hi => ?_⟩
  · have hr := E.r_pos
    have : E.r * (p - E.pstar) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  · by_contra hz
    have hz0 : 0 < z := lt_of_le_of_ne hopt.2.1 (Ne.symm hz)
    have h18 := foc18_eq_zero hS hopt hz0 hp
    unfold foc18 at h18
    rw [hH, hL, ratio_qstar hS] at h18
    linarith

/-- Nosal and Rocheteau (2011), (11.21) p. 298 (sufficiency): if `A(p* + κ_L) ≥ c(q*)`, then for
every `i ≥ 0` holding the supply `A > 0` and no money at `p = p*` is optimal, and
`q_H = q_L = q*`: the efficient allocation is an equilibrium without fiat money. -/
theorem isOpt_of_1121 (hS : P.Smooth) {i A : ℝ} (hi : 0 ≤ i) (hA : 0 < A)
    (h : P.c P.qstar ≤ A * (E.pstar + E.κL)) :
    IsOpt E P i E.pstar A 0 ∧ tq P (A * (E.pstar + E.κH) + 0) = P.qstar ∧
      tq P (A * (E.pstar + E.κL) + 0) = P.qstar := by
  have hp : 0 < E.pstar + E.κL := by linarith [E.pstar_pos, E.κL_nonneg]
  have hκ := E.κL_lt_κH
  have hyL : P.c P.qstar ≤ A * (E.pstar + E.κL) + 0 := by linarith
  have hyH : P.c P.qstar ≤ A * (E.pstar + E.κH) + 0 := by nlinarith
  have qL := tq_of_le hyL
  have qH := tq_of_le hyH
  refine ⟨(isOpt_iff_foc hS hp hA.le le_rfl (by positivity)).mpr ?_, qH, qL⟩
  unfold foc18 foc19
  rw [qH, qL, ratio_qstar hS]
  refine ⟨⟨by linarith, fun h0 => absurd h0 (lt_irrefl 0)⟩, ⟨by simp, fun _ => by simp⟩⟩

/-- Nosal and Rocheteau (2011), (11.21) p. 298 (necessity for `i > 0`, which the book leaves
open): if `i > 0` and an equilibrium attains `q_L = q*`, then `A(p* + κ_L) ≥ c(q*)` (and
`p = p*`, `z = 0`, `q_H = q*`). -/
theorem necessary_1121 (hS : P.Smooth) {i p A z : ℝ} (hi : 0 < i) (hopt : IsOpt E P i p A z)
    (hA : 0 < A) (hp : 0 < p + E.κL) (hL : tq P (A * (p + E.κL) + z) = P.qstar) :
    P.c P.qstar ≤ A * (E.pstar + E.κL) ∧ p = E.pstar ∧ z = 0 ∧
      tq P (A * (p + E.κH) + z) = P.qstar := by
  have hz := hopt.2.1
  have hκ := E.κL_lt_κH
  have hyL := (tq_eq_qstar_iff (by positivity)).mp hL
  have hyH : P.c P.qstar ≤ A * (p + E.κH) + z := by nlinarith
  have hH := tq_of_le hyH
  obtain ⟨hpp, hz0⟩ := efficient_price_eq hS hopt hA hp hH hL
  have hz0 := hz0 hi
  refine ⟨?_, hpp, hz0, hH⟩
  rw [hpp, hz0, add_zero] at hyL
  exact hyL

/-- Nosal and Rocheteau (2011), (11.21) p. 298: at `i = 0`, condition (11.21) is not necessary:
for every `A > 0`, `p = p*` with real balances `z = c(q*)` is an equilibrium with
`q_H = q_L = q*`. -/
theorem isOpt_at_zero (hS : P.Smooth) {A : ℝ} (hA : 0 < A) :
    IsOpt E P 0 E.pstar A (P.c P.qstar) ∧ tq P (A * (E.pstar + E.κL) + P.c P.qstar) = P.qstar ∧
      tq P (A * (E.pstar + E.κH) + P.c P.qstar) = P.qstar := by
  have hp : 0 < E.pstar + E.κL := by linarith [E.pstar_pos, E.κL_nonneg]
  have hz := zbar_pos P
  have hκ := E.κL_lt_κH
  have hyL : P.c P.qstar ≤ A * (E.pstar + E.κL) + P.c P.qstar := by nlinarith
  have hyH : P.c P.qstar ≤ A * (E.pstar + E.κH) + P.c P.qstar := by nlinarith
  have qL := tq_of_le hyL
  have qH := tq_of_le hyH
  refine ⟨(isOpt_iff_foc hS hp hA.le hz.le (by positivity)).mpr ?_, qL, qH⟩
  unfold foc18 foc19
  rw [qH, qL, ratio_qstar hS]
  refine ⟨⟨by simp, fun _ => by simp⟩, ⟨by simp, fun _ => by simp⟩⟩

/-- Nosal and Rocheteau (2011), (11.21) p. 298, counterexample to necessity at `i = 0`: there is
a supply `A > 0` with `A(p* + κ_L) < c(q*)` (condition (11.21) fails) and an equilibrium with
`q_L = q* `. -/
theorem not_necessary_1121_at_zero (hS : P.Smooth) :
    ∃ A z : ℝ, 0 < A ∧ A * (E.pstar + E.κL) < P.c P.qstar ∧ IsOpt E P 0 E.pstar A z ∧
      tq P (A * (E.pstar + E.κL) + z) = P.qstar := by
  have hp : 0 < E.pstar + E.κL := by linarith [E.pstar_pos, E.κL_nonneg]
  have hz := zbar_pos P
  refine ⟨P.c P.qstar / (2 * (E.pstar + E.κL)), P.c P.qstar, by positivity, ?_,
    (isOpt_at_zero hS (by positivity)).1, (isOpt_at_zero hS (by positivity)).2.1⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 298 ("If condition (11.21) fails to hold and `i > 0`, then
`q_L < q*`, and the price of the asset will rise above its fundamental value"). -/
theorem premium_of_not_1121 (hS : P.Smooth) {i p A z : ℝ} (hi : 0 < i)
    (hopt : IsOpt E P i p A z) (hA : 0 < A) (hp : 0 < p)
    (h : A * (E.pstar + E.κL) < P.c P.qstar) :
    tq P (A * (p + E.κL) + z) < P.qstar ∧ E.pstar < p := by
  have hpL : 0 < p + E.κL := by linarith [E.κL_nonneg]
  have hz := hopt.2.1
  have hκ := E.κL_lt_κH
  have hyL : 0 < A * (p + E.κL) + z := by positivity
  have hyH : A * (p + E.κL) + z ≤ A * (p + E.κH) + z := by nlinarith
  have hlt : tq P (A * (p + E.κL) + z) < P.qstar := by
    rcases (tq_le_qstar hyL.le).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (necessary_1121 hS hi hopt hA hpL h').1 (not_le.mpr h)
  refine ⟨hlt, ?_⟩
  have h19 := foc19_eq_zero hS hopt hA hpL
  unfold foc19 at h19
  have hM := one_lt_ratio hS (tq_pos hyL) hlt
  have hMH := one_le_ratio hS (tq_pos (hyL.trans_le hyH)) (tq_le_qstar (hyL.le.trans hyH))
  have t1 : 0 ≤ E.πH * ((p + E.κH) * (ratio P (tq P (A * (p + E.κH) + z)) - 1)) :=
    mul_nonneg E.πH_pos.le (mul_nonneg (by linarith) (by linarith))
  have t2 : 0 < E.πL * ((p + E.κL) * (ratio P (tq P (A * (p + E.κL) + z)) - 1)) :=
    mul_pos E.πL_pos (mul_pos hpL (by linarith))
  have : 0 < E.r * (p - E.pstar) := by nlinarith [E.σ_pos]
  have := (pos_iff_pos_of_mul_pos this).mp E.r_pos
  linarith

/-- Nosal and Rocheteau (2011), p. 298 ("In any monetary equilibrium, (11.18) and (11.19) imply
that `i ≤ (p − p*)/(p + κ_L) r < r`"): with `z > 0`, `A > 0` held and `p > 0`. -/
theorem monetary_rate_bound (hS : P.Smooth) {i p A z : ℝ} (hopt : IsOpt E P i p A z)
    (hz : 0 < z) (hA : 0 < A) (hp : 0 < p) :
    i ≤ E.r * (p - E.pstar) / (p + E.κL) ∧ E.r * (p - E.pstar) / (p + E.κL) < E.r ∧
      i < E.r := by
  have hpL : 0 < p + E.κL := by linarith [E.κL_nonneg]
  have hκ := E.κL_lt_κH
  have hyL : 0 < A * (p + E.κL) + z := by positivity
  have hyH : A * (p + E.κL) + z ≤ A * (p + E.κH) + z := by nlinarith
  have h18 := foc18_eq_zero hS hopt hz hpL
  have h19 := foc19_eq_zero hS hopt hA hpL
  unfold foc18 at h18
  unfold foc19 at h19
  have hML := one_le_ratio hS (tq_pos hyL) (tq_le_qstar hyL.le)
  have hMH := one_le_ratio hS (tq_pos (hyL.trans_le hyH)) (tq_le_qstar (hyL.le.trans hyH))
  have k1 : (p + E.κL) * (ratio P (tq P (A * (p + E.κH) + z)) - 1) ≤
      (p + E.κH) * (ratio P (tq P (A * (p + E.κH) + z)) - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have k2 : E.σ * (E.πH * ((p + E.κL) * (ratio P (tq P (A * (p + E.κH) + z)) - 1))) ≤
      E.σ * (E.πH * ((p + E.κH) * (ratio P (tq P (A * (p + E.κH) + z)) - 1))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k1 E.πH_pos.le) E.σ_pos.le
  have hb1 : i ≤ E.r * (p - E.pstar) / (p + E.κL) := by
    rw [le_div_iff₀ hpL]
    nlinarith
  have hb2 : E.r * (p - E.pstar) / (p + E.κL) < E.r := by
    rw [div_lt_iff₀ hpL]
    nlinarith [E.pstar_pos, E.r_pos, E.κL_nonneg]
  exact ⟨hb1, hb2, hb1.trans_lt hb2⟩

/-- Nosal and Rocheteau (2011), p. 298 ("any monetary equilibrium will be characterized by a
negative inflation rate"): with `γ = (1 + i)/(1 + r)`, `γ < 1` iff `i < r`. -/
theorem gamma_lt_one_iff {i r : ℝ} (hr : 0 < 1 + r) : (1 + i) / (1 + r) < 1 ↔ i < r := by
  rw [div_lt_one hr]; constructor <;> intro h <;> linarith

/-! ### The covariance `ρ` and the price (11.22)–(11.23), appendix (11.52)–(11.54) -/

variable (E P) in
/-- Nosal and Rocheteau (2011), (11.22) p. 298: the covariance between the value of the asset and
the marginal return of wealth in the DM,
`ρ = π_H(κ_H − κ̄)(M(q_H) − M̄) + π_L(κ_L − κ̄)(M(q_L) − M̄)`, `M̄ = π_H M(q_H) + π_L M(q_L)`. -/
noncomputable def rho (qH qL : ℝ) : ℝ :=
  E.πH * (E.κH - E.κbar) * (ratio P qH - (E.πH * ratio P qH + E.πL * ratio P qL)) +
    E.πL * (E.κL - E.κbar) * (ratio P qL - (E.πH * ratio P qH + E.πL * ratio P qL))

/-- Nosal and Rocheteau (2011), p. 299: `ρ = π_H(κ_H − κ̄)(M(q_H) − M(q_L))
= π_H π_L (κ_H − κ_L)(M(q_H) − M(q_L))`. -/
theorem rho_eq (qH qL : ℝ) :
    rho E P qH qL = E.πH * (E.κH - E.κbar) * (ratio P qH - ratio P qL) ∧
      rho E P qH qL = E.πH * E.πL * (E.κH - E.κL) * (ratio P qH - ratio P qL) := by
  unfold rho RiskEnv.κbar RiskEnv.πL
  constructor <;> ring

/-- Nosal and Rocheteau (2011), appendix p. 315 ("the `ρ` given by (11.22) is identical to the
above bracketed term"): `ρ = π_H(κ_H − κ̄)(M(q_H) − 1) + π_L(κ_L − κ̄)(M(q_L) − 1)`. -/
theorem rho_eq_bracket (qH qL : ℝ) :
    rho E P qH qL = E.πH * (E.κH - E.κbar) * (ratio P qH - 1) +
      E.πL * (E.κL - E.κbar) * (ratio P qL - 1) := by
  unfold rho RiskEnv.κbar RiskEnv.πL
  ring

/-- Nosal and Rocheteau (2011), p. 299: under `DMPrefs.Smooth`, for `q_H, q_L > 0`, `ρ < 0` iff
`q_L < q_H` (the book proves the "if" direction). -/
theorem rho_neg_iff (hS : P.Smooth) {qH qL : ℝ} (hH : 0 < qH) (hL : 0 < qL) :
    rho E P qH qL < 0 ↔ qL < qH := by
  rw [(rho_eq qH qL).2]
  have hc : 0 < E.πH * E.πL * (E.κH - E.κL) :=
    mul_pos (mul_pos E.πH_pos E.πL_pos) (sub_pos.mpr E.κL_lt_κH)
  have hA : ratio P qH < ratio P qL ↔ qL < qH := (ratio_strictAntiOn hS).lt_iff_gt hH hL
  constructor
  · intro h; apply hA.mp; by_contra h'; push Not at h'; nlinarith
  · intro h; have := hA.mpr h; nlinarith

/-- Nosal and Rocheteau (2011), p. 300: `ρ = 0` when `q_H = q_L` (e.g. both `q*`). -/
theorem rho_self (q : ℝ) : rho E P q q = 0 := by
  rw [(rho_eq q q).1, sub_self, mul_zero]

/-- Nosal and Rocheteau (2011), (11.53) p. 314: if (11.19) binds, `r(p − p*) = (p + κ̄)σ[π_H(M_H −
1) + π_L(M_L − 1)] + σ[π_H(κ_H − κ̄)(M_H − 1) + π_L(κ_L − κ̄)(M_L − 1)]`. -/
theorem eq_1153 {p qH qL : ℝ} (h19 : foc19 E P p qH qL = 0) :
    E.r * (p - E.pstar) =
      (p + E.κbar) * (E.σ * (E.πH * (ratio P qH - 1) + E.πL * (ratio P qL - 1))) +
      E.σ * (E.πH * (E.κH - E.κbar) * (ratio P qH - 1) +
        E.πL * (E.κL - E.κbar) * (ratio P qL - 1)) := by
  unfold foc19 at h19
  linear_combination (-1 : ℝ) * h19

/-- Nosal and Rocheteau (2011), (11.52) and (11.54) pp. 314–315: if (11.18) and (11.19) bind,
`r(p − p*) = i(p + κ̄) + σ[π_H(κ_H − κ̄)(M_H − 1) + π_L(κ_L − κ̄)(M_L − 1)]`. -/
theorem eq_1154 {i p qH qL : ℝ} (h18 : foc18 E P i qH qL = 0) (h19 : foc19 E P p qH qL = 0) :
    E.r * (p - E.pstar) = i * (p + E.κbar) +
      E.σ * (E.πH * (E.κH - E.κbar) * (ratio P qH - 1) +
        E.πL * (E.κL - E.κbar) * (ratio P qL - 1)) := by
  unfold foc18 at h18
  unfold foc19 at h19
  linear_combination (p + E.κbar) * h18 - h19

/-- Nosal and Rocheteau (2011), appendix pp. 314–315 (the rearrangement leading to (11.23)): if
(11.19) binds, `p(r − i) − [(1 + i)κ̄ + σρ] = (p + κ̄) × (left side of (11.18))`. -/
theorem price_identity {i p qH qL : ℝ} (h19 : foc19 E P p qH qL = 0) :
    p * (E.r - i) - ((1 + i) * E.κbar + E.σ * rho E P qH qL) =
      (p + E.κbar) * foc18 E P i qH qL := by
  rw [rho_eq_bracket]
  unfold foc19 at h19
  unfold foc18
  linear_combination (-1 : ℝ) * h19 + E.r_mul_pstar

/-- Nosal and Rocheteau (2011), (11.23) p. 298, with the hypothesis the book uses implicitly:
given (11.19) at equality and `p + κ̄ ≠ 0`, the price formula `p(r − i) = (1 + i)κ̄ + σρ` holds
iff (11.18) holds at equality (a monetary equilibrium). -/
theorem price_1123_iff {i p qH qL : ℝ} (h19 : foc19 E P p qH qL = 0) (hne : p + E.κbar ≠ 0) :
    p * (E.r - i) = (1 + i) * E.κbar + E.σ * rho E P qH qL ↔ foc18 E P i qH qL = 0 := by
  have key := price_identity (i := i) h19
  constructor
  · intro h
    rw [h, sub_self] at key
    exact (mul_eq_zero.mp key.symm).resolve_left hne
  · intro h
    rw [h, mul_zero] at key
    linarith

/-- Nosal and Rocheteau (2011), (11.23) p. 298: if (11.18) and (11.19) bind and `r ≠ i`,
`p = ((1 + i)κ̄ + σρ)/(r − i)`. -/
theorem price_1123 {i p qH qL : ℝ} (h18 : foc18 E P i qH qL = 0) (h19 : foc19 E P p qH qL = 0)
    (hri : E.r ≠ i) : p = ((1 + i) * E.κbar + E.σ * rho E P qH qL) / (E.r - i) := by
  have key := price_identity (i := i) h19
  rw [h18, mul_zero] at key
  rw [eq_div_iff (sub_ne_zero.mpr hri)]
  linarith

/-- Nosal and Rocheteau (2011), (11.24) p. 299: if `p(r − i) = (1 + i)κ̄ + σρ =: D ≠ 0` and
`p ≠ 0`, the gross return `R_a = (p + κ̄)/p` equals `((1 + r)κ̄ + σρ)/D`, which equals
`γ⁻¹[1 + (γ − 1)σρ/D]` with `γ = (1 + i)/(1 + r)` (`1 + r, 1 + i > 0`). -/
theorem return_eq_1124 {i p ρ : ℝ} (hp : p ≠ 0) (hr1 : 0 < 1 + E.r) (hi1 : 0 < 1 + i)
    (h : p * (E.r - i) = (1 + i) * E.κbar + E.σ * ρ) (hD : (1 + i) * E.κbar + E.σ * ρ ≠ 0) :
    (p + E.κbar) / p = ((1 + E.r) * E.κbar + E.σ * ρ) / ((1 + i) * E.κbar + E.σ * ρ) ∧
      ((1 + E.r) * E.κbar + E.σ * ρ) / ((1 + i) * E.κbar + E.σ * ρ) =
        ((1 + i) / (1 + E.r))⁻¹ *
          (1 + ((1 + i) / (1 + E.r) - 1) * E.σ * ρ / ((1 + i) * E.κbar + E.σ * ρ)) := by
  constructor
  · rw [div_eq_div_iff hp hD]
    linear_combination (-E.κbar) * h
  · have := hr1.ne'
    have := hi1.ne'
    rw [show (1 + E.r) * E.κbar + E.σ * ρ = ((1 + i) * E.κbar + E.σ * ρ) + (E.r - i) * E.κbar by
      ring]
    generalize hDd : (1 + i) * E.κbar + E.σ * ρ = D at hD ⊢
    field_simp
    linear_combination (E.r - i) * hDd

/-- Nosal and Rocheteau (2011), (11.24)–(11.25) p. 299: for `0 < γ < 1`, `σ > 0` and `D > 0`,
`γ⁻¹[1 + (γ − 1)σρ/D] > γ⁻¹` iff `ρ < 0`: the return differential `R_a − γ⁻¹` has the sign
opposite to the covariance. -/
theorem return_gt_iff {γ ρ D : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1) (hD : 0 < D) :
    γ⁻¹ < γ⁻¹ * (1 + (γ - 1) * E.σ * ρ / D) ↔ ρ < 0 := by
  rw [lt_mul_iff_one_lt_right (inv_pos.mpr hγ0), lt_add_iff_pos_right,
    div_pos_iff_of_pos_right hD]
  have hσ := E.σ_pos
  have hn : (γ - 1) * E.σ < 0 := mul_neg_of_neg_of_pos (by linarith) hσ
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

/-- Nosal and Rocheteau (2011), (11.23) and (11.25), pp. 298–299: in every monetary equilibrium
with `i > 0` (supply `A > 0` held, `z > 0`, `p > 0`): `q_L < q_H`, the covariance is negative,
the price is `((1 + i)κ̄ + σρ)/(r − i)`, and the asset's return exceeds that of money,
`R_a = (p + κ̄)/p > γ⁻¹ = (1 + r)/(1 + i)`. -/
theorem monetary_eq_return_gt (hS : P.Smooth) {i p A z : ℝ} (hopt : IsOpt E P i p A z)
    (hz : 0 < z) (hA : 0 < A) (hp : 0 < p) (hi : 0 < i) :
    tq P (A * (p + E.κL) + z) < tq P (A * (p + E.κH) + z) ∧
      rho E P (tq P (A * (p + E.κH) + z)) (tq P (A * (p + E.κL) + z)) < 0 ∧
      p = ((1 + i) * E.κbar + E.σ * rho E P (tq P (A * (p + E.κH) + z))
        (tq P (A * (p + E.κL) + z))) / (E.r - i) ∧
      (1 + E.r) / (1 + i) < (p + E.κbar) / p := by
  have hpL : 0 < p + E.κL := by linarith [E.κL_nonneg]
  have hκ := E.κL_lt_κH
  have hyL : 0 < A * (p + E.κL) + z := by positivity
  have hyy : A * (p + E.κL) + z < A * (p + E.κH) + z := by nlinarith
  have h18 := foc18_eq_zero hS hopt hz hpL
  have h19 := foc19_eq_zero hS hopt hA hpL
  have hir := (monetary_rate_bound hS hopt hz hA hp).2.2
  have hsat : A * (p + E.κL) + z < P.c P.qstar := by
    by_contra hge
    push Not at hge
    have hL := tq_of_le hge
    have hH := tq_of_le (hge.trans hyy.le)
    unfold foc18 at h18
    rw [hH, hL, ratio_qstar hS] at h18
    linarith
  have hlt := tq_lt hyL.le hyy hsat
  have hρ := (rho_neg_iff (E := E) hS (tq_pos (hyL.trans hyy)) (tq_pos hyL)).mpr hlt
  have hprice := price_1123 h18 h19 hir.ne'
  refine ⟨hlt, hρ, hprice, ?_⟩
  have key : p * (E.r - i) = (1 + i) * E.κbar +
      E.σ * rho E P (tq P (A * (p + E.κH) + z)) (tq P (A * (p + E.κL) + z)) := by
    rw [hprice, div_mul_cancel₀ _ (sub_ne_zero.mpr hir.ne')]
    rw [← hprice]
  rw [div_lt_div_iff₀ (by linarith) hp]
  nlinarith [E.σ_pos]

/-- Nosal and Rocheteau (2011), p. 299 ("the risk-free real asset with a dividend payment equal
to `κ̄` will be more expensive than a risky real asset"): for `r > i`, `σ > 0` and `ρ < 0`,
`((1 + i)κ̄ + σρ)/(r − i) < (1 + i)κ̄/(r − i)`, the latter being (11.15). -/
theorem riskless_price_gt {i ρ : ℝ} (hri : i < E.r) (hρ : ρ < 0) :
    ((1 + i) * E.κbar + E.σ * ρ) / (E.r - i) < (1 + i) * E.κbar / (E.r - i) :=
  div_lt_div_of_pos_right (by nlinarith [E.σ_pos]) (sub_pos.mpr hri)

/-! ### The Friedman-rule limit, p. 300 -/

/-- Nosal and Rocheteau (2011), p. 300 ("as `i → 0`, `q_H → q*` and `q_L → q*`, which implies
that `ρ → 0`"): if for `i → 0⁺` the quantities satisfy (11.18) at equality with
`0 < q_L ≤ q_H ≤ q*`, then `q_L, q_H → q*` and `ρ → 0`. -/
theorem tendsto_of_foc (hS : P.Smooth) {qH qL : ℝ → ℝ}
    (h : ∀ᶠ i in 𝓝[>] (0 : ℝ), foc18 E P i (qH i) (qL i) = 0 ∧ 0 < qL i ∧ qL i ≤ qH i ∧
      qH i ≤ P.qstar) :
    Tendsto qL (𝓝[>] 0) (𝓝 P.qstar) ∧ Tendsto qH (𝓝[>] 0) (𝓝 P.qstar) ∧
      Tendsto (fun i => rho E P (qH i) (qL i)) (𝓝[>] 0) (𝓝 0) := by
  have hσ := E.σ_pos
  have hπL := E.πL_pos
  have hπH := E.πH_pos
  have hL : Tendsto qL (𝓝[>] 0) (𝓝 P.qstar) := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · set m := (max a 0 + P.qstar) / 2 with hm
      have hm0 : 0 < m := by have := le_max_right a 0; linarith [P.qstar_pos]
      have ham : a < m := by have := le_max_left a 0; linarith
      have hmq : m < P.qstar := by
        have : max a 0 < P.qstar := max_lt ha P.qstar_pos
        linarith
      have hδ := one_lt_ratio hS hm0 hmq
      have hε : 0 < E.σ * E.πL * (ratio P m - 1) := by
        have := sub_pos.mpr hδ
        positivity
      filter_upwards [h, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)] with i hi hlt
      obtain ⟨h18, hq0, hqq, hqs⟩ := hi
      by_contra hle
      push Not at hle
      have hle' : qL i ≤ m := hle.trans ham.le
      have hr1 : ratio P m ≤ ratio P (qL i) :=
        (ratio_strictAntiOn hS).antitoneOn hq0 hm0 hle'
      have hr2 := one_le_ratio hS (hq0.trans_le hqq) hqs
      unfold foc18 at h18
      have hi' : i < E.σ * E.πL * (ratio P m - 1) := hlt
      have t1 : 0 ≤ E.σ * (E.πH * (ratio P (qH i) - 1)) :=
        mul_nonneg hσ.le (mul_nonneg hπH.le (by linarith))
      have t2 : E.σ * E.πL * (ratio P m - 1) ≤ E.σ * (E.πL * (ratio P (qL i) - 1)) := by
        have := mul_le_mul_of_nonneg_left (by linarith : ratio P m - 1 ≤ ratio P (qL i) - 1)
          (mul_nonneg hσ.le hπL.le)
        linarith
      linarith
    · filter_upwards [h] with i hi
      exact lt_of_le_of_lt (hi.2.2.1.trans hi.2.2.2) hb
  have hH : Tendsto qH (𝓝[>] 0) (𝓝 P.qstar) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
      (h.mono fun _ hi => hi.2.2.1) (h.mono fun _ hi => hi.2.2.2)
  refine ⟨hL, hH, ?_⟩
  set K := E.πH * (E.κH - E.κL) with hK
  have hK0 : 0 < K := mul_pos hπH (sub_pos.mpr E.κL_lt_κH)
  have hid0 : Tendsto (fun i : ℝ => i) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlow : Tendsto (fun i : ℝ => -(K / E.σ) * i) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid0.const_mul (-(K / E.σ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [h] with i hi
    obtain ⟨h18, hq0, hqq, hqs⟩ := hi
    have hr2 := one_le_ratio hS (hq0.trans_le hqq) hqs
    unfold foc18 at h18
    have hiv : i = E.σ * (E.πH * (ratio P (qH i) - 1) + E.πL * (ratio P (qL i) - 1)) := by
      linarith
    have e : -(K / E.σ) * i =
        -(K * (E.πH * (ratio P (qH i) - 1) + E.πL * (ratio P (qL i) - 1))) := by
      conv_lhs => rw [hiv]
      field_simp
    rw [e, (rho_eq (qH i) (qL i)).2, hK]
    unfold RiskEnv.πL
    nlinarith
  · filter_upwards [h] with i hi
    obtain ⟨-, hq0, hqq, -⟩ := hi
    have hr : ratio P (qH i) ≤ ratio P (qL i) :=
      (ratio_strictAntiOn hS).antitoneOn hq0 (hq0.trans_le hqq) hqq
    rw [(rho_eq (qH i) (qL i)).2]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hπH.le hπL.le) (sub_pos.mpr E.κL_lt_κH).le) (by linarith)

/-- Nosal and Rocheteau (2011), p. 300 ("as `i → 0`, `q_H → q*` and `q_L → q*` ... `ρ → 0` and
`R_a = γ⁻¹ = β⁻¹`"), for any selection of monetary equilibria `(p(i), z(i))` with the supply
`A > 0`: `q_H, q_L → q*`, `ρ → 0`, `p → p*` and `R_a = (p + κ̄)/p → 1 + r = β⁻¹`. -/
theorem tendsto_eq_of_monetary (hS : P.Smooth) {A : ℝ} {p z : ℝ → ℝ} (hA : 0 < A)
    (h : ∀ᶠ i in 𝓝[>] (0 : ℝ), IsOpt E P i (p i) A (z i) ∧ 0 < z i ∧ 0 < p i) :
    Tendsto (fun i => tq P (A * (p i + E.κL) + z i)) (𝓝[>] 0) (𝓝 P.qstar) ∧
      Tendsto (fun i => tq P (A * (p i + E.κH) + z i)) (𝓝[>] 0) (𝓝 P.qstar) ∧
      Tendsto (fun i => rho E P (tq P (A * (p i + E.κH) + z i)) (tq P (A * (p i + E.κL) + z i)))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto p (𝓝[>] 0) (𝓝 E.pstar) ∧
      Tendsto (fun i => (p i + E.κbar) / p i) (𝓝[>] 0) (𝓝 (1 + E.r)) := by
  have hκ := E.κL_lt_κH
  have hfoc : ∀ᶠ i in 𝓝[>] (0 : ℝ),
      foc18 E P i (tq P (A * (p i + E.κH) + z i)) (tq P (A * (p i + E.κL) + z i)) = 0 ∧
      0 < tq P (A * (p i + E.κL) + z i) ∧
      tq P (A * (p i + E.κL) + z i) ≤ tq P (A * (p i + E.κH) + z i) ∧
      tq P (A * (p i + E.κH) + z i) ≤ P.qstar := by
    filter_upwards [h] with i hi
    obtain ⟨hopt, hz, hp⟩ := hi
    have hpL : 0 < p i + E.κL := by linarith [E.κL_nonneg]
    have hyL : 0 < A * (p i + E.κL) + z i := by positivity
    have hyy : A * (p i + E.κL) + z i ≤ A * (p i + E.κH) + z i := by nlinarith
    exact ⟨foc18_eq_zero hS hopt hz hpL, tq_pos hyL, tq_mono hyL.le hyy,
      tq_le_qstar (hyL.le.trans hyy)⟩
  obtain ⟨hL, hH, hρ⟩ := tendsto_of_foc hS hfoc
  have hid : Tendsto (fun i : ℝ => i) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hnum := ((tendsto_const_nhds (x := (1 : ℝ))).add hid |>.mul
    (tendsto_const_nhds (x := E.κbar))).add ((tendsto_const_nhds (x := E.σ)).mul hρ)
  have hden := (tendsto_const_nhds (x := E.r)).sub hid
  have hfrac := hnum.div hden (by simpa using E.r_pos.ne')
  have hlim : ((1 + 0) * E.κbar + E.σ * 0) / (E.r - 0) = E.pstar := by
    simp [RiskEnv.pstar]
  rw [hlim] at hfrac
  have hp : Tendsto p (𝓝[>] 0) (𝓝 E.pstar) := by
    refine hfrac.congr' ?_
    filter_upwards [h] with i hi
    obtain ⟨hopt, hz, hpi⟩ := hi
    have hpL : 0 < p i + E.κL := by linarith [E.κL_nonneg]
    have hir := (monetary_rate_bound hS hopt hz hA hpi).2.2
    exact (price_1123 (foc18_eq_zero hS hopt hz hpL) (foc19_eq_zero hS hopt hA hpL)
      hir.ne').symm
  refine ⟨hL, hH, hρ, hp, ?_⟩
  have hR := (hp.add_const E.κbar).div hp E.pstar_pos.ne'
  have hv : (E.pstar + E.κbar) / E.pstar = 1 + E.r := by
    have := E.r_pos.ne'
    have := E.κbar_pos.ne'
    unfold RiskEnv.pstar
    field_simp
  rwa [hv] at hR

/-! ### Instance: `u = 2√q`, `c = q` -/

/-- Nosal and Rocheteau (2011), §11.3 with numbers: `r = 1`, `σ = 1/3`, `π_H = 1/2`,
`κ_H = 7/36`, `κ_L = 0`. -/
noncomputable def sqrtEnv : RiskEnv where
  r := 1
  σ := 1 / 3
  πH := 1 / 2
  κH := 7 / 36
  κL := 0
  r_pos := one_pos
  σ_pos := by norm_num
  πH_pos := by norm_num
  πH_lt_one := by norm_num
  κL_nonneg := le_rfl
  κL_lt_κH := by norm_num

/-- Nosal and Rocheteau (2011), Ch 9 example `u = 2√q`, `c = q`: `M(q) = u'(q)/c'(q) = 1/√q`
for `q > 0`. -/
theorem sqrt_ratio {q : ℝ} (hq : 0 < q) : ratio NosalRocheteau.Environment.Examples.sqrtLinear q =
    1 / Real.sqrt q := by
  have hd := HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt hq.ne')
  have hu : HasDerivAt NosalRocheteau.Environment.Examples.sqrtLinear.u
      (2 * (1 / (2 * Real.sqrt q))) q := hd
  have hc : HasDerivAt NosalRocheteau.Environment.Examples.sqrtLinear.c 1 q := hasDerivAt_id q
  have hs := (Real.sqrt_pos.mpr hq).ne'
  rw [ratio, hu.deriv, hc.deriv]
  field_simp

/-- Nosal and Rocheteau (2011), §11.3 with `u = 2√q`, `c = q` and `sqrtEnv`: at `i = 1/4`, the
portfolio `A = 1`, `z = 8/81` is optimal at `p = 49/324`: a monetary equilibrium (liquid wealth
`1/4` and `4/9` in the two states). -/
theorem instance_isOpt :
    IsOpt sqrtEnv NosalRocheteau.Environment.Examples.sqrtLinear (1 / 4) (49 / 324) 1 (8 / 81) ∧
      tq NosalRocheteau.Environment.Examples.sqrtLinear (1 * (49 / 324 + sqrtEnv.κL) + 8 / 81) =
        1 / 4 ∧
      tq NosalRocheteau.Environment.Examples.sqrtLinear (1 * (49 / 324 + sqrtEnv.κH) + 8 / 81) =
        4 / 9 := by
  have hc : NosalRocheteau.Environment.Examples.sqrtLinear.c
      NosalRocheteau.Environment.Examples.sqrtLinear.qstar = 1 :=
    NosalRocheteau.Environment.Examples.sqrtLinear_qstar
  have hyL : (1 : ℝ) * (49 / 324 + sqrtEnv.κL) + 8 / 81 = 1 / 4 := by
    norm_num [sqrtEnv]
  have hyH : (1 : ℝ) * (49 / 324 + sqrtEnv.κH) + 8 / 81 = 4 / 9 := by
    norm_num [sqrtEnv]
  have tL : tq NosalRocheteau.Environment.Examples.sqrtLinear (1 / 4) = 1 / 4 := by
    rw [tq_of_lt (by rw [hc]; norm_num)]
    exact NosalRocheteau.Environment.Examples.sqrtLinear.cinv_c (q := 1 / 4) (by norm_num)
  have tH : tq NosalRocheteau.Environment.Examples.sqrtLinear (4 / 9) = 4 / 9 := by
    rw [tq_of_lt (by rw [hc]; norm_num)]
    exact NosalRocheteau.Environment.Examples.sqrtLinear.cinv_c (q := 4 / 9) (by norm_num)
  have rL : ratio NosalRocheteau.Environment.Examples.sqrtLinear (1 / 4) = 2 := by
    rw [sqrt_ratio (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have rH : ratio NosalRocheteau.Environment.Examples.sqrtLinear (4 / 9) = 3 / 2 := by
    rw [sqrt_ratio (by norm_num), show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨?_, by rw [hyL, tL], by rw [hyH, tH]⟩
  refine (isOpt_iff_foc NosalRocheteau.Environment.Examples.sqrtLinear_smooth
    (by norm_num [sqrtEnv]) zero_le_one (by norm_num) (by rw [hyL]; norm_num)).mpr ?_
  rw [hyL, hyH, tL, tH]
  unfold foc18 foc19
  rw [rL, rH]
  norm_num [sqrtEnv, RiskEnv.pstar, RiskEnv.κbar, RiskEnv.πL]

/-- Nosal and Rocheteau (2011), (11.22) p. 298 in the instance: `ρ = −7/288 < 0`. -/
theorem instance_rho :
    rho sqrtEnv NosalRocheteau.Environment.Examples.sqrtLinear (4 / 9) (1 / 4) = -7 / 288 := by
  rw [(rho_eq _ _).2, sqrt_ratio (by norm_num), sqrt_ratio (by norm_num),
    show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  norm_num [sqrtEnv, RiskEnv.πL]

/-- Nosal and Rocheteau (2011), (11.23)–(11.25) pp. 298–299 in the instance:
`p = ((1 + i)κ̄ + σρ)/(r − i) = 49/324`, and `R_a = 1 + κ̄/p = 81/49 > γ⁻¹ = 8/5`. -/
theorem instance_return_gt :
    ((1 + 1 / 4) * sqrtEnv.κbar + sqrtEnv.σ * (-7 / 288)) / (sqrtEnv.r - 1 / 4) =
        (49 / 324 : ℝ) ∧
      (1 + sqrtEnv.r) / (1 + 1 / 4) < (49 / 324 + sqrtEnv.κbar) / (49 / 324) := by
  norm_num [sqrtEnv, RiskEnv.κbar, RiskEnv.πL]

end NosalRocheteau.AssetPrices.RiskLiquidity
