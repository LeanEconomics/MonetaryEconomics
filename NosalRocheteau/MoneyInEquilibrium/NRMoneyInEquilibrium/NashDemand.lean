/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.NashLiquidity
import NRMoneyInEquilibrium.PortfolioSurplus

/-!
# Money demand under generalised Nash bargaining: nonmonotonicity

Nosal and Rocheteau (2011), Chapter 4, Section 4.2.2, pp. 80–82, eqs. (4.29)–(4.33).

The buyer's money choice (4.30) is `max_{z ≥ 0} −r z + σ S_b(z)` with the Nash buyer surplus
`S_b = NashLiquidity.nashSb`; in terms of `q` it is (4.31)
`max_{q ∈ [0, q*]} −r z_θ(q) + σ (u(q) − z_θ(q))` (`nashObj`).

* **Existence** by compactness: (4.31) has a maximiser on `[0, q*]` for every `θ ∈ [0, 1]`,
  `σ`, `r` (`nashObj_exists`), and (4.30) has one for `r ≥ 0` (`exists_isMaxOn_demand`).
  For `r > 0`, `z` solves (4.30) iff `z ≤ z_θ(q*)` and `q(z)` solves (4.31)
  (`isMaxOn_demand_iff`).
* **(4.32)**: an interior maximiser satisfies `u'(q)/z_θ'(q) = 1 + r/σ` (`foc_432`). For
  `θ = 1`, (4.32) is the steady-state condition (4.17), `u'/c' = 1 + r/σ`, and its unique root
  is `SteadyState.qss` (`foc_one_iff`). **Printed error 1 (p. 81):** the book says the solution
  of (4.32) "coincides with (4.16)"; (4.16) is the nonstationary difference equation, the
  intended reference is the steady-state condition (4.17).
* **Nonmonotonicity**: for `θ ∈ (0, 1)`, every `σ > 0` and every `r ≥ 0` (including `r = 0`),
  every maximiser of (4.31) has `q < q*` (`isMaxOn_lt_qstar`) and every solution of (4.30) has
  `z < z_θ(q*)` (`demand_lt_zbar`); maximisers at `r > 0` lie below any maximiser at `r = 0`
  (`le_of_isMaxOn_zero`), so `q` stays bounded away from `q*` as `r → 0`
  (`nash_bounded_away`). The Nash buyer surplus is not monotone (`nashSb_not_monotone`), hence
  neither concave on `[0, ∞)` (`nashSb_not_concaveOn`) nor a `PortfolioSurplus.SurplusShape`
  (`nashSb_not_surplusShape`). So the book does not (and we do not) claim that the Nash money
  demand is unique; what is unique is the bargaining outcome for given real balances
  (`NashLiquidity.nash_isMaxOn`).
* **`θ = 0`**: `z_0 = u` and for `r > 0` the unique solution of (4.31) is `q = 0`
  (`theta_zero_isMaxOn_iff`); for `r = 0` every `q` solves (4.31) (`theta_zero_r_zero`), so the
  book's "`q = 0`" needs the standing assumption `r > 0`.
* **Example** `u = 2√q`, `c = q`, `θ = 1/2`: `Θ(q) = 1/(1 + √q)`, `z_θ(q) = 3q/(1 + √q)`
  (`sqrtLinear_zN_half`), and `S_b(147/170) = 91/170 > 1/2 = S_b(3/2) = S_b(z_θ(q*))`
  (`sqrtLinear_nonmonotone`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.NashDemand

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.PhaseLine NosalRocheteau.MoneyInEquilibrium.NashLiquidity
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus

/-- Nosal and Rocheteau (2011), Ch 4, (4.31), p. 81: the buyer's objective in terms of `q`,
`−r z_θ(q) + σ (u(q) − z_θ(q))`. -/
noncomputable def nashObj (P : DMPrefs) (θ σ r q : ℝ) : ℝ :=
  -r * zN P θ q + σ * (P.u q - zN P θ q)

variable {P : DMPrefs} {θ σ r : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: "it is continuous and the choice of `q` is in the
compact set `[0, q*]`. Therefore a solution exists" — for every `θ ∈ [0, 1]`, `σ`, `r`. -/
theorem nashObj_exists (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (σ r : ℝ) :
    ∃ q ∈ Set.Icc 0 P.qstar, IsMaxOn (nashObj P θ σ r) (Set.Icc 0 P.qstar) q := by
  have hz := zN_continuousOn hS hC h0 h1
  have hu : ContinuousOn P.u (Set.Icc 0 P.qstar) := P.u_continuousOn.mono Set.Icc_subset_Ici_self
  exact isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr P.qstar_pos.le)
    ((continuousOn_const.mul hz).add (continuousOn_const.mul (hu.sub hz)))

/-- Nosal and Rocheteau (2011), Ch 4, (4.30)–(4.31), p. 81: on `[0, z_θ(q*)]` the objective
(4.30) in real balances is (4.31) at `q(z)`. -/
theorem demandObj_eq_nashObj (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1) {z : ℝ}
    (hz : 0 ≤ z) (hzb : z ≤ zN P θ P.qstar) :
    demandObj (nashSb P θ) σ r z = nashObj P θ σ r (qN P θ z) := by
  have he : zN P θ (qN P θ z) = z := by rw [zN_qN hS hC h0 h1 hz, min_eq_left hzb]
  unfold demandObj nashObj nashSb
  rw [he]

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: the Nash surplus is constant beyond `z_θ(q*)`. -/
theorem nashSb_of_le (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) {z : ℝ}
    (hz : zN P θ P.qstar ≤ z) : nashSb P θ z = nashSb P θ (zN P θ P.qstar) := by
  unfold nashSb
  rw [qN_of_le hS h0 h1 hz, qN_of_le hS h0 h1 le_rfl]

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: "provided that `r > 0` [here `r ≥ 0`], the buyer
will never accumulate more balances than he would spend": `z` does no better than
`min(z, z_θ(q*))`. -/
theorem demandObj_le_min (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) (hr : 0 ≤ r) {z : ℝ} :
    demandObj (nashSb P θ) σ r z ≤ demandObj (nashSb P θ) σ r (min z (zN P θ P.qstar)) := by
  rcases le_total z (zN P θ P.qstar) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    unfold demandObj
    rw [nashSb_of_le hS h0 h1 h]
    nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.30), p. 81: for `r ≥ 0` the money-demand problem under
Nash bargaining has a solution, in `[0, z_θ(q*)]`. -/
theorem exists_isMaxOn_demand (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1)
    (hr : 0 ≤ r) : ∃ z ∈ Set.Icc 0 (zN P θ P.qstar),
      IsMaxOn (demandObj (nashSb P θ) σ r) (Set.Ici 0) z := by
  obtain ⟨q, hq, hmax⟩ := nashObj_exists hS hC h0.le h1 σ r
  have hzq : zN P θ q ∈ Set.Icc 0 (zN P θ P.qstar) := by
    refine ⟨?_, (zN_strictMonoOn hS h0 h1).monotoneOn hq ⟨P.qstar_pos.le, le_rfl⟩ hq.2⟩
    rw [← zN_zero (P := P) θ]
    exact (zN_strictMonoOn hS h0 h1).monotoneOn ⟨le_rfl, P.qstar_pos.le⟩ hq hq.1
  refine ⟨zN P θ q, hzq, fun y (hy : 0 ≤ y) => ?_⟩
  change demandObj (nashSb P θ) σ r y ≤ demandObj (nashSb P θ) σ r (zN P θ q)
  have hmin : min y (zN P θ P.qstar) ∈ Set.Icc 0 (zN P θ P.qstar) :=
    ⟨le_min hy (hzq.1.trans hzq.2), min_le_right _ _⟩
  refine (demandObj_le_min hS h0 h1 hr).trans ?_
  rw [demandObj_eq_nashObj hS hC h0 h1 hmin.1 hmin.2, demandObj_eq_nashObj hS hC h0 h1 hzq.1
    hzq.2, qN_zN hS hC h0 h1 hq]
  exact hmax (qN_mem hS hC h0 h1 _)

/-- Nosal and Rocheteau (2011), Ch 4, (4.30)–(4.31), p. 81: for `r > 0`, `z ≥ 0` solves (4.30)
iff `z ≤ z_θ(q*)` and `q(z)` solves (4.31). -/
theorem isMaxOn_demand_iff (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ ≤ 1)
    (hr : 0 < r) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj (nashSb P θ) σ r) (Set.Ici 0) z ↔
      z ≤ zN P θ P.qstar ∧ IsMaxOn (nashObj P θ σ r) (Set.Icc 0 P.qstar) (qN P θ z) := by
  have hzb0 : 0 < zN P θ P.qstar := by
    have := zN_strictMonoOn hS h0 h1 ⟨le_rfl, P.qstar_pos.le⟩ ⟨P.qstar_pos.le, le_rfl⟩
      P.qstar_pos
    rwa [zN_zero] at this
  constructor
  · intro hmax
    have hle : z ≤ zN P θ P.qstar := by
      by_contra hlt
      have h1' := hmax (Set.mem_Ici.mpr hzb0.le)
      change demandObj (nashSb P θ) σ r (zN P θ P.qstar) ≤ demandObj (nashSb P θ) σ r z at h1'
      unfold demandObj at h1'
      rw [nashSb_of_le hS h0 h1 (not_le.mp hlt).le] at h1'
      nlinarith [not_le.mp hlt]
    refine ⟨hle, fun q hq => ?_⟩
    change nashObj P θ σ r q ≤ nashObj P θ σ r (qN P θ z)
    have hzq : zN P θ q ∈ Set.Icc 0 (zN P θ P.qstar) := by
      refine ⟨?_, (zN_strictMonoOn hS h0 h1).monotoneOn hq ⟨P.qstar_pos.le, le_rfl⟩ hq.2⟩
      rw [← zN_zero (P := P) θ]
      exact (zN_strictMonoOn hS h0 h1).monotoneOn ⟨le_rfl, P.qstar_pos.le⟩ hq hq.1
    have h2 := hmax (Set.mem_Ici.mpr hzq.1)
    change demandObj (nashSb P θ) σ r (zN P θ q) ≤ demandObj (nashSb P θ) σ r z at h2
    rwa [demandObj_eq_nashObj hS hC h0 h1 hzq.1 hzq.2, qN_zN hS hC h0 h1 hq,
      demandObj_eq_nashObj hS hC h0 h1 hz hle] at h2
  · rintro ⟨hle, hmax⟩ y (hy : 0 ≤ y)
    change demandObj (nashSb P θ) σ r y ≤ demandObj (nashSb P θ) σ r z
    have hmin : min y (zN P θ P.qstar) ∈ Set.Icc 0 (zN P θ P.qstar) :=
      ⟨le_min hy hzb0.le, min_le_right _ _⟩
    refine (demandObj_le_min hS h0 h1 hr.le).trans ?_
    rw [demandObj_eq_nashObj hS hC h0 h1 hmin.1 hmin.2, demandObj_eq_nashObj hS hC h0 h1 hz hle]
    exact hmax (qN_mem hS hC h0 h1 _)

/-- Nosal and Rocheteau (2011), Ch 4, (4.31), p. 81: the derivative of the objective (4.31). -/
theorem hasDerivAt_nashObj (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ}
    (hq : 0 < q) : HasDerivAt (nashObj P θ σ r)
      (-r * dzN P hC θ q + σ * (deriv P.u q - dzN P hC θ q)) q := by
  have hz := hasDerivAt_zN hS hC h0 h1 hq
  have hu := (hS.u_differentiableAt q hq).hasDerivAt
  exact (hz.const_mul (-r)).add ((hu.sub hz).const_mul σ)

/-- Nosal and Rocheteau (2011), Ch 4, (4.32), p. 81: "assuming an interior solution", the
first-order condition `u'(q)/z_θ'(q) = 1 + r/σ`. -/
theorem foc_432 (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hσ : 0 < σ)
    {q : ℝ} (hq0 : 0 < q) (hqs : q < P.qstar)
    (hmax : IsMaxOn (nashObj P θ σ r) (Set.Icc 0 P.qstar) q) :
    deriv P.u q / dzN P hC θ q = 1 + r / σ := by
  have hloc : IsLocalMax (nashObj P θ σ r) q := hmax.isLocalMax (Icc_mem_nhds hq0 hqs)
  have h := hloc.hasDerivAt_eq_zero (hasDerivAt_nashObj (σ := σ) (r := r) hS hC h0 h1 hq0)
  have hd := dzN_pos hS hC h0 h1 hq0 hqs.le
  rw [div_eq_iff hd.ne']
  field_simp
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: for `θ = 1`, `z_1' = c'`. -/
theorem dzN_one (hS : P.Smooth) (hC : C2Prefs P) {q : ℝ} (hq : 0 < q) :
    dzN P hC 1 q = deriv P.c q := by
  unfold dzN
  rw [dTheta_eq, Theta_theta_one hS hq]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 81, corrected reference (printed error 1): for
`θ = 1` the first-order condition (4.32) is the steady-state condition (4.17),
`u'(q)/c'(q) = 1 + r/σ` (printed: "coincides with (4.16)"), whose unique positive root is the
steady-state quantity `SteadyState.qss`. -/
theorem foc_one_iff (hS : P.Smooth) (hC : C2Prefs P) (hσ : 0 < σ) (hr : 0 < r) {q : ℝ}
    (hq0 : 0 < q) : deriv P.u q / dzN P hC 1 q = 1 + r / σ ↔ q = SteadyState.qss P σ r := by
  rw [dzN_one hS hC hq0]
  exact eq_qD_iff hS hσ hr hq0

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: for `θ = 1` the interior solution of (4.31) is the
steady-state quantity of (4.17). -/
theorem isMaxOn_one_eq_qss (hS : P.Smooth) (hC : C2Prefs P) (hσ : 0 < σ) (hr : 0 < r)
    {q : ℝ} (hq0 : 0 < q) (hqs : q < P.qstar)
    (hmax : IsMaxOn (nashObj P 1 σ r) (Set.Icc 0 P.qstar) q) : q = SteadyState.qss P σ r :=
  (foc_one_iff hS hC hσ hr hq0).mp (foc_432 hS hC zero_le_one le_rfl hσ hq0 hqs hmax)

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: for `θ ∈ (0, 1)`, `σ > 0`, `r ≥ 0`, the objective
(4.31) is strictly larger somewhere in `(0, q*)` than at `q*` (its derivative at `q*` is
`−r z_θ'(q*) + σ (u'(q*) − z_θ'(q*)) < 0`). -/
theorem exists_nashObj_gt (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1)
    (hσ : 0 < σ) (hr : 0 ≤ r) :
    ∃ y ∈ Set.Ioo 0 P.qstar, nashObj P θ σ r P.qstar < nashObj P θ σ r y := by
  have hd := hasDerivAt_nashObj (σ := σ) (r := r) hS hC h0.le h1.le P.qstar_pos
  have hgt := deriv_u_lt_dzN_qstar hS hC h0 h1
  have hpos := dzN_pos hS hC h0.le h1.le P.qstar_pos le_rfl
  have hD : -r * dzN P hC θ P.qstar + σ * (deriv P.u P.qstar - dzN P hC θ P.qstar) < 0 := by
    have := mul_neg_of_pos_of_neg hσ (by linarith : deriv P.u P.qstar - dzN P hC θ P.qstar < 0)
    nlinarith [mul_nonneg hr hpos.le]
  obtain ⟨ε, hε, hleft, _⟩ := locally_decreasing_of_hasDerivAt_neg hd hD
  set y := max (P.qstar - ε / 2) (P.qstar / 2)
  have hy1 : P.qstar - ε < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hy2 : y < P.qstar := max_lt (by linarith) (by linarith [P.qstar_pos])
  have hy0 : 0 < y := lt_of_lt_of_le (by linarith [P.qstar_pos]) (le_max_right _ _)
  exact ⟨y, ⟨hy0, hy2⟩, hleft y ⟨hy1, hy2⟩⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: "if `θ < 1`, then `q < q*` even in the limit when
`r → 0`": for `θ ∈ (0, 1)`, `σ > 0` and every `r ≥ 0`, every maximiser of (4.31) is below
`q*`. -/
theorem isMaxOn_lt_qstar (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1)
    (hσ : 0 < σ) (hr : 0 ≤ r) {q : ℝ} (hq : q ∈ Set.Icc 0 P.qstar)
    (hmax : IsMaxOn (nashObj P θ σ r) (Set.Icc 0 P.qstar) q) : q < P.qstar := by
  rcases hq.2.lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨y, hy, hgt⟩ := exists_nashObj_gt hS hC h0 h1 hσ hr
  have := hmax ⟨hy.1.le, hy.2.le⟩
  change nashObj P θ σ r y ≤ nashObj P θ σ r q at this
  rw [h] at this
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: "even if it is not costly to hold real balances,
`r ≈ 0`, the buyer will not bring sufficient real balances into the DM to be able to purchase
`q*`": for `θ ∈ (0, 1)`, `σ > 0` and every `r ≥ 0`, every solution of (4.30) is strictly below
`z_θ(q*)`. -/
theorem demand_lt_zbar (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1)
    (hσ : 0 < σ) (hr : 0 ≤ r) {z : ℝ}
    (hmax : IsMaxOn (demandObj (nashSb P θ) σ r) (Set.Ici 0) z) : z < zN P θ P.qstar := by
  by_contra hle
  push Not at hle
  obtain ⟨y, hy, hgt⟩ := exists_nashObj_gt hS hC h0 h1 hσ hr
  have hzy : zN P θ y ∈ Set.Icc 0 (zN P θ P.qstar) := by
    refine ⟨?_, (zN_strictMonoOn hS h0 h1.le).monotoneOn ⟨hy.1.le, hy.2.le⟩
      ⟨P.qstar_pos.le, le_rfl⟩ hy.2.le⟩
    rw [← zN_zero (P := P) θ]
    exact (zN_strictMonoOn hS h0 h1.le).monotoneOn ⟨le_rfl, P.qstar_pos.le⟩ ⟨hy.1.le, hy.2.le⟩
      hy.1.le
  have hzb0 : 0 ≤ zN P θ P.qstar := hzy.1.trans hzy.2
  have h2 := hmax (Set.mem_Ici.mpr hzy.1)
  change demandObj (nashSb P θ) σ r (zN P θ y) ≤ demandObj (nashSb P θ) σ r z at h2
  have h3 := demandObj_le_min (σ := σ) hS h0 h1.le hr (z := z)
  rw [min_eq_right hle] at h3
  rw [demandObj_eq_nashObj hS hC h0 h1.le hzy.1 hzy.2, qN_zN hS hC h0 h1.le ⟨hy.1.le, hy.2.le⟩]
    at h2
  rw [demandObj_eq_nashObj hS hC h0 h1.le hzb0 le_rfl, qN_of_le hS h0 h1.le le_rfl] at h3
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 81 (monotone comparative statics): for `θ ∈ (0, 1]`, a
maximiser of (4.31) at `r > 0` is at most any maximiser at `r = 0`. -/
theorem le_of_isMaxOn_zero (hS : P.Smooth) (h0 : 0 < θ) (h1 : θ ≤ 1) (hr : 0 < r) {q q₀ : ℝ}
    (hq : q ∈ Set.Icc 0 P.qstar) (hq₀ : q₀ ∈ Set.Icc 0 P.qstar)
    (hmax : IsMaxOn (nashObj P θ σ r) (Set.Icc 0 P.qstar) q)
    (hmax₀ : IsMaxOn (nashObj P θ σ 0) (Set.Icc 0 P.qstar) q₀) : q ≤ q₀ := by
  by_contra hlt
  push Not at hlt
  have a1 := hmax hq₀
  have a2 := hmax₀ hq
  change nashObj P θ σ r q₀ ≤ nashObj P θ σ r q at a1
  change nashObj P θ σ 0 q ≤ nashObj P θ σ 0 q₀ at a2
  have hz := zN_strictMonoOn hS h0 h1 hq₀ hq hlt
  unfold nashObj at a1 a2
  nlinarith [mul_lt_mul_of_pos_left hz hr]

/-- Nosal and Rocheteau (2011), Ch 4, p. 81: "`q < q*` even in the limit when `r → 0`": for
`θ ∈ (0, 1)` and `σ > 0` there is `q̂ < q*` such that, for every `r > 0`, every maximiser of
(4.31) is at most `q̂` (any maximiser at `r = 0`; at `r = 0` itself see `isMaxOn_lt_qstar`). -/
theorem nash_bounded_away (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1)
    (hσ : 0 < σ) : ∃ qh < P.qstar, ∀ r, 0 < r → ∀ q ∈ Set.Icc 0 P.qstar,
      IsMaxOn (nashObj P θ σ r) (Set.Icc 0 P.qstar) q → q ≤ qh := by
  obtain ⟨q₀, hq₀, hmax₀⟩ := nashObj_exists hS hC h0.le h1.le σ 0
  exact ⟨q₀, isMaxOn_lt_qstar hS hC h0 h1 hσ le_rfl hq₀ hmax₀,
    fun _ hr _ hq hmax => le_of_isMaxOn_zero hS h0 h1.le hr hq hq₀ hmax hmax₀⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: "the buyer's surplus is not always increasing in
his real balances: the generalized Nash bargaining solution is said to be nonmonotonic": for
`θ ∈ (0, 1)` some `z ∈ (0, z_θ(q*))` gives the buyer a larger surplus than `z_θ(q*)`. -/
theorem nashSb_not_monotone (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ z ∈ Set.Ioo 0 (zN P θ P.qstar), nashSb P θ (zN P θ P.qstar) < nashSb P θ z := by
  obtain ⟨y, hy, hgt⟩ := exists_nashObj_gt (σ := 1) (r := 0) hS hC h0 h1 one_pos le_rfl
  have hm := zN_strictMonoOn hS h0 h1.le
  have hz0 : 0 < zN P θ y := by
    have := hm ⟨le_rfl, P.qstar_pos.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1
    rwa [zN_zero] at this
  have hz1 : zN P θ y < zN P θ P.qstar := hm ⟨hy.1.le, hy.2.le⟩ ⟨P.qstar_pos.le, le_rfl⟩ hy.2
  refine ⟨zN P θ y, ⟨hz0, hz1⟩, ?_⟩
  unfold nashSb
  rw [qN_zN hS hC h0 h1.le ⟨hy.1.le, hy.2.le⟩, qN_of_le hS h0 h1.le le_rfl]
  unfold nashObj at hgt
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 81 ("the objective function in (4.31) is not necessarily
concave"): for `θ ∈ (0, 1)` the Nash buyer surplus is not concave on `[0, ∞)`. -/
theorem nashSb_not_concaveOn (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1) :
    ¬ ConcaveOn ℝ (Set.Ici 0) (nashSb P θ) := by
  intro hc
  obtain ⟨z, hz, hgt⟩ := nashSb_not_monotone hS hC h0 h1
  set zb := zN P θ P.qstar
  have hw := hc.2 (Set.mem_Ici.mpr hz.1.le) (Set.mem_Ici.mpr (by linarith [hz.1, hz.2] : (0 : ℝ) ≤
    2 * zb - z)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hw
  have hmid : 1 / 2 * z + 1 / 2 * (2 * zb - z) = zb := by ring
  rw [hmid, nashSb_of_le hS h0 h1.le (by linarith [hz.2] : zb ≤ 2 * zb - z)] at hw
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 82, and Ch 10, p. 255: for `θ ∈ (0, 1)` the Nash buyer
surplus is not a `PortfolioSurplus.SurplusShape` for any satiation point: the portfolio lemma
does not apply to Nash bargaining. -/
theorem nashSb_not_surplusShape (hS : P.Smooth) (hC : C2Prefs P) (h0 : 0 < θ) (h1 : θ < 1)
    (Ωs : ℝ) : ¬ SurplusShape (nashSb P θ) Ωs := by
  intro h
  obtain ⟨z, hz, hgt⟩ := nashSb_not_monotone hS hC h0 h1
  have := h.monotoneOn_Ici (Set.mem_Ici.mpr hz.1.le) (Set.mem_Ici.mpr (hz.1.trans hz.2).le)
    hz.2.le
  linarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: with `θ = 0` the objective (4.31) is `−r u(q)`. -/
theorem nashObj_theta_zero (σ r q : ℝ) : nashObj P 0 σ r q = -r * P.u q := by
  unfold nashObj
  rw [zN_theta_zero]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: "if the buyer has no bargaining power, `θ = 0`, ...
the solution to problem (4.31) is `q = 0`", for `r > 0`. -/
theorem theta_zero_isMaxOn_iff (hr : 0 < r) {q : ℝ} (hq : q ∈ Set.Icc 0 P.qstar) :
    IsMaxOn (nashObj P 0 σ r) (Set.Icc 0 P.qstar) q ↔ q = 0 := by
  constructor
  · intro hmax
    by_contra hne
    have hq0 : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm hne)
    have := hmax ⟨le_rfl, P.qstar_pos.le⟩
    change nashObj P 0 σ r 0 ≤ nashObj P 0 σ r q at this
    rw [nashObj_theta_zero, nashObj_theta_zero, P.u_zero] at this
    nlinarith [P.u_pos hq0]
  · rintro rfl y hy
    change nashObj P 0 σ r y ≤ nashObj P 0 σ r 0
    rw [nashObj_theta_zero, nashObj_theta_zero, P.u_zero]
    nlinarith [P.u_nonneg hy.1]

/-- Nosal and Rocheteau (2011), Ch 4, p. 82: with `θ = 0` and `r = 0` every `q ∈ [0, q*]`
solves (4.31): the book's "`q = 0`" needs `r > 0`. -/
theorem theta_zero_r_zero {q : ℝ} : IsMaxOn (nashObj P 0 σ 0) (Set.Icc 0 P.qstar) q := by
  intro y _
  change nashObj P 0 σ 0 y ≤ nashObj P 0 σ 0 q
  rw [nashObj_theta_zero, nashObj_theta_zero]
  ring_nf
  exact le_rfl

/-! ### The example `u = 2√q`, `c = q`, `θ = 1/2` -/

/-- Nosal and Rocheteau (2011), Ch 4, (4.33), p. 82, example `u = 2√q`, `c = q`, `θ = 1/2`:
`Θ(q) = 1/(1 + √q)`. -/
theorem sqrtLinear_Theta_half {q : ℝ} (hq : 0 < q) :
    Theta Examples.sqrtLinear (1 / 2) q = 1 / (1 + Real.sqrt q) := by
  have hs := Real.sqrt_pos.mpr hq
  unfold Theta
  rw [sqrtLinear_deriv_u hq, sqrtLinear_deriv_c]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.28), p. 80, example `u = 2√q`, `c = q`, `θ = 1/2`:
`z_θ(q) = 3q/(1 + √q)`. -/
theorem sqrtLinear_zN_half {q : ℝ} (hq : 0 ≤ q) :
    zN Examples.sqrtLinear (1 / 2) q = 3 * q / (1 + Real.sqrt q) := by
  rcases hq.lt_or_eq with h | h
  · have hs := Real.sqrt_pos.mpr h
    have hss := Real.sq_sqrt h.le
    unfold zN
    rw [sqrtLinear_Theta_half h]
    change (1 - 1 / (1 + Real.sqrt q)) * (2 * Real.sqrt q) + 1 / (1 + Real.sqrt q) * q = _
    field_simp
    nlinarith [hss]
  · rw [← h, zN_zero]
    simp

/-- Nosal and Rocheteau (2011), Ch 4, p. 82, example `u = 2√q`, `c = q`, `θ = 1/2` (`q* = 1`,
`z_θ(q*) = 3/2`): the Nash buyer surplus is nonmonotone,
`S_b(147/170) = 91/170 > 1/2 = S_b(3/2)`. -/
theorem sqrtLinear_nonmonotone :
    nashSb Examples.sqrtLinear (1 / 2) (3 / 2) = 1 / 2 ∧
      nashSb Examples.sqrtLinear (1 / 2) (147 / 170) = 91 / 170 ∧ (1 / 2 : ℝ) < 91 / 170 := by
  have hS := Examples.sqrtLinear_smooth
  have hC := sqrtLinear_C2
  have hq1 := Examples.sqrtLinear_qstar
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hzs : zN Examples.sqrtLinear (1 / 2) Examples.sqrtLinear.qstar = 3 / 2 := by
    rw [hq1, sqrtLinear_zN_half zero_le_one, Real.sqrt_one]
    norm_num
  have h7 : Real.sqrt (49 / 100) = 7 / 10 := by
    rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hz7 : zN Examples.sqrtLinear (1 / 2) (49 / 100) = 147 / 170 := by
    rw [sqrtLinear_zN_half (by norm_num), h7]
    norm_num
  refine ⟨?_, ?_, by norm_num⟩
  · unfold nashSb
    rw [qN_of_le hS h0 h1 (le_of_eq hzs), hzs, hq1]
    change 2 * Real.sqrt 1 - 3 / 2 = 1 / 2
    rw [Real.sqrt_one]
    norm_num
  · unfold nashSb
    have hmem : (49 / 100 : ℝ) ∈ Set.Icc 0 Examples.sqrtLinear.qstar := by
      rw [hq1]
      constructor <;> norm_num
    rw [← hz7, qN_zN hS hC h0 h1 hmem, hz7]
    change 2 * Real.sqrt (49 / 100) - 147 / 170 = 91 / 170
    rw [h7]
    norm_num

/-- Nosal and Rocheteau (2011), Ch 4, p. 81 (non-vacuity): with `u = 2√q`, `c = q`, `θ = 1/2`,
`σ = 1` and any `r ≥ 0`, every maximiser of (4.31) is below `q* = 1`. -/
theorem sqrtLinear_isMaxOn_lt_one (hr : 0 ≤ r) {q : ℝ}
    (hq : q ∈ Set.Icc 0 Examples.sqrtLinear.qstar)
    (hmax : IsMaxOn (nashObj Examples.sqrtLinear (1 / 2) 1 r)
      (Set.Icc 0 Examples.sqrtLinear.qstar) q) : q < 1 := by
  have := isMaxOn_lt_qstar Examples.sqrtLinear_smooth sqrtLinear_C2 (by norm_num) (by norm_num)
    one_pos hr hq hmax
  rwa [Examples.sqrtLinear_qstar] at this

end NosalRocheteau.MoneyInEquilibrium.NashDemand
