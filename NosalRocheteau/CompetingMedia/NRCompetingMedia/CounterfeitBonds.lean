/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRCompetingMedia.Bonds
import Mathlib.Analysis.Convex.Extrema

/-!
# Recognizability and rate-of-return dominance

Nosal and Rocheteau (2011), Chapter 10, Section 10.4 "Recognizability and Rate-of-Return
Dominance", pp. 274–280, eqs. (10.42)–(10.59) and Figure 10.5.

Bonds can be counterfeited in the CM at a fixed utility cost `κ`, money cannot; there are no
search frictions (`σ = 1`) and buyers make take-it-or-leave-it offers `(q, d_m, d_b)`. The
no-counterfeiting constraint (10.42) is `ω d_b ≤ κ` (10.43) (`noCounterfeit_iff`). The buyer
chooses a plan `(q, d_m, d_b, b)` (`Plan`) to maximise (10.44) (`obj`) subject to (10.45)–(10.46)
(`Feasible`); an equilibrium (`IsCfEq`) has `d_m = M`, `b = B` (10.52)–(10.53).

Throughout, `Ω₀` is the optimal liquid wealth of the reduced problem `−rΩ + S(Ω)` with the
take-it-or-leave-it surplus `S`, i.e. `c(q)` for the `q` of (10.47) (`ratio_eq_of_isMaxOn`); it
exists and is positive for every `DMPrefs` (`zD`).

* **Characterisation.** In every equilibrium `q = c⁻¹(Ω₀)`, `φ(M + d_b) = Ω₀`, and exactly one
  of the three regimes of pp. 277–279 holds: `ω = φ`, `d_b = B` (case 1); `βφ < ω < φ`,
  `d_b = B`, `ωB = κ` (case 3); `ω = βφ`, `ω d_b = κ ≤ ωB` (case 2) (`IsCfEq.cases`), and
  conversely (`isCfEq_of_cases`). No differentiability is needed: the proof uses deviations only.
* **The three regimes with exact thresholds** (`isCfEq_iff_regime1`, (10.54);
  `isCfEq_iff_regime2`, (10.55)–(10.56); `isCfEq_iff_regime3`, (10.57)–(10.59)); the equilibrium
  exists and is unique (`existsUnique_isCfEq`).
* **Kuhn–Tucker conditions** (10.47)–(10.51) with `λ = (1 − ω/φ)/β`, `μ = (ω/φ − β)/β`
  (`lam`, `mu`): `λ + μ = r`, both nonnegative, complementary slackness, `u'/c' = 1 + r`
  (`IsCfEq.kkt`); not both multipliers vanish (`not_lam_mu_zero`).
* **Figure 10.5.** `ω/φ` is the piecewise function `relPrice` of `B/(M + B)` (`IsCfEq.relPrice_eq`):
  `1` up to `κ/c(q)`, `κ/(c(q)s)` in between, `β` from `κ/(βc(q))` on; it is continuous and
  antitone, strictly decreasing in the middle (`relPrice_continuous`, `relPrice_antitone`,
  `relPrice_strictAntiOn`); bonds pay interest iff `B/(M + B) > κ/c(q)`
  (`IsCfEq.bondRate_pos_iff`), and `r_b = r` in regime 2 (`bondRate_eq_rate`).
* **(10.55).** In regime 2 the value of money falls with `κ` (`IsCfEq.phi_lt_of_kappa_lt`); at
  `κ = 0` it is the pure monetary value `c(q)/M` (`IsCfEq.phi_kappa_zero`).

Correction (p. 276, "It can be checked that `d_b = 0` only if `ω = φ`"): false at `κ = 0`, which
the text allows (p. 278): there `d_b = 0` and `ω = βφ < φ` (`printed_db_zero_false`); for `κ > 0`
and `B > 0`, `d_b = 0` never occurs in equilibrium (`IsCfEq.db_pos`), so the claim is vacuous.
-/

namespace NosalRocheteau.CompetingMedia.CounterfeitBonds

open Filter Topology
open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.Environment.Env
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioExamples
open NosalRocheteau.MoneyInEquilibrium.PortfolioLink
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.CompetingMedia.Bonds

/-- Nosal and Rocheteau (2011), (10.42)–(10.43) pp. 274–275: the buyer prefers accumulating genuine
bonds, `−ωd_b − φd_m + βu(q) ≥ −κ − φd_m + βu(q)`, iff `ωd_b ≤ κ`. -/
theorem noCounterfeit_iff {φ ω κ β dm db uq : ℝ} :
    -κ - φ * dm + β * uq ≤ -(ω * db) - φ * dm + β * uq ↔ ω * db ≤ κ := by
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), (10.44)–(10.46) p. 275: a plan of the buyer: DM output `q`,
transfers of money `d_m` and bonds `d_b`, and bond holdings `b`. -/
structure Plan where
  q : ℝ
  dm : ℝ
  db : ℝ
  b : ℝ

/-- Nosal and Rocheteau (2011), (10.45)–(10.46) p. 275: the plan is feasible: nonnegative, the
seller accepts, `c(q) ≤ φ(d_m + d_b)`, no counterfeiting, `ωd_b ≤ κ`, and `d_b ≤ b`. -/
def Feasible (P : DMPrefs) (κ φ ω : ℝ) (t : Plan) : Prop :=
  0 ≤ t.q ∧ 0 ≤ t.dm ∧ 0 ≤ t.db ∧ t.db ≤ t.b ∧ P.c t.q ≤ φ * (t.dm + t.db) ∧ ω * t.db ≤ κ

/-- Nosal and Rocheteau (2011), (10.44) p. 275: the buyer's objective
`−rφd_m − [(ω/φ − β)/β]φb + u(q) − φ(d_m + d_b)`, `r = (1 − β)/β`. -/
noncomputable def obj (P : DMPrefs) (β φ ω : ℝ) (t : Plan) : ℝ :=
  -(rate β * φ * t.dm) - (ω / φ - β) / β * φ * t.b + P.u t.q - φ * (t.dm + t.db)

/-- Nosal and Rocheteau (2011), (10.44)–(10.46) and (10.52)–(10.53) pp. 275–277: a symmetric
equilibrium: positive prices, the plan `t` solves the buyer's problem, and markets clear,
`d_m = M`, `b = B`. -/
def IsCfEq (P : DMPrefs) (β κ M B φ ω : ℝ) (t : Plan) : Prop :=
  0 < φ ∧ 0 < ω ∧ t.dm = M ∧ t.b = B ∧ Feasible P κ φ ω t ∧
    ∀ t' : Plan, Feasible P κ φ ω t' → obj P β φ ω t' ≤ obj P β φ ω t

/-- Nosal and Rocheteau (2011), p. 276: the buyer's net value of spending liquid wealth `w` on DM
output when it is all held as money, `u(c⁻¹(w)) − (1 + r)w`. -/
noncomputable def netValue (P : DMPrefs) (r w : ℝ) : ℝ := P.u (P.cinv w) - (1 + r) * w

/-- Nosal and Rocheteau (2011), (10.51) p. 276: the multiplier of the no-counterfeiting constraint,
`λ = (1 − ω/φ)/β`. -/
noncomputable def lam (β φ ω : ℝ) : ℝ := (1 - ω / φ) / β

/-- Nosal and Rocheteau (2011), (10.50) p. 276: the multiplier of `d_b ≤ b`,
`μ = (ω/φ − β)/β`. -/
noncomputable def mu (β φ ω : ℝ) : ℝ := (ω / φ - β) / β

/-- Nosal and Rocheteau (2011), Figure 10.5 p. 278: the relative price of bonds `ω/φ` as a function
of the relative supply `s = B/(M + B)`: `1` if `s c(q) ≤ κ`, `κ/(c(q)s)` if `κ < s c(q) < κ/β`,
and `β` otherwise (here `Ω = c(q)`). -/
noncomputable def relPrice (β κ Ω s : ℝ) : ℝ :=
  if s * Ω ≤ κ then 1 else if s * Ω < κ / β then κ / (Ω * s) else β

variable {P : DMPrefs} {β κ M B φ ω Ω₀ : ℝ} {t : Plan}

/-- Nosal and Rocheteau (2011), (10.44) p. 275: the objective with the bond cost written as
`(ω − βφ)/β` per unit of bonds. -/
theorem obj_eq (hφ : φ ≠ 0) (t : Plan) : obj P β φ ω t =
    -(rate β * φ * t.dm) - (ω - β * φ) / β * t.b + P.u t.q - φ * (t.dm + t.db) := by
  have h : (ω / φ - β) / β * φ = (ω - β * φ) / β := by field_simp
  unfold obj
  rw [h]

/-- Nosal and Rocheteau (2011), p. 275: if `c(q) ≤ w`, then `u(q) ≤ u(c⁻¹(w))`. -/
theorem u_le_u_cinv {q w : ℝ} (hq : 0 ≤ q) (hw : P.c q ≤ w) : P.u q ≤ P.u (P.cinv w) := by
  have hw0 : 0 ≤ w := (P.c_nonneg hq).trans hw
  have h1 : q ≤ P.cinv w := by
    rw [← P.cinv_c hq]
    exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg hq)) (Set.mem_Ici.mpr hw0)
      hw
  exact P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr (hq.trans h1)) h1

/-- Nosal and Rocheteau (2011), (10.44)–(10.45) p. 275: every feasible plan is worth at most
`u(c⁻¹(Ω')) − (1 + r)Ω' + rφd_b − [(ω − βφ)/β]b` with `Ω' = φ(d_m + d_b)`. -/
theorem obj_le_bound (hφ : 0 < φ) (hF : Feasible P κ φ ω t) :
    obj P β φ ω t ≤ netValue P (rate β) (φ * (t.dm + t.db)) + rate β * φ * t.db -
      (ω - β * φ) / β * t.b := by
  have hu := u_le_u_cinv hF.1 hF.2.2.2.2.1
  rw [obj_eq hφ.ne', netValue]
  have e : -(rate β * φ * t.dm) - (ω - β * φ) / β * t.b + P.u t.q - φ * (t.dm + t.db) =
      P.u t.q - (1 + rate β) * (φ * (t.dm + t.db)) + rate β * φ * t.db -
        (ω - β * φ) / β * t.b := by ring
  rw [e]
  linarith

/-- Nosal and Rocheteau (2011), (10.45) at equality, p. 277: if the seller's participation
constraint binds, the objective equals `u(c⁻¹(Ω)) − (1 + r)Ω + rφd_b − [(ω − βφ)/β]b`. -/
theorem obj_eq_of_pay (hφ : φ ≠ 0) (hq : 0 ≤ t.q) (hpay : P.c t.q = φ * (t.dm + t.db)) :
    obj P β φ ω t = netValue P (rate β) (φ * (t.dm + t.db)) + rate β * φ * t.db -
      (ω - β * φ) / β * t.b := by
  rw [obj_eq hφ, netValue, ← hpay, P.cinv_c hq, hpay]
  ring

/-- Nosal and Rocheteau (2011), p. 276: `w ↦ u(c⁻¹(w)) − (1 + r)w` is concave on `[0, ∞)` for
`r ≥ −1`. -/
theorem netValue_concaveOn {r : ℝ} (hr : -1 ≤ r) : ConcaveOn ℝ (Set.Ici 0) (netValue P r) := by
  have hg : ConvexOn ℝ (Set.Ici 0) (fun w : ℝ => (1 + r) * w) :=
    (convexOn_id (convex_Ici (0 : ℝ))).smul (by linarith : (0 : ℝ) ≤ 1 + r)
  exact P.u_cinv_strictConcaveOn.concaveOn.sub hg

/-- Nosal and Rocheteau (2011), (10.47) p. 276 and p. 255: on `[0, ∞)` the net value is at most the
reduced objective `−rw + S(w)` with the take-it-or-leave-it surplus (with equality up to
`c(q*)`). -/
theorem netValue_le_reduced {r w : ℝ} (hw : 0 ≤ w) :
    netValue P r w ≤ reduced r 1 (tioliSurplus P) w := by
  unfold netValue reduced tioliSurplus
  rcases le_total w (P.c P.qstar) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h, P.cinv_c P.qstar_pos.le]
    have hs := P.qstar_isMaxOn (Set.mem_Ici.mpr (P.cinv_nonneg w))
    simp only [Set.mem_ofPred_eq, DMPrefs.surplus, P.c_cinv hw] at hs
    linarith

/-- Nosal and Rocheteau (2011), p. 276: up to `c(q*)` the net value equals the reduced
objective. -/
theorem netValue_eq_reduced {r w : ℝ} (hw : w ≤ P.c P.qstar) :
    netValue P r w = reduced r 1 (tioliSurplus P) w := by
  unfold netValue reduced tioliSurplus
  rw [min_eq_left hw]; ring

/-- Nosal and Rocheteau (2011), (10.47) p. 276: if `Ω₀ ≥ 0` solves the reduced problem with cost
`r > 0`, it maximises the net value on `[0, ∞)`. -/
theorem netValue_le_of_isMaxOn {r : ℝ} (hr : 0 < r)
    (hmax : IsMaxOn (reduced r 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) {w : ℝ} (hw : 0 ≤ w) :
    netValue P r w ≤ netValue P r Ω₀ := by
  rw [netValue_eq_reduced (le_sat_of_isMaxOn (tioliSurplus_shape P) hr hmax)]
  exact (netValue_le_reduced hw).trans (hmax (Set.mem_Ici.mpr hw))

/-- Nosal and Rocheteau (2011), (10.47) p. 276: the maximiser of the net value on `[0, ∞)` is the
solution `Ω₀` of the reduced problem (unique for `r > 0`). -/
theorem eq_of_netValue_le {r Ω : ℝ} (hr : 0 < r)
    (hmax : IsMaxOn (reduced r 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 ≤ Ω₀) (hΩ : 0 ≤ Ω)
    (h : ∀ w, 0 ≤ w → netValue P r w ≤ netValue P r Ω) : Ω = Ω₀ := by
  have hle : IsMaxOn (reduced r 1 (tioliSurplus P)) (Set.Ici 0) Ω := by
    intro w (hw : 0 ≤ w)
    have h1 := netValue_le_reduced (P := P) (r := r) hΩ
    have h2 := h Ω₀ hΩ₀
    rw [netValue_eq_reduced (le_sat_of_isMaxOn (tioliSurplus_shape P) hr hmax)] at h2
    have h3 := hmax (Set.mem_Ici.mpr hw)
    change reduced r 1 (tioliSurplus P) w ≤ reduced r 1 (tioliSurplus P) Ω
    change reduced r 1 (tioliSurplus P) w ≤ reduced r 1 (tioliSurplus P) Ω₀ at h3
    linarith
  exact isMaxOn_reduced_unique (tioliSurplus_shape P) hr one_pos hΩ hΩ₀ hle hmax

/-- Nosal and Rocheteau (2011), (10.47) p. 276: under `DMPrefs.Smooth`, the solution `Ω > 0` of
the reduced problem with cost `r > 0` and matching probability `σ > 0` satisfies
`u'(q)/c'(q) = 1 + r/σ` at `q = c⁻¹(Ω)` (with `σ = 1`: `u'/c' = 1 + r`). -/
theorem ratio_eq_of_isMaxOn (hS : P.Smooth) {r σ Ω : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hΩ : 0 < Ω)
    (hmax : IsMaxOn (reduced r σ (tioliSurplus P)) (Set.Ici 0) Ω) :
    ratio P (P.cinv Ω) = 1 + r / σ := by
  have hlt := lt_sat_of_isMaxOn (tioliSurplus_shape P) (tioliSurplus_hasDerivWithinAt_sat hS) hr
    hmax
  have hD := hasDerivAt_tioliSurplus hS hΩ hlt
  have hfoc := (isMaxOn_reduced_iff_deriv (tioliSurplus_shape P).concaveOn_Ici hσ.le hΩ hD).mp
    hmax
  field_simp
  linarith

/-- Nosal and Rocheteau (2011), p. 275 (`d_b ≤ b`, buyers can hold more bonds than they spend):
in equilibrium holding bonds is not subsidised, `ω ≥ βφ` (else holding more bonds is always
better). -/
theorem IsCfEq.beta_mul_le (hβ0 : 0 < β) (he : IsCfEq P β κ M B φ ω t) : β * φ ≤ ω := by
  obtain ⟨hφ, -, -, -, ⟨hq, hdm0, hdb0, hdbb, hpay, hcf⟩, hopt⟩ := he
  have h1 := hopt ⟨t.q, t.dm, t.db, t.b + 1⟩ ⟨hq, hdm0, hdb0, by dsimp only; linarith, hpay, hcf⟩
  rw [obj_eq hφ.ne', obj_eq hφ.ne'] at h1
  dsimp only at h1
  set cb := (ω - β * φ) / β with hcb
  have hcbβ : cb * β = ω - β * φ := by rw [hcb]; field_simp
  have h2 : 0 ≤ cb := by linarith
  nlinarith [mul_nonneg h2 hβ0.le]

/-- Nosal and Rocheteau (2011), (10.45) at equality, p. 277: in equilibrium the seller's
participation constraint binds, `c(q) = φ(M + d_b)`. -/
theorem IsCfEq.pay_eq (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (he : IsCfEq P β κ M B φ ω t) :
    P.c t.q = φ * (M + t.db) := by
  obtain ⟨hφ, -, hdm, -, ⟨hq, hdm0, hdb0, hdbb, hpay, hcf⟩, hopt⟩ := he
  rw [← hdm]
  by_contra hne
  have hlt : P.c t.q < φ * (t.dm + t.db) := lt_of_le_of_ne hpay hne
  set ε := min t.dm ((φ * (t.dm + t.db) - P.c t.q) / φ) with hε
  have hε0 : 0 < ε := lt_min (hdm ▸ hM) (div_pos (sub_pos.mpr hlt) hφ)
  have hε1 : ε ≤ t.dm := min_le_left _ _
  have hε2 : ε * φ ≤ φ * (t.dm + t.db) - P.c t.q :=
    (le_div_iff₀ hφ).mp (min_le_right _ _)
  have hF : Feasible P κ φ ω ⟨t.q, t.dm - ε, t.db, t.b⟩ := by
    refine ⟨hq, by dsimp only; linarith, hdb0, hdbb, ?_, hcf⟩
    dsimp only
    nlinarith
  have h1 := hopt _ hF
  rw [obj_eq hφ.ne', obj_eq hφ.ne'] at h1
  dsimp only at h1
  nlinarith [mul_pos (mul_pos (rate_pos hβ0 hβ1) hφ) hε0, mul_pos hφ hε0]

/-- Nosal and Rocheteau (2011), p. 275 ("if `ω > βφ` ... buyers will choose to hold the exact
amount they spend in the DM; hence `d_b = b`"): in equilibrium, `βφ < ω` implies `d_b = B`. -/
theorem IsCfEq.db_eq_of_lt (hβ0 : 0 < β) (h : β * φ < ω) (he : IsCfEq P β κ M B φ ω t) :
    t.db = B := by
  obtain ⟨hφ, -, -, hb, ⟨hq, hdm0, hdb0, hdbb, hpay, hcf⟩, hopt⟩ := he
  rw [← hb]
  by_contra hne
  have hlt : t.db < t.b := lt_of_le_of_ne hdbb hne
  have h1 := hopt ⟨t.q, t.dm, t.db, t.db⟩ ⟨hq, hdm0, hdb0, le_rfl, hpay, hcf⟩
  rw [obj_eq hφ.ne', obj_eq hφ.ne'] at h1
  dsimp only at h1
  have hcb : 0 < (ω - β * φ) / β := div_pos (by linarith) hβ0
  nlinarith [mul_pos hcb (sub_pos.mpr hlt)]

/-- Nosal and Rocheteau (2011), (10.47) p. 276 (derivative-free): in equilibrium the liquid wealth
spent, `φ(M + d_b)`, maximises `u(c⁻¹(w)) − (1 + r)w` on `[0, ∞)`. -/
theorem IsCfEq.netValue_le (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M)
    (he : IsCfEq P β κ M B φ ω t) {w : ℝ} (hw : 0 ≤ w) :
    netValue P (rate β) w ≤ netValue P (rate β) (φ * (M + t.db)) := by
  have hpay' := he.pay_eq hβ0 hβ1 hM
  obtain ⟨hφ, -, hdm, -, ⟨hq, hdm0, hdb0, hdbb, hpay, hcf⟩, hopt⟩ := he
  have hr := rate_pos hβ0 hβ1
  have hloc : ∀ v, φ * t.db ≤ v →
      netValue P (rate β) v ≤ netValue P (rate β) (φ * (M + t.db)) := by
    intro v hv
    have hv0 : 0 ≤ v := (mul_nonneg hφ.le hdb0).trans hv
    have hsum : φ * ((v - φ * t.db) / φ + t.db) = v := by field_simp; ring
    have hF : Feasible P κ φ ω ⟨P.cinv v, (v - φ * t.db) / φ, t.db, t.b⟩ := by
      refine ⟨P.cinv_nonneg v, div_nonneg (sub_nonneg.mpr hv) hφ.le, hdb0, hdbb, ?_, hcf⟩
      dsimp only
      rw [hsum, P.c_cinv hv0]
    have h1 := hopt _ hF
    rw [obj_eq_of_pay (t := ⟨P.cinv v, (v - φ * t.db) / φ, t.db, t.b⟩) hφ.ne'
      (P.cinv_nonneg v) (by dsimp only; rw [hsum, P.c_cinv hv0]),
      obj_eq_of_pay hφ.ne' hq (by rw [hdm]; exact hpay')] at h1
    dsimp only at h1
    rw [hsum, hdm] at h1
    linarith
  have hΩy : φ * t.db < φ * (M + t.db) := by nlinarith
  have hΩ0 : 0 ≤ φ * (M + t.db) := by nlinarith
  have hlm : IsLocalMaxOn (netValue P (rate β)) (Set.Ici 0) (φ * (M + t.db)) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hΩy)] with v hv
    exact hloc v (le_of_lt hv)
  exact IsMaxOn.of_isLocalMaxOn_of_concaveOn (Set.mem_Ici.mpr hΩ0) hlm
    (netValue_concaveOn (by linarith)) (Set.mem_Ici.mpr hw)

/-- Nosal and Rocheteau (2011), (10.49)–(10.51) p. 276 (`λ ≥ 0`): in equilibrium, if
`βφ < ω` and `B > 0`, then `ω ≤ φ` (otherwise money would dominate bonds as means of payment). -/
theorem IsCfEq.le_of_lt (hβ0 : 0 < β) (hβ1 : β < 1) (hB : 0 < B) (h : β * φ < ω)
    (he : IsCfEq P β κ M B φ ω t) : ω ≤ φ := by
  have hdbB := he.db_eq_of_lt hβ0 h
  obtain ⟨hφ, hω, -, hb, ⟨hq, hdm0, hdb0, hdbb, hpay, hcf⟩, hopt⟩ := he
  have hκ : 0 ≤ κ := (mul_nonneg hω.le hdb0).trans hcf
  have hF : Feasible P κ φ ω ⟨t.q, t.dm + t.db, 0, 0⟩ := by
    refine ⟨hq, by dsimp only; linarith, le_rfl, le_rfl, ?_, ?_⟩
    · dsimp only; rw [add_zero]; exact hpay
    · dsimp only; rw [mul_zero]; exact hκ
  have h1 := hopt _ hF
  rw [obj_eq hφ.ne', obj_eq hφ.ne'] at h1
  dsimp only at h1
  rw [hb, hdbB] at h1
  set cb := (ω - β * φ) / β with hcb
  have hcbβ : cb * β = ω - β * φ := by rw [hcb]; field_simp
  have hrβ : rate β * β = 1 - β := by unfold rate; field_simp
  have h2 : cb * B ≤ rate β * φ * B := by nlinarith
  have h3 : cb ≤ rate β * φ := le_of_mul_le_mul_right h2 hB
  nlinarith [mul_le_mul_of_nonneg_right h3 hβ0.le]

/-- Nosal and Rocheteau (2011), (10.51) p. 276 (`λ > 0` iff `φ > ω`): in equilibrium, if bonds are
cheaper than money (`ω < φ`) the no-counterfeiting constraint binds, `ωd_b = κ`. -/
theorem IsCfEq.cf_binds (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (h : ω < φ)
    (he : IsCfEq P β κ M B φ ω t) : ω * t.db = κ := by
  obtain ⟨hφ, hω, hdm, -, ⟨hq, hdm0, hdb0, hdbb, hpay, hcf⟩, hopt⟩ := he
  by_contra hne
  have hlt : ω * t.db < κ := lt_of_le_of_ne hcf hne
  set ε := min t.dm ((κ - ω * t.db) / ω) with hε
  have hε0 : 0 < ε := lt_min (hdm ▸ hM) (div_pos (sub_pos.mpr hlt) hω)
  have hε1 : ε ≤ t.dm := min_le_left _ _
  have hε2 : ε * ω ≤ κ - ω * t.db := (le_div_iff₀ hω).mp (min_le_right _ _)
  have hF : Feasible P κ φ ω ⟨t.q, t.dm - ε, t.db + ε, t.b + ε⟩ := by
    refine ⟨hq, by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith, ?_, ?_⟩
    · dsimp only
      have : φ * (t.dm - ε + (t.db + ε)) = φ * (t.dm + t.db) := by ring
      rw [this]; exact hpay
    · dsimp only; nlinarith
  have h1 := hopt _ hF
  rw [obj_eq hφ.ne', obj_eq hφ.ne'] at h1
  dsimp only at h1
  set cb := (ω - β * φ) / β with hcb
  have hcbβ : cb * β = ω - β * φ := by rw [hcb]; field_simp
  have hrβ : rate β * β = 1 - β := by unfold rate; field_simp
  have h2 : cb < rate β * φ := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_right hc hβ0.le]
  nlinarith [mul_pos (sub_pos.mpr h2) hε0]

/-- Nosal and Rocheteau (2011), (10.47)–(10.59) pp. 276–279, the equilibrium characterisation
(necessity): with `β ∈ (0, 1)`, `M, B > 0` and `Ω₀ ≥ 0` solving the reduced problem with cost
`r`, every equilibrium has `q = c⁻¹(Ω₀)`, `φ(M + d_b) = Ω₀`, and one of: (case 1) `ω = φ`,
`d_b = B`, `φB ≤ κ`; (case 3) `βφ < ω < φ`, `d_b = B`, `ωB = κ`; (case 2) `ω = βφ`,
`ωd_b = κ`, `d_b ≤ B`. -/
theorem IsCfEq.cases (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 ≤ Ω₀)
    (he : IsCfEq P β κ M B φ ω t) :
    t.q = P.cinv Ω₀ ∧ φ * (M + t.db) = Ω₀ ∧
      ((ω = φ ∧ t.db = B ∧ φ * B ≤ κ) ∨ (β * φ < ω ∧ ω < φ ∧ t.db = B ∧ ω * B = κ) ∨
        (ω = β * φ ∧ ω * t.db = κ ∧ t.db ≤ B)) := by
  have hr := rate_pos hβ0 hβ1
  have hpay := he.pay_eq hβ0 hβ1 hM
  have hφ := he.1
  have hdb0 := he.2.2.2.2.1.2.2.1
  have hΩ : φ * (M + t.db) = Ω₀ :=
    eq_of_netValue_le hr hmax hΩ₀ (by nlinarith) fun w hw => he.netValue_le hβ0 hβ1 hM hw
  have hq : t.q = P.cinv Ω₀ := by rw [← hΩ, ← hpay, P.cinv_c he.2.2.2.2.1.1]
  refine ⟨hq, hΩ, ?_⟩
  rcases (he.beta_mul_le hβ0).lt_or_eq with hlt | heq
  · have hdbB := he.db_eq_of_lt hβ0 hlt
    rcases (he.le_of_lt hβ0 hβ1 hB hlt).lt_or_eq with hlt' | heq'
    · right; left
      exact ⟨hlt, hlt', hdbB, by rw [← hdbB]; exact he.cf_binds hβ0 hβ1 hM hlt'⟩
    · left
      refine ⟨heq', hdbB, ?_⟩
      have := he.2.2.2.2.1.2.2.2.2.2
      rw [heq', hdbB] at this
      exact this
  · right; right
    have hlt' : ω < φ := by rw [← heq]; nlinarith
    have hdbb := he.2.2.2.2.1.2.2.2.1
    rw [he.2.2.2.1] at hdbb
    exact ⟨heq.symm, he.cf_binds hβ0 hβ1 hM hlt', hdbb⟩

/-- Nosal and Rocheteau (2011), pp. 277–279, the equilibrium characterisation (sufficiency): with
`β ∈ (0, 1)`, `M ≥ 0` and `Ω₀ ≥ 0` solving the reduced problem with cost `r`, a plan with
`d_m = M`, `b = B`, `q = c⁻¹(Ω₀)`, `φ(M + d_b) = Ω₀`, `d_b ≥ 0` in one of the three cases is an
equilibrium. -/
theorem isCfEq_of_cases (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 ≤ M)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 ≤ Ω₀)
    (hφ : 0 < φ) (hω : 0 < ω) (hdm : t.dm = M) (hb : t.b = B) (hq : t.q = P.cinv Ω₀)
    (hpay : φ * (M + t.db) = Ω₀) (hdb : 0 ≤ t.db)
    (hc : (ω = φ ∧ t.db = B ∧ φ * B ≤ κ) ∨ (β * φ < ω ∧ ω < φ ∧ t.db = B ∧ ω * B = κ) ∨
        (ω = β * φ ∧ ω * t.db = κ ∧ t.db ≤ B)) :
    IsCfEq P β κ M B φ ω t := by
  have hr := rate_pos hβ0 hβ1
  have hpay' : P.c t.q = φ * (t.dm + t.db) := by rw [hq, P.c_cinv hΩ₀, hdm, hpay]
  have hdbb : t.db ≤ t.b := by
    rw [hb]
    rcases hc with h | h | h
    · exact h.2.1.le
    · exact h.2.2.1.le
    · exact h.2.2
  have hcf : ω * t.db ≤ κ := by
    rcases hc with h | h | h
    · rw [h.1, h.2.1]; exact h.2.2
    · rw [h.2.2.1]; exact h.2.2.2.le
    · exact h.2.1.le
  have hq0 : 0 ≤ t.q := by rw [hq]; exact P.cinv_nonneg _
  refine ⟨hφ, hω, hdm, hb, ⟨hq0, hdm ▸ hM, hdb, hdbb, hpay'.le, hcf⟩, fun t' hF' => ?_⟩
  have b1 := obj_le_bound (β := β) hφ hF'
  have b2 := netValue_le_of_isMaxOn hr hmax (w := φ * (t'.dm + t'.db))
    (by have := hF'.2.1; have := hF'.2.2.1; positivity)
  rw [obj_eq_of_pay hφ.ne' hq0 hpay', hdm, hpay, hb]
  obtain ⟨-, -, hdb0', hdbb', -, hcf'⟩ := hF'
  set cb := (ω - β * φ) / β with hcb
  have hcbβ : cb * β = ω - β * φ := by rw [hcb]; field_simp
  have hrβ : rate β * β = 1 - β := by unfold rate; field_simp
  rcases hc with ⟨hωφ, hdbB, -⟩ | ⟨hlt1, hlt2, hdbB, hωB⟩ | ⟨hωβ, hωdb, -⟩
  · have hcbr : cb = rate β * φ := by
      have : cb * β = rate β * φ * β := by rw [hcbβ, hωφ]; nlinarith
      exact mul_right_cancel₀ hβ0.ne' this
    rw [hdbB]
    nlinarith [mul_le_mul_of_nonneg_left hdbb' (mul_pos hr hφ).le]
  · have hcb0 : 0 ≤ cb := by nlinarith
    have hcbr : cb ≤ rate β * φ := by
      by_contra hc'
      push Not at hc'
      nlinarith [mul_lt_mul_of_pos_right hc' hβ0]
    have hdbB' : t'.db ≤ B := by
      by_contra hc'
      push Not at hc'
      nlinarith [mul_lt_mul_of_pos_left hc' hω]
    rw [hdbB]
    nlinarith [mul_le_mul_of_nonneg_left hdbb' hcb0,
      mul_le_mul_of_nonneg_left hdbB' (sub_nonneg.mpr hcbr)]
  · have hcb0 : cb = 0 := by
      have : cb * β = 0 := by rw [hcbβ, hωβ]; ring
      exact (mul_eq_zero.mp this).resolve_right hβ0.ne'
    have hdb' : t'.db ≤ t.db := by
      by_contra hc'
      push Not at hc'
      nlinarith [mul_lt_mul_of_pos_left hc' hω]
    rw [hcb0]
    nlinarith [mul_le_mul_of_nonneg_left hdb' (mul_pos hr hφ).le]

/-- Nosal and Rocheteau (2011), p. 276 (`d_b = 0` never happens for `κ > 0`): with `κ > 0`,
`B > 0`, every equilibrium has `d_b > 0`, so the printed claim "`d_b = 0` only if `ω = φ`" is
vacuous there. -/
theorem IsCfEq.db_pos (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B) (hκ : 0 < κ)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 ≤ Ω₀)
    (he : IsCfEq P β κ M B φ ω t) : 0 < t.db := by
  obtain ⟨-, -, hc⟩ := he.cases hβ0 hβ1 hM hB hmax hΩ₀
  rcases hc with h | h | h
  · rw [h.2.1]; exact hB
  · rw [h.2.2.1]; exact hB
  · by_contra h0
    have : t.db = 0 := le_antisymm (not_lt.mp h0) he.2.2.2.2.1.2.2.1
    rw [this, mul_zero] at h
    linarith [h.2.1]

/-- Nosal and Rocheteau (2011), (10.54) p. 277, regime 1 (the no-counterfeiting constraint does not
bind): if `(B/(M + B))c(q) ≤ κ`, the unique equilibrium is `ω = φ = c(q)/(M + B)`, `d_b = B`. -/
theorem isCfEq_iff_regime1 (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 < Ω₀)
    (hs : B / (M + B) * Ω₀ ≤ κ) :
    IsCfEq P β κ M B φ ω t ↔ t = ⟨P.cinv Ω₀, M, B, B⟩ ∧ φ = Ω₀ / (M + B) ∧ ω = φ := by
  have hMB : 0 < M + B := by linarith
  have hs' : B * Ω₀ ≤ κ * (M + B) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hMB] at hs; exact hs
  constructor
  · intro he
    have hφ := he.1
    have hω := he.2.1
    obtain ⟨hq, hpay, hc⟩ := he.cases hβ0 hβ1 hM hB hmax hΩ₀.le
    rcases hc with ⟨hωφ, hdbB, -⟩ | ⟨-, hlt2, hdbB, hωB⟩ | ⟨hωβ, hωdb, hdbB⟩
    · refine ⟨?_, ?_, hωφ⟩
      · obtain ⟨q, dm, db, b⟩ := t
        simp only [Plan.mk.injEq]
        exact ⟨hq, he.2.2.1, hdbB, he.2.2.2.1⟩
      · rw [eq_div_iff hMB.ne', ← hpay, hdbB]
    · exfalso
      rw [hdbB] at hpay
      have : κ * (M + B) < B * Ω₀ := by rw [← hpay, ← hωB]; nlinarith [mul_pos hB hMB]
      linarith
    · exfalso
      have hdb0 := he.2.2.2.2.1.2.2.1
      have key : B * Ω₀ - κ * (M + B) = φ * (M * (B - β * t.db) + (1 - β) * B * t.db) := by
        rw [← hpay, ← hωdb, hωβ]; ring
      have h1 : 0 < M * (B - β * t.db) := mul_pos hM (by nlinarith)
      have h2 : 0 ≤ (1 - β) * B * t.db := by
        have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - β) hB.le) hdb0; exact this
      have : 0 < φ * (M * (B - β * t.db) + (1 - β) * B * t.db) := mul_pos hφ (by linarith)
      linarith
  · rintro ⟨rfl, hφe, hωφ⟩
    have hφ : 0 < φ := by rw [hφe]; exact div_pos hΩ₀ hMB
    have hpay : φ * (M + B) = Ω₀ := by rw [hφe]; field_simp
    refine isCfEq_of_cases hβ0 hβ1 hM.le hmax hΩ₀.le hφ (hωφ ▸ hφ) rfl rfl rfl hpay hB.le
      (Or.inl ⟨hωφ, rfl, ?_⟩)
    have : φ * B * (M + B) ≤ κ * (M + B) := by nlinarith
    exact le_of_mul_le_mul_right this hMB

/-- Nosal and Rocheteau (2011), (10.55)–(10.56) pp. 277–278, regime 2 (only the no-counterfeiting
constraint binds): if `κ ≥ 0` and `κ/β ≤ (B/(M + B))c(q)`, the unique equilibrium is
`φ = (c(q) − κ/β)/M`, `ω = βφ` (`r_b = r`), `d_b = κ/ω`. -/
theorem isCfEq_iff_regime2 (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 < Ω₀)
    (hκ : 0 ≤ κ) (hs : κ / β ≤ B / (M + B) * Ω₀) :
    IsCfEq P β κ M B φ ω t ↔
      t = ⟨P.cinv Ω₀, M, κ / ω, B⟩ ∧ φ = (Ω₀ - κ / β) / M ∧ ω = β * φ := by
  have hMB : 0 < M + B := by linarith
  have hs' : κ * (M + B) ≤ B * Ω₀ * β := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hβ0 hMB] at hs; exact hs
  constructor
  · intro he
    have hφ := he.1
    have hω := he.2.1
    obtain ⟨hq, hpay, hc⟩ := he.cases hβ0 hβ1 hM hB hmax hΩ₀.le
    rcases hc with ⟨hωφ, hdbB, hφB⟩ | ⟨hlt1, -, hdbB, hωB⟩ | ⟨hωβ, hωdb, hdbB⟩
    · exfalso
      rw [hdbB] at hpay
      rw [← hpay] at hs'
      nlinarith [mul_pos (mul_pos hφ hB) hMB, mul_le_mul_of_nonneg_right hφB hMB.le]
    · exfalso
      rw [hdbB] at hpay
      rw [← hpay, ← hωB] at hs'
      nlinarith [mul_lt_mul_of_pos_right hlt1 (mul_pos hB hMB)]
    · have hdb : t.db = κ / ω := by rw [eq_div_iff hω.ne', mul_comm]; exact hωdb
      refine ⟨?_, ?_, hωβ⟩
      · obtain ⟨q, dm, db, b⟩ := t
        simp only [Plan.mk.injEq]
        exact ⟨hq, he.2.2.1, hdb, he.2.2.2.1⟩
      · rw [eq_div_iff hM.ne']
        have : φ * t.db = κ / β := by
          rw [eq_div_iff hβ0.ne', ← hωdb, hωβ]; ring
        linarith
  · rintro ⟨rfl, hφe, hωβ⟩
    have hlt : κ / β < Ω₀ := by
      have h1 : κ * (M + B) < Ω₀ * β * (M + B) := by nlinarith [mul_pos (mul_pos hΩ₀ hβ0) hM]
      rw [div_lt_iff₀ hβ0]
      exact lt_of_mul_lt_mul_right h1 hMB.le
    have hφ : 0 < φ := by rw [hφe]; exact div_pos (by linarith) hM
    have hω : 0 < ω := by rw [hωβ]; positivity
    have hφκ : φ * (κ / ω) = κ / β := by rw [hωβ]; field_simp
    have hpay : φ * (M + κ / ω) = Ω₀ := by
      rw [mul_add, hφκ, hφe]; field_simp; ring
    refine isCfEq_of_cases hβ0 hβ1 hM.le hmax hΩ₀.le hφ hω rfl rfl rfl hpay
      (div_nonneg hκ hω.le) (Or.inr (Or.inr ⟨hωβ, by field_simp, ?_⟩))
    dsimp only
    rw [div_le_iff₀ hω, hωβ, hφe]
    have e : B * (β * ((Ω₀ - κ / β) / M)) = (B * Ω₀ * β - κ * B) / M := by field_simp
    rw [e, le_div_iff₀ hM]
    linarith

/-- Nosal and Rocheteau (2011), (10.57)–(10.59) p. 279, regime 3 (both constraints bind): if
`κ/c(q) < B/(M + B) < κ/(βc(q))`, the unique equilibrium is `φ = c(q)/(M + B)` (10.58),
`ω = κ/B`, `d_b = B`. -/
theorem isCfEq_iff_regime3 (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 < Ω₀)
    (hs1 : κ < B / (M + B) * Ω₀) (hs2 : B / (M + B) * Ω₀ < κ / β) :
    IsCfEq P β κ M B φ ω t ↔ t = ⟨P.cinv Ω₀, M, B, B⟩ ∧ φ = Ω₀ / (M + B) ∧ ω = κ / B := by
  have hMB : 0 < M + B := by linarith
  have hs1' : κ * (M + B) < B * Ω₀ := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hMB] at hs1; exact hs1
  have hs2' : B * Ω₀ * β < κ * (M + B) := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hMB hβ0] at hs2; exact hs2
  constructor
  · intro he
    have hφ := he.1
    have hω := he.2.1
    obtain ⟨hq, hpay, hc⟩ := he.cases hβ0 hβ1 hM hB hmax hΩ₀.le
    rcases hc with ⟨hωφ, hdbB, hφB⟩ | ⟨-, -, hdbB, hωB⟩ | ⟨hωβ, hωdb, hdbB⟩
    · exfalso
      rw [hdbB] at hpay
      rw [← hpay] at hs1'
      nlinarith [mul_le_mul_of_nonneg_right hφB hMB.le]
    · refine ⟨?_, ?_, ?_⟩
      · obtain ⟨q, dm, db, b⟩ := t
        simp only [Plan.mk.injEq]
        exact ⟨hq, he.2.2.1, hdbB, he.2.2.2.1⟩
      · rw [eq_div_iff hMB.ne', ← hpay, hdbB]
      · rw [eq_div_iff hB.ne', hωB]
    · exfalso
      have hdb0 := he.2.2.2.2.1.2.2.1
      have key : B * Ω₀ * β - κ * (M + B) = β * φ * M * (B - t.db) := by
        rw [← hpay, ← hωdb, hωβ]; ring
      have : 0 ≤ β * φ * M * (B - t.db) :=
        mul_nonneg (mul_nonneg (mul_nonneg hβ0.le hφ.le) hM.le) (sub_nonneg.mpr hdbB)
      linarith
  · rintro ⟨rfl, hφe, hωe⟩
    have hφ : 0 < φ := by rw [hφe]; exact div_pos hΩ₀ hMB
    have hκ : 0 < κ := by
      by_contra h
      push Not at h
      nlinarith [mul_pos (mul_pos hB hΩ₀) hβ0]
    have hω : 0 < ω := by rw [hωe]; exact div_pos hκ hB
    have hpay : φ * (M + B) = Ω₀ := by rw [hφe]; field_simp
    refine isCfEq_of_cases hβ0 hβ1 hM.le hmax hΩ₀.le hφ hω rfl rfl rfl hpay hB.le
      (Or.inr (Or.inl ⟨?_, ?_, rfl, by rw [hωe]; field_simp⟩))
    · rw [hωe, hφe, lt_div_iff₀ hB]
      rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ hMB]
      linarith
    · rw [hωe, hφe, div_lt_div_iff₀ hB hMB]
      linarith

/-- Nosal and Rocheteau (2011), (10.57) p. 279: in regime 3 the relative price of bonds is
`ω/φ = (κ/c(q))(M + B)/B`. -/
theorem relPrice_regime3 {Ω₀ M B κ : ℝ} (hΩ₀ : 0 < Ω₀) (hMB : 0 < M + B) :
    (κ / B) / (Ω₀ / (M + B)) = κ / Ω₀ * ((M + B) / B) := by
  field_simp

/-- Nosal and Rocheteau (2011), pp. 277–279: for every `DMPrefs`, `β ∈ (0, 1)`, `κ > 0` and
`M, B > 0`, the equilibrium `(φ, ω, (q, d_m, d_b, b))` exists and is unique. -/
theorem existsUnique_isCfEq (P : DMPrefs) {β κ M B : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hκ : 0 < κ) (hM : 0 < M) (hB : 0 < B) :
    ∃! x : ℝ × ℝ × Plan, IsCfEq P β κ M B x.1 x.2.1 x.2.2 := by
  have hr := rate_pos hβ0 hβ1
  set Ω₀ := zD (tS P) 1 (rate β) with hΩdef
  have hspec := zD_spec (σ := 1) (tS_demandShape (P := P)) hr
  have hΩ₀ : 0 < Ω₀ := pos_of_isMaxOn (tS_demandShape (P := P)) one_pos hspec.2 hspec.1
  have hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀ :=
    zD_isMaxOn_reduced hr
  by_cases h1 : B / (M + B) * Ω₀ ≤ κ
  · have hiff := fun φ ω t => isCfEq_iff_regime1 (P := P) (φ := φ) (ω := ω) (t := t) hβ0 hβ1
      hM hB hmax hΩ₀ h1
    refine ⟨(Ω₀ / (M + B), Ω₀ / (M + B), ⟨P.cinv Ω₀, M, B, B⟩), (hiff _ _ _).mpr
      ⟨rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨φ, ω, t⟩ hx
    obtain ⟨ht, hφ, hω⟩ := (hiff φ ω t).mp hx
    simp only [Prod.mk.injEq]
    exact ⟨hφ, hω.trans hφ, ht⟩
  · by_cases h2 : κ / β ≤ B / (M + B) * Ω₀
    · have hiff := fun φ ω t => isCfEq_iff_regime2 (P := P) (φ := φ) (ω := ω) (t := t) hβ0 hβ1
        hM hB hmax hΩ₀ hκ.le h2
      refine ⟨((Ω₀ - κ / β) / M, β * ((Ω₀ - κ / β) / M),
        ⟨P.cinv Ω₀, M, κ / (β * ((Ω₀ - κ / β) / M)), B⟩), (hiff _ _ _).mpr ⟨rfl, rfl, rfl⟩, ?_⟩
      rintro ⟨φ, ω, t⟩ hx
      obtain ⟨ht, hφ, hω⟩ := (hiff φ ω t).mp hx
      simp only [Prod.mk.injEq]
      refine ⟨hφ, by rw [hω, hφ], ?_⟩
      rw [ht, hω, hφ]
    · push Not at h1 h2
      have hiff := fun φ ω t => isCfEq_iff_regime3 (P := P) (φ := φ) (ω := ω) (t := t) hβ0 hβ1
        hM hB hmax hΩ₀ h1 h2
      refine ⟨(Ω₀ / (M + B), κ / B, ⟨P.cinv Ω₀, M, B, B⟩), (hiff _ _ _).mpr ⟨rfl, rfl, rfl⟩, ?_⟩
      rintro ⟨φ, ω, t⟩ hx
      obtain ⟨ht, hφ, hω⟩ := (hiff φ ω t).mp hx
      simp only [Prod.mk.injEq]
      exact ⟨hφ, hω, ht⟩

/-- Nosal and Rocheteau (2011), (10.49) p. 276: `λ + μ = r`. -/
theorem lam_add_mu {β φ ω : ℝ} (hβ : 0 < β) : lam β φ ω + mu β φ ω = rate β := by
  unfold lam mu rate
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (10.47)–(10.51) p. 276, the Kuhn–Tucker conditions in
equilibrium: under `DMPrefs.Smooth`, `u'(q)/c'(q) = 1 + r` (10.47), `λ + μ = r` (10.49), the
first-order condition (10.48) holds at equality, `λ, μ ≥ 0`, and complementary slackness
`λ(κ − ωd_b) = 0`, `μ(B − d_b) = 0`. -/
theorem IsCfEq.kkt (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 < Ω₀)
    (he : IsCfEq P β κ M B φ ω t) :
    ratio P t.q = 1 + rate β ∧ lam β φ ω + mu β φ ω = rate β ∧
      ratio P t.q - 1 - lam β φ ω - mu β φ ω = 0 ∧ 0 ≤ lam β φ ω ∧ 0 ≤ mu β φ ω ∧
      lam β φ ω * (κ - ω * t.db) = 0 ∧ mu β φ ω * (B - t.db) = 0 := by
  have hr := rate_pos hβ0 hβ1
  have hφ := he.1
  obtain ⟨hq, -, hc⟩ := he.cases hβ0 hβ1 hM hB hmax hΩ₀.le
  have hrat : ratio P t.q = 1 + rate β := by
    rw [hq, ratio_eq_of_isMaxOn hS hr one_pos hΩ₀ hmax, div_one]
  have hsum := lam_add_mu (φ := φ) (ω := ω) hβ0
  have hlam0 : 0 ≤ lam β φ ω ↔ ω ≤ φ := by
    rw [lam, div_nonneg_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · rwa [sub_nonneg, div_le_one hφ] at h
      · linarith
    · intro h; left; exact ⟨by rwa [sub_nonneg, div_le_one hφ], hβ0.le⟩
  have hmu0 : 0 ≤ mu β φ ω ↔ β * φ ≤ ω := by
    rw [mu, div_nonneg_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · rwa [sub_nonneg, le_div_iff₀ hφ] at h
      · linarith
    · intro h; left; exact ⟨by rwa [sub_nonneg, le_div_iff₀ hφ], hβ0.le⟩
  refine ⟨hrat, hsum, by rw [hrat]; linarith, ?_⟩
  rcases hc with ⟨hωφ, hdbB, -⟩ | ⟨hlt1, hlt2, hdbB, hωB⟩ | ⟨hωβ, hωdb, -⟩
  · have hl : lam β φ ω = 0 := by rw [lam, hωφ, div_self hφ.ne', sub_self, zero_div]
    refine ⟨hl.ge, hmu0.mpr (by rw [hωφ]; nlinarith), by rw [hl, zero_mul], ?_⟩
    rw [hdbB, sub_self, mul_zero]
  · refine ⟨hlam0.mpr hlt2.le, hmu0.mpr hlt1.le, ?_, ?_⟩
    · rw [hdbB, hωB, sub_self, mul_zero]
    · rw [hdbB, sub_self, mul_zero]
  · have hm : mu β φ ω = 0 := by
      rw [mu, hωβ, mul_div_assoc, div_self hφ.ne', mul_one, sub_self, zero_div]
    refine ⟨hlam0.mpr (by rw [hωβ]; nlinarith), hm.ge, ?_, by rw [hm, zero_mul]⟩
    rw [hωdb, sub_self, mul_zero]

/-- Nosal and Rocheteau (2011), p. 276 ("`λ = μ = 0` cannot occur in equilibrium"): `λ + μ = r > 0`.
-/
theorem not_lam_mu_zero {β φ ω : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ (lam β φ ω = 0 ∧ mu β φ ω = 0) := by
  rintro ⟨h1, h2⟩
  have := lam_add_mu (φ := φ) (ω := ω) hβ0
  rw [h1, h2, add_zero] at this
  exact absurd this (rate_pos hβ0 hβ1).ne

/-- Nosal and Rocheteau (2011), Figure 10.5 p. 278: for `β ∈ (0, 1)`, `κ > 0` and `Ω > 0`,
`relPrice β κ Ω s = max β (κ/(Ω max(s, κ/Ω)))`. -/
theorem relPrice_eq_max {β κ Ω : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ) (hΩ : 0 < Ω)
    (s : ℝ) : relPrice β κ Ω s = max β (κ / (Ω * max s (κ / Ω))) := by
  unfold relPrice
  split_ifs with h1 h2
  · have hs : s ≤ κ / Ω := by rw [le_div_iff₀ hΩ]; exact h1
    rw [max_eq_right hs, mul_div_cancel₀ _ hΩ.ne', div_self hκ.ne', max_eq_right hβ1.le]
  · have hs : κ / Ω ≤ s := by
      rw [div_le_iff₀ hΩ]; push Not at h1; exact h1.le
    rw [max_eq_left hs]
    have hpos : 0 < Ω * s := by push Not at h1; nlinarith
    refine (max_eq_right ?_).symm
    rw [le_div_iff₀ hpos]
    rw [lt_div_iff₀ hβ0] at h2
    nlinarith
  · have hs : κ / Ω ≤ s := by
      rw [div_le_iff₀ hΩ]; push Not at h1; exact h1.le
    rw [max_eq_left hs]
    have hpos : 0 < Ω * s := by push Not at h1; nlinarith
    refine (max_eq_left ?_).symm
    rw [div_le_iff₀ hpos]
    push Not at h2
    rw [div_le_iff₀ hβ0] at h2
    nlinarith

/-- Nosal and Rocheteau (2011), Figure 10.5 p. 278: the price of bonds is a continuous function of
the relative supply of bonds. -/
theorem relPrice_continuous {β κ Ω : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ) (hΩ : 0 < Ω) :
    Continuous (relPrice β κ Ω) := by
  have he : relPrice β κ Ω = fun s => max β (κ / (Ω * max s (κ / Ω))) :=
    funext (relPrice_eq_max hβ0 hβ1 hκ hΩ)
  rw [he]
  refine continuous_const.max (continuous_const.div
    (continuous_const.mul (continuous_id.max continuous_const)) fun s => ?_)
  have : κ / Ω ≤ max s (κ / Ω) := le_max_right _ _
  have : 0 < κ / Ω := div_pos hκ hΩ
  positivity

/-- Nosal and Rocheteau (2011), Figure 10.5 p. 278 and p. 279 ("As the relative supply of bonds
increases, the relative price of newly issued bonds decreases"): `relPrice` is antitone. -/
theorem relPrice_antitone {β κ Ω : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ) (hΩ : 0 < Ω) :
    Antitone (relPrice β κ Ω) := by
  intro s₁ s₂ hs
  rw [relPrice_eq_max hβ0 hβ1 hκ hΩ, relPrice_eq_max hβ0 hβ1 hκ hΩ]
  refine max_le_max le_rfl ?_
  have h1 : 0 < Ω * max s₁ (κ / Ω) :=
    mul_pos hΩ ((div_pos hκ hΩ).trans_le (le_max_right _ _))
  exact div_le_div_of_nonneg_left hκ.le h1
    (mul_le_mul_of_nonneg_left (max_le_max hs le_rfl) hΩ.le)

/-- Nosal and Rocheteau (2011), (10.57) p. 279 and Figure 10.5: on `[κ/Ω, κ/(βΩ)]` the relative
price `κ/(Ωs)` is strictly decreasing. -/
theorem relPrice_strictAntiOn {β κ Ω : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hκ : 0 < κ)
    (hΩ : 0 < Ω) : StrictAntiOn (relPrice β κ Ω) (Set.Icc (κ / Ω) (κ / (β * Ω))) := by
  have hval : ∀ s ∈ Set.Icc (κ / Ω) (κ / (β * Ω)), relPrice β κ Ω s = κ / (Ω * s) := by
    intro s hs
    rw [relPrice_eq_max hβ0 hβ1 hκ hΩ, max_eq_left hs.1]
    have hpos : 0 < Ω * s := mul_pos hΩ ((div_pos hκ hΩ).trans_le hs.1)
    refine max_eq_right ?_
    rw [le_div_iff₀ hpos]
    have := hs.2
    rw [le_div_iff₀ (mul_pos hβ0 hΩ)] at this
    nlinarith
  intro s₁ h₁ s₂ h₂ hlt
  rw [hval s₁ h₁, hval s₂ h₂]
  have hp : 0 < Ω * s₁ := mul_pos hΩ ((div_pos hκ hΩ).trans_le h₁.1)
  exact div_lt_div_of_pos_left hκ hp (mul_lt_mul_of_pos_left hlt hΩ)

/-- Nosal and Rocheteau (2011), Figure 10.5 p. 278: for `β < 1` and `κ ≥ 0`, the relative price
is below one iff `κ < sΩ`. -/
theorem relPrice_lt_one_iff {β κ Ω s : ℝ} (hβ1 : β < 1) (hκ : 0 ≤ κ) :
    relPrice β κ Ω s < 1 ↔ κ < s * Ω := by
  unfold relPrice
  split_ifs with h1 h2
  · exact ⟨fun h => absurd h (lt_irrefl 1), fun h => absurd h1 (not_le.mpr h)⟩
  · push Not at h1
    refine ⟨fun _ => h1, fun _ => ?_⟩
    have hpos : 0 < Ω * s := by nlinarith
    rw [div_lt_one hpos]; linarith
  · push Not at h1
    exact ⟨fun _ => h1, fun _ => hβ1⟩

/-- Nosal and Rocheteau (2011), Figure 10.5 p. 278 and pp. 277–279: in every equilibrium the
relative price of bonds is `ω/φ = relPrice β κ c(q) (B/(M + B))`. -/
theorem IsCfEq.relPrice_eq (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 ≤ Ω₀)
    (he : IsCfEq P β κ M B φ ω t) : ω / φ = relPrice β κ Ω₀ (B / (M + B)) := by
  have hφ := he.1
  have hω := he.2.1
  have hMB : 0 < M + B := by linarith
  obtain ⟨-, hpay, hc⟩ := he.cases hβ0 hβ1 hM hB hmax hΩ₀
  unfold relPrice
  rcases hc with ⟨hωφ, hdbB, hφB⟩ | ⟨hlt1, hlt2, hdbB, hωB⟩ | ⟨hωβ, hωdb, hdbB⟩
  · rw [hdbB] at hpay
    have hs : B / (M + B) * Ω₀ = φ * B := by rw [← hpay]; field_simp
    rw [hs, hωφ, div_self hφ.ne']
    simp only [hφB, ↓reduceIte]
  · rw [hdbB] at hpay
    have hs : B / (M + B) * Ω₀ = φ * B := by rw [← hpay]; field_simp
    have h1 : ¬ φ * B ≤ κ := by rw [← hωB]; push Not; nlinarith
    have h2 : φ * B < κ / β := by rw [lt_div_iff₀ hβ0, ← hωB]; nlinarith
    rw [hs]
    simp only [h1, h2, ↓reduceIte]
    rw [← hωB]
    have : Ω₀ * (B / (M + B)) = φ * B := by rw [mul_comm]; exact hs
    rw [this]
    field_simp
  · have hdb0 := he.2.2.2.2.1.2.2.1
    have hκ : 0 ≤ κ := by rw [← hωdb]; positivity
    have key : B * Ω₀ * β - κ * (M + B) = β * φ * M * (B - t.db) := by
      rw [← hpay, ← hωdb, hωβ]; ring
    have hge : κ / β ≤ B / (M + B) * Ω₀ := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hβ0 hMB]
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hβ0.le hφ.le) hM.le) (sub_nonneg.mpr hdbB)]
    have h1 : ¬ B / (M + B) * Ω₀ ≤ κ := by
      intro h
      have hpos : 0 < B / (M + B) * Ω₀ := by
        rw [← hpay]; have := div_pos hB hMB; positivity
      have : κ / β ≤ κ := hge.trans h
      rw [div_le_iff₀ hβ0] at this
      nlinarith
    simp only [h1, not_lt.mpr hge, ↓reduceIte]
    rw [hωβ, mul_div_assoc, div_self hφ.ne', mul_one]

/-- Nosal and Rocheteau (2011), p. 279 ("bonds will pay interest provided ... `B/(M + B) >
κ/c(q)`"): in equilibrium `r_b > 0` iff `κ < (B/(M + B))c(q)`. -/
theorem IsCfEq.bondRate_pos_iff (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 < Ω₀)
    (he : IsCfEq P β κ M B φ ω t) : 0 < bondRate φ ω ↔ κ < B / (M + B) * Ω₀ := by
  have hφ := he.1
  have hω := he.2.1
  have hκ : 0 ≤ κ := (mul_nonneg hω.le he.2.2.2.2.1.2.2.1).trans he.2.2.2.2.1.2.2.2.2.2
  rw [Bonds.bondRate_pos_iff hω, ← relPrice_lt_one_iff hβ1 hκ,
    ← he.relPrice_eq hβ0 hβ1 hM hB hmax hΩ₀.le, div_lt_one hφ]

/-- Nosal and Rocheteau (2011), p. 277 ("the interest rate paid by bonds is `r_b = r`"): if
`ω = βφ`, then `r_b = r`. -/
theorem bondRate_eq_rate (hβ0 : 0 < β) (hφ : 0 < φ) (h : ω = β * φ) :
    bondRate φ ω = rate β := by
  rw [bondRate, rate, h]
  field_simp

/-- Nosal and Rocheteau (2011), (10.55) p. 277 and p. 278 ("The value of money decreases with the
cost of producing counterfeits"): for equilibria in regime 2 at `κ₁ < κ₂`, `φ₂ < φ₁`. -/
theorem IsCfEq.phi_lt_of_kappa_lt {κ₁ κ₂ φ₁ φ₂ ω₁ ω₂ : ℝ} {t₁ t₂ : Plan} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 < Ω₀)
    (hκ₁ : 0 ≤ κ₁) (hs₂ : κ₂ / β ≤ B / (M + B) * Ω₀) (hκ : κ₁ < κ₂)
    (he₁ : IsCfEq P β κ₁ M B φ₁ ω₁ t₁) (he₂ : IsCfEq P β κ₂ M B φ₂ ω₂ t₂) : φ₂ < φ₁ := by
  have hs₁ : κ₁ / β ≤ B / (M + B) * Ω₀ :=
    le_trans (div_le_div_of_nonneg_right hκ.le hβ0.le) hs₂
  have e₁ := ((isCfEq_iff_regime2 hβ0 hβ1 hM hB hmax hΩ₀ hκ₁ hs₁).mp he₁).2.1
  have e₂ := ((isCfEq_iff_regime2 hβ0 hβ1 hM hB hmax hΩ₀ (hκ₁.trans hκ.le) hs₂).mp he₂).2.1
  rw [e₁, e₂]
  exact div_lt_div_of_pos_right (by linarith [div_lt_div_of_pos_right hκ hβ0]) hM

/-- Nosal and Rocheteau (2011), p. 278 ("If counterfeited bonds can be produced at no cost,
`κ = 0`, ... the value of money is the one that prevails in a pure monetary economy"): at
`κ = 0` the equilibrium has `φ = c(q)/M`, `ω = βφ`, and no bonds are spent. -/
theorem IsCfEq.phi_kappa_zero (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M) (hB : 0 < B)
    (hmax : IsMaxOn (reduced (rate β) 1 (tioliSurplus P)) (Set.Ici 0) Ω₀) (hΩ₀ : 0 < Ω₀)
    (he : IsCfEq P β 0 M B φ ω t) : φ = Ω₀ / M ∧ ω = β * φ ∧ t.db = 0 := by
  have hs : 0 / β ≤ B / (M + B) * Ω₀ := by
    rw [zero_div]; have := div_pos hB (by linarith : 0 < M + B); positivity
  obtain ⟨ht, hφ, hω⟩ := (isCfEq_iff_regime2 hβ0 hβ1 hM hB hmax hΩ₀ le_rfl hs).mp he
  refine ⟨by rw [hφ, zero_div, sub_zero], hω, by rw [ht, zero_div]⟩

/-- Nosal and Rocheteau (2011), p. 276, correction: the printed claim "`d_b = 0` only if `ω = φ`"
is false at `κ = 0` (allowed on p. 278): with `u = 2√q`, `c = q`, `β = 1/2`, `M = B = 1`, the
equilibrium has `d_b = 0` and `ω = 1/8 ≠ 1/4 = φ`. -/
theorem printed_db_zero_false :
    ∃ (φ ω : ℝ) (t : Plan), IsCfEq sqrtLinear (1 / 2) 0 1 1 φ ω t ∧ t.db = 0 ∧ ω ≠ φ := by
  refine ⟨1 / 4, 1 / 8, ⟨sqrtLinear.cinv (1 / 4), 1, 0, 1⟩, ?_, rfl, by norm_num⟩
  refine (isCfEq_iff_regime2 (by norm_num) (by norm_num) one_pos one_pos sqrt_isMaxOn_rate
    (by norm_num) le_rfl (by norm_num)).mpr ⟨?_, by norm_num, by norm_num⟩
  simp only [zero_div]

/-- Nosal and Rocheteau (2011), (10.54) p. 277, non-vacuity of regime 1: with `u = 2√q`, `c = q`,
`β = 1/2` (`c(q) = 1/4`), `M = B = 1` and `κ = 1/4`, `φ = ω = 1/8`, `d_b = 1`. -/
theorem regime1_instance :
    IsCfEq sqrtLinear (1 / 2) (1 / 4) 1 1 (1 / 8) (1 / 8) ⟨sqrtLinear.cinv (1 / 4), 1, 1, 1⟩ :=
  (isCfEq_iff_regime1 (by norm_num) (by norm_num) one_pos one_pos sqrt_isMaxOn_rate
    (by norm_num) (by norm_num)).mpr ⟨rfl, by norm_num, rfl⟩

/-- Nosal and Rocheteau (2011), (10.55)–(10.56) pp. 277–278, non-vacuity of regime 2: with
`u = 2√q`, `c = q`, `β = 1/2`, `M = B = 1` and `κ = 1/32`, `φ = 3/16`, `ω = 3/32`,
`d_b = 1/3`. -/
theorem regime2_instance :
    IsCfEq sqrtLinear (1 / 2) (1 / 32) 1 1 (3 / 16) (3 / 32)
      ⟨sqrtLinear.cinv (1 / 4), 1, 1 / 3, 1⟩ :=
  (isCfEq_iff_regime2 (by norm_num) (by norm_num) one_pos one_pos sqrt_isMaxOn_rate
    (by norm_num) (by norm_num) (by norm_num)).mpr ⟨by norm_num, by norm_num, by norm_num⟩

/-- Nosal and Rocheteau (2011), (10.57)–(10.59) p. 279, non-vacuity of regime 3: with `u = 2√q`,
`c = q`, `β = 1/2`, `M = B = 1` and `κ = 1/10`, `φ = 1/8`, `ω = 1/10` (`ω/φ = 4/5`),
`d_b = 1`. -/
theorem regime3_instance :
    IsCfEq sqrtLinear (1 / 2) (1 / 10) 1 1 (1 / 8) (1 / 10)
      ⟨sqrtLinear.cinv (1 / 4), 1, 1, 1⟩ :=
  (isCfEq_iff_regime3 (by norm_num) (by norm_num) one_pos one_pos sqrt_isMaxOn_rate
    (by norm_num) (by norm_num) (by norm_num)).mpr ⟨rfl, by norm_num, by norm_num⟩

end NosalRocheteau.CompetingMedia.CounterfeitBonds
