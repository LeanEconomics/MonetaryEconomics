/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRPropertiesOfMoney.Reservation
import NRMoneyInEquilibrium.MoneyDemand
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen

/-!
# Costly record keeping

Nosal and Rocheteau (2011), Chapter 8 "Money and Credit", Section 8.2 "Costly Record Keeping",
pp. 202–207, eqs. (8.15)–(8.21).

A matched buyer draws a match-specific preference shock `ε ∼ F` (a probability measure `μ` on
`[0, ε_max]`, `ShockOn`) and gets `ε u(q)`; recording a credit trade costs him `ζ > 0`. The
efficient quantity `q*_ε` is the Ch 5 core `qstarEps`; we assume `AllRoots` (so that it exists for
every `ε > 0`) and, where derivatives appear, `DMPrefs.Smooth`; `u = 2√q`, `c = q` satisfies both
(`standing_instance`).

* (8.15): `S^b(z, ε) = max{smax(ε) − ζ, smon(z, ε)}` (`Sb`), with `smax(ε) = ε u(q*_ε) − c(q*_ε)`,
  `smon(z, ε) = ε u(q_ε(z)) − c(q_ε(z))`, `q_ε(z) = min(q*_ε, c⁻¹(z))`. It is the value of the
  take-it-or-leave-it offer problem with the fixed cost (`offer_le_Sb`, `exists_offer_eq_Sb`),
  nondecreasing in `ε`, and the two terms have the envelope slopes `u(q*_ε)` and `u(q_ε(z))`
  (`hasDerivAt_smax`, `hasDerivAt_smon`).
* `ε̄(z) = c'(c⁻¹z)/u'(c⁻¹z)` (`epsBar`, the core `epsTilde`): `q*_{ε̄} = c⁻¹(z)`
  (`qstarEps_epsBar`), strictly increasing in `z` (`epsBar_strictMonoOn`).
* (8.16): `D(z, ε) = smax(ε) − ζ − smon(z, ε)` is `−ζ` on `[0, ε̄]` and strictly increasing
  after, so there is a unique `ε_c(z) > ε̄(z)` with `D = 0` (`existsUnique_epsC`, `eq_816`;
  intermediate value theorem); credit is used iff `ε > ε_c(z)` (`D_pos_iff`). **Gap**: `ε_c(z)`
  may exceed `ε_max`, and then no trade uses credit (`money_only_of_le`, `sqrtLinear_epsC_gt`).
* `dε_c/dz = [ε_c u'(c⁻¹z)/c'(c⁻¹z) − 1]/[u(q*_{ε_c}) − u(c⁻¹z)] > 0` (`hasDerivAt_epsC`, a
  one-dimensional implicit-function argument), so `ε_c` is strictly increasing
  (`epsC_strictMonoOn`) and the credit share `F(ε > ε_c(z))` falls with `z`.
* (8.17)–(8.18): the CM problem is `max_{z ≥ 0} {−i z + σ ∫ S^b(z, ε) dF}` (`cm_isMaxOn_iff_818`);
  the objective is continuous (dominated convergence), constant beyond `c(q*_{ε_max})`, and has
  a solution in `[0, c(q*_{ε_max})]` (`exists_isMaxOn_818`, `le_zmax_of_isMaxOn`).
* (8.20)–(8.21): solutions are antitone in `i` (`le_of_lt_818`, the core lemma); strictly when
  the solution at the higher rate is positive and the objective is differentiable there
  (`lt_of_isMaxOn_of_lt`, `lt_of_lt_818`), and then credit use rises (`credit_rises_with_i`).
* (8.19): if `F` has no atom at `ε_c(z)`, the Leibniz rule gives
  `d/dz ∫ S^b = ∫_{ε̄}^{ε_c} [ε u'(c⁻¹z)/c'(c⁻¹z) − 1] dF` (`hasDerivAt_ES`), whence the
  first-order condition (`eq_819`). **Gap**: with an atom at `ε_c(z)` the objective has a kink
  and is not differentiable (`kink_counterexample`).
* **Error, p. 207**: "`z = z'` when `i < i'` is inconsistent with (8.19)" fails when the
  solutions are `0`, which `u'(0) = ∞` does not exclude: for `F` concentrated on high shocks
  `z = 0` is the unique solution for all `i > 1/3` (`zero_demand_counterexample`).
* As `i → 0⁺`, every selection of solutions tends to `c(q*_{ε_max})` when `ε_max` is the top of
  the support of `F` (`tendsto_zmax`), and then all trades use money (`epsC_zmax_gt`).
* Instance `u = 2√q`, `c = q`: `ε̄(z) = √z`, `ε_c(z) = √z + √ζ` (`sqrtLinear_epsBar`,
  `sqrtLinear_epsC`).
-/

namespace NosalRocheteau.MoneyCredit.RecordKeeping

open MeasureTheory Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.PropertiesOfMoney.Reservation.Value
open NosalRocheteau.PropertiesOfMoney.Reservation.Planner

/-! ### A one-dimensional envelope lemma -/

/-- Nosal and Rocheteau (2011), p. 204 (the envelope argument): if `F y − F x ≥ (y − x) a(x)` on
`U`, then every slope of `F` at `x` lies between `a(x)` and `a(y)`. -/
theorem abs_slope_sub_le {F a : ℝ → ℝ} {U : Set ℝ}
    (h : ∀ x ∈ U, ∀ y ∈ U, (y - x) * a x ≤ F y - F x) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U)
    (hne : y ≠ x) : |slope F x y - a x| ≤ |a y - a x| := by
  have h1 := h x hx y hy
  have h2 := h y hy x hx
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd : y - x < 0 := sub_neg.mpr hlt
    have l1 : (F y - F x) / (y - x) ≤ a x := by rw [div_le_iff_of_neg hd]; linarith
    have l2 : a y ≤ (F y - F x) / (y - x) := by rw [le_div_iff_of_neg hd]; linarith
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (a y - a x), le_abs_self (a y - a x)]
  · have hd : 0 < y - x := sub_pos.mpr hgt
    have l1 : a x ≤ (F y - F x) / (y - x) := by rw [le_div_iff₀ hd]; linarith
    have l2 : (F y - F x) / (y - x) ≤ a y := by rw [div_le_iff₀ hd]; linarith
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (a y - a x), le_abs_self (a y - a x)]

/-- Nosal and Rocheteau (2011), p. 204 (the envelope argument): if `F y − F x ≥ (y − x) a(x)` for
`x, y` in a neighbourhood of `e` and `a` is continuous at `e`, then `F'(e) = a(e)`. -/
theorem hasDerivAt_of_supporting {F a : ℝ → ℝ} {U : Set ℝ} {e : ℝ} (hU : U ∈ 𝓝 e)
    (h : ∀ x ∈ U, ∀ y ∈ U, (y - x) * a x ≤ F y - F x) (ha : ContinuousAt a e) :
    HasDerivAt F (a e) e := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun y => |a y - a e|) (𝓝[≠] e) (𝓝 0) := by
    have := ((ha.tendsto.sub_const (a e)).abs).mono_left (nhdsWithin_le_nhds (s := {e}ᶜ))
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with y hyU (hne : y ≠ e)
  exact abs_slope_sub_le h (mem_of_mem_nhds hU) hyU hne

/-! ### The efficient match surplus `smax(ε)` -/

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), p. 203: `q*_ε = 0` (the junk value) for `ε ≤ 0`. -/
theorem qstarEps_of_nonpos {ε : ℝ} (hε : ε ≤ 0) : qstarEps P ε = 0 := by
  have h : ¬ HasRoot P ε := fun h => absurd h.1 (not_lt.mpr hε)
  unfold qstarEps
  simp [h]

/-- Nosal and Rocheteau (2011), p. 203: `q*_ε ≥ 0`. -/
theorem qstarEps_nonneg (hA : AllRoots P) (ε : ℝ) : 0 ≤ qstarEps P ε := by
  rcases le_or_gt ε 0 with h | h
  · rw [qstarEps_of_nonpos h]
  · exact (qstarEps_pos (hasRoot_of_allRoots hA h)).le

/-- Nosal and Rocheteau (2011), p. 203: `q*_ε` is nondecreasing in `ε ∈ ℝ`. -/
theorem qstarEps_monotone (hA : AllRoots P) : Monotone (qstarEps P) := by
  intro x y hxy
  rcases le_or_gt x 0 with hx | hx
  · rw [qstarEps_of_nonpos hx]; exact qstarEps_nonneg hA y
  · exact qstarEps_mono (hasRoot_of_allRoots hA hx) (hasRoot_of_allRoots hA (hx.trans_le hxy)) hxy

variable (P) in
/-- Nosal and Rocheteau (2011), eq. (8.15), p. 203: the efficient match surplus
`smax(ε) = ε u(q*_ε) − c(q*_ε)`, the buyer's surplus when he pays with credit, gross of `ζ`. -/
noncomputable def smax (ε : ℝ) : ℝ := ε * P.u (qstarEps P ε) - P.c (qstarEps P ε)

/-- Nosal and Rocheteau (2011), p. 203: `smax(ε) = 0` for `ε ≤ 0`. -/
theorem smax_of_nonpos {ε : ℝ} (hε : ε ≤ 0) : smax P ε = 0 := by
  simp [smax, qstarEps_of_nonpos hε, P.u_zero, P.c_zero]

/-- Nosal and Rocheteau (2011), p. 203: `ε u(q) − c(q) ≤ smax(ε)` for `ε > 0`, `q ≥ 0`. -/
theorem le_smax (hA : AllRoots P) {ε q : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) :
    ε * P.u q - P.c q ≤ smax P ε :=
  qstarEps_isMaxOn (hasRoot_of_allRoots hA hε) (Set.mem_Ici.mpr hq)

/-- Nosal and Rocheteau (2011), p. 203: `smax(ε) > 0` for `ε > 0`. -/
theorem smax_pos (hA : AllRoots P) {ε : ℝ} (hε : 0 < ε) : 0 < smax P ε :=
  planner_surplus_pos (hasRoot_of_allRoots hA hε)

/-- Nosal and Rocheteau (2011), p. 204 (envelope): for `x, y > 0`,
`smax(y) − smax(x) ≥ (y − x) u(q*_x)`. -/
theorem smax_supporting (hA : AllRoots P) {x y : ℝ} (hy : 0 < y) :
    (y - x) * P.u (qstarEps P x) ≤ smax P y - smax P x := by
  have := le_smax hA hy (qstarEps_nonneg hA x)
  unfold smax at this ⊢
  linarith

/-- Nosal and Rocheteau (2011), p. 204: `smax` is nondecreasing on `ℝ`. -/
theorem smax_monotone (hA : AllRoots P) : Monotone (smax P) := by
  intro x y hxy
  rcases le_or_gt y 0 with hy | hy
  · rw [smax_of_nonpos hy, smax_of_nonpos (hxy.trans hy)]
  rcases le_or_gt x 0 with hx | hx
  · rw [smax_of_nonpos hx]; exact (smax_pos hA hy).le
  · have := smax_supporting (x := x) hA hy
    have hu := P.u_nonneg (qstarEps_nonneg hA x)
    nlinarith

/-- Nosal and Rocheteau (2011), p. 204: `q*_ε` is continuous at every `ε > 0` (the maximiser of
the strictly concave `ε u − c` moves continuously with `ε`). -/
theorem qstarEps_continuousAt (hA : AllRoots P) {e : ℝ} (he : 0 < e) :
    ContinuousAt (qstarEps P) e := by
  have hR := hasRoot_of_allRoots hA he
  set Q := qstarEps P e with hQdef
  have hQ : 0 < Q := qstarEps_pos hR
  have hstrict : ∀ q, 0 ≤ q → q ≠ Q → e * P.u q - P.c q < e * P.u Q - P.c Q := by
    intro q hq hne
    have := (epsPrefs P e hR).surplus_lt_qstar hq (by rwa [← qstarEps_eq hR])
    rw [← qstarEps_eq hR] at this
    exact this
  have hev : ∀ q, 0 ≤ q → q ≠ Q →
      ∀ᶠ ε in 𝓝 e, 0 < ε ∧ ε * P.u q - P.c q < ε * P.u Q - P.c Q := by
    intro q hq hne
    have hc : Continuous (fun ε : ℝ => (ε * P.u Q - P.c Q) - (ε * P.u q - P.c q)) := by
      fun_prop
    have h0 : 0 < (e * P.u Q - P.c Q) - (e * P.u q - P.c q) := sub_pos.mpr (hstrict q hq hne)
    filter_upwards [Ioi_mem_nhds he, hc.continuousAt.eventually (lt_mem_nhds h0)] with ε hε h
    exact ⟨hε, sub_pos.mp h⟩
  have hconc : ∀ ε, 0 < ε → ConcaveOn ℝ (Set.Ici 0) (fun q => ε * P.u q - P.c q) :=
    fun ε hε => (epsPrefs P ε (hasRoot_of_allRoots hA hε)).surplus_strictConcaveOn.concaveOn
  have hmax : ∀ ε, 0 < ε → ε * P.u Q - P.c Q ≤ smax P ε := fun ε hε => le_smax hA hε hQ.le
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    set a' := max a (Q / 2)
    have ha' : a' < Q := max_lt ha (by linarith)
    have ha0 : 0 ≤ a' := le_max_of_le_right (by linarith)
    filter_upwards [hev a' ha0 ha'.ne] with ε ⟨hε, hlt⟩
    refine lt_of_le_of_lt (le_max_left a (Q / 2)) (lt_of_not_ge fun hle => ?_)
    have hm := (hconc ε hε).min_le_of_mem_Icc (Set.mem_Ici.mpr (qstarEps_nonneg hA ε))
      (Set.mem_Ici.mpr hQ.le) ⟨hle, ha'.le⟩
    have := hmax ε hε
    unfold smax at this
    rw [min_eq_right this] at hm
    linarith
  · intro b hb
    filter_upwards [hev b (hQ.le.trans hb.le) hb.ne'] with ε ⟨hε, hlt⟩
    refine lt_of_not_ge fun hle => ?_
    have hm := (hconc ε hε).min_le_of_mem_Icc (Set.mem_Ici.mpr hQ.le)
      (Set.mem_Ici.mpr (qstarEps_nonneg hA ε)) ⟨hb.le, hle⟩
    have := hmax ε hε
    unfold smax at this
    rw [min_eq_left this] at hm
    linarith

/-- Nosal and Rocheteau (2011), p. 204 (T8.4, envelope): the slope of the first term of (8.15) is
`d smax/dε = u(q*_ε)` at every `ε > 0`. -/
theorem hasDerivAt_smax (hA : AllRoots P) {e : ℝ} (he : 0 < e) :
    HasDerivAt (smax P) (P.u (qstarEps P e)) e := by
  have hu : ContinuousAt P.u (qstarEps P e) :=
    P.u_continuousOn.continuousAt (Ici_mem_nhds (qstarEps_pos (hasRoot_of_allRoots hA he)))
  exact hasDerivAt_of_supporting (Ioi_mem_nhds he)
    (fun x hx y hy => smax_supporting hA hy) (hu.comp (qstarEps_continuousAt hA he))

/-! ### The monetary surplus `smon(z, ε)` and `S^b(z, ε)` -/

variable (P) in
/-- Nosal and Rocheteau (2011), p. 203: the quantity bought with money only,
`q_ε(z) = min(q*_ε, c⁻¹(z))`. -/
noncomputable def qEps (z ε : ℝ) : ℝ := min (qstarEps P ε) (P.cinv z)

variable (P) in
/-- Nosal and Rocheteau (2011), eq. (8.15), p. 203: the buyer's surplus when he pays with money
only, `smon(z, ε) = ε u(q_ε(z)) − c(q_ε(z))`. -/
noncomputable def smon (z ε : ℝ) : ℝ := ε * P.u (qEps P z ε) - P.c (qEps P z ε)

variable (P) in
/-- Nosal and Rocheteau (2011), eq. (8.15), p. 203: the buyer's surplus in a match,
`S^b(z, ε) = max{ε u(q*_ε) − c(q*_ε) − ζ, ε u(q_ε(z)) − c(q_ε(z))}`. -/
noncomputable def Sb (ζ z ε : ℝ) : ℝ := max (smax P ε - ζ) (smon P z ε)

/-- Nosal and Rocheteau (2011), p. 203: `0 ≤ q_ε(z) ≤ c⁻¹(z)`. -/
theorem qEps_mem (hA : AllRoots P) (z ε : ℝ) : qEps P z ε ∈ Set.Icc 0 (P.cinv z) :=
  ⟨le_min (qstarEps_nonneg hA ε) (P.cinv_nonneg z), min_le_right _ _⟩

/-- Nosal and Rocheteau (2011), p. 203: `smon(z, ε) = 0` for `ε ≤ 0`. -/
theorem smon_of_nonpos {z ε : ℝ} (hε : ε ≤ 0) : smon P z ε = 0 := by
  have : qEps P z ε = 0 := by
    rw [qEps, qstarEps_of_nonpos hε, min_eq_left (P.cinv_nonneg z)]
  simp [smon, this, P.u_zero, P.c_zero]

/-- Nosal and Rocheteau (2011), p. 203 (T8.1 in money only): for `ε > 0`, `q_ε(z)` maximises the
match surplus `ε u(q) − c(q)` over the quantities `q ≤ c⁻¹(z)` the buyer can pay for. -/
theorem smon_isMaxOn (hA : AllRoots P) {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    IsMaxOn (fun q => ε * P.u q - P.c q) (Set.Icc 0 (P.cinv z)) (qEps P z ε) := by
  have h := hasRoot_of_allRoots hA hε
  have hmono : MonotoneOn (fun q => ε * P.u q - P.c q) (Set.Icc 0 (qstarEps P ε)) := by
    rw [qstarEps_eq h]; exact (epsPrefs P ε h).surplus_strictMonoOn.monotoneOn
  intro q ⟨hq0, hqz⟩
  change ε * P.u q - P.c q ≤ ε * P.u (qEps P z ε) - P.c (qEps P z ε)
  by_cases hle : q ≤ qstarEps P ε
  · exact hmono ⟨hq0, hle⟩ ⟨(qEps_mem hA z ε).1, min_le_left _ _⟩ (le_min hle hqz)
  · have hlt : qstarEps P ε < P.cinv z := (not_le.mp hle).trans_le hqz
    rw [qEps, min_eq_left hlt.le]
    exact le_smax hA hε hq0

/-- Nosal and Rocheteau (2011), p. 203: `0 ≤ smon(z, ε)` for `ε ≥ 0`. -/
theorem smon_nonneg (hA : AllRoots P) {z ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ smon P z ε := by
  rcases hε.lt_or_eq with h | h
  · have := smon_isMaxOn hA h z (Set.mem_Icc.mpr ⟨le_rfl, P.cinv_nonneg z⟩)
    simp only [Set.mem_ofPred_eq, P.u_zero, P.c_zero, mul_zero, sub_zero] at this
    exact this
  · rw [smon_of_nonpos h.ge]

/-- Nosal and Rocheteau (2011), p. 203: `smon(z, ε) ≤ smax(ε)`. -/
theorem smon_le_smax (hA : AllRoots P) (z ε : ℝ) : smon P z ε ≤ smax P ε := by
  rcases le_or_gt ε 0 with h | h
  · rw [smon_of_nonpos h, smax_of_nonpos h]
  · exact le_smax hA h (qEps_mem hA z ε).1

/-- Nosal and Rocheteau (2011), p. 203: if `q*_ε ≤ c⁻¹(z)` the buyer buys `q*_ε` with money and
`smon(z, ε) = smax(ε)`. -/
theorem smon_eq_smax_of_le {z ε : ℝ} (h : qstarEps P ε ≤ P.cinv z) : smon P z ε = smax P ε := by
  simp only [smon, qEps, min_eq_left h, smax]

/-- Nosal and Rocheteau (2011), p. 203: if `c⁻¹(z) ≤ q*_ε` the buyer spends all his balances,
`smon(z, ε) = ε u(c⁻¹(z)) − z`. -/
theorem smon_eq_of_ge {z ε : ℝ} (hz : 0 ≤ z) (h : P.cinv z ≤ qstarEps P ε) :
    smon P z ε = ε * P.u (P.cinv z) - z := by
  simp only [smon, qEps, min_eq_right h, P.c_cinv hz]

/-- Nosal and Rocheteau (2011), p. 203: if `c⁻¹(z) < q*_ε`, money only gives strictly less than
the efficient surplus. -/
theorem smon_lt_smax (hA : AllRoots P) {z ε : ℝ} (hε : 0 < ε) (h : P.cinv z < qstarEps P ε) :
    smon P z ε < smax P ε := by
  have hR := hasRoot_of_allRoots hA hε
  have := (epsPrefs P ε hR).surplus_lt_qstar (P.cinv_nonneg z)
    (by rw [← qstarEps_eq hR]; exact h.ne)
  rw [← qstarEps_eq hR] at this
  simp only [smon, qEps, min_eq_right h.le, smax]
  exact this

/-- Nosal and Rocheteau (2011), p. 204 (envelope): for `x, y > 0`,
`smon(z, y) − smon(z, x) ≥ (y − x) u(q_x(z))`. -/
theorem smon_supporting (hA : AllRoots P) (z : ℝ) {x y : ℝ} (hy : 0 < y) :
    (y - x) * P.u (qEps P z x) ≤ smon P z y - smon P z x := by
  have := smon_isMaxOn hA hy z (qEps_mem hA z x)
  simp only [Set.mem_ofPred_eq] at this
  unfold smon
  linarith

/-- Nosal and Rocheteau (2011), p. 204: `smon(z, ·)` is nondecreasing on `ℝ`. -/
theorem smon_monotone (hA : AllRoots P) (z : ℝ) : Monotone (smon P z) := by
  intro x y hxy
  rcases le_or_gt y 0 with hy | hy
  · rw [smon_of_nonpos hy, smon_of_nonpos (hxy.trans hy)]
  rcases le_or_gt x 0 with hx | hx
  · rw [smon_of_nonpos hx]; exact smon_nonneg hA hy.le
  · have := smon_supporting hA z (x := x) hy
    have hu := P.u_nonneg (qEps_mem hA z x).1
    nlinarith

/-- Nosal and Rocheteau (2011), p. 204: `smon(·, ε)` is nondecreasing in real balances `z ≥ 0`. -/
theorem smon_monotoneOn_z (hA : AllRoots P) (ε : ℝ) :
    MonotoneOn (fun z => smon P z ε) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rcases le_or_gt ε 0 with h | h
  · simp only [smon_of_nonpos h, le_refl]
  · have hm : qEps P x ε ∈ Set.Icc 0 (P.cinv y) :=
      ⟨(qEps_mem hA x ε).1, (qEps_mem hA x ε).2.trans
        (P.cinv_strictMonoOn.monotoneOn hx hy hxy)⟩
    exact smon_isMaxOn hA h y hm

/-- Nosal and Rocheteau (2011), p. 204 (T8.4, envelope): the slope of the second term of (8.15)
in `ε` is `u(q_ε(z))` at every `ε > 0`. -/
theorem hasDerivAt_smon (hA : AllRoots P) (z : ℝ) {e : ℝ} (he : 0 < e) :
    HasDerivAt (smon P z) (P.u (qEps P z e)) e := by
  have hq : ContinuousAt (fun ε => qEps P z ε) e :=
    (qstarEps_continuousAt hA he).min continuousAt_const
  have hu : ContinuousWithinAt P.u (Set.Ici 0) (qEps P z e) :=
    P.u_continuousOn _ (Set.mem_Ici.mpr (qEps_mem hA z e).1)
  have hcomp : ContinuousAt (fun ε => P.u (qEps P z ε)) e :=
    hu.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hq.tendsto, Eventually.of_forall fun ε => Set.mem_Ici.mpr (qEps_mem hA z ε).1⟩)
  exact hasDerivAt_of_supporting (Ioi_mem_nhds he)
    (fun x _ y hy => smon_supporting hA z (x := x) hy) hcomp

/-- Nosal and Rocheteau (2011), p. 204: `S^b(z, ε)` is nondecreasing in `ε` ("both terms in the
maximization problem (8.15) increase with `ε`"). -/
theorem Sb_monotone (hA : AllRoots P) (ζ z : ℝ) : Monotone (Sb P ζ z) :=
  Monotone.max (fun _ _ h => by linarith [smax_monotone hA h]) (smon_monotone hA z)

/-- Nosal and Rocheteau (2011), p. 203: `S^b(z, ·)` is measurable (it is monotone). -/
theorem Sb_measurable (hA : AllRoots P) (ζ z : ℝ) : Measurable (Sb P ζ z) :=
  (Sb_monotone hA ζ z).measurable

/-- Nosal and Rocheteau (2011), p. 203: bounds `0 ≤ S^b(z, ε) ≤ smax(ε)` for `ε ≥ 0`, `ζ ≥ 0`. -/
theorem Sb_mem (hA : AllRoots P) {ζ z ε : ℝ} (hζ : 0 ≤ ζ) (hε : 0 ≤ ε) :
    0 ≤ Sb P ζ z ε ∧ Sb P ζ z ε ≤ smax P ε :=
  ⟨le_max_of_le_right (smon_nonneg hA hε),
    max_le (by linarith) (smon_le_smax hA z ε)⟩

/-- Nosal and Rocheteau (2011), p. 203: `S^b(·, ε)` is nondecreasing in `z ≥ 0`. -/
theorem Sb_monotoneOn_z (hA : AllRoots P) (ζ ε : ℝ) :
    MonotoneOn (fun z => Sb P ζ z ε) (Set.Ici 0) :=
  fun _ hx _ hy hxy => max_le_max le_rfl (smon_monotoneOn_z hA ε hx hy hxy)

/-- Nosal and Rocheteau (2011), p. 203: `smon(·, ε)` is continuous on `z ≥ 0`. -/
theorem smon_continuousOn_z (hA : AllRoots P) (ε : ℝ) :
    ContinuousOn (fun z => smon P z ε) (Set.Ici 0) := by
  have hq : ContinuousOn (fun z => qEps P z ε) (Set.Ici 0) :=
    fun x hx => continuousWithinAt_const.min (P.cinv_continuousOn x hx)
  have hmap : Set.MapsTo (fun z => qEps P z ε) (Set.Ici 0) (Set.Ici 0) :=
    fun z _ => Set.mem_Ici.mpr (qEps_mem hA z ε).1
  exact (continuousOn_const.mul (P.u_continuousOn.comp hq hmap)).sub
    (P.c_continuousOn.comp hq hmap)

/-- Nosal and Rocheteau (2011), p. 203: `S^b(·, ε)` is continuous on `z ≥ 0`. -/
theorem Sb_continuousOn_z (hA : AllRoots P) (ζ ε : ℝ) :
    ContinuousOn (fun z => Sb P ζ z ε) (Set.Ici 0) :=
  fun x hx => continuousWithinAt_const.max (smon_continuousOn_z hA ε x hx)

/-! ### The offer problem with costly record keeping -/

/-- Nosal and Rocheteau (2011), p. 202: the buyer's payoff `ε u(q) − d − b − ζ I{b > 0}` from an
offer `(q, d, b)` (quantity, money, IOU). -/
noncomputable def offerObj (P : DMPrefs) (ζ ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  ε * P.u p.1 - p.2.1 - p.2.2 - if 0 < p.2.2 then ζ else 0

/-- Nosal and Rocheteau (2011), p. 202: the offer constraints `q ≥ 0`, `0 ≤ d ≤ z`, `b ≥ 0` and
the seller's participation constraint `c(q) ≤ d + b`. -/
def OfferFeasible (P : DMPrefs) (z : ℝ) (p : ℝ × ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ z ∧ 0 ≤ p.2.2 ∧ P.c p.1 ≤ p.2.1 + p.2.2

/-- Nosal and Rocheteau (2011), eq. (8.15), p. 203: every feasible offer gives the buyer at most
`S^b(z, ε)` (for `ε > 0`, `z ≥ 0`). -/
theorem offer_le_Sb (hA : AllRoots P) {ζ z ε : ℝ} (hε : 0 < ε) (hz : 0 ≤ z) {p : ℝ × ℝ × ℝ}
    (hp : OfferFeasible P z p) : offerObj P ζ ε p ≤ Sb P ζ z ε := by
  obtain ⟨hq, hd, hdz, hb, hir⟩ := hp
  unfold offerObj
  by_cases hb0 : 0 < p.2.2
  · simp only [hb0, ↓reduceIte]
    have := le_smax hA hε hq
    exact le_max_of_le_left (by linarith)
  · have hb' : p.2.2 = 0 := le_antisymm (not_lt.mp hb0) hb
    simp only [hb0, ↓reduceIte, sub_zero]
    have hqz : p.1 ≤ P.cinv z := by
      rw [← P.cinv_c hq]
      exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.c_nonneg hq))
        (Set.mem_Ici.mpr hz) (by linarith)
    have := smon_isMaxOn hA hε z ⟨hq, hqz⟩
    simp only [Set.mem_ofPred_eq] at this
    exact le_max_of_le_right (by unfold smon; linarith)

/-- Nosal and Rocheteau (2011), p. 203: the money-only offer `(q_ε(z), c(q_ε(z)), 0)` and the
credit-only offer `(q*_ε, 0, c(q*_ε))` are feasible and give `smon(z, ε)` and `smax(ε) − ζ`;
hence `S^b(z, ε)` is the value of the offer problem (it is attained). -/
theorem exists_offer_eq_Sb (hA : AllRoots P) {ζ z ε : ℝ} (hε : 0 < ε) (hz : 0 ≤ z) :
    OfferFeasible P z (qEps P z ε, P.c (qEps P z ε), 0) ∧
      offerObj P ζ ε (qEps P z ε, P.c (qEps P z ε), 0) = smon P z ε ∧
      OfferFeasible P z (qstarEps P ε, 0, P.c (qstarEps P ε)) ∧
      offerObj P ζ ε (qstarEps P ε, 0, P.c (qstarEps P ε)) = smax P ε - ζ ∧
      ∃ p, OfferFeasible P z p ∧ offerObj P ζ ε p = Sb P ζ z ε := by
  have hm := qEps_mem hA z ε
  have hq := qstarEps_pos (hasRoot_of_allRoots hA hε)
  have hcq := P.c_pos hq
  have hcz : P.c (qEps P z ε) ≤ z := by
    have := P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hm.1) (Set.mem_Ici.mpr
      (P.cinv_nonneg z)) hm.2
    rwa [P.c_cinv hz] at this
  have h1 : OfferFeasible P z (qEps P z ε, P.c (qEps P z ε), 0) :=
    ⟨hm.1, P.c_nonneg hm.1, hcz, le_rfl, by simp⟩
  have h2 : offerObj P ζ ε (qEps P z ε, P.c (qEps P z ε), 0) = smon P z ε := by
    simp [offerObj, smon]
  have h3 : OfferFeasible P z (qstarEps P ε, 0, P.c (qstarEps P ε)) :=
    ⟨hq.le, le_rfl, hz, hcq.le, by simp⟩
  have h4 : offerObj P ζ ε (qstarEps P ε, 0, P.c (qstarEps P ε)) = smax P ε - ζ := by
    simp only [offerObj, hcq, ↓reduceIte, smax]
    ring
  refine ⟨h1, h2, h3, h4, ?_⟩
  rcases le_total (smax P ε - ζ) (smon P z ε) with h | h
  · exact ⟨_, h1, by rw [h2, Sb, max_eq_right h]⟩
  · exact ⟨_, h3, by rw [h4, Sb, max_eq_left h]⟩

/-! ### The threshold `ε̄(z)` -/

variable (P) in
/-- Nosal and Rocheteau (2011), p. 204: `ε̄(z) = c'(c⁻¹(z))/u'(c⁻¹(z))`, the shock with
`ε̄ u'(c⁻¹(z)) = c'(c⁻¹(z))`, i.e. `c(q*_{ε̄}) = z` (the core `epsTilde`). -/
noncomputable def epsBar (z : ℝ) : ℝ := epsTilde P z

/-- Nosal and Rocheteau (2011), p. 204: `ε̄(z) > 0` for `z > 0`. -/
theorem epsBar_pos (hS : P.Smooth) {z : ℝ} (hz : 0 < z) : 0 < epsBar P z :=
  div_pos (hS.deriv_c_pos (P.cinv_pos hz)) (hS.deriv_u_pos (P.cinv_pos hz))

/-- Nosal and Rocheteau (2011), p. 204: for `z > 0`, `q*_ε < c⁻¹(z)` iff `ε < ε̄(z)` (all `ε`). -/
theorem qstarEps_lt_cinv_iff (hA : AllRoots P) (hS : P.Smooth) {z : ℝ} (hz : 0 < z) (ε : ℝ) :
    qstarEps P ε < P.cinv z ↔ ε < epsBar P z := by
  rcases le_or_gt ε 0 with h | h
  · rw [qstarEps_of_nonpos h]
    exact iff_of_true (P.cinv_pos hz) (h.trans_lt (epsBar_pos hS hz))
  · exact qstarEps_lt_iff hS hz (hasRoot_of_allRoots hA h)

/-- Nosal and Rocheteau (2011), p. 204: for `z > 0`, `c⁻¹(z) < q*_ε` iff `ε̄(z) < ε` (all `ε`). -/
theorem cinv_lt_qstarEps_iff (hA : AllRoots P) (hS : P.Smooth) {z : ℝ} (hz : 0 < z) (ε : ℝ) :
    P.cinv z < qstarEps P ε ↔ epsBar P z < ε := by
  rcases le_or_gt ε 0 with h | h
  · rw [qstarEps_of_nonpos h]
    exact iff_of_false (not_lt.mpr (P.cinv_nonneg z))
      (not_lt.mpr (h.trans (epsBar_pos hS hz).le))
  · exact lt_qstarEps_iff hS hz (hasRoot_of_allRoots hA h)

/-- Nosal and Rocheteau (2011), p. 204: `c(q*_{ε̄(z)}) = z`: `q*_{ε̄(z)} = c⁻¹(z)`. -/
theorem qstarEps_epsBar (hA : AllRoots P) (hS : P.Smooth) {z : ℝ} (hz : 0 < z) :
    qstarEps P (epsBar P z) = P.cinv z := by
  rcases lt_trichotomy (qstarEps P (epsBar P z)) (P.cinv z) with h | h | h
  · exact absurd ((qstarEps_lt_cinv_iff hA hS hz _).mp h) (lt_irrefl _)
  · exact h
  · exact absurd ((cinv_lt_qstarEps_iff hA hS hz _).mp h) (lt_irrefl _)

/-- Nosal and Rocheteau (2011), p. 205 ("as `z` increases, `ε̄` increases"): `ε̄` is strictly
increasing on `z > 0`. -/
theorem epsBar_strictMonoOn (hA : AllRoots P) (hS : P.Smooth) :
    StrictMonoOn (epsBar P) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [← qstarEps_lt_cinv_iff hA hS hy, qstarEps_epsBar hA hS hx]
  exact P.cinv_strictMonoOn (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hy.le) hxy

/-- Nosal and Rocheteau (2011), p. 204: `ε̄(c(q*_ε)) = ε` for `ε > 0`. -/
theorem epsBar_c_qstarEps (hA : AllRoots P) (hS : P.Smooth) {ε : ℝ} (hε : 0 < ε) :
    epsBar P (P.c (qstarEps P ε)) = ε := by
  have hR := hasRoot_of_allRoots hA hε
  have hq := qstarEps_pos hR
  have hfoc := (qstarEps_foc hS hR hq).mpr rfl
  rw [epsBar, epsTilde, P.cinv_c hq.le, ← hfoc, mul_div_assoc,
    div_self (hS.deriv_u_pos hq).ne', mul_one]

/-! ### The credit threshold `ε_c(z)`, (8.16) -/

variable (P) in
/-- Nosal and Rocheteau (2011), (8.15)–(8.16), p. 204: the gain from using credit,
`D(z, ε) = [ε u(q*_ε) − c(q*_ε) − ζ] − [ε u(q_ε(z)) − c(q_ε(z))]`. -/
noncomputable def D (ζ z ε : ℝ) : ℝ := smax P ε - ζ - smon P z ε

/-- Nosal and Rocheteau (2011), p. 204: for `ε ≤ ε̄(z)` the two terms of (8.15) differ by `ζ`:
`D(z, ε) = −ζ`. -/
theorem D_of_le (hA : AllRoots P) (hS : P.Smooth) {ζ z ε : ℝ} (hz : 0 < z)
    (hε : ε ≤ epsBar P z) : D P ζ z ε = -ζ := by
  have : qstarEps P ε ≤ P.cinv z :=
    not_lt.mp fun h => absurd ((cinv_lt_qstarEps_iff hA hS hz ε).mp h) (not_lt.mpr hε)
  rw [D, smon_eq_smax_of_le this]
  ring

/-- Nosal and Rocheteau (2011), (8.16), p. 204: for `ε ≥ ε̄(z)`,
`D(z, ε) = ε u(q*_ε) − c(q*_ε) − ζ − [ε u(c⁻¹(z)) − z]`. -/
theorem D_of_ge (hA : AllRoots P) (hS : P.Smooth) {ζ z ε : ℝ} (hz : 0 < z)
    (hε : epsBar P z ≤ ε) : D P ζ z ε = smax P ε - ζ - (ε * P.u (P.cinv z) - z) := by
  have : P.cinv z ≤ qstarEps P ε :=
    not_lt.mp fun h => absurd ((qstarEps_lt_cinv_iff hA hS hz ε).mp h) (not_lt.mpr hε)
  rw [D, smon_eq_of_ge hz.le this]

/-- Nosal and Rocheteau (2011), p. 204 (single crossing): `D(z, ·)` is strictly increasing on
`[ε̄(z), ∞)` (its slope `u(q*_ε) − u(c⁻¹(z))` is positive there). -/
theorem D_strictMonoOn (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hz : 0 < z) :
    StrictMonoOn (D P ζ z) (Set.Ici (epsBar P z)) := by
  intro a (ha : epsBar P z ≤ a) b (hb : epsBar P z ≤ b) hab
  have hε0 := epsBar_pos hS hz
  set m := (a + b) / 2
  have ham : a < m := by simp only [m]; linarith
  have hmb : m < b := by simp only [m]; linarith
  have ha0 : 0 < a := hε0.trans_le ha
  have hm0 : 0 < m := ha0.trans ham
  rw [D_of_ge hA hS hz ha, D_of_ge hA hS hz hb]
  have hD2 := D_of_ge hA hS hz (ha.trans ham.le) (ζ := ζ)
  have s1 := smax_supporting (x := a) hA hm0
  have s2 := smax_supporting (x := m) hA (hm0.trans hmb)
  have hqa : P.cinv z ≤ qstarEps P a :=
    not_lt.mp fun h => absurd ((qstarEps_lt_cinv_iff hA hS hz a).mp h) (not_lt.mpr ha)
  have hqm : P.cinv z < qstarEps P m := (cinv_lt_qstarEps_iff hA hS hz m).mpr (ha.trans_lt ham)
  have u1 := P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (P.cinv_nonneg z))
    (Set.mem_Ici.mpr (qstarEps_nonneg hA a)) hqa
  have u2 := P.u_strictMonoOn (Set.mem_Ici.mpr (P.cinv_nonneg z))
    (Set.mem_Ici.mpr (qstarEps_nonneg hA m)) hqm
  nlinarith

/-- Nosal and Rocheteau (2011), p. 204: `smax` is continuous on `ε > 0`. -/
theorem smax_continuousOn (hA : AllRoots P) : ContinuousOn (smax P) (Set.Ioi 0) :=
  fun _ he => (hasDerivAt_smax hA he).continuousAt.continuousWithinAt

/-- Nosal and Rocheteau (2011), p. 204: `D(z, ·)` is continuous on `[ε̄(z), ∞)`. -/
theorem D_continuousOn (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hz : 0 < z) :
    ContinuousOn (D P ζ z) (Set.Ici (epsBar P z)) := by
  have hsub : Set.Ici (epsBar P z) ⊆ Set.Ioi 0 := fun _ h =>
    (epsBar_pos hS hz).trans_le h
  refine ContinuousOn.congr (f := fun ε => smax P ε - ζ - (ε * P.u (P.cinv z) - z)) ?_
    (fun ε hε => D_of_ge hA hS hz hε)
  exact (((smax_continuousOn hA).mono hsub).sub continuousOn_const).sub
    ((continuousOn_id.mul continuousOn_const).sub continuousOn_const)

/-- Nosal and Rocheteau (2011), p. 204: "for `ε > ε̄` sufficiently large" the gain from credit is
positive: there is `E > ε̄(z)` with `D(z, E) > 0`. -/
theorem exists_D_pos (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hz : 0 < z) :
    ∃ E, epsBar P z < E ∧ 0 < D P ζ z E := by
  set qz := P.cinv z
  have hqz := P.cinv_nonneg z
  have hΔ : 0 < P.u (qz + 1) - P.u qz := sub_pos.mpr
    (P.u_strictMonoOn (Set.mem_Ici.mpr hqz) (Set.mem_Ici.mpr (by linarith)) (by linarith))
  set E := max (epsBar P z) ((P.c (qz + 1) + |ζ|) / (P.u (qz + 1) - P.u qz)) + 1
  have hE1 : epsBar P z < E := by
    have := le_max_left (epsBar P z) ((P.c (qz + 1) + |ζ|) / (P.u (qz + 1) - P.u qz))
    simp only [E]; linarith
  have hE2 : (P.c (qz + 1) + |ζ|) / (P.u (qz + 1) - P.u qz) < E := by
    have := le_max_right (epsBar P z) ((P.c (qz + 1) + |ζ|) / (P.u (qz + 1) - P.u qz))
    simp only [E]; linarith
  have hE0 : 0 < E := (epsBar_pos hS hz).trans hE1
  refine ⟨E, hE1, ?_⟩
  rw [D_of_ge hA hS hz hE1.le]
  have h1 := le_smax hA hE0 (by linarith : (0 : ℝ) ≤ qz + 1)
  have h2 : P.c (qz + 1) + |ζ| < E * (P.u (qz + 1) - P.u qz) := by rwa [div_lt_iff₀ hΔ] at hE2
  have h3 := le_abs_self ζ
  nlinarith

/-- Nosal and Rocheteau (2011), (8.16), p. 204 (T8.5, intermediate value theorem): for `z > 0` and
`ζ > 0` there is `ε_c > ε̄(z)` with `D(z, ε_c) = 0`. -/
theorem exists_root (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ) (hz : 0 < z) :
    ∃ e, epsBar P z < e ∧ D P ζ z e = 0 := by
  obtain ⟨E, hE, hpos⟩ := exists_D_pos (ζ := ζ) hA hS hz
  have hcont := (D_continuousOn (ζ := ζ) hA hS hz).mono
    (Set.Icc_subset_Ici_self : Set.Icc (epsBar P z) E ⊆ _)
  have hivt := intermediate_value_Icc hE.le hcont
  rw [D_of_le hA hS hz le_rfl] at hivt
  obtain ⟨e, ⟨he1, -⟩, he⟩ := hivt ⟨by linarith, hpos.le⟩
  refine ⟨e, lt_of_le_of_ne he1 fun h => ?_, he⟩
  rw [← h, D_of_le hA hS hz le_rfl] at he
  linarith

open Classical in
variable (P) in
/-- Nosal and Rocheteau (2011), (8.16), p. 204: the credit threshold `ε_c(z)`, the root of
`D(z, ·)` above `ε̄(z)` (junk value `0` when there is none). -/
noncomputable def epsC (ζ z : ℝ) : ℝ :=
  if h : ∃ e, epsBar P z < e ∧ D P ζ z e = 0 then h.choose else 0

/-- Nosal and Rocheteau (2011), (8.16), p. 204: `ε̄(z) < ε_c(z)` and `D(z, ε_c(z)) = 0`. -/
theorem epsC_spec (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ) (hz : 0 < z) :
    epsBar P z < epsC P ζ z ∧ D P ζ z (epsC P ζ z) = 0 := by
  have h := exists_root hA hS hζ hz
  simp only [epsC, h, ↓reduceDIte]
  exact h.choose_spec

/-- Nosal and Rocheteau (2011), p. 204: the buyer prefers money (`D < 0`) iff `ε < ε_c(z)`. -/
theorem D_neg_iff (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ) (hz : 0 < z)
    (ε : ℝ) : D P ζ z ε < 0 ↔ ε < epsC P ζ z := by
  obtain ⟨hlt, h0⟩ := epsC_spec hA hS hζ hz
  rcases le_or_gt ε (epsBar P z) with hε | hε
  · rw [D_of_le hA hS hz hε]
    exact iff_of_true (by linarith) (hε.trans_lt hlt)
  · rw [← h0]
    exact (D_strictMonoOn hA hS hz).lt_iff_lt (Set.mem_Ici.mpr hε.le) (Set.mem_Ici.mpr hlt.le)

/-- Nosal and Rocheteau (2011), p. 204: the buyer uses credit (`D > 0`) iff `ε > ε_c(z)`. -/
theorem D_pos_iff (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ) (hz : 0 < z)
    (ε : ℝ) : 0 < D P ζ z ε ↔ epsC P ζ z < ε := by
  obtain ⟨hlt, h0⟩ := epsC_spec hA hS hζ hz
  rcases le_or_gt ε (epsBar P z) with hε | hε
  · rw [D_of_le hA hS hz hε]
    exact iff_of_false (by linarith) (not_lt.mpr (hε.trans hlt.le))
  · rw [← h0]
    exact (D_strictMonoOn hA hS hz).lt_iff_lt (Set.mem_Ici.mpr hlt.le) (Set.mem_Ici.mpr hε.le)

/-- Nosal and Rocheteau (2011), (8.16), p. 204 (T8.5): `ε_c(z)` is the unique root of `D(z, ·)`
(on all of `ℝ`), and it lies above `ε̄(z)`. -/
theorem existsUnique_epsC (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ)
    (hz : 0 < z) : ∃! e, D P ζ z e = 0 := by
  refine ⟨epsC P ζ z, (epsC_spec hA hS hζ hz).2, fun e he => ?_⟩
  rcases lt_trichotomy e (epsC P ζ z) with h | h | h
  · have := (D_neg_iff hA hS hζ hz e).mpr h; linarith
  · exact h
  · have := (D_pos_iff hA hS hζ hz e).mpr h; linarith

/-- Nosal and Rocheteau (2011), eq. (8.16), p. 204, as printed:
`ε_c u(q*_{ε_c}) − c(q*_{ε_c}) − ζ = ε_c u(c⁻¹(z)) − z`. -/
theorem eq_816 (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ) (hz : 0 < z) :
    epsC P ζ z * P.u (qstarEps P (epsC P ζ z)) - P.c (qstarEps P (epsC P ζ z)) - ζ =
      epsC P ζ z * P.u (P.cinv z) - z := by
  obtain ⟨hlt, h0⟩ := epsC_spec hA hS hζ hz
  rw [D_of_ge hA hS hz hlt.le, smax] at h0
  linarith

/-- Nosal and Rocheteau (2011), p. 204: with money, `S^b(z, ε) = smon(z, ε)` for
`ε ≤ ε_c(z)`. -/
theorem Sb_of_le_epsC (hA : AllRoots P) (hS : P.Smooth) {ζ z ε : ℝ} (hζ : 0 < ζ) (hz : 0 < z)
    (hε : ε ≤ epsC P ζ z) : Sb P ζ z ε = smon P z ε := by
  have : D P ζ z ε ≤ 0 := not_lt.mp fun h => absurd ((D_pos_iff hA hS hζ hz ε).mp h)
    (not_lt.mpr hε)
  rw [Sb, max_eq_right (by unfold D at this; linarith)]

/-- Nosal and Rocheteau (2011), p. 204: with credit, `S^b(z, ε) = smax(ε) − ζ` for
`ε > ε_c(z)`. -/
theorem Sb_of_epsC_lt (hA : AllRoots P) (hS : P.Smooth) {ζ z ε : ℝ} (hζ : 0 < ζ) (hz : 0 < z)
    (hε : epsC P ζ z < ε) : Sb P ζ z ε = smax P ε - ζ := by
  have := (D_pos_iff hA hS hζ hz ε).mpr hε
  rw [Sb, max_eq_left (by unfold D at this; linarith)]

/-- Nosal and Rocheteau (2011), p. 204 (gap: the degenerate case the book does not mention): if
`ε_c(z) ≥ ε_max`, no trade in `[0, ε_max]` uses credit, `S^b(z, ε) = smon(z, ε)`. -/
theorem money_only_of_le (hA : AllRoots P) (hS : P.Smooth) {ζ z εmax : ℝ} (hζ : 0 < ζ)
    (hz : 0 < z) (hle : εmax ≤ epsC P ζ z) {ε : ℝ} (hε : ε ≤ εmax) :
    Sb P ζ z ε = smon P z ε :=
  Sb_of_le_epsC hA hS hζ hz (hε.trans hle)

/-! ### Continuity and the derivative of `ε_c(z)` -/

/-- Nosal and Rocheteau (2011), p. 204: `D(·, ε)` is continuous at every `z > 0`. -/
theorem D_continuousAt_z (hA : AllRoots P) {ζ z : ℝ} (hz : 0 < z) (ε : ℝ) :
    ContinuousAt (fun y => D P ζ y ε) z := by
  have := (smon_continuousOn_z hA ε).continuousAt (Ici_mem_nhds hz)
  exact continuousAt_const.sub this

/-- Nosal and Rocheteau (2011), p. 205: `ε_c` is continuous at every `z > 0`. -/
theorem epsC_continuousAt (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ)
    (hz : 0 < z) : ContinuousAt (epsC P ζ) z := by
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    have h0 : D P ζ z a < 0 := (D_neg_iff hA hS hζ hz a).mpr ha
    filter_upwards [Ioi_mem_nhds hz,
      (D_continuousAt_z (ζ := ζ) hA hz a).eventually (gt_mem_nhds h0)] with y hy hD
    exact (D_neg_iff hA hS hζ hy a).mp hD
  · intro b hb
    have h0 : 0 < D P ζ z b := (D_pos_iff hA hS hζ hz b).mpr hb
    filter_upwards [Ioi_mem_nhds hz,
      (D_continuousAt_z (ζ := ζ) hA hz b).eventually (lt_mem_nhds h0)] with y hy hD
    exact (D_pos_iff hA hS hζ hy b).mp hD

variable (P) in
/-- Nosal and Rocheteau (2011), p. 204: `(u∘c⁻¹)'(z) = u'(c⁻¹(z))/c'(c⁻¹(z))`. -/
noncomputable def gder (z : ℝ) : ℝ := deriv P.u (P.cinv z) / deriv P.c (P.cinv z)

/-- Nosal and Rocheteau (2011), p. 204: at `ε_c(z)`, the numerator
`ε_c u'(c⁻¹z)/c'(c⁻¹z) − 1` and the denominator `u(q*_{ε_c}) − u(c⁻¹z)` of `dε_c/dz` are positive
("since `q*_{ε_c} > c⁻¹(z)`"). -/
theorem epsC_num_den_pos (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ)
    (hz : 0 < z) :
    0 < epsC P ζ z * gder P z - 1 ∧
      0 < P.u (qstarEps P (epsC P ζ z)) - P.u (P.cinv z) := by
  have hlt := (epsC_spec hA hS hζ hz).1
  have hq := P.cinv_pos hz
  have hu := hS.deriv_u_pos hq
  have hc := hS.deriv_c_pos hq
  refine ⟨?_, sub_pos.mpr (P.u_strictMonoOn (Set.mem_Ici.mpr hq.le)
    (Set.mem_Ici.mpr (qstarEps_nonneg hA _)) ((cinv_lt_qstarEps_iff hA hS hz _).mpr hlt))⟩
  have h1 : deriv P.c (P.cinv z) < epsC P ζ z * deriv P.u (P.cinv z) := by
    rw [epsBar, epsTilde, div_lt_iff₀ hu] at hlt
    exact hlt
  rw [gder, sub_pos, ← mul_div_assoc, one_lt_div hc]
  exact h1

/-- Nosal and Rocheteau (2011), p. 204 (T8.6): `ε_c` is differentiable at every `z > 0` with
`dε_c/dz = [ε_c u'(c⁻¹z)/c'(c⁻¹z) − 1]/[u(q*_{ε_c}) − u(c⁻¹z)]` (implicit differentiation of
(8.16)). -/
theorem hasDerivAt_epsC (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ) (hz : 0 < z) :
    HasDerivAt (epsC P ζ)
      ((epsC P ζ z * gder P z - 1) / (P.u (qstarEps P (epsC P ζ z)) - P.u (P.cinv z))) z := by
  set g : ℝ → ℝ := fun y => P.u (P.cinv y) with hg_def
  obtain ⟨hNpos, hKpos⟩ := epsC_num_den_pos hA hS hζ hz
  have he0 : 0 < (epsC P ζ z) := (epsBar_pos hS hz).trans (epsC_spec hA hS hζ hz).1
  -- the identity (8.16) along the curve
  have hid : ∀ y, 0 < y → smax P (epsC P ζ y) - ζ - (epsC P ζ y * g y - y) = 0 := by
    intro y hy
    have := (epsC_spec hA hS hζ hy).2
    rwa [D_of_ge hA hS hy (epsC_spec hA hS hζ hy).1.le] at this
  have hez : ∀ y, 0 < y → 0 < epsC P ζ y := fun y hy =>
    (epsBar_pos hS hy).trans (epsC_spec hA hS hζ hy).1
  -- the slope of smax between ε_c(z) and ε_c(y), with the value u(q*_{ε_c(z)}) if they coincide
  set sf : ℝ → ℝ := fun y => if epsC P ζ y = (epsC P ζ z) then P.u (qstarEps P (epsC P ζ z))
    else slope (smax P) (epsC P ζ z) (epsC P ζ y) with hsf_def
  have hsfb : ∀ y, 0 < y →
      |sf y - P.u (qstarEps P (epsC P ζ z))| ≤
        |P.u (qstarEps P (epsC P ζ y)) - P.u (qstarEps P (epsC P ζ z))| := by
    intro y hy
    by_cases h : epsC P ζ y = (epsC P ζ z)
    · simp only [hsf_def, h, ↓reduceIte, sub_self, abs_zero, le_refl]
    · simp only [hsf_def, h, ↓reduceIte]
      exact abs_slope_sub_le (U := Set.Ioi 0) (F := smax P)
        (a := fun ε => P.u (qstarEps P ε)) (fun x hx y hy => smax_supporting hA hy) he0
        (hez y hy) h
  have hcomp : ContinuousAt (fun y => P.u (qstarEps P (epsC P ζ y))) z := by
    have hu : ContinuousAt P.u (qstarEps P (epsC P ζ z)) :=
      P.u_continuousOn.continuousAt (Ici_mem_nhds (qstarEps_pos (hasRoot_of_allRoots hA he0)))
    exact ContinuousAt.comp (g := P.u) (f := fun y => qstarEps P (epsC P ζ y)) hu
      (ContinuousAt.comp (g := qstarEps P) (f := epsC P ζ) (qstarEps_continuousAt hA he0)
        (epsC_continuousAt hA hS hζ hz))
  have hsf : Tendsto sf (𝓝[≠] z) (𝓝 (P.u (qstarEps P (epsC P ζ z)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun y => |P.u (qstarEps P (epsC P ζ y)) - P.u (qstarEps P (epsC P ζ z))|)
        (𝓝[≠] z) (𝓝 0) := by
      have := ((hcomp.tendsto.sub_const (P.u (qstarEps P (epsC P ζ z)))).abs).mono_left
        (nhdsWithin_le_nhds (s := {z}ᶜ))
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hz)] with y hy
    exact hsfb y hy
  have hgd : HasDerivAt g (gder P z) z := hS.hasDerivAt_u_cinv hz
  have hgc : Tendsto g (𝓝[≠] z) (𝓝 (g z)) :=
    hgd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun y => sf y - g y) (𝓝[≠] z)
      (𝓝 (P.u (qstarEps P (epsC P ζ z)) - P.u (P.cinv z))) := hsf.sub hgc
  have hnum : Tendsto (fun y => epsC P ζ z * slope g z y - 1) (𝓝[≠] z)
      (𝓝 (epsC P ζ z * gder P z - 1)) :=
    ((hgd.tendsto_slope).const_mul (epsC P ζ z)).sub_const 1
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hnum.div hden hKpos.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hz),
    hden.eventually (lt_mem_nhds hKpos)] with y (hne : y ≠ z) (hy : 0 < y) hpos
  have hyz : y - z ≠ 0 := sub_ne_zero.mpr hne
  -- (ε_c(y) − ε_c(z))(sf y − g y) = ε_c(z) (g y − g z) − (y − z)
  have key : (epsC P ζ y - epsC P ζ z) * (sf y - g y) =
      epsC P ζ z * (g y - g z) - (y - z) := by
    have i1 := hid y hy
    have i2 := hid z hz
    by_cases h : epsC P ζ y = (epsC P ζ z)
    · rw [h] at i1
      rw [h, sub_self, zero_mul]
      linarith
    · have hs : sf y * (epsC P ζ y - epsC P ζ z) =
          smax P (epsC P ζ y) - smax P (epsC P ζ z) := by
        simp only [hsf_def, h, ↓reduceIte, slope_def_field]
        field_simp [sub_ne_zero.mpr h]
      linear_combination hs + i1 - i2
  have hp : sf y - g y ≠ 0 := hpos.ne'
  simp only [Pi.div_apply, slope_def_field]
  rw [div_eq_div_iff hp hyz, key]
  field_simp

/-- Nosal and Rocheteau (2011), p. 204: `dε_c/dz > 0` at every `z > 0`. -/
theorem deriv_epsC_pos (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ) (hz : 0 < z) :
    0 < deriv (epsC P ζ) z := by
  rw [(hasDerivAt_epsC hA hS hζ hz).deriv]
  obtain ⟨h1, h2⟩ := epsC_num_den_pos hA hS hζ hz
  exact div_pos h1 h2

/-- Nosal and Rocheteau (2011), p. 205 ("money and credit are substitutes"): `ε_c` is strictly
increasing on `z > 0`. -/
theorem epsC_strictMonoOn (hA : AllRoots P) (hS : P.Smooth) {ζ : ℝ} (hζ : 0 < ζ) :
    StrictMonoOn (epsC P ζ) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun z hz => (epsC_continuousAt hA hS hζ hz).continuousWithinAt) (fun z hz => ?_)
  rw [interior_Ioi] at hz
  exact deriv_epsC_pos hA hS hζ hz

/-- Nosal and Rocheteau (2011), p. 206: the expected fraction of credit trades `F(ε > ε_c(z))`
falls as real balances rise ("money and credit are substitutes"). -/
theorem credit_share_antitoneOn (hA : AllRoots P) (hS : P.Smooth) {ζ : ℝ} (hζ : 0 < ζ)
    (μ : Measure ℝ) {z₁ z₂ : ℝ} (h₁ : 0 < z₁) (h₁₂ : z₁ ≤ z₂) :
    μ (Set.Ioi (epsC P ζ z₂)) ≤ μ (Set.Ioi (epsC P ζ z₁)) :=
  measure_mono (Set.Ioi_subset_Ioi ((epsC_strictMonoOn hA hS hζ).monotoneOn h₁
    (h₁.trans_le h₁₂) h₁₂))

/-! ### The buyer's portfolio problem, (8.17)–(8.18) -/

variable (μ : Measure ℝ) (εmax : ℝ)

/-- Nosal and Rocheteau (2011), p. 202: the distribution `F` of the match-specific shock, a
probability measure `μ` concentrated on `[0, ε_max]`, `ε_max > 0`. -/
structure ShockOn where
  isProb : IsProbabilityMeasure μ
  supp : ∀ᵐ ε ∂μ, ε ∈ Set.Icc 0 εmax
  emax_pos : 0 < εmax

variable {μ εmax}

/-- Nosal and Rocheteau (2011), p. 202: a point mass at `a ∈ [0, ε_max]` is a shock
distribution on `[0, ε_max]`. -/
theorem shockOn_dirac {a : ℝ} (ha : a ∈ Set.Icc 0 εmax) (he : 0 < εmax) :
    ShockOn (Measure.dirac a) εmax where
  isProb := inferInstance
  supp := (ae_dirac_iff measurableSet_Icc).mpr ha
  emax_pos := he

variable (P) in
/-- Nosal and Rocheteau (2011), eq. (8.17), p. 205: the expected DM surplus
`∫₀^{ε_max} S^b(z, ε) dF(ε)`. -/
noncomputable def ES (ζ : ℝ) (μ : Measure ℝ) (z : ℝ) : ℝ := ∫ ε, Sb P ζ z ε ∂μ

/-- Nosal and Rocheteau (2011), p. 206: `c(q*_{ε_max})`, the real balances that buy the efficient
quantity in every match. -/
noncomputable def zmax (P : DMPrefs) (εmax : ℝ) : ℝ := P.c (qstarEps P εmax)

/-- Nosal and Rocheteau (2011), p. 205: `S^b(z, ·)` is integrable, bounded by `smax(ε_max)`. -/
theorem Sb_integrable (F : ShockOn μ εmax) (hA : AllRoots P) {ζ : ℝ} (hζ : 0 ≤ ζ) (z : ℝ) :
    Integrable (Sb P ζ z) μ := by
  have := F.isProb
  refine Integrable.of_bound (Sb_measurable hA ζ z).aestronglyMeasurable (smax P εmax) ?_
  filter_upwards [F.supp] with ε hε
  have h := Sb_mem (z := z) hA hζ hε.1
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2.trans (smax_monotone hA hε.2)

/-- Nosal and Rocheteau (2011), p. 206 ("the objective function in (8.18) is continuous"): the
expected surplus is continuous on `z ≥ 0` (dominated convergence). -/
theorem ES_continuousOn (F : ShockOn μ εmax) (hA : AllRoots P) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    ContinuousOn (ES P ζ μ) (Set.Ici 0) := by
  have := F.isProb
  refine continuousOn_of_dominated (bound := fun _ => smax P εmax)
    (fun z _ => (Sb_measurable hA ζ z).aestronglyMeasurable) (fun z _ => ?_)
    (integrable_const _) (Eventually.of_forall fun ε => Sb_continuousOn_z hA ζ ε)
  filter_upwards [F.supp] with ε hε
  have h := Sb_mem (z := z) hA hζ hε.1
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2.trans (smax_monotone hA hε.2)

/-- Nosal and Rocheteau (2011), p. 206: the expected surplus is nondecreasing in `z ≥ 0`. -/
theorem ES_monotoneOn (F : ShockOn μ εmax) (hA : AllRoots P) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    MonotoneOn (ES P ζ μ) (Set.Ici 0) := fun _ hx _ hy hxy =>
  integral_mono (Sb_integrable F hA hζ _) (Sb_integrable F hA hζ _)
    (fun ε => Sb_monotoneOn_z hA ζ ε hx hy hxy)

/-- Nosal and Rocheteau (2011), p. 206: for `ε ≤ ε_max` and `z ≥ c(q*_{ε_max})` the buyer is
satiated: `S^b(z, ε) = smax(ε)`. -/
theorem Sb_of_zmax_le (hA : AllRoots P) {ζ z ε : ℝ} (hζ : 0 ≤ ζ) (hε : ε ≤ εmax)
    (hz : zmax P εmax ≤ z) : Sb P ζ z ε = smax P ε := by
  have h0 : 0 ≤ zmax P εmax := P.c_nonneg (qstarEps_nonneg hA εmax)
  have hq : qstarEps P ε ≤ P.cinv z := by
    have := P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr (h0.trans hz)) hz
    rw [zmax, P.cinv_c (qstarEps_nonneg hA εmax)] at this
    exact (qstarEps_monotone hA hε).trans this
  rw [Sb, smon_eq_smax_of_le hq, max_eq_right (by linarith)]

/-- Nosal and Rocheteau (2011), p. 206: "if `z > c(q*_{ε_max})`, the surplus is maximum in all
matches and independent of `z`". -/
theorem ES_of_zmax_le (F : ShockOn μ εmax) (hA : AllRoots P) {ζ z : ℝ} (hζ : 0 ≤ ζ)
    (hz : zmax P εmax ≤ z) : ES P ζ μ z = ES P ζ μ (zmax P εmax) := by
  refine integral_congr_ae ?_
  filter_upwards [F.supp] with ε hε
  rw [Sb_of_zmax_le hA hζ hε.2 hz, Sb_of_zmax_le hA hζ hε.2 le_rfl]

/-- Nosal and Rocheteau (2011), eqs. (8.17)–(8.18), p. 206: with `V^b(z) = σ ∫ S^b(z, ε) dF + z +
W^b(0, 0)`, the CM choice maximising `−γ z + β V^b(z)` is the solution of (8.18),
`max_{z ≥ 0} {−i z + σ ∫ S^b(z, ε) dF}`, `i = (γ − β)/β`. -/
theorem cm_isMaxOn_iff_818 {ζ β γ σ W0 z : ℝ} (hβ : 0 < β) :
    IsMaxOn (fun z => -γ * z + β * (σ * ES P ζ μ z + z + W0)) (Set.Ici 0) z ↔
      IsMaxOn (MoneyInEquilibrium.MoneyDemand.demandObj (ES P ζ μ) σ ((γ - β) / β))
        (Set.Ici 0) z := by
  have key : ∀ y, -γ * y + β * (σ * ES P ζ μ y + y + W0) =
      β * MoneyInEquilibrium.MoneyDemand.demandObj (ES P ζ μ) σ ((γ - β) / β) y + β * W0 := by
    intro y
    rw [MoneyInEquilibrium.MoneyDemand.demandObj]
    field_simp
    ring
  constructor
  · intro h y hy
    have := h hy
    simp only [Set.mem_ofPred_eq, key] at this ⊢
    nlinarith
  · intro h y hy
    have := h hy
    simp only [Set.mem_ofPred_eq, key] at this ⊢
    nlinarith

open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), p. 206 (T8.7): for `i > 0` every solution of (8.18) lies in
`[0, c(q*_{ε_max})]`. -/
theorem le_zmax_of_isMaxOn (F : ShockOn μ εmax) (hA : AllRoots P) {ζ σ i z : ℝ} (hζ : 0 ≤ ζ)
    (hi : 0 < i) (hz : IsMaxOn (demandObj (ES P ζ μ) σ i) (Set.Ici 0) z) :
    z ≤ zmax P εmax := by
  by_contra hlt
  push Not at hlt
  have h0 : 0 ≤ zmax P εmax := P.c_nonneg (qstarEps_nonneg hA εmax)
  have := hz (Set.mem_Ici.mpr h0)
  simp only [Set.mem_ofPred_eq, demandObj, ES_of_zmax_le F hA hζ hlt.le] at this
  nlinarith

open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), p. 206 (T8.7): for `i > 0` problem (8.18) has a solution, in
`[0, c(q*_{ε_max})]` (a continuous function on a compact set). -/
theorem exists_isMaxOn_818 (F : ShockOn μ εmax) (hA : AllRoots P) {ζ σ i : ℝ} (hζ : 0 ≤ ζ)
    (hi : 0 < i) :
    ∃ z ∈ Set.Icc 0 (zmax P εmax), IsMaxOn (demandObj (ES P ζ μ) σ i) (Set.Ici 0) z := by
  have h0 : 0 ≤ zmax P εmax := P.c_nonneg (qstarEps_nonneg hA εmax)
  have hc : ContinuousOn (demandObj (ES P ζ μ) σ i) (Set.Icc 0 (zmax P εmax)) :=
    ((continuousOn_const.mul continuousOn_id).add
      (continuousOn_const.mul (ES_continuousOn F hA hζ))).mono Set.Icc_subset_Ici_self
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr h0⟩ hc
  refine ⟨z, hz, fun y (hy : 0 ≤ y) => ?_⟩
  rcases le_or_gt y (zmax P εmax) with hyz | hyz
  · exact hmax ⟨hy, hyz⟩
  · have h1 := hmax (Set.right_mem_Icc.mpr h0)
    simp only [Set.mem_ofPred_eq, demandObj, ES_of_zmax_le F hA hζ hyz.le] at h1 ⊢
    nlinarith

open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), eqs. (8.20)–(8.21), p. 207 (T8.8): monotone comparative statics
(the core lemma `MoneyInEquilibrium.MoneyDemand.le_of_isMaxOn_of_lt`, valid for any surplus):
if `z` solves (8.18) at `i` and `z'` at `i' > i`, then `z' ≤ z`. -/
theorem le_of_lt_818 {ζ σ i i' z z' : ℝ} (hii : i < i')
    (hz : IsMaxOn (demandObj (ES P ζ μ) σ i) (Set.Ici 0) z)
    (hz' : IsMaxOn (demandObj (ES P ζ μ) σ i') (Set.Ici 0) z') (h0 : 0 ≤ z) (h0' : 0 ≤ z') :
    z' ≤ z :=
  le_of_isMaxOn_of_lt hii hz hz' h0 h0'

open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), p. 207 (T8.8, strictness, for any surplus `S`): if `z` solves the
problem at `i`, `z'` at `i' > i`, `z' > 0` and `S` is differentiable at `z'`, then `z' < z`
(both first-order conditions cannot hold at the same `z`). -/
theorem lt_of_isMaxOn_of_lt {S : ℝ → ℝ} {σ i i' z z' s : ℝ} (hii : i < i')
    (hz : IsMaxOn (demandObj S σ i) (Set.Ici 0) z) (hz' : IsMaxOn (demandObj S σ i') (Set.Ici 0) z')
    (h0 : 0 ≤ z) (h0' : 0 < z') (hd : HasDerivAt S s z') : z' < z := by
  refine lt_of_le_of_ne (le_of_isMaxOn_of_lt hii hz hz' h0 h0'.le) fun heq => ?_
  have hD : ∀ j, HasDerivAt (demandObj S σ j) (-j + σ * s) z' := fun j => by
    have := ((hasDerivAt_id z').const_mul (-j)).add (hd.const_mul σ)
    rw [mul_one] at this
    exact this
  have e1 := (hz'.isLocalMax (Ici_mem_nhds h0')).hasDerivAt_eq_zero (hD i')
  rw [← heq] at hz
  have e2 := (hz.isLocalMax (Ici_mem_nhds h0')).hasDerivAt_eq_zero (hD i)
  linarith

/-! ### The first-order condition (8.19) -/

variable (P) in
/-- Nosal and Rocheteau (2011), eq. (8.19), p. 206: the integrand of the first-order condition,
`ε u'(c⁻¹z)/c'(c⁻¹z) − 1` on `ε̄(z) < ε < ε_c(z)` and `0` elsewhere. -/
noncomputable def fprime (ζ z ε : ℝ) : ℝ :=
  Set.indicator (Set.Ioo (epsBar P z) (epsC P ζ z)) (fun ε => ε * gder P z - 1) ε

/-- Nosal and Rocheteau (2011), p. 206: `u∘c⁻¹(z) − u∘c⁻¹(y) ≤ (u∘c⁻¹(a)/a)(z − y)` for
`0 < a ≤ y ≤ z` (concavity of `u∘c⁻¹`). -/
theorem g_sub_le {a y z : ℝ} (ha : 0 < a) (hay : a ≤ y) (hyz : y ≤ z) :
    P.u (P.cinv z) - P.u (P.cinv y) ≤ P.u (P.cinv a) / a * (z - y) := by
  set g : ℝ → ℝ := fun x => P.u (P.cinv x)
  have hg0 : g 0 = 0 := by simp [g, P.cinv_zero, P.u_zero]
  rcases hyz.lt_or_eq with hlt | heq
  · have hy : 0 < y := ha.trans_le hay
    have h1 := P.u_cinv_strictConcaveOn.concaveOn.slope_anti_adjacent
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (hy.trans hlt).le) hy hlt
    have h2 : g y / y ≤ g a / a := by
      rcases hay.lt_or_eq with h | h
      · exact (strictConcave_div_lt_div P.u_cinv_strictConcaveOn hg0 ha h).le
      · rw [h]
    change (g z - g y) / (z - y) ≤ (g y - g 0) / (y - 0) at h1
    rw [hg0, sub_zero, sub_zero] at h1
    have := (div_le_iff₀ (sub_pos.mpr hlt)).mp (h1.trans h2)
    change g z - g y ≤ g a / a * (z - y)
    linarith
  · rw [heq]; simp

/-- Nosal and Rocheteau (2011), p. 206: `smon(·, ε)` is Lipschitz on `[a, ∞)`, `a > 0`, with
constant `ε u∘c⁻¹(a)/a` (for `ε ≥ 0`): `0 ≤ smon(z, ε) − smon(y, ε) ≤ ε (u∘c⁻¹(a)/a)(z − y)`. -/
theorem smon_sub_le (hA : AllRoots P) {a y z ε : ℝ} (ha : 0 < a) (hay : a ≤ y) (hyz : y ≤ z)
    (hε : 0 ≤ ε) :
    0 ≤ smon P z ε - smon P y ε ∧
      smon P z ε - smon P y ε ≤ ε * (P.u (P.cinv a) / a) * (z - y) := by
  have hy : 0 ≤ y := ha.le.trans hay
  have hmono := smon_monotoneOn_z (P := P) hA ε (Set.mem_Ici.mpr hy)
    (Set.mem_Ici.mpr (hy.trans hyz)) hyz
  refine ⟨sub_nonneg.mpr hmono, ?_⟩
  rcases hε.lt_or_eq with hε | hε
  swap
  · rw [← hε, smon_of_nonpos le_rfl, smon_of_nonpos le_rfl]; simp
  have hcy := P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hy)
    (Set.mem_Ici.mpr (hy.trans hyz)) hyz
  have hm : qEps P y ε ≤ qEps P z ε := min_le_min le_rfl hcy
  have hc := P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (qEps_mem hA y ε).1)
    (Set.mem_Ici.mpr (qEps_mem hA z ε).1) hm
  have hu : P.u (qEps P z ε) - P.u (qEps P y ε) ≤ P.u (P.cinv z) - P.u (P.cinv y) := by
    rcases le_total (qstarEps P ε) (P.cinv y) with h | h
    · have h' : qstarEps P ε ≤ P.cinv z := h.trans hcy
      rw [qEps, qEps, min_eq_left h, min_eq_left h', sub_self]
      exact sub_nonneg.mpr (P.u_cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hy)
        (Set.mem_Ici.mpr (hy.trans hyz)) hyz)
    · rw [show qEps P y ε = P.cinv y from min_eq_right h]
      have := P.u_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (qEps_mem hA z ε).1)
        (Set.mem_Ici.mpr (P.cinv_nonneg z)) (qEps_mem hA z ε).2
      exact sub_le_sub_right this _
  have hg := g_sub_le (P := P) ha hay hyz
  unfold smon
  nlinarith

/-- Nosal and Rocheteau (2011), p. 206: `D(z, ε̄(z)) = −ζ < 0`, so near `z` the buyer with shock
`ε̄(z)` pays with money. -/
theorem eventually_D_neg_epsBar (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ} (hζ : 0 < ζ)
    (hz : 0 < z) : ∀ᶠ y in 𝓝 z, D P ζ y (epsBar P z) < 0 := by
  have h0 : D P ζ z (epsBar P z) < 0 := by rw [D_of_le hA hS hz le_rfl]; linarith
  exact (D_continuousAt_z (ζ := ζ) hA hz _).eventually (gt_mem_nhds h0)

/-- Nosal and Rocheteau (2011), eq. (8.19), p. 206: for every `ε ≠ ε_c(z)`, `S^b(·, ε)` is
differentiable at `z > 0`, with derivative `ε u'(c⁻¹z)/c'(c⁻¹z) − 1` if `ε̄(z) < ε < ε_c(z)` and
`0` otherwise (no kink at `ε̄(z)`, where `ε̄ u'/c' = 1`). -/
theorem hasDerivAt_Sb_z (hA : AllRoots P) (hS : P.Smooth) {ζ z ε : ℝ} (hζ : 0 < ζ) (hz : 0 < z)
    (hε : ε ≠ epsC P ζ z) : HasDerivAt (fun y => Sb P ζ y ε) (fprime P ζ z ε) z := by
  have hlt := (epsC_spec hA hS hζ hz).1
  have hcz : ContinuousAt P.cinv z := P.cinv_continuousAt hz
  rcases lt_trichotomy ε (epsBar P z) with h | h | h
  · -- money, satiated: locally constant
    have hq := (qstarEps_lt_cinv_iff hA hS hz ε).mpr h
    have hf : fprime P ζ z ε = 0 :=
      Set.indicator_of_notMem (fun hm => absurd hm.1 (not_lt.mpr h.le)) _
    rw [hf]
    refine (hasDerivAt_const z (smax P ε)).congr_of_eventuallyEq ?_
    filter_upwards [hcz.eventually (lt_mem_nhds hq)] with y hy
    rw [Sb, smon_eq_smax_of_le hy.le, max_eq_right (by linarith)]
  · -- the kink-free point ε = ε̄(z)
    subst h
    have hf : fprime P ζ z (epsBar P z) = 0 :=
      Set.indicator_of_notMem (fun hm => lt_irrefl _ hm.1) _
    rw [hf]
    have hu := hS.deriv_u_pos (P.cinv_pos hz)
    have hc := hS.deriv_c_pos (P.cinv_pos hz)
    set k : ℝ → ℝ := fun y => epsBar P z * P.u (P.cinv y) - y
    have hk0 : epsBar P z * gder P z - 1 = 0 := by
      rw [epsBar, epsTilde, gder]
      field_simp
      ring
    have hk : HasDerivAt k (epsBar P z * gder P z - 1) z :=
      ((hS.hasDerivAt_u_cinv hz).const_mul (epsBar P z)).sub (hasDerivAt_id z)
    rw [hk0] at hk
    have hsm : ∀ y, 0 < y → smon P y (epsBar P z) - smon P z (epsBar P z) =
        if y ≤ z then k y - k z else 0 := by
      intro y hy
      have hqb := qstarEps_epsBar hA hS hz
      split_ifs with hyz
      · have hcy : P.cinv y ≤ qstarEps P (epsBar P z) := by
          rw [hqb]
          exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hy.le)
            (Set.mem_Ici.mpr hz.le) hyz
        rw [smon_eq_of_ge hy.le hcy, smon_eq_of_ge hz.le hqb.ge]
      · have hcy : qstarEps P (epsBar P z) ≤ P.cinv y := by
          rw [hqb]
          exact P.cinv_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hz.le)
            (Set.mem_Ici.mpr hy.le) (not_le.mp hyz).le
        rw [smon_eq_smax_of_le hcy, smon_eq_smax_of_le hqb.le, sub_self]
    have hsl : HasDerivAt (fun y => smon P y (epsBar P z)) 0 z := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hks := hk.tendsto_slope
      refine squeeze_zero_norm' ?_ (by simpa using hks.norm)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hz)] with y (hy : 0 < y)
      rw [slope_def_field, slope_def_field, hsm y hy]
      split_ifs
      · exact le_rfl
      · simp
    refine hsl.congr_of_eventuallyEq ?_
    filter_upwards [eventually_D_neg_epsBar hA hS hζ hz] with y hy
    rw [Sb, max_eq_right (by unfold D at hy; linarith)]
  · rcases lt_or_gt_of_ne hε with h2 | h2
    · -- money, constrained: S^b = ε u(c⁻¹ y) − y
      have hq := (cinv_lt_qstarEps_iff hA hS hz ε).mpr h
      have hf : fprime P ζ z ε = ε * gder P z - 1 :=
        Set.indicator_of_mem (show ε ∈ Set.Ioo _ _ from ⟨h, h2⟩) _
      rw [hf]
      have hd := ((hS.hasDerivAt_u_cinv hz).const_mul ε).sub (hasDerivAt_id z)
      refine hd.congr_of_eventuallyEq ?_
      have hD : D P ζ z ε < 0 := (D_neg_iff hA hS hζ hz ε).mpr h2
      filter_upwards [hcz.eventually (gt_mem_nhds hq), Ioi_mem_nhds hz,
        (D_continuousAt_z (ζ := ζ) hA hz ε).eventually (gt_mem_nhds hD)] with y hy hy0 hDy
      rw [Sb, max_eq_right (by unfold D at hDy; linarith), smon_eq_of_ge hy0.le hy.le]
      rfl
    · -- credit: locally constant
      have hf : fprime P ζ z ε = 0 :=
        Set.indicator_of_notMem (fun hm => absurd hm.2 (not_lt.mpr h2.le)) _
      rw [hf]
      refine (hasDerivAt_const z (smax P ε - ζ)).congr_of_eventuallyEq ?_
      have hD : 0 < D P ζ z ε := (D_pos_iff hA hS hζ hz ε).mpr h2
      filter_upwards [(D_continuousAt_z (ζ := ζ) hA hz ε).eventually (lt_mem_nhds hD)] with y hDy
      rw [Sb, max_eq_left (by unfold D at hDy; linarith)]

/-- Nosal and Rocheteau (2011), eq. (8.19), p. 206 (T8.9, Leibniz rule): if `F` has no atom at
`ε_c(z)`, the expected surplus is differentiable at `z > 0` with derivative
`∫_{ε̄(z)}^{ε_c(z)} [ε u'(c⁻¹z)/c'(c⁻¹z) − 1] dF(ε)`. -/
theorem hasDerivAt_ES (F : ShockOn μ εmax) (hA : AllRoots P) (hS : P.Smooth) {ζ z : ℝ}
    (hζ : 0 < ζ) (hz : 0 < z) (hatom : μ {epsC P ζ z} = 0) :
    HasDerivAt (ES P ζ μ) (∫ ε, fprime P ζ z ε ∂μ) z := by
  have := F.isProb
  set B : ℝ := εmax * (P.u (P.cinv (z / 2)) / (z / 2))
  have hlip : ∀ᵐ ε ∂μ, LipschitzOnWith (Real.nnabs B) (fun y => Sb P ζ y ε)
      (Metric.ball z (z / 2)) := by
    filter_upwards [F.supp] with ε hε
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_nnabs, Real.dist_eq, Real.dist_eq]
    have hx' : z / 2 ≤ x := by
      have := (abs_lt.mp (Real.dist_eq x z ▸ Metric.mem_ball.mp hx)).1; linarith
    have hy' : z / 2 ≤ y := by
      have := (abs_lt.mp (Real.dist_eq y z ▸ Metric.mem_ball.mp hy)).1; linarith
    have hB0 : 0 ≤ P.u (P.cinv (z / 2)) / (z / 2) :=
      div_nonneg (P.u_nonneg (P.cinv_nonneg _)) (by linarith)
    have hbnd : ∀ a b, z / 2 ≤ a → a ≤ b → |Sb P ζ b ε - Sb P ζ a ε| ≤ |B| * |b - a| := by
      intro a b ha hab
      have h := smon_sub_le (P := P) hA (half_pos hz) ha hab hε.1
      have hm : |Sb P ζ b ε - Sb P ζ a ε| ≤ |smon P b ε - smon P a ε| := by
        unfold Sb
        rw [max_comm (smax P ε - ζ) (smon P b ε), max_comm (smax P ε - ζ) (smon P a ε)]
        exact abs_max_sub_max_le_abs (smon P b ε) (smon P a ε) (smax P ε - ζ)
      have hε2 : ε * (P.u (P.cinv (z / 2)) / (z / 2)) ≤ B :=
        mul_le_mul_of_nonneg_right hε.2 hB0
      calc |Sb P ζ b ε - Sb P ζ a ε| ≤ |smon P b ε - smon P a ε| := hm
        _ = smon P b ε - smon P a ε := abs_of_nonneg h.1
        _ ≤ ε * (P.u (P.cinv (z / 2)) / (z / 2)) * (b - a) := h.2
        _ ≤ B * (b - a) := mul_le_mul_of_nonneg_right hε2 (by linarith)
        _ ≤ |B| * |b - a| := by
          rw [abs_of_nonneg (by linarith : 0 ≤ b - a)]
          exact mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
    rcases le_total x y with hxy | hxy
    · rw [abs_sub_comm (Sb P ζ x ε), abs_sub_comm x y]; exact hbnd x y hx' hxy
    · exact hbnd y x hy' hxy
  have hne : ∀ᵐ ε ∂μ, ε ≠ epsC P ζ z := by
    rw [ae_iff]
    simpa [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using hatom
  have hmeas : Measurable (fprime P ζ z) :=
    ((measurable_id.mul_const _).sub_const _).indicator measurableSet_Ioo
  exact (hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun _ => B)
    (Metric.ball_mem_nhds z (half_pos hz))
    (Eventually.of_forall fun y => (Sb_measurable hA ζ y).aestronglyMeasurable)
    (Sb_integrable F hA hζ.le z) hmeas.aestronglyMeasurable hlip (integrable_const _)
    (by filter_upwards [hne] with ε hε; exact hasDerivAt_Sb_z hA hS hζ hz hε)).2

/-- Nosal and Rocheteau (2011), eq. (8.19), p. 206: the derivative of the expected surplus as the
printed integral `∫_{ε̄(z)}^{ε_c(z)} [ε u'(c⁻¹z)/c'(c⁻¹z) − 1] dF(ε)`. -/
theorem integral_fprime {ζ z : ℝ} :
    ∫ ε, fprime P ζ z ε ∂μ =
      ∫ ε in Set.Ioo (epsBar P z) (epsC P ζ z), (ε * gder P z - 1) ∂μ :=
  integral_indicator measurableSet_Ioo

open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), eq. (8.19), p. 206 (T8.9): at a solution `z > 0` of (8.18), if `F`
has no atom at `ε_c(z)`, `i = σ ∫_{ε̄(z)}^{ε_c(z)} [ε u'(c⁻¹z)/c'(c⁻¹z) − 1] dF(ε)`. -/
theorem eq_819 (F : ShockOn μ εmax) (hA : AllRoots P) (hS : P.Smooth) {ζ σ i z : ℝ}
    (hζ : 0 < ζ) (hz : 0 < z) (hatom : μ {epsC P ζ z} = 0)
    (hmax : IsMaxOn (demandObj (ES P ζ μ) σ i) (Set.Ici 0) z) :
    i = σ * ∫ ε in Set.Ioo (epsBar P z) (epsC P ζ z), (ε * gder P z - 1) ∂μ := by
  have hd := hasDerivAt_ES F hA hS hζ hz hatom
  have hD : HasDerivAt (demandObj (ES P ζ μ) σ i) (-i + σ * ∫ ε, fprime P ζ z ε ∂μ) z := by
    have := ((hasDerivAt_id z).const_mul (-i)).add (hd.const_mul σ)
    rw [mul_one] at this
    exact this
  have := (hmax.isLocalMax (Ici_mem_nhds hz)).hasDerivAt_eq_zero hD
  rw [integral_fprime] at this
  linarith

open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), p. 207 (T8.8, "Hence `z > z'`"): if `i < i'`, `z` and `z'` solve
(8.18) at `i` and `i'`, `z' > 0` and `F` has no atom at `ε_c(z')`, then `z' < z`: inflation
strictly reduces real balances. -/
theorem lt_of_lt_818 (F : ShockOn μ εmax) (hA : AllRoots P) (hS : P.Smooth) {ζ σ i i' z z' : ℝ}
    (hζ : 0 < ζ) (hii : i < i') (hz : IsMaxOn (demandObj (ES P ζ μ) σ i) (Set.Ici 0) z)
    (hz' : IsMaxOn (demandObj (ES P ζ μ) σ i') (Set.Ici 0) z') (h0 : 0 ≤ z) (h0' : 0 < z')
    (hatom : μ {epsC P ζ z'} = 0) : z' < z :=
  lt_of_isMaxOn_of_lt hii hz hz' h0 h0' (hasDerivAt_ES F hA hS hζ h0' hatom)

open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), p. 207 ("an increase in inflation ... increases the use of costly
credit"): under the hypotheses of `lt_of_lt_818`, `ε_c` is strictly lower at `i'`, and the
fraction of credit trades `F(ε > ε_c)` is weakly higher. -/
theorem credit_rises_with_i (F : ShockOn μ εmax) (hA : AllRoots P) (hS : P.Smooth)
    {ζ σ i i' z z' : ℝ} (hζ : 0 < ζ) (hii : i < i')
    (hz : IsMaxOn (demandObj (ES P ζ μ) σ i) (Set.Ici 0) z)
    (hz' : IsMaxOn (demandObj (ES P ζ μ) σ i') (Set.Ici 0) z') (h0 : 0 ≤ z) (h0' : 0 < z')
    (hatom : μ {epsC P ζ z'} = 0) :
    epsC P ζ z' < epsC P ζ z ∧ μ (Set.Ioi (epsC P ζ z)) ≤ μ (Set.Ioi (epsC P ζ z')) := by
  have hlt := lt_of_lt_818 F hA hS hζ hii hz hz' h0 h0' hatom
  exact ⟨epsC_strictMonoOn hA hS hζ h0' (h0'.trans hlt) hlt,
    credit_share_antitoneOn hA hS hζ μ h0' hlt.le⟩

/-! ### The limit `i → 0` -/

/-- Nosal and Rocheteau (2011), p. 204: `ε̄(c(q*_{ε_max})) = ε_max`. -/
theorem epsBar_zmax (hA : AllRoots P) (hS : P.Smooth) (he : 0 < εmax) :
    epsBar P (zmax P εmax) = εmax :=
  epsBar_c_qstarEps hA hS he

/-- Nosal and Rocheteau (2011), p. 207: at `z = c(q*_{ε_max})` buyers "trade with money only":
`ε_c(z) > ε_max`. -/
theorem epsC_zmax_gt (hA : AllRoots P) (hS : P.Smooth) {ζ : ℝ} (hζ : 0 < ζ) (he : 0 < εmax) :
    εmax < epsC P ζ (zmax P εmax) := by
  have hz : 0 < zmax P εmax := P.c_pos (qstarEps_pos (hasRoot_of_allRoots hA he))
  have := (epsC_spec hA hS hζ hz).1
  rwa [epsBar_zmax hA hS he] at this

/-- Nosal and Rocheteau (2011), p. 207: if `ε_max` is the top of the support of `F`
(`F(a, ε_max] > 0` for `a < ε_max`), the expected surplus is strictly below its maximum for every
`0 < w < c(q*_{ε_max})`. -/
theorem ES_lt_zmax (F : ShockOn μ εmax) (hA : AllRoots P) (hS : P.Smooth) {ζ w : ℝ}
    (hζ : 0 < ζ) (htop : ∀ a < εmax, 0 < μ (Set.Ioc a εmax)) (hw : 0 < w)
    (hwz : w < zmax P εmax) : ES P ζ μ w < ES P ζ μ (zmax P εmax) := by
  have he := F.emax_pos
  have hzm : 0 < zmax P εmax := hw.trans hwz
  have hbar : epsBar P w < εmax := by
    rw [← epsBar_zmax hA hS he]; exact epsBar_strictMonoOn hA hS hw hzm hwz
  have hmono : ∀ ε, Sb P ζ w ε ≤ Sb P ζ (zmax P εmax) ε := fun ε =>
    Sb_monotoneOn_z hA ζ ε (Set.mem_Ici.mpr hw.le) (Set.mem_Ici.mpr hzm.le) hwz.le
  have hint := (Sb_integrable F hA hζ.le (zmax P εmax)).sub (Sb_integrable F hA hζ.le w)
  have hpos : 0 < ∫ ε, (Sb P ζ (zmax P εmax) ε - Sb P ζ w ε) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun ε => sub_nonneg.mpr (hmono ε)) hint]
    refine (htop _ hbar).trans_le (measure_mono fun ε hε => ?_)
    have hε0 : 0 < ε := (epsBar_pos hS hw).trans hε.1
    have hq := (cinv_lt_qstarEps_iff hA hS hw ε).mpr hε.1
    have h1 := smon_lt_smax hA hε0 hq
    rw [Function.mem_support, Sb_of_zmax_le hA hζ.le hε.2 le_rfl, Sb]
    exact (sub_pos.mpr (max_lt (by linarith) h1)).ne'
  rw [integral_sub (Sb_integrable F hA hζ.le _) (Sb_integrable F hA hζ.le _)] at hpos
  unfold ES
  linarith

open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), p. 207: "as the cost of holding real balances approaches zero ...
real balances approach `c(q*_{ε_max})`": for any selection `z(i)` of solutions of (8.18),
`z(i) → c(q*_{ε_max})` as `i → 0⁺`, provided `ε_max` is the top of the support of `F`
(`F(a, ε_max] > 0` for every `a < ε_max`, the book's "support `[0, ε_max]`"). -/
theorem tendsto_zmax (F : ShockOn μ εmax) (hA : AllRoots P) (hS : P.Smooth) {ζ σ : ℝ}
    (hζ : 0 < ζ) (hσ : 0 < σ) (htop : ∀ a < εmax, 0 < μ (Set.Ioc a εmax)) {zsel : ℝ → ℝ}
    (hsel : ∀ i, 0 < i → 0 ≤ zsel i ∧ IsMaxOn (demandObj (ES P ζ μ) σ i) (Set.Ici 0) (zsel i)) :
    Tendsto zsel (𝓝[>] 0) (𝓝 (zmax P εmax)) := by
  have he := F.emax_pos
  have hzm : 0 < zmax P εmax := P.c_pos (qstarEps_pos (hasRoot_of_allRoots hA he))
  rw [tendsto_order]
  constructor
  · intro a ha
    set w := max a (zmax P εmax / 2)
    have hw0 : 0 < w := lt_max_of_lt_right (by linarith)
    have hwz : w < zmax P εmax := max_lt ha (by linarith)
    have hgap := ES_lt_zmax F hA hS hζ htop hw0 hwz
    set Δ := σ * (ES P ζ μ (zmax P εmax) - ES P ζ μ w)
    have hΔ : 0 < Δ := mul_pos hσ (by linarith)
    filter_upwards [Ioo_mem_nhdsGT (div_pos hΔ hzm)] with i hi
    obtain ⟨hz0, hmax⟩ := hsel i hi.1
    refine lt_of_le_of_lt (le_max_left a (zmax P εmax / 2)) (lt_of_not_ge fun hle => ?_)
    have h1 := hmax (Set.mem_Ici.mpr hzm.le)
    have h2 := ES_monotoneOn F hA hζ.le (Set.mem_Ici.mpr hz0) (Set.mem_Ici.mpr hw0.le) hle
    have h3 : i * zmax P εmax < Δ := by
      have := hi.2; rwa [lt_div_iff₀ hzm] at this
    simp only [Set.mem_ofPred_eq, demandObj] at h1
    have h4 : 0 ≤ i * zsel i := mul_nonneg hi.1.le hz0
    have h5 := mul_le_mul_of_nonneg_left h2 hσ.le
    simp only [Δ] at h3
    nlinarith
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with i (hi : 0 < i)
    exact (le_zmax_of_isMaxOn F hA hζ.le hi (hsel i hi).2).trans_lt hb

/-! ### Instance and counterexamples: `u = 2√q`, `c = q` -/

open Examples in
/-- Nosal and Rocheteau (2011), p. 204, `u = 2√q`, `c = q`: `c⁻¹(z) = z` for `z ≥ 0`. -/
theorem sqrtLinear_cinv {z : ℝ} (hz : 0 ≤ z) : sqrtLinear.cinv z = z :=
  sqrtLinear.cinv_c (q := z) hz

open Examples NosalRocheteau.PropertiesOfMoney.Reservation.Instances in
/-- Nosal and Rocheteau (2011), p. 203, `u = 2√q`, `c = q`: `smax(ε) = ε²` for `ε > 0`. -/
theorem sqrtLinear_smax {ε : ℝ} (hε : 0 < ε) : smax sqrtLinear ε = ε ^ 2 := by
  rw [smax, sqrtLinear_qstarEps hε]
  change ε * (2 * Real.sqrt (ε ^ 2)) - ε ^ 2 = ε ^ 2
  rw [Real.sqrt_sq hε.le]
  ring

open Examples NosalRocheteau.PropertiesOfMoney.Reservation.Instances in
/-- Nosal and Rocheteau (2011), p. 203, `u = 2√q`, `c = q`: for `ε > 0`, `z ≥ 0`,
`smon(z, ε) = 2 ε √m − m` with `m = min(ε², z)`. -/
theorem sqrtLinear_smon {z ε : ℝ} (hz : 0 ≤ z) (hε : 0 < ε) :
    smon sqrtLinear z ε = ε * (2 * Real.sqrt (min (ε ^ 2) z)) - min (ε ^ 2) z := by
  rw [smon, qEps, sqrtLinear_qstarEps hε, sqrtLinear_cinv hz]
  rfl

open Examples in
/-- Nosal and Rocheteau (2011), p. 204, `u = 2√q`, `c = q`: `ε̄(z) = √z`. -/
theorem sqrtLinear_epsBar {z : ℝ} (hz : 0 < z) : epsBar sqrtLinear z = Real.sqrt z := by
  have hu : HasDerivAt sqrtLinear.u (2 * (1 / (2 * Real.sqrt z))) z :=
    HasDerivAt.const_mul 2 (Real.hasDerivAt_sqrt hz.ne')
  have hc : HasDerivAt sqrtLinear.c 1 z := hasDerivAt_id _
  have hs := Real.sqrt_pos.mpr hz
  rw [epsBar, epsTilde, sqrtLinear_cinv hz.le, hu.deriv, hc.deriv]
  field_simp

open Examples NosalRocheteau.PropertiesOfMoney.Reservation.Instances in
/-- Nosal and Rocheteau (2011), (8.16), p. 204, `u = 2√q`, `c = q`: `ε_c(z) = √z + √ζ`. -/
theorem sqrtLinear_epsC {ζ z : ℝ} (hζ : 0 < ζ) (hz : 0 < z) :
    epsC sqrtLinear ζ z = Real.sqrt z + Real.sqrt ζ := by
  have hS := sqrtLinear_smooth
  have hA := sqrtLinear_allRoots
  have hsz := Real.sqrt_pos.mpr hz
  have hsζ := Real.sqrt_pos.mpr hζ
  have hge : epsBar sqrtLinear z ≤ Real.sqrt z + Real.sqrt ζ := by
    rw [sqrtLinear_epsBar hz]; linarith
  have hD : D sqrtLinear ζ z (Real.sqrt z + Real.sqrt ζ) = 0 := by
    rw [D_of_ge hA hS hz hge, sqrtLinear_smax (by linarith), sqrtLinear_cinv hz.le]
    change (Real.sqrt z + Real.sqrt ζ) ^ 2 - ζ -
      ((Real.sqrt z + Real.sqrt ζ) * (2 * Real.sqrt z) - z) = 0
    have h1 := Real.sq_sqrt hz.le
    have h2 := Real.sq_sqrt hζ.le
    nlinarith
  obtain ⟨e, -, he⟩ := existsUnique_epsC hA hS hζ hz
  rw [he _ (epsC_spec hA hS hζ hz).2, he _ hD]

open Examples NosalRocheteau.PropertiesOfMoney.Reservation.Instances in
/-- Nosal and Rocheteau (2011), p. 204 (gap): `ε_c(z)` can exceed `ε_max`: with `u = 2√q`,
`c = q` and `ζ ≥ ε_max²`, `ε_c(z) = √z + √ζ > ε_max` for every `z > 0`, so no trade uses credit. -/
theorem sqrtLinear_epsC_gt {ζ z εmax : ℝ} (hζ : 0 < ζ) (hz : 0 < z) (he : 0 ≤ εmax)
    (hle : εmax ^ 2 ≤ ζ) : εmax < epsC sqrtLinear ζ z := by
  rw [sqrtLinear_epsC hζ hz]
  have h1 : εmax ≤ Real.sqrt ζ := by
    rw [← Real.sqrt_sq he]; exact Real.sqrt_le_sqrt hle
  have := Real.sqrt_pos.mpr hz
  linarith

open Examples NosalRocheteau.PropertiesOfMoney.Reservation.Instances in
/-- Nosal and Rocheteau (2011), p. 206 (counterexample shape): with `u = 2√q`, `c = q`, `ζ = 1`
and `ε = 2`, `S^b(y, 2) = max(3, 4√m − m)`, `m = min(4, y)`. -/
theorem sqrtLinear_Sb_two {y : ℝ} (hy : 0 ≤ y) :
    Sb sqrtLinear 1 y 2 = max 3 (2 * (2 * Real.sqrt (min 4 y)) - min 4 y) := by
  rw [Sb, sqrtLinear_smax two_pos, sqrtLinear_smon hy two_pos]
  norm_num

open Examples NosalRocheteau.PropertiesOfMoney.Reservation.Instances in
/-- Nosal and Rocheteau (2011), p. 206 (gap in (8.19): the kink at `ε_c`): with `u = 2√q`, `c = q`,
`ζ = 1` and `F` a point mass at `ε = 2 = ε_c(1)`, the expected surplus is not differentiable at
`z = 1` (left derivative `0`, right derivative `1`), so the Leibniz rule needs `F` atomless at
`ε_c(z)`. -/
theorem kink_counterexample :
    epsC sqrtLinear 1 1 = 2 ∧
      ¬ DifferentiableAt ℝ (ES sqrtLinear 1 (Measure.dirac 2)) 1 := by
  refine ⟨by rw [sqrtLinear_epsC one_pos one_pos, Real.sqrt_one]; norm_num, fun hd => ?_⟩
  have hES : ∀ y, ES sqrtLinear 1 (Measure.dirac 2) y = Sb sqrtLinear 1 y 2 := fun y =>
    integral_dirac _ _
  have hdiff := hd.hasDerivAt
  set d := deriv (ES sqrtLinear 1 (Measure.dirac 2)) 1
  -- left of 1 the function is constant 3
  have hL : HasDerivWithinAt (ES sqrtLinear 1 (Measure.dirac 2)) 0 (Set.Iic 1) 1 := by
    refine (hasDerivWithinAt_const (1 : ℝ) (Set.Iic 1) (3 : ℝ)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioc_mem_nhdsLE (by norm_num : (0 : ℝ) < 1)] with y hy
      rw [hES, sqrtLinear_Sb_two hy.1.le, min_eq_right (by linarith [hy.2]),
        max_eq_left]
      have hs := Real.sq_sqrt hy.1.le
      have hs1 : Real.sqrt y ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy.2
      nlinarith [Real.sqrt_nonneg y]
    · rw [hES, sqrtLinear_Sb_two zero_le_one, min_eq_right (by norm_num : (1 : ℝ) ≤ 4),
        Real.sqrt_one]
      norm_num
  -- right of 1 the function is 4√y − y
  have hR : HasDerivWithinAt (ES sqrtLinear 1 (Measure.dirac 2)) 1 (Set.Ici 1) 1 := by
    have hsq0 : HasDerivAt (fun y => 2 * (2 * Real.sqrt y) - y)
        (2 * (2 * (1 / (2 * Real.sqrt 1))) - 1) 1 :=
      (((Real.hasDerivAt_sqrt one_ne_zero).const_mul 2).const_mul 2).sub (hasDerivAt_id (1 : ℝ))
    have e : (2 * (2 * (1 / (2 * Real.sqrt 1))) - 1 : ℝ) = 1 := by
      rw [Real.sqrt_one]; norm_num
    have hsq : HasDerivAt (fun y => 2 * (2 * Real.sqrt y) - y) 1 1 := by
      convert hsq0 using 1
      exact e.symm
    refine hsq.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ico_mem_nhdsGE (by norm_num : (1 : ℝ) < 4)] with y hy
      have hy0 : 0 ≤ y := by linarith [hy.1]
      rw [hES, sqrtLinear_Sb_two hy0, min_eq_right hy.2.le, max_eq_right]
      have hs := Real.sq_sqrt hy0
      have hs1 : 1 ≤ Real.sqrt y := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy.1
      have hs2 : Real.sqrt y ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hy.2.le
      nlinarith
    · rw [hES, sqrtLinear_Sb_two zero_le_one, min_eq_right (by norm_num : (1 : ℝ) ≤ 4),
        Real.sqrt_one]
      norm_num
  have e1 := (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _ hdiff.hasDerivWithinAt hL
  have e2 := (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ hdiff.hasDerivWithinAt hR
  rw [e1] at e2
  norm_num at e2

open Examples NosalRocheteau.PropertiesOfMoney.Reservation.Instances
open MoneyInEquilibrium.MoneyDemand in
/-- Nosal and Rocheteau (2011), p. 207 (error: "`z = z'` when `i < i'` is inconsistent with
(8.19). Hence `z > z'`" needs `z' > 0`, which `u'(0) = ∞` does not deliver): with `u = 2√q`,
`c = q`, `ζ = 1`, `σ = 1` and `F` a point mass at `ε = 2` on `[0, 2]`, `z = 0` is the unique
solution of (8.18) for every `i > 1/3`, so `z(1) = z(2) = 0`. -/
theorem zero_demand_counterexample {i : ℝ} (hi : 1 / 3 < i) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj (ES sqrtLinear 1 (Measure.dirac 2)) 1 i) (Set.Ici 0) z ↔ z = 0 := by
  have hES : ∀ y, ES sqrtLinear 1 (Measure.dirac 2) y = Sb sqrtLinear 1 y 2 := fun y =>
    integral_dirac _ _
  have hbound : ∀ y, 0 ≤ y → Sb sqrtLinear 1 y 2 ≤ 3 + y / 3 := by
    intro y hy
    rw [sqrtLinear_Sb_two hy]
    have hm0 : 0 ≤ min 4 y := le_min (by norm_num) hy
    have hmy : min 4 y ≤ y := min_le_right _ _
    have hs := Real.sq_sqrt hm0
    refine max_le (by linarith) ?_
    nlinarith [sq_nonneg (2 * Real.sqrt (min 4 y) - 3), Real.sqrt_nonneg (min 4 y)]
  have h0 : Sb sqrtLinear 1 0 2 = 3 := by
    rw [sqrtLinear_Sb_two le_rfl, min_eq_right (by norm_num), Real.sqrt_zero]; norm_num
  have hlt : ∀ y, 0 < y → demandObj (ES sqrtLinear 1 (Measure.dirac 2)) 1 i y <
      demandObj (ES sqrtLinear 1 (Measure.dirac 2)) 1 i 0 := by
    intro y hy
    simp only [demandObj, hES, h0]
    have := hbound y hy.le
    nlinarith
  constructor
  · intro hmax
    by_contra hne
    have := hmax (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
    simp only [Set.mem_ofPred_eq] at this
    exact absurd this (not_le.mpr (hlt z (lt_of_le_of_ne hz (Ne.symm hne))))
  · rintro rfl y (hy : 0 ≤ y)
    rcases hy.lt_or_eq with h | h
    · exact (hlt y h).le
    · rw [← h]
      exact le_refl (demandObj (ES sqrtLinear 1 (Measure.dirac 2)) 1 i 0)

open Examples NosalRocheteau.PropertiesOfMoney.Reservation.Instances in
/-- Nosal and Rocheteau (2011), p. 202: non-vacuity of the standing assumptions of this module:
`u = 2√q`, `c = q` satisfy `AllRoots` and `DMPrefs.Smooth`, and a point mass at `ε_max` is a shock
distribution with `ε_max` at the top of its support. -/
theorem standing_instance {εmax : ℝ} (he : 0 < εmax) :
    AllRoots sqrtLinear ∧ sqrtLinear.Smooth ∧
      Nonempty (ShockOn (Measure.dirac εmax) εmax) ∧
      ∀ a < εmax, 0 < Measure.dirac εmax (Set.Ioc a εmax) := by
  refine ⟨sqrtLinear_allRoots, sqrtLinear_smooth, ⟨shockOn_dirac ⟨he.le, le_rfl⟩ he⟩,
    fun a ha => ?_⟩
  rw [Measure.dirac_apply_of_mem (show εmax ∈ Set.Ioc a εmax from ⟨ha, le_rfl⟩)]
  exact one_pos

end NosalRocheteau.MoneyCredit.RecordKeeping
