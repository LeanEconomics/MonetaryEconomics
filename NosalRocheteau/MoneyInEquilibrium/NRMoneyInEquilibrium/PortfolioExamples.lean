/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.PortfolioCorollaries
import NREnvironment.Examples

/-!
# Instances of the portfolio lemma (non-vacuity)

Nosal and Rocheteau (2011), p. 254–255 (the take-it-or-leave-it surplus
`S(Ω) = u[q(Ω)] − c[q(Ω)]`, `q(Ω) = min(q*, c⁻¹(Ω))`) and the book's example `u(q) = 2√q`,
`c(q) = q` (`q* = 1`).

* `tioliSurplus_shape`: for every `DMPrefs` (Ch 1, p. 16), the take-it-or-leave-it surplus has the
  `SurplusShape` with satiation point `Ω* = c(q*)`; under the `DMPrefs.Smooth` mixin it has zero
  left derivative at `Ω*` (`tioliSurplus_hasDerivWithinAt_sat`, from `u'(q*) = c'(q*)`).
* With `u = 2√q`, `c = q`: `S(Ω) = 2√Ω − Ω` on `[0, 1]`, `S = 1` after; the optimal aggregate is
  `Ω = (σ/(σ + ρ))²` (`sqrt_isMaxOn`), i.e. `σ S'(Ω) = σ(1/√Ω − 1) = ρ`.
* Two assets with costs `(1, 2)`: the unique optimum holds only the first
  (`twoAsset_isOptimal_iff`). Three assets with costs `(1, 2, 3)` and liquidity `(1, 2, 1)`: the
  first two tie, the optima are exactly the splits of `Ω = 1/4` between them
  (`threeAsset_isOptimal_iff`), and there are distinct optima (`threeAsset_indeterminate`).
* The hypotheses of the Ch 6, 10 and 11 corollaries are satisfiable: coexisting money and capital
  at `R = 1`, capital alone at `R = 3/2`, two currencies at every exchange rate, money and bonds
  with `g = 1/2`, `r_b = 1/3` (equation (10.41)), a Lucas tree priced by (11.33), and satiation at
  `γ = β(1 + i_m)`.
-/

namespace NosalRocheteau.MoneyInEquilibrium.PortfolioExamples

open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioLemma
open NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries

/-- Nosal and Rocheteau (2011), pp. 254–255: the buyer's take-it-or-leave-it surplus as a function
of liquid wealth, `S(Ω) = u(c⁻¹(min Ω c(q*))) − min Ω c(q*)` (`= u[q(Ω)] − c[q(Ω)]`). -/
noncomputable def tioliSurplus (P : DMPrefs) (Ω : ℝ) : ℝ :=
  P.u (P.cinv (min Ω (P.c P.qstar))) - min Ω (P.c P.qstar)

/-- Nosal and Rocheteau (2011), pp. 254–255 and p. 16: for every `DMPrefs`, the
take-it-or-leave-it surplus has the `SurplusShape` with satiation point `c(q*)`. -/
theorem tioliSurplus_shape (P : DMPrefs) : SurplusShape (tioliSurplus P) (P.c P.qstar) := by
  have hpos : 0 < P.c P.qstar := P.c_pos P.qstar_pos
  have hsub : Set.Icc 0 (P.c P.qstar) ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
  have hc : StrictConcaveOn ℝ (Set.Icc 0 (P.c P.qstar)) (fun y => P.u (P.cinv y) - y) :=
    (P.u_cinv_strictConcaveOn.subset hsub (convex_Icc _ _)).sub_convexOn
      (convexOn_id (convex_Icc _ _))
  have hm : MonotoneOn (fun y => P.u (P.cinv y) - y) (Set.Icc 0 (P.c P.qstar)) := by
    intro x hx y hy hxy
    have hcx : P.cinv x ∈ Set.Icc 0 P.qstar :=
      ⟨P.cinv_nonneg x, by
        rw [← P.cinv_c P.qstar_pos.le]
        exact P.cinv_strictMonoOn.monotoneOn hx.1 (Set.mem_Ici.mpr hpos.le) hx.2⟩
    have hcy : P.cinv y ∈ Set.Icc 0 P.qstar :=
      ⟨P.cinv_nonneg y, by
        rw [← P.cinv_c P.qstar_pos.le]
        exact P.cinv_strictMonoOn.monotoneOn hy.1 (Set.mem_Ici.mpr hpos.le) hy.2⟩
    have hxy' := P.cinv_strictMonoOn.monotoneOn hx.1 hy.1 hxy
    have h := P.surplus_strictMonoOn.monotoneOn hcx hcy hxy'
    simp only [DMPrefs.surplus, P.c_cinv hx.1, P.c_cinv hy.1] at h
    exact h
  have hcont : ContinuousOn (fun y => P.u (P.cinv y) - y) (Set.Icc 0 (P.c P.qstar)) :=
    ((P.u_continuousOn.comp P.cinv_continuousOn fun y _ => P.cinv_nonneg y).sub
      continuousOn_id).mono hsub
  exact SurplusShape.of_comp_min (h := fun y => P.u (P.cinv y) - y) hpos hc hm hcont

/-- Nosal and Rocheteau (2011), p. 255 ("when `q = q*`, the liquidity return ... is zero") and
p. 17 (`u'(q*) = c'(q*)`): under `DMPrefs.Smooth`, the take-it-or-leave-it surplus has zero left
derivative at the satiation point `c(q*)`. -/
theorem tioliSurplus_hasDerivWithinAt_sat {P : DMPrefs} (hS : P.Smooth) :
    HasDerivWithinAt (tioliSurplus P) 0 (Set.Iio (P.c P.qstar)) (P.c P.qstar) := by
  have hpos : 0 < P.c P.qstar := P.c_pos P.qstar_pos
  have hd := (hS.hasDerivAt_u_cinv hpos).sub (hasDerivAt_id (P.c P.qstar))
  rw [P.cinv_c P.qstar_pos.le, hS.deriv_u_qstar,
    div_self (hS.deriv_c_pos P.qstar_pos).ne', sub_self] at hd
  refine hd.hasDerivWithinAt.congr (fun y hy => ?_) ?_
  · simp only [tioliSurplus, min_eq_left (le_of_lt (Set.mem_Iio.mp hy)), Pi.sub_apply, id]
  · simp only [tioliSurplus, min_self, Pi.sub_apply, id]

/-- Nosal and Rocheteau (2011), Ch 9 example `u = 2√q`, `c = q` (`q* = 1`): the
take-it-or-leave-it surplus is `2√Ω − Ω` on `[0, 1]`. -/
theorem sqrtSurplus_of_le {Ω : ℝ} (h0 : 0 ≤ Ω) (h1 : Ω ≤ 1) :
    tioliSurplus sqrtLinear Ω = 2 * Real.sqrt Ω - Ω := by
  have hc : sqrtLinear.c sqrtLinear.qstar = 1 := sqrtLinear_qstar
  have hinv : sqrtLinear.cinv Ω = Ω := sqrtLinear.cinv_c h0
  simp only [tioliSurplus, hc, min_eq_left h1, hinv]
  rfl

/-- Nosal and Rocheteau (2011), Ch 9 example: the take-it-or-leave-it surplus with `u = 2√q`,
`c = q` is `1` (`= u(q*) − c(q*)`) from `Ω = 1` on. -/
theorem sqrtSurplus_of_ge {Ω : ℝ} (h1 : 1 ≤ Ω) : tioliSurplus sqrtLinear Ω = 1 := by
  have hc : sqrtLinear.c sqrtLinear.qstar = 1 := sqrtLinear_qstar
  have hinv : sqrtLinear.cinv 1 = 1 := sqrtLinear.cinv_c zero_le_one
  simp only [tioliSurplus, hc, min_eq_right h1, hinv]
  change 2 * Real.sqrt 1 - 1 = 1
  rw [Real.sqrt_one]; norm_num

/-- Nosal and Rocheteau (2011), (4.14) p. 69 with `u = 2√q`, `c = q`: for `σ > 0`, `ρ ≥ 0` the
optimal aggregate liquidity is `Ω = (σ/(σ + ρ))²` (`σ(1/√Ω − 1) = ρ`). -/
theorem sqrt_isMaxOn {ρ σ : ℝ} (hσ : 0 < σ) (hρ : 0 ≤ ρ) :
    IsMaxOn (reduced ρ σ (tioliSurplus sqrtLinear)) (Set.Ici 0) ((σ / (σ + ρ)) ^ 2) := by
  set a := σ / (σ + ρ) with ha
  have hsr : 0 < σ + ρ := by linarith
  have ha0 : 0 < a := div_pos hσ hsr
  have ha1 : a ≤ 1 := (div_le_one hsr).mpr (by linarith)
  have hae : a * (σ + ρ) = σ := by rw [ha]; field_simp
  have hSa : tioliSurplus sqrtLinear (a ^ 2) = 2 * a - a ^ 2 := by
    rw [sqrtSurplus_of_le (by positivity) (by nlinarith), Real.sqrt_sq ha0.le]
  rw [isMaxOn_reduced_iff_supergradient]
  intro y hy
  rw [hSa]
  rcases le_total y 1 with hy1 | hy1
  · rw [sqrtSurplus_of_le hy hy1]
    set s := Real.sqrt y with hs
    have hss : s ^ 2 = y := Real.sq_sqrt hy
    rw [← hss]
    have e1 : a * a * (σ + ρ) = σ * a := by rw [mul_assoc, hae]; ring
    have e2 : a * s * (σ + ρ) = σ * s := by
      rw [mul_comm a s, mul_assoc, hae, mul_comm]
    nlinarith [mul_nonneg hsr.le (sq_nonneg (s - a))]
  · rw [sqrtSurplus_of_ge hy1]
    have e1 : a * a * (σ + ρ) = σ * a := by rw [mul_assoc, hae]; ring
    nlinarith [mul_nonneg hρ (mul_nonneg (sub_nonneg.mpr ha1) ha0.le),
      mul_nonneg hρ (sub_nonneg.mpr hy1)]

/-- Nosal and Rocheteau (2011), (4.14) with `u = 2√q`, `c = q`, `σ = ρ = 1`: the optimal aggregate
is `1/4`. -/
theorem sqrt_isMaxOn_quarter :
    IsMaxOn (reduced 1 1 (tioliSurplus sqrtLinear)) (Set.Ici 0) (1 / 4) := by
  have := sqrt_isMaxOn (ρ := 1) (σ := 1) one_pos zero_le_one
  norm_num at this ⊢
  exact this

/-- Nosal and Rocheteau (2011), p. 255 (ii) with two assets of costs `(1, 2)`, liquidity `(1, 1)`,
`σ = 1` and `u = 2√q`, `c = q`: the unique optimum holds `1/4` of the cheaper asset and none of
the other. -/
theorem twoAsset_isOptimal_iff {x : Fin 2 → ℝ} :
    IsOptimal ![1, 2] ![1, 1] 1 (tioliSurplus sqrtLinear) x ↔ x = ![1 / 4, 0] := by
  have hρ : IsBestRatio ![(1 : ℝ), 2] ![1, 1] 1 := by
    refine ⟨fun k => ?_, ⟨0, by simp, by simp⟩⟩
    fin_cases k <;> norm_num
  have hg : ∀ k, 0 ≤ (![1, 1] : Fin 2 → ℝ) k := fun k => by fin_cases k <;> simp
  have hopt : IsOptimal ![1, 2] ![1, 1] 1 (tioliSurplus sqrtLinear) ![1 / 4, 0] := by
    refine (isOptimal_iff hρ hg).mpr ⟨fun k => ?_, fun k hk => ?_, ?_⟩
    · fin_cases k <;> norm_num
    · fin_cases k
      · simp
      · simp at hk
    · have : aggregate ![(1 : ℝ), 1] ![1 / 4, 0] = 1 / 4 := by
        simp [aggregate, Fin.sum_univ_two]
      rw [this]; exact sqrt_isMaxOn_quarter
  constructor
  · intro hx
    have h1 : x 1 = 0 := by
      rcases (hx.1 1).lt_or_eq with h | h
      · have := hx.holdsOnlyBest hρ hg 1 h
        norm_num at this
      · exact h.symm
    have he := hx.aggregate_eq (tioliSurplus_shape sqrtLinear) one_pos hρ one_pos hg hopt
    simp [aggregate, Fin.sum_univ_two, h1] at he
    ext k; fin_cases k
    · simpa using he
    · simpa using h1
  · rintro rfl; exact hopt

/-- Nosal and Rocheteau (2011), p. 264 (iii) with three assets of costs `(1, 2, 3)`, liquidity
`(1, 2, 1)`, `σ = 1`, `u = 2√q`, `c = q`: the first two tie (`c/g = 1`), the third is dominated;
a portfolio is optimal iff it splits `Ω = 1/4` between the first two and holds none of the
third. -/
theorem threeAsset_isOptimal_iff {x : Fin 3 → ℝ} :
    IsOptimal ![1, 2, 3] ![1, 2, 1] 1 (tioliSurplus sqrtLinear) x ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 2 = 0 ∧ x 0 + 2 * x 1 = 1 / 4 := by
  have hρ : IsBestRatio ![(1 : ℝ), 2, 3] ![1, 2, 1] 1 := by
    refine ⟨fun k => ?_, ⟨0, by simp, by simp⟩⟩
    fin_cases k <;> norm_num
  have hg : ∀ k, 0 ≤ (![1, 2, 1] : Fin 3 → ℝ) k := fun k => by fin_cases k <;> norm_num
  have hagg : ∀ y : Fin 3 → ℝ, aggregate ![1, 2, 1] y = y 0 + 2 * y 1 + y 2 := fun y => by
    simp [aggregate, Fin.sum_univ_three]
  rw [isOptimal_iff hρ hg, hagg]
  constructor
  · rintro ⟨hx, hb, hmax⟩
    have h2 : x 2 = 0 := by
      rcases (hx 2).lt_or_eq with h | h
      · have := hb 2 h
        norm_num at this
      · exact h.symm
    have hu := isMaxOn_reduced_unique (tioliSurplus_shape sqrtLinear) one_pos one_pos
      (by linarith [hx 0, hx 1, hx 2]) (by norm_num) hmax sqrt_isMaxOn_quarter
    exact ⟨hx 0, hx 1, h2, by linarith⟩
  · rintro ⟨h0, h1, h2, hs⟩
    refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
    · fin_cases k
      · exact h0
      · exact h1
      · simp [h2]
    · fin_cases k
      · simp
      · simp
      · simp [h2] at hk
    · rw [h2, add_zero, hs]; exact sqrt_isMaxOn_quarter

/-- Nosal and Rocheteau (2011), p. 264 ("does not pin down a unique composition"): in the
three-asset instance there are two distinct optimal portfolios. -/
theorem threeAsset_indeterminate :
    IsOptimal ![1, 2, 3] ![1, 2, 1] 1 (tioliSurplus sqrtLinear) ![1 / 4, 0, 0] ∧
      IsOptimal ![1, 2, 3] ![1, 2, 1] 1 (tioliSurplus sqrtLinear) ![0, 1 / 8, 0] ∧
      (![1 / 4, 0, 0] : Fin 3 → ℝ) ≠ ![0, 1 / 8, 0] := by
  refine ⟨threeAsset_isOptimal_iff.mpr (by norm_num), threeAsset_isOptimal_iff.mpr (by norm_num),
    fun h => ?_⟩
  have := congrFun h 0
  norm_num at this

/-- Nosal and Rocheteau (2011), §10.1.1, p. 256, non-vacuity of `moneyCapital_coexist`: with
`β = 1/2`, `R = 1`, `σ = 1` and `u = 2√q`, `c = q`, holding `1/8` of money and `1/8` of capital
is optimal (both assets held). -/
theorem moneyCapital_coexist_instance :
    IsOptimal (fun k => returnCost (1 / 2) (![1, 1] k)) (fun _ => 1) 1
      (tioliSurplus sqrtLinear) ![1 / 8, 1 / 8] := by
  have hc : (fun k : Fin 2 => returnCost (1 / 2) (![1, 1] k)) = fun _ => 1 := by
    funext k; fin_cases k <;> norm_num [returnCost]
  rw [hc]
  have hρ : IsBestRatio (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) 1 :=
    ⟨fun _ => by simp, ⟨0, one_pos, by simp⟩⟩
  refine (isOptimal_iff hρ fun _ => zero_le_one).mpr ⟨fun k => ?_, fun _ _ => by simp, ?_⟩
  · fin_cases k <;> norm_num
  · have : aggregate (fun _ : Fin 2 => (1 : ℝ)) ![1 / 8, 1 / 8] = 1 / 4 := by
      simp [aggregate, Fin.sum_univ_two]; norm_num
    rw [this]; exact sqrt_isMaxOn_quarter

/-- Nosal and Rocheteau (2011), §10.1.1, p. 256, non-vacuity of `moneyCapital_money_zero`: with
`β = 1/2`, `R = 3/2` (`βR = 3/4 ≤ 1`), `σ = 1` and `u = 2√q`, `c = q`, holding only capital,
`9/16` units of DM liquidity, is optimal (capital costs `1/3`, money `1`). -/
theorem moneyCapital_capital_instance :
    IsOptimal (fun k => returnCost (1 / 2) (![1, 3 / 2] k)) (fun _ => 1) 1
      (tioliSurplus sqrtLinear) ![0, 9 / 16] := by
  have hc : (fun k : Fin 2 => returnCost (1 / 2) (![1, 3 / 2] k)) = ![1, 1 / 3] := by
    funext k; fin_cases k <;> norm_num [returnCost]
  rw [hc]
  have hρ : IsBestRatio ![(1 : ℝ), 1 / 3] (fun _ => 1) (1 / 3) := by
    refine ⟨fun k => ?_, ⟨1, one_pos, by simp⟩⟩
    fin_cases k <;> norm_num
  have hmax := sqrt_isMaxOn (ρ := 1 / 3) (σ := 1) one_pos (by norm_num)
  refine (isOptimal_iff hρ fun _ => zero_le_one).mpr ⟨fun k => ?_, fun k hk => ?_, ?_⟩
  · fin_cases k <;> norm_num
  · fin_cases k
    · simp at hk
    · simp
  · have : aggregate (fun _ : Fin 2 => (1 : ℝ)) ![0, 9 / 16] = (1 / (1 + 1 / 3)) ^ 2 := by
      simp [aggregate, Fin.sum_univ_two]; norm_num
    rw [this]; exact hmax

/-- Nosal and Rocheteau (2011), §10.2.1, p. 264, non-vacuity of `exchangeRate_indeterminate`:
with `r = 1`, `σ = 1`, `M₁ = M₂ = 1` and `u = 2√q`, `c = q`, every exchange rate `ε ≥ 0` gives an
optimal portfolio `(εφ₂, φ₂)` with `φ₂ = (1/4)/(ε + 1)`. -/
theorem exchangeRate_instance {ε : ℝ} (hε : 0 ≤ ε) :
    IsOptimal (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) 1 (tioliSurplus sqrtLinear)
      ![ε * (1 / 4 / (ε * 1 + 1)) * 1, 1 / 4 / (ε * 1 + 1) * 1] :=
  exchangeRate_indeterminate (by norm_num) sqrt_isMaxOn_quarter hε zero_le_one one_pos

/-- Nosal and Rocheteau (2011), (10.41) p. 273, non-vacuity of `illiquidBond_rate`: with `r = 1`,
`g = 1/2`, `r_b = 1/3 = r(1 − g)/(1 + gr)`, `σ = 1`, `M = 1`, `B = 2` and `u = 2√q`, `c = q`,
money and bonds are both held at `φ = 1/8`. -/
theorem illiquidBond_instance :
    IsOptimal ![1, (1 - 1 / 3) / (1 + 1 / 3)] ![1, 1 / 2] 1 (tioliSurplus sqrtLinear)
      ![1 / 4 / (1 + 1 / 2 * 2) * 1, 1 / 4 / (1 + 1 / 2 * 2) * 2] :=
  bonds_isOptimal (by norm_num) (by norm_num) (by norm_num) sqrt_isMaxOn_quarter zero_le_one
    (by norm_num) (by norm_num)

/-- Nosal and Rocheteau (2011), p. 272, non-vacuity of `bond_rate_nonpos`: with fully liquid
bonds at `r_b = 0`, money is held in an optimum (`r = 1`, `σ = 1`, `M = B = 1`). -/
theorem liquidBond_instance :
    IsOptimal ![1, (1 - 0) / (1 + 0)] ![1, 1] 1 (tioliSurplus sqrtLinear)
      ![1 / 4 / (1 + 1 * 1) * 1, 1 / 4 / (1 + 1 * 1) * 1] :=
  bonds_isOptimal (by norm_num) (by norm_num) (by norm_num) sqrt_isMaxOn_quarter zero_le_one
    zero_le_one (by norm_num)

/-- Nosal and Rocheteau (2011), (11.33) p. 302, non-vacuity of `assetPricing_tie`: money (cost
`i = 1`) and a Lucas tree with `r = 2`, `κ = 1`, `ν = 1/2` priced at
`p = (1 + iν)κ/(r − iν) = 1` are both held in an optimum (`σ = 1`, `u = 2√q`, `c = q`). -/
theorem lucasTree_instance :
    IsOptimal ![1, 2 * 1 - 1] ![1, 1 / 2 * (1 + 1)] 1 (tioliSurplus sqrtLinear)
      ![1 / 8, 1 / 8] := by
  have hc : (![1, 2 * 1 - 1] : Fin 2 → ℝ) = fun _ => 1 := by
    funext k; fin_cases k <;> norm_num
  have hg : (![1, 1 / 2 * (1 + 1)] : Fin 2 → ℝ) = fun _ => 1 := by
    funext k; fin_cases k <;> norm_num
  rw [hc, hg]
  have hρ : IsBestRatio (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) 1 :=
    ⟨fun _ => by simp, ⟨0, one_pos, by simp⟩⟩
  refine (isOptimal_iff hρ fun _ => zero_le_one).mpr ⟨fun k => ?_, fun _ _ => by simp, ?_⟩
  · fin_cases k <;> norm_num
  · have : aggregate (fun _ : Fin 2 => (1 : ℝ)) ![1 / 8, 1 / 8] = 1 / 4 := by
      simp [aggregate, Fin.sum_univ_two]; norm_num
    rw [this]; exact sqrt_isMaxOn_quarter

/-- Nosal and Rocheteau (2011), (11.33) p. 302: the instance price `p = 1` solves (11.33) with
`i = 1`, `r = 2`, `κ = 1`, `ν = 1/2`. -/
theorem lucasTree_price : (1 : ℝ) = (1 + 1 * (1 / 2)) * 1 / (2 - 1 * (1 / 2)) := by norm_num

/-- Nosal and Rocheteau (2011), (6.18) p. 135, non-vacuity of `interestOnCurrency_sat_iff`: with
`u = 2√q`, `c = q` the left-derivative hypothesis holds, and at `β = 1/2`, `i_m = 0`, `γ = 1/2`
satiation real balances `Ω* = c(q*)` are optimal. -/
theorem interestOnCurrency_instance :
    IsOptimal (fun _ : Fin 1 => currencyCost (1 / 2) (1 / 2) 0) (fun _ => 1) 1
      (tioliSurplus sqrtLinear) (fun _ => sqrtLinear.c sqrtLinear.qstar) :=
  (interestOnCurrency_sat_iff (tioliSurplus_shape sqrtLinear)
    (tioliSurplus_hasDerivWithinAt_sat sqrtLinear_smooth) one_pos (by norm_num) (by norm_num)
    (by norm_num)).mpr (by norm_num)

end NosalRocheteau.MoneyInEquilibrium.PortfolioExamples
