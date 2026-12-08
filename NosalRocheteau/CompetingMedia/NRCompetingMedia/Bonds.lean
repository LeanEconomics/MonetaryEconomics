/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.PortfolioLink
import NREnvironment.Env

/-!
# Money and nominal bonds: the rate-of-return dominance puzzle and illiquid bonds

Nosal and Rocheteau (2011), Chapter 10, Section 10.3 "Money and Nominal Bonds", pp. 270–274,
eqs. (10.31)–(10.41).

Buyers carry money (price `φ`) and one-period nominal bonds (issue price `ω`, real rate
`r_b = φ/ω − 1`, supply `B`) from the CM into the DM, where they make take-it-or-leave-it offers
and can spend all their money and a fraction `g ∈ [0, 1]` of their bonds; money is constant
(`γ = 1`) and `r = (1 − β)/β` (`NosalRocheteau.Environment.Env.rate`).

* **The portfolio problem.** With `W` linear, the buyer's CM problem (10.32) is `β` times the
  core portfolio objective with costs `(r, (r − r_b)/(1 + r_b))` and liquidity `(1, g)`
  (`cmObj_eq`), and the cost of bonds `(ω − βφ)/(βφ)` equals `(r − r_b)/(1 + r_b)`
  (`bondCost_rate`), (10.33) and (10.38). An equilibrium (`IsBondEq`) is exactly a core optimum
  at the market-clearing real portfolio `(φM, φB)` (`isBondEq_iff_isOptimal`).
* **First-order conditions.** (10.34)–(10.35) and (10.39)–(10.40) in Kuhn–Tucker form under the
  `Smooth` mixin (`kkt_tioli`, `IsBondEq.foc`): `u'(q)/c'(q) = 1 + r/σ`, (10.36).
* **The puzzle (§10.3.1).** If bonds are as liquid as money, `r_b > 0` means money is not held
  (`money_zero_of_discount`), so in every equilibrium `r_b = 0` and `ω = φ`
  (`IsBondEq.bondRate_eq_zero`); `φ = c(q)/(M + B)` (10.37) (`isBondEq_liquid_iff`), the
  economy is the pure monetary economy with money stock `M + B` (`isBondEq_liquid_iff_pureMoney`)
  and open-market operations are irrelevant (`omo_irrelevant`).
* **Illiquid bonds (§10.3.2).** Every equilibrium has `r_b = r(1 − g)/(1 + gr)` (10.41) and
  `φ = c(q)/(M + gB)`, and conversely; the equilibrium exists and is unique
  (`isBondEq_iff`, `existsUnique_isBondEq`). The rate is `0` at `g = 1`, `r` at `g = 0`, positive
  iff `g < 1` and strictly decreasing in `g` (`illiquidRate_one`, `illiquidRate_zero`,
  `illiquidRate_pos_iff`, `illiquidRate_strictAntiOn`); the composition `B/M` does not affect
  `r_b` or `q` but does affect `φ` when `g < 1` (`phi_strictMonoOn_bonds`).
* **Instances** with `u = 2√q`, `c = q`, `β = 1/2`, `σ = 1`: `liquid_instance`,
  `illiquid_instance`.
-/

namespace NosalRocheteau.CompetingMedia.Bonds

open Filter Topology
open NosalRocheteau.Environment.Prefs NosalRocheteau.Environment.Examples
open NosalRocheteau.Environment.Env
open NosalRocheteau.MoneyInEquilibrium.PortfolioSurplus
open NosalRocheteau.MoneyInEquilibrium.PortfolioLemma
open NosalRocheteau.MoneyInEquilibrium.PortfolioCorollaries
open NosalRocheteau.MoneyInEquilibrium.PortfolioExamples
open NosalRocheteau.MoneyInEquilibrium.PortfolioLink
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt

/-- Nosal and Rocheteau (2011), p. 271: the one-period real rate of return on newly issued bonds,
`r_b = φ/ω − 1`. -/
noncomputable def bondRate (φ ω : ℝ) : ℝ := φ / ω - 1

/-- Nosal and Rocheteau (2011), (10.33) p. 271: the cost of holding nominal bonds,
`(r − r_b)/(1 + r_b)`. -/
noncomputable def bondCost (r rb : ℝ) : ℝ := (r - rb) / (1 + rb)

/-- Nosal and Rocheteau (2011), (10.41) p. 273: the real rate on partially liquid bonds,
`r(1 − g)/(1 + gr)`. -/
noncomputable def illiquidRate (r g : ℝ) : ℝ := r * (1 - g) / (1 + g * r)

/-- Nosal and Rocheteau (2011), (10.32) p. 271 (with (10.31) and `W` linear): the buyer's CM
objective when choosing `(m, b)`, `−φm − ωb + β[σ S(φ(m + gb)) + φ(m + b)]`, where `S` is the DM
surplus of liquid wealth (`g = 1` in §10.3.1, `g ∈ [0, 1]` in §10.3.2). -/
def cmObj (β σ g φ ω : ℝ) (S : ℝ → ℝ) (m b : ℝ) : ℝ :=
  -(φ * m) - ω * b + β * (σ * S (φ * (m + g * b)) + φ * (m + b))

/-- Nosal and Rocheteau (2011), (10.32), (10.52)–(10.53) and pp. 271–273: a steady-state
equilibrium with money and bonds: positive prices `φ`, `ω`, and the market-clearing portfolio
`(M, B)` solves the buyer's CM problem over `m, b ≥ 0`. -/
def IsBondEq (β σ g : ℝ) (S : ℝ → ℝ) (M B φ ω : ℝ) : Prop :=
  0 < φ ∧ 0 < ω ∧ ∀ m b : ℝ, 0 ≤ m → 0 ≤ b → cmObj β σ g φ ω S m b ≤ cmObj β σ g φ ω S M B

/-- Nosal and Rocheteau (2011), p. 271: bonds are sold at a discount, `r_b > 0`, iff `ω < φ`. -/
theorem bondRate_pos_iff {φ ω : ℝ} (hω : 0 < ω) : 0 < bondRate φ ω ↔ ω < φ := by
  rw [bondRate, sub_pos, one_lt_div hω]

/-- Nosal and Rocheteau (2011), p. 271: `r_b = 0` iff `ω = φ`. -/
theorem bondRate_eq_zero_iff {φ ω : ℝ} (hω : 0 < ω) : bondRate φ ω = 0 ↔ ω = φ := by
  rw [bondRate, sub_eq_zero, div_eq_one_iff_eq hω.ne']
  exact eq_comm

/-- Nosal and Rocheteau (2011), p. 271: `r_b > −1` at positive prices. -/
theorem bondRate_gt {φ ω : ℝ} (hφ : 0 < φ) (hω : 0 < ω) : -1 < bondRate φ ω := by
  rw [bondRate]; have := div_pos hφ hω; linarith

/-- Nosal and Rocheteau (2011), p. 271: the lump-sum tax that finances interest payments,
`(φ − ω)B = r_b ωB`. -/
theorem tax_eq {φ ω B : ℝ} (hω : 0 < ω) : (φ - ω) * B = bondRate φ ω * ω * B := by
  rw [bondRate]; field_simp

/-- Nosal and Rocheteau (2011), p. 272: the cost of holding bonds, `(ω − βφ)/(βφ)`, equals
`(r − r_b)/(1 + r_b)` with `r = (1 − β)/β` and `r_b = φ/ω − 1`. -/
theorem bondCost_rate {β φ ω : ℝ} (hβ : 0 < β) (hφ : 0 < φ) (hω : 0 < ω) :
    bondCost (rate β) (bondRate φ ω) = (ω - β * φ) / (β * φ) := by
  unfold bondCost bondRate rate
  rw [show 1 + (φ / ω - 1) = φ / ω by ring, show β⁻¹ - 1 - (φ / ω - 1) = β⁻¹ - φ / ω by ring]
  field_simp

/-- Nosal and Rocheteau (2011), p. 272: with `r > −1`, bonds are cheaper to hold than money,
`(r − r_b)/(1 + r_b) < r`, iff `r_b > 0`. -/
theorem bondCost_lt_iff {r rb : ℝ} (hr : -1 < r) (hrb : -1 < rb) :
    bondCost r rb < r ↔ 0 < rb := by
  have h1 : 0 < 1 + rb := by linarith
  rw [bondCost, div_lt_iff₀ h1]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Nosal and Rocheteau (2011), p. 272: with `r > −1`, bonds cost at most as much as money,
`(r − r_b)/(1 + r_b) ≤ r`, iff `r_b ≥ 0`. -/
theorem bondCost_le_iff {r rb : ℝ} (hr : -1 < r) (hrb : -1 < rb) :
    bondCost r rb ≤ r ↔ 0 ≤ rb := by
  have h1 : 0 < 1 + rb := by linarith
  rw [bondCost, div_le_iff₀ h1]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Nosal and Rocheteau (2011), (10.31) p. 271: the DM surplus of a buyer with liquid wealth
`Ω = φ(m + b) ≥ 0`, `u(q) − c(q)` at `q = min(q*, c⁻¹(Ω))`, is the take-it-or-leave-it surplus
`tioliSurplus`. -/
theorem dmSurplus_eq (P : DMPrefs) {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    P.u (tq P Ω) - P.c (tq P Ω) = tioliSurplus P Ω := by
  rw [← tS_eq_tioliSurplus hΩ, tS_eq_surplus]
  rfl

/-- Nosal and Rocheteau (2011), (10.32)–(10.33) p. 271 and (10.38) p. 273: the CM objective is `β`
times the core portfolio objective with costs `(r, (r − r_b)/(1 + r_b))` and liquidity `(1, g)`
at the real portfolio `(φm, φb)`. -/
theorem cmObj_eq {β σ g φ ω : ℝ} {S : ℝ → ℝ} (hβ : 0 < β) (hφ : 0 < φ) (hω : 0 < ω)
    (m b : ℝ) : cmObj β σ g φ ω S m b =
      β * objective ![rate β, bondCost (rate β) (bondRate φ ω)] ![1, g] σ S ![φ * m, φ * b] := by
  have hagg : aggregate ![1, g] ![φ * m, φ * b] = φ * (m + g * b) := by
    simp only [aggregate, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  rw [objective, hagg, bondCost_rate hβ hφ hω]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold cmObj rate
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (10.32)–(10.33) and (10.52)–(10.53): an equilibrium is exactly a
pair of positive prices at which the market-clearing real portfolio `(φM, φB)` solves the core
portfolio problem (10.33)/(10.38). -/
theorem isBondEq_iff_isOptimal {β σ g M B φ ω : ℝ} {S : ℝ → ℝ} (hβ : 0 < β) (hM : 0 ≤ M)
    (hB : 0 ≤ B) : IsBondEq β σ g S M B φ ω ↔ 0 < φ ∧ 0 < ω ∧
      IsOptimal ![rate β, bondCost (rate β) (bondRate φ ω)] ![1, g] σ S ![φ * M, φ * B] := by
  constructor
  · rintro ⟨hφ, hω, h⟩
    refine ⟨hφ, hω, ⟨fun k => ?_, fun y hy => ?_⟩⟩
    · fin_cases k
      · simpa using mul_nonneg hφ.le hM
      · simpa using mul_nonneg hφ.le hB
    · have hyv : (![φ * (y 0 / φ), φ * (y 1 / φ)] : Fin 2 → ℝ) = y := by
        ext k; fin_cases k <;> simp <;> field_simp
      have := h (y 0 / φ) (y 1 / φ) (div_nonneg (hy 0) hφ.le) (div_nonneg (hy 1) hφ.le)
      rw [cmObj_eq hβ hφ hω, cmObj_eq hβ hφ hω, hyv] at this
      exact le_of_mul_le_mul_left this hβ
  · rintro ⟨hφ, hω, hx⟩
    refine ⟨hφ, hω, fun m b hm hb => ?_⟩
    rw [cmObj_eq hβ hφ hω, cmObj_eq hβ hφ hω]
    refine mul_le_mul_of_nonneg_left (hx.2 _ fun k => ?_) hβ.le
    fin_cases k
    · simpa using mul_nonneg hφ.le hm
    · simpa using mul_nonneg hφ.le hb

/-- Nosal and Rocheteau (2011), (10.36) p. 272 (derivative of the take-it-or-leave-it surplus):
under `DMPrefs.Smooth`, for `0 < Ω < c(q*)` the surplus has derivative `u'(q)/c'(q) − 1` at
`Ω`, with `q = c⁻¹(Ω)`. -/
theorem hasDerivAt_tioliSurplus {P : DMPrefs} (hS : P.Smooth) {Ω : ℝ} (hΩ : 0 < Ω)
    (hlt : Ω < P.c P.qstar) :
    HasDerivAt (tioliSurplus P) (ratio P (P.cinv Ω) - 1) Ω := by
  have hd := HasDerivAt.sub (hS.hasDerivAt_u_cinv hΩ) (hasDerivAt_id Ω)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hlt] with z (hz : z < P.c P.qstar)
  simp only [tioliSurplus, min_eq_left hz.le, Pi.sub_apply, id]

/-- Nosal and Rocheteau (2011), (10.34)–(10.35) p. 272 and (10.39)–(10.40) p. 273, the
Kuhn–Tucker conditions: under `DMPrefs.Smooth`, if `x` is optimal with take-it-or-leave-it
offers, best ratio `ρ > 0`, `σ > 0` and positive liquid wealth `Ω`, then `σ(u'/c' − 1) = ρ` at
`q = c⁻¹(Ω)`, every asset satisfies `−c_k + σ g_k (u'/c' − 1) ≤ 0`, with equality if held. -/
theorem kkt_tioli {ι : Type*} [Fintype ι] {P : DMPrefs} (hS : P.Smooth) {c g x : ι → ℝ}
    {ρ σ : ℝ} (hx : IsOptimal c g σ (tioliSurplus P) x) (hρ : IsBestRatio c g ρ)
    (hρ0 : 0 < ρ) (hσ : 0 < σ) (hg : ∀ k, 0 ≤ g k) (hΩ : 0 < aggregate g x) :
    σ * (ratio P (P.cinv (aggregate g x)) - 1) = ρ ∧
      (∀ k, -c k + σ * (g k * (ratio P (P.cinv (aggregate g x)) - 1)) ≤ 0) ∧
      ∀ k, 0 < x k → -c k + σ * (g k * (ratio P (P.cinv (aggregate g x)) - 1)) = 0 := by
  have hmax := hx.isMaxOn_aggregate hρ hg
  have hlt := lt_sat_of_isMaxOn (tioliSurplus_shape P) (tioliSurplus_hasDerivWithinAt_sat hS)
    hρ0 hmax
  have hD := hasDerivAt_tioliSurplus hS hΩ hlt
  have hfoc := (isMaxOn_reduced_iff_deriv (tioliSurplus_shape P).concaveOn_Ici hσ.le hΩ hD).mp
    hmax
  refine ⟨hfoc, fun k => ?_, fun k hk => ?_⟩
  · have h1 := hρ.1 k
    have h2 : σ * (g k * (ratio P (P.cinv (aggregate g x)) - 1)) = ρ * g k := by
      rw [← hfoc]; ring
    linarith
  · have h1 := hx.holdsOnlyBest hρ hg k hk
    have h2 : σ * (g k * (ratio P (P.cinv (aggregate g x)) - 1)) = ρ * g k := by
      rw [← hfoc]; ring
    linarith

/-- Nosal and Rocheteau (2011), p. 272 ("buyers would only hold bonds, and fiat money would not
be valued"): with fully liquid bonds sold at a discount (`ω < φ`), no solution of the CM problem
(10.32) holds money. -/
theorem money_zero_of_discount {β σ φ ω m b : ℝ} {S : ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hφ : 0 < φ) (hω : 0 < ω) (hdisc : ω < φ) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hopt : ∀ m' b' : ℝ, 0 ≤ m' → 0 ≤ b' → cmObj β σ 1 φ ω S m' b' ≤ cmObj β σ 1 φ ω S m b) :
    m = 0 := by
  have hx : IsBondEq β σ 1 S m b φ ω := ⟨hφ, hω, hopt⟩
  obtain ⟨-, -, hx⟩ := (isBondEq_iff_isOptimal hβ0 hm hb).mp hx
  have h0 := money_zero_of_bond_rate_pos (rate_pos hβ0 hβ1).le ((bondRate_pos_iff hω).mpr hdisc)
    hx
  simp only [Fin.isValue, Matrix.cons_val_zero] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h hφ.ne'
  · exact h

/-- Nosal and Rocheteau (2011), p. 272 (the rate-of-return dominance puzzle): with fully liquid
bonds and money and bonds in positive supply, every equilibrium has `r_b = 0`, i.e. `ω = φ`. No
assumption on the surplus `S`. -/
theorem IsBondEq.bondRate_eq_zero {β σ M B φ ω : ℝ} {S : ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hM : 0 < M) (hB : 0 < B) (he : IsBondEq β σ 1 S M B φ ω) :
    bondRate φ ω = 0 ∧ ω = φ := by
  obtain ⟨hφ, hω, hx⟩ := (isBondEq_iff_isOptimal hβ0 hM.le hB.le).mp he
  have hr := rate_pos hβ0 hβ1
  have hrb := bondRate_gt hφ hω
  have h0 : 0 < (![φ * M, φ * B] : Fin 2 → ℝ) 0 := by simpa using mul_pos hφ hM
  have h1 : 0 < (![φ * M, φ * B] : Fin 2 → ℝ) 1 := by simpa using mul_pos hφ hB
  have hle := bond_rate_nonpos hr.le hrb hx h0
  have hge := hx.cost_mul_le (j := 1) (k := 0) h1 (by simp) (by simp)
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hge
  have hz : bondRate φ ω = 0 := le_antisymm hle ((bondCost_le_iff (by linarith) hrb).mp hge)
  exact ⟨hz, (bondRate_eq_zero_iff hω).mp hz⟩

/-- Nosal and Rocheteau (2011), (10.41) p. 273: at the rate `r(1 − g)/(1 + gr)` the relative
price of bonds is `ω/φ = 1/(1 + r_b) = (1 + gr)/(1 + r)`. -/
theorem one_add_illiquidRate {r g : ℝ} (hr : 0 ≤ r) (hg : 0 ≤ g) :
    1 + illiquidRate r g = (1 + r) / (1 + g * r) := by
  have h1 : 0 < 1 + g * r := by positivity
  unfold illiquidRate
  field_simp
  ring

/-- Nosal and Rocheteau (2011), (10.41) p. 273: at the rate `r(1 − g)/(1 + gr)` money and bonds
tie, `(r − r_b)/(1 + r_b) = rg`. -/
theorem bondCost_illiquidRate {r g : ℝ} (hr : 0 ≤ r) (hg : 0 ≤ g) :
    bondCost r (illiquidRate r g) = r * g := by
  have h1 : 0 < 1 + g * r := by positivity
  have h2 : 0 < 1 + r := by linarith
  have e2 : r - illiquidRate r g = r * g * (1 + r) / (1 + g * r) := by
    unfold illiquidRate; field_simp; ring
  rw [bondCost, one_add_illiquidRate hr hg, e2]
  field_simp


/-- Nosal and Rocheteau (2011), (10.38)–(10.41) p. 273 and (10.37) p. 272, the equilibrium with
partially liquid bonds: for a `SurplusShape`, `β ∈ (0, 1)`, `σ > 0`, `g ≥ 0`, `M, B > 0` and the
optimal liquid wealth `Ω > 0` of the reduced problem at cost `r`, `(φ, ω)` is an equilibrium iff
`r_b = r(1 − g)/(1 + gr)` and `φ = Ω/(M + gB)`. -/
theorem isBondEq_iff {β σ g Ωs Ω M B φ ω : ℝ} {S : ℝ → ℝ} (hS : SurplusShape S Ωs)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) (hg : 0 ≤ g) (hΩ : 0 < Ω)
    (hmax : IsMaxOn (reduced (rate β) σ S) (Set.Ici 0) Ω) (hM : 0 < M) (hB : 0 < B) :
    IsBondEq β σ g S M B φ ω ↔
      bondRate φ ω = illiquidRate (rate β) g ∧ φ = Ω / (M + g * B) := by
  have hr := rate_pos hβ0 hβ1
  rw [isBondEq_iff_isOptimal hβ0 hM.le hB.le]
  constructor
  · rintro ⟨hφ, hω, hx⟩
    have h0 : 0 < (![φ * M, φ * B] : Fin 2 → ℝ) 0 := by simpa using mul_pos hφ hM
    have h1 : 0 < (![φ * M, φ * B] : Fin 2 → ℝ) 1 := by simpa using mul_pos hφ hB
    have hrb := illiquidBond_rate hr.le (bondRate_gt hφ hω) hg hx h0 h1
    refine ⟨hrb, ?_⟩
    have htie : bondCost (rate β) (bondRate φ ω) = rate β * g := by
      rw [hrb]; exact bondCost_illiquidRate hr.le hg
    exact (bonds_isOptimal_iff hS hσ hr hg htie hΩ.le hmax hM hB.le).mp hx
  · rintro ⟨hrb, hφe⟩
    have hpos : 0 < M + g * B := by positivity
    have hφ : 0 < φ := by rw [hφe]; exact div_pos hΩ hpos
    have hω : 0 < ω := by
      have h1 : 0 < 1 + illiquidRate (rate β) g := by
        rw [one_add_illiquidRate hr.le hg]; positivity
      rw [← hrb, bondRate] at h1
      have h2 : 0 < φ / ω := by linarith
      rcases lt_trichotomy ω 0 with h | h | h
      · exact absurd h2 (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hφ.le h.le))
      · rw [h, div_zero] at h2; exact absurd h2 (lt_irrefl 0)
      · exact h
    have htie : bondCost (rate β) (bondRate φ ω) = rate β * g := by
      rw [hrb]; exact bondCost_illiquidRate hr.le hg
    exact ⟨hφ, hω, (bonds_isOptimal_iff hS hσ hr hg htie hΩ.le hmax hM hB.le).mpr hφe⟩

/-- Nosal and Rocheteau (2011), (10.41) p. 273: in equilibrium the price of bonds is
`ω = φ(1 + gr)/(1 + r)`. -/
theorem omega_eq {r g φ ω : ℝ} (hr : 0 ≤ r) (hg : 0 ≤ g) (hω : 0 < ω)
    (h : bondRate φ ω = illiquidRate r g) : ω = φ * (1 + g * r) / (1 + r) := by
  have h1 : 0 < 1 + g * r := by positivity
  have h2 : 0 < 1 + r := by linarith
  have e := one_add_illiquidRate hr hg
  rw [← h, bondRate] at e
  field_simp at e
  rw [eq_div_iff h2.ne']
  linarith

/-- Nosal and Rocheteau (2011), pp. 273–274: for every take-it-or-leave-it economy
(`DMPrefs`), `β ∈ (0, 1)`, `σ > 0`, `g ≥ 0` and `M, B > 0`, the equilibrium prices `(φ, ω)` exist
and are unique. -/
theorem existsUnique_isBondEq (P : DMPrefs) {β σ g M B : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hσ : 0 < σ) (hg : 0 ≤ g) (hM : 0 < M) (hB : 0 < B) :
    ∃! p : ℝ × ℝ, IsBondEq β σ g (tioliSurplus P) M B p.1 p.2 := by
  have hr := rate_pos hβ0 hβ1
  set Ω := zD (tS P) σ (rate β) with hΩdef
  have hspec := zD_spec (σ := σ) (tS_demandShape (P := P)) hr
  have hΩ : 0 < Ω := pos_of_isMaxOn (tS_demandShape (P := P)) hσ hspec.2 hspec.1
  have hmax : IsMaxOn (reduced (rate β) σ (tioliSurplus P)) (Set.Ici 0) Ω :=
    zD_isMaxOn_reduced hr
  have hiff := fun φ ω => isBondEq_iff (φ := φ) (ω := ω) (tioliSurplus_shape P) hβ0 hβ1 hσ hg
    hΩ hmax hM hB
  have hpos : 0 < M + g * B := by positivity
  set φ₀ := Ω / (M + g * B) with hφ₀
  have hφ₀pos : 0 < φ₀ := div_pos hΩ hpos
  have h1 : 0 < 1 + g * rate β := by positivity
  have h2 : 0 < 1 + rate β := by linarith
  refine ⟨(φ₀, φ₀ * (1 + g * rate β) / (1 + rate β)), (hiff _ _).mpr ⟨?_, rfl⟩, ?_⟩
  · rw [bondRate, illiquidRate]
    field_simp
    ring
  · rintro ⟨φ, ω⟩ hp
    obtain ⟨hrb, hφe⟩ := (hiff φ ω).mp hp
    have hω : 0 < ω := hp.2.1
    have hωe := omega_eq hr.le hg hω hrb
    rw [hωe, hφe]

/-- Nosal and Rocheteau (2011), (10.37) p. 272: with fully liquid bonds (`g = 1`) the
equilibrium is `ω = φ` and `φ = Ω/(M + B)`, where `Ω = c(q)`. -/
theorem isBondEq_liquid_iff {β σ Ωs Ω M B φ ω : ℝ} {S : ℝ → ℝ} (hS : SurplusShape S Ωs)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) (hΩ : 0 < Ω)
    (hmax : IsMaxOn (reduced (rate β) σ S) (Set.Ici 0) Ω) (hM : 0 < M) (hB : 0 < B) :
    IsBondEq β σ 1 S M B φ ω ↔ ω = φ ∧ φ = Ω / (M + B) := by
  rw [isBondEq_iff hS hβ0 hβ1 hσ zero_le_one hΩ hmax hM hB, one_mul]
  have h0 : illiquidRate (rate β) 1 = 0 := by simp [illiquidRate]
  rw [h0]
  constructor
  · rintro ⟨hrb, hφe⟩
    refine ⟨?_, hφe⟩
    have hφ : 0 < φ := by rw [hφe]; positivity
    rw [bondRate, sub_eq_zero] at hrb
    rcases eq_or_ne ω 0 with h | h
    · rw [h, div_zero] at hrb; exact absurd hrb zero_ne_one
    · rw [div_eq_one_iff_eq h] at hrb; exact hrb.symm
  · rintro ⟨hωφ, hφe⟩
    have hφ : 0 < φ := by rw [hφe]; positivity
    refine ⟨?_, hφe⟩
    rw [hωφ, bondRate, div_self hφ.ne', sub_self]

/-- Nosal and Rocheteau (2011), p. 272 ("identical to the ones in a pure monetary economy, where
the stock of money ... is equal to `M + B`"): for a `SurplusShape`, `σ > 0`, cost `r > 0` and
the optimal aggregate `Ω`, money balances `φ(M + B)` are optimal in the one-asset economy iff
`φ = Ω/(M + B)`. -/
theorem pureMoney_isOptimal_iff {r σ Ωs Ω M B φ : ℝ} {S : ℝ → ℝ} (hS : SurplusShape S Ωs)
    (hσ : 0 < σ) (hr : 0 < r) (hΩ : 0 ≤ Ω) (hmax : IsMaxOn (reduced r σ S) (Set.Ici 0) Ω)
    (hMB : 0 < M + B) :
    IsOptimal (fun _ : Fin 1 => r) (fun _ => 1) σ S (fun _ => φ * (M + B)) ↔
      φ = Ω / (M + B) := by
  have hρ : IsBestRatio (fun _ : Fin 1 => r) (fun _ => 1) r :=
    ⟨fun _ => by simp, ⟨0, one_pos, by simp⟩⟩
  have hagg : aggregate (fun _ : Fin 1 => (1 : ℝ)) (fun _ => φ * (M + B)) = φ * (M + B) := by
    simp [aggregate]
  rw [isOptimal_iff hρ fun _ => zero_le_one, hagg, eq_div_iff hMB.ne']
  constructor
  · rintro ⟨hx, -, hm⟩
    exact isMaxOn_reduced_unique hS hr hσ (hx 0) hΩ hm hmax
  · intro h
    refine ⟨fun _ => ?_, fun _ _ => by simp, ?_⟩
    · rw [h]; exact hΩ
    · rw [h]; exact hmax

/-- Nosal and Rocheteau (2011), (10.37) p. 272: with fully liquid bonds, `(φ, ω)` is an
equilibrium iff `ω = φ` and `φ` is an equilibrium value of money in the pure monetary economy
with money stock `M + B`. -/
theorem isBondEq_liquid_iff_pureMoney {β σ Ωs Ω M B φ ω : ℝ} {S : ℝ → ℝ}
    (hS : SurplusShape S Ωs) (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) (hΩ : 0 < Ω)
    (hmax : IsMaxOn (reduced (rate β) σ S) (Set.Ici 0) Ω) (hM : 0 < M) (hB : 0 < B) :
    IsBondEq β σ 1 S M B φ ω ↔ ω = φ ∧
      IsOptimal (fun _ : Fin 1 => rate β) (fun _ => 1) σ S (fun _ => φ * (M + B)) := by
  rw [isBondEq_liquid_iff hS hβ0 hβ1 hσ hΩ hmax hM hB,
    pureMoney_isOptimal_iff hS hσ (rate_pos hβ0 hβ1) hΩ.le hmax (by positivity)]

/-- Nosal and Rocheteau (2011), p. 272 ("open-market operations ... are irrelevant"): with fully
liquid bonds, two economies with the same total `M + B` have the same equilibria. -/
theorem omo_irrelevant {β σ Ωs Ω M B M' B' φ ω : ℝ} {S : ℝ → ℝ} (hS : SurplusShape S Ωs)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) (hΩ : 0 < Ω)
    (hmax : IsMaxOn (reduced (rate β) σ S) (Set.Ici 0) Ω) (hM : 0 < M) (hB : 0 < B)
    (hM' : 0 < M') (hB' : 0 < B') (hsum : M + B = M' + B') :
    IsBondEq β σ 1 S M B φ ω ↔ IsBondEq β σ 1 S M' B' φ ω := by
  rw [isBondEq_liquid_iff hS hβ0 hβ1 hσ hΩ hmax hM hB,
    isBondEq_liquid_iff hS hβ0 hβ1 hσ hΩ hmax hM' hB', hsum]

/-- Nosal and Rocheteau (2011), (10.36)–(10.37) and (10.39)–(10.40), pp. 272–273, the
first-order conditions in equilibrium: under `DMPrefs.Smooth`, with `β ∈ (0, 1)`, `σ > 0`,
`g ≥ 0` and `M, B > 0`, the DM output `q = c⁻¹(φ(M + gB))` satisfies
`u'(q)/c'(q) = 1 + r/σ` (10.40), it is the money-demand quantity `qD P σ r` (so it does not
depend on `g`, `M` or `B`), and for `g > 0` also `u'(q)/c'(q) = 1 + (r − r_b)/(σg(1 + r_b))`
(10.39). -/
theorem IsBondEq.foc {P : DMPrefs} (hS : P.Smooth) {β σ g M B φ ω : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hσ : 0 < σ) (hg : 0 ≤ g) (hM : 0 < M) (hB : 0 < B)
    (he : IsBondEq β σ g (tioliSurplus P) M B φ ω) :
    ratio P (P.cinv (φ * (M + g * B))) = 1 + rate β / σ ∧
      P.cinv (φ * (M + g * B)) = qD P σ (rate β) ∧
      (0 < g → ratio P (P.cinv (φ * (M + g * B))) =
        1 + bondCost (rate β) (bondRate φ ω) / (σ * g)) := by
  have hr := rate_pos hβ0 hβ1
  obtain ⟨hφ, hω, hx⟩ := (isBondEq_iff_isOptimal hβ0 hM.le hB.le).mp he
  have h0 : 0 < (![φ * M, φ * B] : Fin 2 → ℝ) 0 := by simpa using mul_pos hφ hM
  have h1 : 0 < (![φ * M, φ * B] : Fin 2 → ℝ) 1 := by simpa using mul_pos hφ hB
  have hrb := illiquidBond_rate hr.le (bondRate_gt hφ hω) hg hx h0 h1
  have htie : bondCost (rate β) (bondRate φ ω) = rate β * g := by
    rw [hrb]; exact bondCost_illiquidRate hr.le hg
  have hρ : IsBestRatio ![rate β, bondCost (rate β) (bondRate φ ω)] ![1, g] (rate β) := by
    refine ⟨fun k => ?_, ⟨0, by simp, by simp⟩⟩
    fin_cases k
    · simp
    · simp [htie, mul_comm]
  have hgv : ∀ k, 0 ≤ (![1, g] : Fin 2 → ℝ) k := by
    intro k; fin_cases k
    · simp
    · simpa using hg
  have hagg : aggregate ![1, g] ![φ * M, φ * B] = φ * (M + g * B) := by
    simp only [aggregate, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hpos : 0 < φ * (M + g * B) := by positivity
  obtain ⟨-, -, hheld⟩ := kkt_tioli hS hx hρ hr hσ hgv (by rw [hagg]; exact hpos)
  rw [hagg] at hheld
  have e0 := hheld 0 h0
  have e1 := hheld 1 h1
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at e0 e1
  have hrat : ratio P (P.cinv (φ * (M + g * B))) = 1 + rate β / σ := by
    field_simp; linarith
  refine ⟨hrat, (eq_qD_iff hS hσ hr (P.cinv_pos hpos)).mp hrat, fun hg0 => ?_⟩
  field_simp
  linarith

/-- Nosal and Rocheteau (2011), p. 273: `r_b = 0` for perfectly liquid bonds (`g = 1`). -/
theorem illiquidRate_one (r : ℝ) : illiquidRate r 1 = 0 := by simp [illiquidRate]

/-- Nosal and Rocheteau (2011), p. 273: `r_b = r` for illiquid bonds (`g = 0`). -/
theorem illiquidRate_zero (r : ℝ) : illiquidRate r 0 = r := by simp [illiquidRate]

/-- Nosal and Rocheteau (2011), p. 273 ("if `g < 1`, then `r_b > 0`"): for `r > 0` and `g ≥ 0`,
bonds dominate money in rate of return iff they are partially illiquid, `g < 1`. -/
theorem illiquidRate_pos_iff {r g : ℝ} (hr : 0 < r) (hg : 0 ≤ g) :
    0 < illiquidRate r g ↔ g < 1 := by
  have h1 : 0 < 1 + g * r := by positivity
  rw [illiquidRate, div_pos_iff_of_pos_right h1]
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

/-- Nosal and Rocheteau (2011), p. 273: for `r > 0` the rate of return on bonds is strictly
decreasing in their liquidity `g ≥ 0`. -/
theorem illiquidRate_strictAntiOn {r : ℝ} (hr : 0 < r) :
    StrictAntiOn (illiquidRate r) (Set.Ici 0) := by
  intro g₁ (h₁ : 0 ≤ g₁) g₂ (h₂ : 0 ≤ g₂) hlt
  have a1 : 0 < 1 + g₁ * r := by positivity
  have a2 : 0 < 1 + g₂ * r := by positivity
  rw [illiquidRate, illiquidRate, div_lt_div_iff₀ a2 a1]
  nlinarith [mul_pos (mul_pos hr (by linarith : (0 : ℝ) < 1 + r)) (sub_pos.mpr hlt)]

/-- Nosal and Rocheteau (2011), p. 273: for `r ≥ 0` and `g ∈ [0, 1]`, `0 ≤ r_b ≤ r`. -/
theorem illiquidRate_mem {r g : ℝ} (hr : 0 ≤ r) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    illiquidRate r g ∈ Set.Icc 0 r := by
  have h1 : 0 < 1 + g * r := by positivity
  refine ⟨div_nonneg (mul_nonneg hr (by linarith)) h1.le, ?_⟩
  rw [illiquidRate, div_le_iff₀ h1]
  nlinarith [mul_nonneg hr (mul_nonneg hg0 hr)]

/-- Nosal and Rocheteau (2011), p. 274 ("it does affect the value of money, since
`φ = c(q)/(M + gB)`"): for `Ω > 0` and `g ∈ [0, 1)`, holding `M + B = T` fixed, the value of
money `Ω/((T − B) + gB)` is strictly increasing in the bond supply `B ∈ [0, T)`; open-market
operations matter when bonds are partially illiquid. -/
theorem phi_strictMonoOn_bonds {Ω g T : ℝ} (hΩ : 0 < Ω) (hg0 : 0 ≤ g) (hg1 : g < 1) :
    StrictMonoOn (fun B => Ω / ((T - B) + g * B)) (Set.Ico 0 T) := by
  intro B₁ h₁ B₂ h₂ hlt
  have a1 : 0 < (T - B₁) + g * B₁ := by nlinarith [h₁.1, h₁.2]
  have a2 : 0 < (T - B₂) + g * B₂ := by nlinarith [h₂.1, h₂.2]
  simp only
  rw [div_lt_div_iff_of_pos_left hΩ a1 a2]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 274: for `Ω > 0`, `M > 0`, `B > 0`, the value of money
`φ = Ω/(M + gB)` is strictly decreasing in the liquidity `g ≥ 0` of bonds. -/
theorem phi_strictAntiOn_liquidity {Ω M B : ℝ} (hΩ : 0 < Ω) (hM : 0 < M) (hB : 0 < B) :
    StrictAntiOn (fun g => Ω / (M + g * B)) (Set.Ici 0) := by
  intro g₁ (h₁ : 0 ≤ g₁) g₂ (h₂ : 0 ≤ g₂) hlt
  have a1 : 0 < M + g₁ * B := by positivity
  have a2 : 0 < M + g₂ * B := by positivity
  simp only
  rw [div_lt_div_iff_of_pos_left hΩ a2 a1]
  nlinarith

/-- Nosal and Rocheteau (2011), (4.14) with `u = 2√q`, `c = q`, `β = 1/2` (`r = 1`), `σ = 1`:
the optimal liquid wealth is `Ω = 1/4`. -/
theorem sqrt_isMaxOn_rate :
    IsMaxOn (reduced (rate (1 / 2)) 1 (tioliSurplus sqrtLinear)) (Set.Ici 0) (1 / 4) := by
  have h : rate (1 / 2 : ℝ) = 1 := by norm_num [rate]
  rw [h]
  exact sqrt_isMaxOn_quarter

/-- Nosal and Rocheteau (2011), (10.37) p. 272, non-vacuity: with `u = 2√q`, `c = q`, `β = 1/2`,
`σ = 1`, fully liquid bonds, `M = 1`, `B = 2`, the prices `φ = ω = 1/12` are an equilibrium. -/
theorem liquid_instance :
    IsBondEq (1 / 2) 1 1 (tioliSurplus sqrtLinear) 1 2 (1 / 12) (1 / 12) :=
  (isBondEq_liquid_iff (tioliSurplus_shape sqrtLinear) (by norm_num) (by norm_num) one_pos
    (by norm_num) sqrt_isMaxOn_rate one_pos two_pos).mpr ⟨rfl, by norm_num⟩

/-- Nosal and Rocheteau (2011), (10.41) p. 273, non-vacuity: with `u = 2√q`, `c = q`, `β = 1/2`
(`r = 1`), `σ = 1`, `g = 1/2`, `M = 1`, `B = 2`, the prices `φ = 1/8`, `ω = 3/32`
(`r_b = 1/3 = r(1 − g)/(1 + gr)`) are an equilibrium. -/
theorem illiquid_instance :
    IsBondEq (1 / 2) 1 (1 / 2) (tioliSurplus sqrtLinear) 1 2 (1 / 8) (3 / 32) :=
  (isBondEq_iff (tioliSurplus_shape sqrtLinear) (by norm_num) (by norm_num) one_pos
    (by norm_num) (by norm_num) sqrt_isMaxOn_rate one_pos two_pos).mpr
    ⟨by norm_num [bondRate, illiquidRate, rate], by norm_num⟩

/-- Nosal and Rocheteau (2011), p. 273, non-vacuity of `IsBondEq.foc`: the `Smooth` mixin holds
for `u = 2√q`, `c = q`, and in `illiquid_instance` the DM output is `q = 1/4` with
`u'(q)/c'(q) = 2 = 1 + r/σ`. -/
theorem illiquid_instance_foc :
    ratio sqrtLinear (sqrtLinear.cinv (1 / 8 * (1 + 1 / 2 * 2))) = 1 + rate (1 / 2) / 1 :=
  (illiquid_instance.foc sqrtLinear_smooth (by norm_num) (by norm_num) one_pos (by norm_num)
    one_pos two_pos).1

end NosalRocheteau.CompetingMedia.Bonds
