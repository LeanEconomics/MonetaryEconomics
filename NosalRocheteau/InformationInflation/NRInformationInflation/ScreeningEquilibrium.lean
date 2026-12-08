/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRInformationInflation.ScreeningReduction
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Informed sellers: money demand and the inflation–output relation

Nosal and Rocheteau (2011), Chapter 7, Section 7.5, pp. 186–187, eqs. (7.40)–(7.41), and the
appendix, pp. 192–193, eqs. (7.60)–(7.61).

Real balances are `z = φ_t m`, so that `φ_L = φ_t/γ̄` and `φ_H = φ_t/γ̲` become `1/γ̄` and `1/γ̲`
(`γ_l = γ̲ < γ_h = γ̄`). The cost of holding money is `ı̂ = β⁻¹ − [α/γ̄ + (1 − α)/γ̲]` (`ihat`,
`ihat_eq_zero_iff`). The buyer's problem (7.60) is `max −ı̂ z + σ F(z, q_L)` over `z ≥ 0`,
`c(q_L) ≤ z/γ̄` (`obj760`, `dom760`), with `F` the reduced screening objective of
`ScreeningReduction`; it is the book's (7.60) with `q_H` given by the two-line formula below it
(`obj760_eq`, `Fobj760_eq`, `qH760`, `qH760_eq`, `budget760`).

**The Friedman rule `ı̂ = 0`, (7.40)–(7.41).** (7.37) and (7.39) turn (7.32) into (7.40)
(`obj732_eq_740`). (7.40) separates (`obj740_eq`); its unique maximiser is `q_H = q*` and the root
`q_L` of (7.41) (`qL740`, `ratio_qL740`, `eq_qL740_iff`, `isMaxOn_objL`, `isMaxOn_740_iff`); with
`γ̲ = γ̄` it is `q_H = q_L = q*` (`isMaxOn_740_iff_eq`). So `q_L < q*` iff `γ̲ < γ̄`
(`qL_lt_qstar_iff`), and the allocation is efficient iff `γ̲ = γ̄` (`efficient_iff`). In the
money-demand problem, `(z, q_L)` is optimal at `ı̂ = 0` iff `q_L` solves (7.41) and
`z ≥ γ̲ c(q*) + (γ̄ − γ̲) c(q_L)` (`isMaxOn_ihat_zero_iff`, via `Fobj_le_Wstar` and
`Fobj_at_case1`): buyers hold enough money for the constraints `d ≤ m` not to bind. With `ı̂ < 0`
there is no solution (`not_isMaxOn_of_ihat_neg`).

**`ı̂ > 0`.** A solution exists (`exists_isMaxOn_760`, by compactness; omitted in the book), has
`z > 0` and `q_L > 0` (`pos_z_of_isMaxOn`, `pos_qL_of_isMaxOn`), and `d_H ≤ m` binds
(`budget_le_of_isMaxOn`, `dH_binds`). The first-order condition (7.61) holds at every solution
(`foc_761`), with its second term zero when `d_L ≤ m` does not bind (`foc_761_interior`): the
corner case is handled by differentiating along `q_L = c⁻¹(z/γ̄)` (`Fobj_diag`).

**Limits.** As `ı̂ → 0⁺`, along any choice of solutions, `q_H → q*` and `q_L → q̃_L < q*`
(`tendsto_ihat_zero`, genuine `Tendsto` statements; a choice exists, `exists_selection`); the
proof compares values with the `ı̂ = 0` optimum and uses strict concavity
(`tendsto_of_value`).

**The sign of the correlation.** With informed sellers, at every solution `q_L ≤ q_H` and
`d_L ≤ d_H = m` (`output_velocity_order`), strictly in the limit (`limit_qL_lt_qH`): output and
velocity are lower when inflation is high, the opposite of Section 7.2 (informed buyers).

Instances with `u = 2√q`, `c = q`, `α = 1/2`, `γ̲ = 1`, `γ̄ = 2`, `σ = 1`: `q_L = 1/4` in (7.41)
(`sqrtLinear_qL740`), the `ı̂ = 0` solutions are `q_L = 1/4`, `z ≥ 5/4` (`sqrtLinear_ihat_zero`),
and the limits are `1/4` and `1` (`sqrtLinear_tendsto`).
-/

namespace NosalRocheteau.InformationInflation.ScreeningEquilibrium

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.InformationInflation.ScreeningReduction

/-- Nosal and Rocheteau (2011), p. 193 (used for the limits as `ı̂ → 0`): if `f` is strictly
concave on `[0, ∞)` with maximiser `x₀ ≥ 0`, and `f(x_i) → f(x₀)` from below along a filter with
`x_i ≥ 0`, then `x_i → x₀`. -/
theorem tendsto_of_value {ι : Type*} {l : Filter ι} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ (Set.Ici 0) f) {x0 : ℝ} (hx0 : 0 ≤ x0)
    (hmax : IsMaxOn f (Set.Ici 0) x0) {xs : ι → ℝ} (hxs : ∀ᶠ i in l, 0 ≤ xs i)
    (hv : ∀ ε, 0 < ε → ∀ᶠ i in l, f x0 - ε < f (xs i)) : Tendsto xs l (𝓝 x0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have h1 : f (x0 + δ) < f x0 := lt_of_isMaxOn_strictConcave hf hmax (Set.mem_Ici.mpr hx0)
    (Set.mem_Ici.mpr (by linarith)) (by linarith)
  obtain ⟨η, hη, hηr, hηl⟩ : ∃ η, 0 < η ∧ f (x0 + δ) ≤ f x0 - η ∧
      (0 ≤ x0 - δ → f (x0 - δ) ≤ f x0 - η) := by
    by_cases h : 0 ≤ x0 - δ
    · have h2 : f (x0 - δ) < f x0 := lt_of_isMaxOn_strictConcave hf hmax (Set.mem_Ici.mpr hx0)
        (Set.mem_Ici.mpr h) (by linarith)
      refine ⟨min (f x0 - f (x0 + δ)) (f x0 - f (x0 - δ)), lt_min (by linarith) (by linarith),
        ?_, fun _ => ?_⟩
      · linarith [min_le_left (f x0 - f (x0 + δ)) (f x0 - f (x0 - δ))]
      · linarith [min_le_right (f x0 - f (x0 + δ)) (f x0 - f (x0 - δ))]
    · exact ⟨f x0 - f (x0 + δ), by linarith, by linarith, fun h' => absurd h' h⟩
  filter_upwards [hv η hη, hxs] with i hi hi0
  have hfi : f (xs i) ≤ f x0 := hmax (Set.mem_Ici.mpr hi0)
  rw [Real.dist_eq, abs_lt]
  constructor
  · by_contra hc
    have hle : xs i ≤ x0 - δ := by linarith [not_lt.mp hc]
    have hm := hf.concaveOn.min_le_of_mem_Icc (Set.mem_Ici.mpr hi0) (Set.mem_Ici.mpr hx0)
      ⟨hle, by linarith⟩
    rw [min_eq_left hfi] at hm
    linarith [hηl (hi0.trans hle)]
  · by_contra hc
    have hle : x0 + δ ≤ xs i := by linarith [not_lt.mp hc]
    have hm := hf.concaveOn.min_le_of_mem_Icc (Set.mem_Ici.mpr hx0) (Set.mem_Ici.mpr hi0)
      ⟨by linarith, hle⟩
    rw [min_eq_right hfi] at hm
    linarith

variable (P : DMPrefs) (α σ γl γh : ℝ)

/-- Nosal and Rocheteau (2011), p. 193: the expected cost of holding money,
`ı̂ = β⁻¹ − [α/γ̄ + (1 − α)/γ̲]`, with `γ_l = γ̲`, `γ_h = γ̄`. -/
noncomputable def ihat (β : ℝ) : ℝ := β⁻¹ - (α / γh + (1 - α) / γl)

/-- Nosal and Rocheteau (2011), p. 187, eq. (7.40): the buyer's objective at `ı̂ = 0`,
`(1 − α)[u(q_H) − c(q_H) − ((γ̄ − γ̲)/γ̲) c(q_L)] + α [u(q_L) − c(q_L)]`. -/
noncomputable def obj740 (qH qL : ℝ) : ℝ :=
  (1 - α) * (P.u qH - P.c qH - (γh - γl) / γl * P.c qL) + α * (P.u qL - P.c qL)

/-- Nosal and Rocheteau (2011), p. 187, (7.40): the `q_L` part of (7.40),
`α [u(q_L) − c(q_L)] − (1 − α) ((γ̄ − γ̲)/γ̲) c(q_L)`. -/
noncomputable def objL (qL : ℝ) : ℝ := α * P.surplus qL - (1 - α) * ((γh - γl) / γl) * P.c qL

/-- Nosal and Rocheteau (2011), p. 187, eq. (7.41): the high-inflation quantity at `ı̂ = 0`, the
solution of `u'(q_L)/c'(q_L) = 1 + ((1 − α)/α)(γ̄/γ̲ − 1)` (it is `q̃_L` of (7.58) with
`φ_L = 1/γ̄`, `φ_H = 1/γ̲`). -/
noncomputable def qL740 : ℝ := qtilde P α γh⁻¹ γl⁻¹

/-- Nosal and Rocheteau (2011), p. 193, (7.60): the buyer's objective in real balances
`z = φ_t m` and `q_L`, `−ı̂ z + σ F(q_L)`, where `F` is the reduced screening objective with
`φ_L = 1/γ̄`, `φ_H = 1/γ̲`, `m = z`. -/
noncomputable def obj760 (ih z qL : ℝ) : ℝ := -ih * z + σ * Fobj P α γh⁻¹ γl⁻¹ z qL

/-- Nosal and Rocheteau (2011), p. 193: the choice set of (7.60): `z ≥ 0` and
`q_L ∈ [0, c⁻¹(z/γ̄)]` (the constraint `d_L ≤ m`). -/
def dom760 : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.2 ∈ Set.Icc 0 (Qmax P γh⁻¹ p.1)}

/-- Nosal and Rocheteau (2011), p. 193: the `H`-state quantity of (7.60),
`q_H = q*` if `z ≥ γ̲ c(q*) + (γ̄ − γ̲) c(q_L)`, `c⁻¹(z/γ̲ − ((γ̄ − γ̲)/γ̲) c(q_L))` otherwise. -/
noncomputable def qH760 (z qL : ℝ) : ℝ := qHof P γh⁻¹ γl⁻¹ z (P.c qL / γh⁻¹)

variable {P α σ γl γh}

/-- Nosal and Rocheteau (2011), p. 193: `ı̂ = 0` iff the expected gross real return of money
`R̄ = (1 − α)/γ̲ + α/γ̄` equals `β⁻¹` (the Friedman rule of Section 7.1). -/
theorem ihat_eq_zero_iff {β : ℝ} : ihat α γl γh β = 0 ↔ (1 - α) / γl + α / γh = β⁻¹ := by
  unfold ihat
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 193: with `φ_L = 1/γ̄` and `φ_H = 1/γ̲`,
`(φ_H − φ_L)/φ_L = (γ̄ − γ̲)/γ̲`. -/
theorem kappa_eq (hl : 0 < γl) (hh : 0 < γh) : (γl⁻¹ - γh⁻¹) / γh⁻¹ = (γh - γl) / γl := by
  field_simp

/-- Nosal and Rocheteau (2011), p. 193: `φ_L = 1/γ̄ < φ_H = 1/γ̲` iff `γ̲ < γ̄`. -/
theorem phi_lt (hl : 0 < γl) (hlh : γl < γh) : γh⁻¹ < γl⁻¹ := inv_strictAnti₀ hl hlh

/-- Nosal and Rocheteau (2011), p. 193: the `H`-budget of (7.60) is
`z/γ̲ − ((γ̄ − γ̲)/γ̲) c(q_L)`. -/
theorem budget760 (hl : 0 < γl) (hh : 0 < γh) (z qL : ℝ) :
    budgetH γh⁻¹ γl⁻¹ z (P.c qL / γh⁻¹) = z / γl - (γh - γl) / γl * P.c qL := by
  rw [budgetH_c_div (inv_pos.mpr hh), kappa_eq hl hh, div_eq_inv_mul z γl]

/-- Nosal and Rocheteau (2011), p. 193, the two-line formula for `q_H` below (7.60). -/
theorem qH760_eq (hl : 0 < γl) (hh : 0 < γh) (z qL : ℝ) :
    qH760 P γl γh z qL = if γl * P.c P.qstar + (γh - γl) * P.c qL ≤ z then P.qstar
      else P.cinv (z / γl - (γh - γl) / γl * P.c qL) := by
  have key : γl * P.c P.qstar + (γh - γl) * P.c qL ≤ z ↔
      P.c P.qstar ≤ z / γl - (γh - γl) / γl * P.c qL := by
    rw [show z / γl - (γh - γl) / γl * P.c qL = (z - (γh - γl) * P.c qL) / γl by ring,
      le_div_iff₀ hl]
    constructor <;> intro h <;> linarith
  unfold qH760 qHof
  rw [budget760 hl hh]
  unfold tq
  simp only [key]

/-- Nosal and Rocheteau (2011), p. 193, eq. (7.60): the objective is
`−ı̂ z + σ {(1 − α)[u(q_H) − c(q_H) − ((γ̄ − γ̲)/γ̲) c(q_L)] + α [u(q_L) − c(q_L)]}`, i.e. the
`H`-state surplus is the match surplus net of the informational rent. -/
theorem obj760_eq (hl : 0 < γl) (hh : 0 < γh) (ih z qL : ℝ) :
    obj760 P α σ γl γh ih z qL = -ih * z + σ * obj740 P α γl γh (qH760 P γl γh z qL) qL := by
  unfold obj760 Fobj SHb obj740 qH760 qHof
  rw [tS_eq_surplus]
  unfold DMPrefs.surplus
  have : (γl⁻¹ - γh⁻¹) * (P.c qL / γh⁻¹) = (γh - γl) / γl * P.c qL := by
    rw [← kappa_eq hl hh]; ring
  rw [this]

/-- Nosal and Rocheteau (2011), p. 187: (7.40) separates into the `H`-surplus and the `q_L`
part. -/
theorem obj740_eq (qH qL : ℝ) :
    obj740 P α γl γh qH qL = (1 - α) * P.surplus qH + objL P α γl γh qL := by
  unfold obj740 objL DMPrefs.surplus
  ring

/-- Nosal and Rocheteau (2011), pp. 186–187: with `φ_H = φ_t/γ̲`, `φ_L = φ_t/γ̄`, the binding
constraints (7.37) and (7.39) turn the objective (7.32) into (7.40). -/
theorem obj732_eq_740 {φt qL dL qH dH : ℝ} (hφt : 0 < φt) (hl : 0 < γl) (hh : 0 < γh)
    (h737 : P.c qL = φt / γh * dL) (h739 : -P.c qH + φt / γl * dH = (φt / γl - φt / γh) * dL) :
    Screening.buyerObj P α (φt / γh) (φt / γl) ⟨qL, dL, qH, dH⟩ = obj740 P α γl γh qH qL := by
  unfold Screening.buyerObj obj740
  dsimp only
  have h1 : φt / γl * dH = P.c qH + (γh - γl) / γl * P.c qL := by
    rw [h737]
    have : (φt / γl - φt / γh) * dL = (γh - γl) / γl * (φt / γh * dL) := by
      field_simp
    linarith
  rw [h1, ← h737]
  ring

/-! ## The Friedman rule `ı̂ = 0`: (7.40)–(7.41) -/

/-- Nosal and Rocheteau (2011), p. 187: the `q_L` part of (7.40) is strictly concave when
`γ̲ ≤ γ̄`. -/
theorem objL_strictConcaveOn (hα0 : 0 < α) (hα1 : α ≤ 1) (hl : 0 < γl) (hlh : γl ≤ γh) :
    StrictConcaveOn ℝ (Set.Ici 0) (objL P α γl γh) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hs := P.surplus_strictConcaveOn.2 hx hy hxy ha hb hab
  have hc := P.c_convexOn.2 hx hy ha.le hb.le hab
  have hk : 0 ≤ (1 - α) * ((γh - γl) / γl) := mul_nonneg (by linarith) (div_nonneg (by linarith)
    hl.le)
  simp only [smul_eq_mul] at hs hc ⊢
  unfold objL
  have key : a * (α * P.surplus x - (1 - α) * ((γh - γl) / γl) * P.c x) +
      b * (α * P.surplus y - (1 - α) * ((γh - γl) / γl) * P.c y) =
      α * (a * P.surplus x + b * P.surplus y) -
        (1 - α) * ((γh - γl) / γl) * (a * P.c x + b * P.c y) := by ring
  rw [key]
  have h1 := mul_lt_mul_of_pos_left hs hα0
  have h2 := mul_le_mul_of_nonneg_left hc hk
  linarith

/-- Nosal and Rocheteau (2011), p. 187: under `DMPrefs.Smooth`, the derivative of the `q_L` part of
(7.40) is `c'(q) [α (u'(q)/c'(q) − 1) − (1 − α)(γ̄ − γ̲)/γ̲]`. -/
theorem hasDerivAt_objL (hS : P.Smooth) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (objL P α γl γh)
      (deriv P.c q * (α * (ratio P q - 1) - (1 - α) * ((γh - γl) / γl))) q := by
  have hc := (hS.c_differentiableAt q hq).hasDerivAt
  have hu := (hS.u_differentiableAt q hq).hasDerivAt
  have h := ((hu.sub hc).const_mul α).sub (hc.const_mul ((1 - α) * ((γh - γl) / γl)))
  convert h using 1
  · rfl
  · rw [deriv_u_eq_ratio_mul hS hq]
    ring

/-- Nosal and Rocheteau (2011), p. 187, eq. (7.41): `q_L` of (7.41) solves
`u'(q_L)/c'(q_L) = 1 + ((1 − α)/α)(γ̄/γ̲ − 1)` and `0 < q_L < q*` when `γ̲ < γ̄`. -/
theorem ratio_qL740 (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh) :
    ratio P (qL740 P α γl γh) = 1 + (1 - α) / α * (γh / γl - 1) ∧
      qL740 P α γl γh ∈ Set.Ioo 0 P.qstar := by
  have hh : 0 < γh := hl.trans hlh
  refine ⟨?_, qtilde_mem hS hα0 hα1 (inv_pos.mpr hh) (phi_lt hl hlh)⟩
  have e : γh / γl - 1 = (γl⁻¹ - γh⁻¹) / γh⁻¹ := by rw [kappa_eq hl hh]; field_simp
  rw [qL740, ratio_qtilde hS hα0 hα1 (inv_pos.mpr hh) (phi_lt hl hlh), ← e]

/-- Nosal and Rocheteau (2011), p. 187, (7.41): `q_L` of (7.41) is the unique positive solution
of (7.41). -/
theorem eq_qL740_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh)
    {q : ℝ} (hq : 0 < q) :
    ratio P q = 1 + (1 - α) / α * (γh / γl - 1) ↔ q = qL740 P α γl γh := by
  have hh : 0 < γh := hl.trans hlh
  have e : γh / γl - 1 = (γl⁻¹ - γh⁻¹) / γh⁻¹ := by rw [kappa_eq hl hh]; field_simp
  rw [e, qL740]
  exact eq_qtilde_iff hS hα0 hα1 (inv_pos.mpr hh) (phi_lt hl hlh) hq

/-- Nosal and Rocheteau (2011), p. 187: when `γ̲ < γ̄`, `q_L` of (7.41) maximises the `q_L` part of
(7.40) over `q ≥ 0`. -/
theorem isMaxOn_objL (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh) :
    IsMaxOn (objL P α γl γh) (Set.Ici 0) (qL740 P α γl γh) := by
  obtain ⟨hr, hq0, _⟩ := ratio_qL740 hS hα0 hα1 hl hlh
  have hd := hasDerivAt_objL (α := α) (γl := γl) (γh := γh) hS hq0
  have h0 : deriv P.c (qL740 P α γl γh) * (α * (ratio P (qL740 P α γl γh) - 1) -
      (1 - α) * ((γh - γl) / γl)) = 0 := by
    rw [hr]
    have : α * (1 + (1 - α) / α * (γh / γl - 1) - 1) - (1 - α) * ((γh - γl) / γl) = 0 := by
      field_simp
      ring
    rw [this, mul_zero]
  rw [h0] at hd
  intro y hy
  have := concave_le_tangent (objL_strictConcaveOn (P := P) hα0 hα1.le hl hlh.le).concaveOn
    (Set.mem_Ici.mpr hq0.le) hy hd
  simp only [Set.mem_ofPred_eq]
  linarith

/-- Nosal and Rocheteau (2011), p. 187: the unique maximiser of (7.40) over `q_H, q_L ≥ 0` is
`q_H = q*` and `q_L` of (7.41), when `γ̲ < γ̄`. -/
theorem isMaxOn_740_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl < γh) {qH qL : ℝ} (hqH : 0 ≤ qH) (hqL : 0 ≤ qL) :
    IsMaxOn (fun p : ℝ × ℝ => obj740 P α γl γh p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) (qH, qL) ↔
      qH = P.qstar ∧ qL = qL740 P α γl γh := by
  have hmaxL := isMaxOn_objL hS hα0 hα1 hl hlh
  have hconcL := objL_strictConcaveOn (P := P) hα0 hα1.le hl hlh.le
  have hq0 := (ratio_qL740 hS hα0 hα1 hl hlh).2.1
  constructor
  · intro hmax
    have h1 := hmax (show (P.qstar, qL) ∈ Set.Ici 0 ×ˢ Set.Ici 0 from
      ⟨Set.mem_Ici.mpr P.qstar_pos.le, Set.mem_Ici.mpr hqL⟩)
    have h2 := hmax (show (qH, qL740 P α γl γh) ∈ Set.Ici 0 ×ˢ Set.Ici 0 from
      ⟨Set.mem_Ici.mpr hqH, Set.mem_Ici.mpr hq0.le⟩)
    simp only [Set.mem_ofPred_eq, obj740_eq] at h1 h2
    constructor
    · by_contra hne
      have := P.surplus_lt_qstar hqH hne
      nlinarith
    · by_contra hne
      have := lt_of_isMaxOn_strictConcave hconcL hmaxL (Set.mem_Ici.mpr hq0.le)
        (Set.mem_Ici.mpr hqL) hne
      linarith
  · rintro ⟨rfl, rfl⟩ p hp
    simp only [Set.mem_ofPred_eq, obj740_eq]
    have h1 := P.qstar_isMaxOn hp.1
    have h2 := hmaxL hp.2
    simp only [Set.mem_ofPred_eq] at h1 h2
    nlinarith

/-- Nosal and Rocheteau (2011), p. 187: when `γ̲ = γ̄` (no informational asymmetry about the value
of money), (7.40) is maximised uniquely at `q_H = q_L = q*`. -/
theorem isMaxOn_740_iff_eq (hα0 : 0 < α) (hα1 : α < 1) {qH qL : ℝ} (hqH : 0 ≤ qH)
    (hqL : 0 ≤ qL) :
    IsMaxOn (fun p : ℝ × ℝ => obj740 P α γl γl p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) (qH, qL) ↔
      qH = P.qstar ∧ qL = P.qstar := by
  have hsimp : ∀ a b, obj740 P α γl γl a b = (1 - α) * P.surplus a + α * P.surplus b := by
    intro a b; unfold obj740 DMPrefs.surplus; ring
  constructor
  · intro hmax
    have h1 := hmax (show (P.qstar, qL) ∈ Set.Ici 0 ×ˢ Set.Ici 0 from
      ⟨Set.mem_Ici.mpr P.qstar_pos.le, Set.mem_Ici.mpr hqL⟩)
    have h2 := hmax (show (qH, P.qstar) ∈ Set.Ici 0 ×ˢ Set.Ici 0 from
      ⟨Set.mem_Ici.mpr hqH, Set.mem_Ici.mpr P.qstar_pos.le⟩)
    simp only [Set.mem_ofPred_eq, hsimp] at h1 h2
    constructor
    · by_contra hne
      have := P.surplus_lt_qstar hqH hne
      nlinarith
    · by_contra hne
      have := P.surplus_lt_qstar hqL hne
      nlinarith
  · rintro ⟨rfl, rfl⟩ p hp
    simp only [Set.mem_ofPred_eq, hsimp]
    have h1 := P.qstar_isMaxOn hp.1
    have h2 := P.qstar_isMaxOn hp.2
    simp only [Set.mem_ofPred_eq] at h1 h2
    nlinarith

/-- Nosal and Rocheteau (2011), p. 187 ("When the Friedman rule is implemented, the quantity traded
in the low-inflation state is socially efficient, while the quantity traded in the high-inflation
state is inefficiently low, provided that `γ̲ < γ̄`"): at the maximiser of (7.40), `q_H = q*`, and
`q_L < q*` iff `γ̲ < γ̄` (with `γ̲ ≤ γ̄`). -/
theorem qL_lt_qstar_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl ≤ γh) {qH qL : ℝ} (hqH : 0 ≤ qH) (hqL : 0 ≤ qL)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj740 P α γl γh p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0)
      (qH, qL)) : qH = P.qstar ∧ (qL < P.qstar ↔ γl < γh) := by
  rcases hlh.lt_or_eq with h | h
  · obtain ⟨h1, h2⟩ := (isMaxOn_740_iff hS hα0 hα1 hl h hqH hqL).mp hmax
    exact ⟨h1, iff_of_true (h2 ▸ (ratio_qL740 hS hα0 hα1 hl h).2.2) h⟩
  · subst h
    obtain ⟨h1, h2⟩ := (isMaxOn_740_iff_eq hα0 hα1 hqH hqL).mp hmax
    exact ⟨h1, iff_of_false (by rw [h2]; exact lt_irrefl _) (lt_irrefl _)⟩

/-- Nosal and Rocheteau (2011), p. 187 ("In order to implement the efficient allocation, the money
growth rate must also be constant, `γ̄ = γ̲`"): `q_H = q_L = q*` maximises (7.40) iff `γ̲ = γ̄`. -/
theorem efficient_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl ≤ γh) :
    IsMaxOn (fun p : ℝ × ℝ => obj740 P α γl γh p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0)
      (P.qstar, P.qstar) ↔ γl = γh := by
  constructor
  · intro hmax
    have := (qL_lt_qstar_iff hS hα0 hα1 hl hlh P.qstar_pos.le P.qstar_pos.le hmax).2
    by_contra hne
    exact lt_irrefl _ (this.mpr (lt_of_le_of_ne hlh hne))
  · rintro rfl
    exact (isMaxOn_740_iff_eq hα0 hα1 P.qstar_pos.le P.qstar_pos.le).mpr ⟨rfl, rfl⟩

/-! ## The money-demand problem (7.60) -/

/-- Nosal and Rocheteau (2011), p. 193, (7.60): `F(z, q_L)` equals the bracket of (7.60). -/
theorem Fobj760_eq (hl : 0 < γl) (hh : 0 < γh) (z qL : ℝ) :
    Fobj P α γh⁻¹ γl⁻¹ z qL = obj740 P α γl γh (qH760 P γl γh z qL) qL := by
  have h := obj760_eq (P := P) (α := α) (σ := 1) hl hh 0 z qL
  unfold obj760 at h
  linarith

/-- Nosal and Rocheteau (2011), p. 193: `(z, q_L)` is in the choice set iff `z ≥ 0`, `q_L ≥ 0`
and `c(q_L) ≤ z/γ̄`. -/
theorem mem_dom760_iff (hh : 0 < γh) {p : ℝ × ℝ} :
    p ∈ dom760 P γh ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ P.c p.2 ≤ γh⁻¹ * p.1 := by
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, ((mem_Icc_Qmax_iff (inv_pos.mpr hh).le h0).mp h1).1,
      ((mem_Icc_Qmax_iff (inv_pos.mpr hh).le h0).mp h1).2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, (mem_Icc_Qmax_iff (inv_pos.mpr hh).le h0).mpr ⟨h1, h2⟩⟩

/-- Nosal and Rocheteau (2011), p. 193: in the choice set, `F(z, q_L) = (1 − α)[u(q_H) − c(q_H)] +
[α (u(q_L) − c(q_L)) − (1 − α)((γ̄ − γ̲)/γ̲) c(q_L)]` is at most its value
`(1 − α)[u(q*) − c(q*)] + (the (7.41) value)` at `q_H = q*`, `q_L` of (7.41). -/
theorem Fobj_le_Wstar (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl < γh) {p : ℝ × ℝ} (hp : p ∈ dom760 P γh) :
    Fobj P α γh⁻¹ γl⁻¹ p.1 p.2 ≤
      (1 - α) * P.surplus P.qstar + objL P α γl γh (qL740 P α γl γh) := by
  have hh : 0 < γh := hl.trans hlh
  obtain ⟨_, hq0, _⟩ := (mem_dom760_iff hh).mp hp
  rw [Fobj760_eq hl hh, obj740_eq]
  have h1 := P.qstar_isMaxOn (Set.mem_Ici.mpr (tq_nonneg (P := P)
    (budgetH γh⁻¹ γl⁻¹ p.1 (P.c p.2 / γh⁻¹))))
  have h2 := isMaxOn_objL hS hα0 hα1 hl hlh (Set.mem_Ici.mpr hq0)
  simp only [Set.mem_ofPred_eq] at h1 h2
  unfold qH760 qHof
  nlinarith

/-- Nosal and Rocheteau (2011), p. 192, case 1, in real balances: if
`z ≥ γ̲ c(q*) + (γ̄ − γ̲) c(q_L)` with `q_L` of (7.41), then `(z, q_L)` is feasible, `q_H = q*`,
and `F(z, q_L)` attains the bound of `Fobj_le_Wstar`. -/
theorem Fobj_at_case1 (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl < γh) {z : ℝ}
    (hz : γl * P.c P.qstar + (γh - γl) * P.c (qL740 P α γl γh) ≤ z) :
    (z, qL740 P α γl γh) ∈ dom760 P γh ∧ qH760 P γl γh z (qL740 P α γl γh) = P.qstar ∧
      Fobj P α γh⁻¹ γl⁻¹ z (qL740 P α γl γh) =
        (1 - α) * P.surplus P.qstar + objL P α γl γh (qL740 P α γl γh) := by
  have hh : 0 < γh := hl.trans hlh
  have hc : P.c P.qstar + (γl⁻¹ - γh⁻¹) / γh⁻¹ * P.c (qtilde P α γh⁻¹ γl⁻¹) ≤ γl⁻¹ * z := by
    rw [kappa_eq hl hh, ← div_eq_inv_mul, le_div_iff₀ hl]
    have : (P.c P.qstar + (γh - γl) / γl * P.c (qtilde P α γh⁻¹ γl⁻¹)) * γl =
        γl * P.c P.qstar + (γh - γl) * P.c (qL740 P α γl γh) := by
      unfold qL740; field_simp
    linarith
  obtain ⟨⟨hI, _⟩, hqH, _⟩ := case1 hS hα0 hα1 (inv_pos.mpr hh) (phi_lt hl hlh) hc
  have hqH' : qH760 P γl γh z (qL740 P α γl γh) = P.qstar := hqH
  have hcq0 : 0 ≤ P.c (qL740 P α γl γh) :=
    P.c_nonneg (ratio_qL740 hS hα0 hα1 hl hlh).2.1.le
  have h1 := mul_nonneg hl.le (zbar_pos P).le
  have h2 := mul_nonneg (sub_nonneg.mpr hlh.le) hcq0
  have hz0 : 0 ≤ z := by linarith
  refine ⟨⟨hz0, hI⟩, hqH', ?_⟩
  rw [Fobj760_eq hl hh, obj740_eq, hqH']

/-- Nosal and Rocheteau (2011), p. 187 and p. 193 (the Friedman rule `ı̂ = 0`): `(z, q_L)` solves
(7.60) iff `q_L` is the (7.41) quantity and `z ≥ γ̲ c(q*) + (γ̄ − γ̲) c(q_L)` (buyers hold enough
money to be unconstrained, so the constraints `d ≤ m` can be ignored). -/
theorem isMaxOn_ihat_zero_iff (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl < γh) (hσ : 0 < σ) {z qL : ℝ} (hp : (z, qL) ∈ dom760 P γh) :
    IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh 0 p.1 p.2) (dom760 P γh) (z, qL) ↔
      qL = qL740 P α γl γh ∧ γl * P.c P.qstar + (γh - γl) * P.c (qL740 P α γl γh) ≤ z := by
  have hh : 0 < γh := hl.trans hlh
  obtain ⟨hz0, hq0, hcq⟩ := (mem_dom760_iff hh).mp hp
  have hq0' := (ratio_qL740 hS hα0 hα1 hl hlh).2.1
  set z1 := γl * P.c P.qstar + (γh - γl) * P.c (qL740 P α γl γh) with hz1
  constructor
  · intro hmax
    obtain ⟨hd1, _, hv1⟩ := Fobj_at_case1 hS hα0 hα1 hl hlh (le_refl z1)
    have h1 := hmax hd1
    simp only [Set.mem_ofPred_eq, obj760, zero_mul, neg_zero, zero_add] at h1
    have hge := le_of_mul_le_mul_left (hv1 ▸ h1) hσ
    rw [Fobj760_eq hl hh, obj740_eq] at hge
    have hsur := P.qstar_isMaxOn (Set.mem_Ici.mpr (tq_nonneg (P := P)
      (budgetH γh⁻¹ γl⁻¹ z (P.c qL / γh⁻¹))))
    have hL := isMaxOn_objL hS hα0 hα1 hl hlh (Set.mem_Ici.mpr hq0)
    simp only [Set.mem_ofPred_eq] at hsur hL
    have hqLeq : qL = qL740 P α γl γh := by
      by_contra hne
      have := lt_of_isMaxOn_strictConcave (objL_strictConcaveOn (P := P) hα0 hα1.le hl hlh.le)
        (isMaxOn_objL hS hα0 hα1 hl hlh) (Set.mem_Ici.mpr hq0'.le) (Set.mem_Ici.mpr hq0) hne
      unfold qH760 qHof at hge
      nlinarith
    refine ⟨hqLeq, ?_⟩
    have hqH : qH760 P γl γh z qL = P.qstar := by
      by_contra hne
      have := P.surplus_lt_qstar (tq_nonneg (P := P) (budgetH γh⁻¹ γl⁻¹ z (P.c qL / γh⁻¹))) hne
      unfold qH760 qHof at hge
      nlinarith
    rw [qH760_eq hl hh] at hqH
    by_contra hlt
    have hlt' : ¬ γl * P.c P.qstar + (γh - γl) * P.c qL ≤ z := by rw [hqLeq]; exact hlt
    simp only [hlt', ↓reduceIte] at hqH
    have hB : 0 ≤ z / γl - (γh - γl) / γl * P.c qL := by
      rw [← budget760 hl hh]
      exact le_trans (mul_nonneg (inv_pos.mpr hh).le hz0)
        (budgetH_ge (phi_lt hl hlh).le ((c_div_mem (inv_pos.mpr hh) hz0 hp.2).2))
    have hlt2 : z / γl - (γh - γl) / γl * P.c qL < P.c P.qstar := by
      rw [show z / γl - (γh - γl) / γl * P.c qL = (z - (γh - γl) * P.c qL) / γl by ring,
        div_lt_iff₀ hl]
      push Not at hlt'
      linarith
    have := (P.cinv_lt_iff hB P.qstar_pos.le).mpr hlt2
    rw [hqH] at this
    exact lt_irrefl _ this
  · rintro ⟨rfl, hz⟩ p hp'
    obtain ⟨_, _, hv⟩ := Fobj_at_case1 hS hα0 hα1 hl hlh hz
    have := Fobj_le_Wstar hS hα0 hα1 hl hlh hp'
    simp only [Set.mem_ofPred_eq, obj760, zero_mul, neg_zero, zero_add]
    rw [hv]
    exact mul_le_mul_of_nonneg_left this hσ.le

/-- Nosal and Rocheteau (2011), p. 193 (`ı̂ < 0`): when the expected return on money exceeds the
rate of time preference, (7.60) has no solution (holding more money is always better). -/
theorem not_isMaxOn_of_ihat_neg (hα1 : α ≤ 1) (hl : 0 < γl) (hlh : γl < γh) (hσ : 0 ≤ σ)
    {ih : ℝ}
    (hih : ih < 0) {p : ℝ × ℝ} (hp : p ∈ dom760 P γh) :
    ¬ IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) p := by
  have hh : 0 < γh := hl.trans hlh
  obtain ⟨hz0, hq0, hcq⟩ := (mem_dom760_iff hh).mp hp
  intro hmax
  have hp' : (p.1 + 1, p.2) ∈ dom760 P γh := (mem_dom760_iff hh).mpr
    ⟨by linarith, hq0, by dsimp only; nlinarith [inv_pos.mpr hh]⟩
  have h1 := hmax hp'
  simp only [Set.mem_ofPred_eq] at h1
  have hd := c_div_mem (inv_pos.mpr hh) hz0 hp.2
  have hB : 0 ≤ budgetH γh⁻¹ γl⁻¹ p.1 (P.c p.2 / γh⁻¹) :=
    le_trans (mul_nonneg (inv_pos.mpr hh).le hz0) (budgetH_ge (phi_lt hl hlh).le hd.2)
  have hBB : budgetH γh⁻¹ γl⁻¹ p.1 (P.c p.2 / γh⁻¹) ≤
      budgetH γh⁻¹ γl⁻¹ (p.1 + 1) (P.c p.2 / γh⁻¹) := by
    unfold budgetH; nlinarith [inv_pos.mpr hl]
  have hT := tS_monotoneOn (P := P) (Set.mem_Ici.mpr hB) (Set.mem_Ici.mpr (hB.trans hBB)) hBB
  unfold obj760 Fobj SHb at h1
  have : σ * ((1 - α) * (tS P (budgetH γh⁻¹ γl⁻¹ p.1 (P.c p.2 / γh⁻¹)))) ≤
      σ * ((1 - α) * (tS P (budgetH γh⁻¹ γl⁻¹ (p.1 + 1) (P.c p.2 / γh⁻¹)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT (by linarith)) hσ
  nlinarith

/-- Nosal and Rocheteau (2011), p. 193: the bracket of (7.60) is at most `u(q*) − c(q*)`. -/
theorem Fobj_le_sstar (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh)
    {p : ℝ × ℝ} (hp : p ∈ dom760 P γh) :
    Fobj P α γh⁻¹ γl⁻¹ p.1 p.2 ≤ P.surplus P.qstar := by
  have hh : 0 < γh := hl.trans hlh
  obtain ⟨_, hq0, _⟩ := (mem_dom760_iff hh).mp hp
  rw [Fobj760_eq hl hh, obj740_eq]
  have h1 := P.qstar_isMaxOn (Set.mem_Ici.mpr (tq_nonneg (P := P)
    (budgetH γh⁻¹ γl⁻¹ p.1 (P.c p.2 / γh⁻¹))))
  have h2 := P.qstar_isMaxOn (Set.mem_Ici.mpr hq0)
  simp only [Set.mem_ofPred_eq] at h1 h2
  have hk : 0 ≤ (1 - α) * ((γh - γl) / γl) * P.c p.2 :=
    mul_nonneg (mul_nonneg (by linarith) (div_nonneg (by linarith) hl.le)) (P.c_nonneg hq0)
  unfold qH760 qHof objL
  nlinarith

/-- Nosal and Rocheteau (2011), p. 193: with no money, `z = q_L = 0`, the bracket of (7.60) is
`0`. -/
theorem Fobj_zero (φL φH : ℝ) : Fobj P α φL φH 0 0 = 0 := by
  unfold Fobj SHb budgetH
  rw [P.c_zero, zero_div, mul_zero, mul_zero, sub_zero, sub_zero, P.surplus_zero,
    (tS_demandShape (P := P)).map_zero]
  ring

/-- Nosal and Rocheteau (2011), p. 193 (omitted in the book): for `ı̂ > 0` the money-demand
problem (7.60) has a solution. -/
theorem exists_isMaxOn_760 (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh)
    (hσ : 0 ≤ σ) {ih : ℝ} (hih : 0 < ih) :
    ∃ p ∈ dom760 P γh, IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2)
      (dom760 P γh) p := by
  have hh : 0 < γh := hl.trans hlh
  have hs := P.surplus_qstar_pos
  set Z := σ * P.surplus P.qstar / ih + 1 with hZ
  have hZ0 : 0 ≤ Z := by positivity
  set K : Set (ℝ × ℝ) := (Set.Icc 0 Z ×ˢ Set.Icc 0 (P.cinv (γh⁻¹ * Z))) ∩
    {p | P.c (max p.2 0) ≤ γh⁻¹ * p.1} with hKdef
  have hcont : Continuous (fun p : ℝ × ℝ => P.c (max p.2 0)) :=
    P.c_continuousOn.comp_continuous (continuous_snd.max continuous_const)
      (fun p => Set.mem_Ici.mpr (le_max_right _ _))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le hcont (continuous_const.mul continuous_fst))
  have hKdom : K ⊆ dom760 P γh := by
    rintro p ⟨⟨⟨h1, _⟩, ⟨h3, _⟩⟩, h5⟩
    simp only [Set.mem_ofPred_eq] at h5
    rw [max_eq_left h3] at h5
    exact (mem_dom760_iff hh).mpr ⟨h1, h3, h5⟩
  have hdomK : ∀ p ∈ dom760 P γh, p.1 ≤ Z → p ∈ K := by
    intro p hp hpZ
    obtain ⟨h1, h2, h3⟩ := (mem_dom760_iff hh).mp hp
    refine ⟨⟨⟨h1, hpZ⟩, (mem_Icc_Qmax_iff (inv_pos.mpr hh).le hZ0).mpr
      ⟨h2, h3.trans (mul_le_mul_of_nonneg_left hpZ (inv_pos.mpr hh).le)⟩⟩, ?_⟩
    change P.c (max p.2 0) ≤ γh⁻¹ * p.1
    rw [max_eq_left h2]
    exact h3
  have h0dom : ((0 : ℝ), (0 : ℝ)) ∈ dom760 P γh :=
    (mem_dom760_iff hh).mpr ⟨le_rfl, le_rfl, by rw [P.c_zero, mul_zero]⟩
  have h0K : ((0 : ℝ), (0 : ℝ)) ∈ K := hdomK _ h0dom hZ0
  have hmapsK : Set.MapsTo (fun p : ℝ × ℝ => p.2) K (Set.Ici 0) :=
    fun p hp => Set.mem_Ici.mpr ((mem_dom760_iff hh).mp (hKdom hp)).2.1
  have hc : ContinuousOn (fun p : ℝ × ℝ => P.c p.2) K :=
    P.c_continuousOn.comp continuous_snd.continuousOn hmapsK
  have hu : ContinuousOn (fun p : ℝ × ℝ => P.u p.2) K :=
    P.u_continuousOn.comp continuous_snd.continuousOn hmapsK
  have hB : ContinuousOn (fun p : ℝ × ℝ => γl⁻¹ * p.1 - (γl⁻¹ - γh⁻¹) * (P.c p.2 / γh⁻¹)) K :=
    (continuous_const.mul continuous_fst).continuousOn.sub
      (continuousOn_const.mul (hc.div_const _))
  have hBmaps : Set.MapsTo (fun p : ℝ × ℝ => γl⁻¹ * p.1 - (γl⁻¹ - γh⁻¹) * (P.c p.2 / γh⁻¹)) K
      (Set.Ici 0) := by
    intro p hp
    obtain ⟨h1, _⟩ := hKdom hp
    exact Set.mem_Ici.mpr (le_trans (mul_nonneg (inv_pos.mpr hh).le h1)
      (budgetH_ge (phi_lt hl hlh).le (c_div_mem (inv_pos.mpr hh) h1 (hKdom hp).2).2))
  have hT := (tS_demandShape (P := P)).continuousOn_Ici.comp hB hBmaps
  have hcontK : ContinuousOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) K :=
    (continuous_const.mul continuous_fst).continuousOn.add (continuousOn_const.mul
      ((continuousOn_const.mul (hT.sub (continuousOn_const.mul (hc.div_const _)))).add
        (continuousOn_const.mul (hu.sub hc))))
  obtain ⟨p0, hp0K, hp0⟩ := hK.exists_isMaxOn ⟨_, h0K⟩ hcontK
  refine ⟨p0, hKdom hp0K, fun p hp => ?_⟩
  by_cases hpZ : p.1 ≤ Z
  · exact hp0 (hdomK p hp hpZ)
  · have h00 := hp0 h0K
    simp only [Set.mem_ofPred_eq] at h00 ⊢
    have hz : obj760 P α σ γl γh ih 0 0 = 0 := by
      unfold obj760; rw [Fobj_zero]; ring
    rw [hz] at h00
    unfold obj760 at h00
    have hF := mul_le_mul_of_nonneg_left (Fobj_le_sstar hα0 hα1 hl hlh hp) hσ
    have hlt : ih * Z < ih * p.1 := mul_lt_mul_of_pos_left (not_le.mp hpZ) hih
    have hiZ : ih * Z = σ * P.surplus P.qstar + ih := by rw [hZ]; field_simp
    unfold obj760
    linarith

/-- Nosal and Rocheteau (2011), p. 193: along the line where `d_L ≤ m` binds,
`q_L = c⁻¹(z/γ̄)`, the bracket of (7.60) is `(1 − α)[S(z/γ̄) − ((γ̄ − γ̲)/γ̲)(z/γ̄)] +
α [u(c⁻¹(z/γ̄)) − z/γ̄]`, with `S` the take-it-or-leave-it surplus. -/
theorem Fobj_diag (hl : 0 < γl) (hh : 0 < γh) {t : ℝ} (ht : 0 ≤ t) :
    Fobj P α γh⁻¹ γl⁻¹ t (P.cinv (γh⁻¹ * t)) =
      (1 - α) * (tS P (γh⁻¹ * t) - (γh - γl) / γl * (γh⁻¹ * t)) + α * g P (γh⁻¹ * t) := by
  have hy : 0 ≤ γh⁻¹ * t := mul_nonneg (inv_pos.mpr hh).le ht
  unfold Fobj SHb
  rw [P.c_cinv hy]
  have e1 : γh⁻¹ * t / γh⁻¹ = t := by field_simp
  have e2 : budgetH γh⁻¹ γl⁻¹ t t = γh⁻¹ * t := by unfold budgetH; ring
  have e3 : (γl⁻¹ - γh⁻¹) * t = (γh - γl) / γl * (γh⁻¹ * t) := by field_simp
  rw [e1, e2, e3]
  unfold DMPrefs.surplus g
  rw [P.c_cinv hy]

/-- Nosal and Rocheteau (2011), p. 193 (money is valued): every solution of (7.60) has `z > 0`
(the Inada condition makes a little money worth holding). -/
theorem pos_z_of_isMaxOn (hl : 0 < γl) (hlh : γl < γh) (hσ : 0 < σ) {ih : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ dom760 P γh)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) p) :
    0 < p.1 := by
  have hh : 0 < γh := hl.trans hlh
  obtain ⟨hz0, hq0, hcq⟩ := (mem_dom760_iff hh).mp hp
  rcases hz0.lt_or_eq with h | h
  · exact h
  exfalso
  have hq : p.2 = 0 := by
    rw [← h, mul_zero] at hcq
    by_contra hne
    have := P.c_pos (lt_of_le_of_ne hq0 (Ne.symm hne))
    linarith
  have hval : obj760 P α σ γl γh ih p.1 p.2 = 0 := by
    rw [← h, hq]; unfold obj760; rw [Fobj_zero]; ring
  set K0 := (ih * γh + σ * (1 - α) * ((γh - γl) / γl)) / σ with hK0
  have hev := (tS_demandShape (P := P)).inada.eventually_gt_atTop K0
  obtain ⟨y, hy1, hy2⟩ := (hev.and (Ioo_mem_nhdsGT (zbar_pos P))).exists
  have hy0 : 0 < y := hy2.1
  have ht : 0 ≤ γh * y := by positivity
  have hyy : γh⁻¹ * (γh * y) = y := by field_simp
  have hdom : (γh * y, P.cinv (γh⁻¹ * (γh * y))) ∈ dom760 P γh :=
    (mem_dom760_iff hh).mpr ⟨ht, P.cinv_nonneg _, by
      dsimp only; rw [P.c_cinv (by rw [hyy]; exact hy0.le)]⟩
  have h1 := hmax hdom
  simp only [Set.mem_ofPred_eq] at h1
  rw [hval] at h1
  unfold obj760 at h1
  rw [Fobj_diag hl hh ht, hyy, ← tS_eq_g hy0.le hy2.2.le] at h1
  have h2 : K0 * y < tS P y := by
    have := (lt_div_iff₀ hy0).mp hy1
    linarith
  have h3 : σ * (K0 * y) = ih * γh * y + σ * (1 - α) * ((γh - γl) / γl) * y := by
    rw [hK0]; field_simp
  have h4 := mul_lt_mul_of_pos_left h2 hσ
  nlinarith

/-- Nosal and Rocheteau (2011), p. 193: a solution of (7.60) gives a `q_L` that maximises the
reduced screening objective `F` at money holdings `z`. -/
theorem isMaxOn_Fobj_of_isMaxOn (hσ : 0 < σ) {ih z qL : ℝ}
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (z, qL))
    (hz : 0 ≤ z) :
    IsMaxOn (Fobj P α γh⁻¹ γl⁻¹ z) (Set.Icc 0 (Qmax P γh⁻¹ z)) qL := by
  intro q hq
  have h := hmax (show (z, q) ∈ dom760 P γh from ⟨hz, hq⟩)
  simp only [Set.mem_ofPred_eq] at h ⊢
  unfold obj760 at h
  exact le_of_mul_le_mul_left (by linarith) hσ

/-- Nosal and Rocheteau (2011), p. 193: every solution of (7.60) has `q_L > 0`. -/
theorem pos_qL_of_isMaxOn (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl < γh) (hσ : 0 < σ) {ih z qL : ℝ} (hp : (z, qL) ∈ dom760 P γh)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (z, qL)) :
    0 < qL := by
  have hh : 0 < γh := hl.trans hlh
  have hz := pos_z_of_isMaxOn hl hlh hσ hp hmax
  exact pos_of_isMaxOn hS hα0 hα1 (inv_pos.mpr hh) (phi_lt hl hlh) hz hp.2
    (isMaxOn_Fobj_of_isMaxOn hσ hmax hz.le)

/-- Nosal and Rocheteau (2011), p. 193 ("Since it is costly to hold money, it is immediate that the
constraint `d_H ≤ m` must be binding"): for `ı̂ > 0`, at a solution of (7.60) the `H`-budget
`z/γ̲ − ((γ̄ − γ̲)/γ̲) c(q_L)` is at most `c(q*)`. -/
theorem budget_le_of_isMaxOn (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh)
    (hσ : 0 ≤ σ) {ih : ℝ} (hih : 0 < ih) {z qL : ℝ} (hp : (z, qL) ∈ dom760 P γh)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (z, qL)) :
    z / γl - (γh - γl) / γl * P.c qL ≤ P.c P.qstar := by
  have hh : 0 < γh := hl.trans hlh
  obtain ⟨hz0, hq0, hcq⟩ := (mem_dom760_iff hh).mp hp
  dsimp only at hz0 hq0 hcq
  by_contra hgt
  push Not at hgt
  have hgt' : γl * P.c P.qstar + (γh - γl) * P.c qL < z := by
    rw [show z / γl - (γh - γl) / γl * P.c qL = (z - (γh - γl) * P.c qL) / γl by ring,
      lt_div_iff₀ hl] at hgt
    linarith
  have hqHz : qH760 P γl γh z qL = P.qstar := by
    rw [qH760_eq hl hh]; simp only [hgt'.le, ↓reduceIte]
  have hcq0 := P.c_nonneg hq0
  rcases hcq.lt_or_eq with hlt | heq
  · set z' := max (γl * P.c P.qstar + (γh - γl) * P.c qL) (γh * P.c qL) with hz'
    have hz'lt : z' < z := by
      refine max_lt hgt' ?_
      have := mul_lt_mul_of_pos_left hlt hh
      rwa [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at this
    have hz'0 : 0 ≤ z' := le_trans (mul_nonneg hh.le hcq0) (le_max_right _ _)
    have hdom : (z', qL) ∈ dom760 P γh := (mem_dom760_iff hh).mpr ⟨hz'0, hq0, by
      dsimp only
      have := mul_le_mul_of_nonneg_left (le_max_right (γl * P.c P.qstar + (γh - γl) * P.c qL)
        (γh * P.c qL)) (inv_pos.mpr hh).le
      rwa [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul] at this⟩
    have hqHz' : qH760 P γl γh z' qL = P.qstar := by
      have hle : γl * P.c P.qstar + (γh - γl) * P.c qL ≤ z' := le_max_left _ _
      rw [qH760_eq hl hh]; simp only [hle, ↓reduceIte]
    have h1 := hmax hdom
    simp only [Set.mem_ofPred_eq] at h1
    unfold obj760 at h1
    rw [Fobj760_eq hl hh, Fobj760_eq hl hh, hqHz, hqHz'] at h1
    have := mul_lt_mul_of_pos_left hz'lt hih
    linarith
  · have hzq : z = γh * P.c qL := by rw [heq]; field_simp
    have hcs : P.c P.qstar < P.c qL := by
      have : z / γl - (γh - γl) / γl * P.c qL = P.c qL := by rw [hzq]; field_simp; ring
      linarith
    have hqs : P.qstar < qL := (P.c_strictMonoOn.lt_iff_lt (Set.mem_Ici.mpr P.qstar_pos.le)
      (Set.mem_Ici.mpr hq0)).mp hcs
    have hdom : (γh * P.c P.qstar, P.qstar) ∈ dom760 P γh := (mem_dom760_iff hh).mpr
      ⟨mul_nonneg hh.le (P.c_nonneg P.qstar_pos.le), P.qstar_pos.le, by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]⟩
    have hqH' : qH760 P γl γh (γh * P.c P.qstar) P.qstar = P.qstar := by
      rw [qH760_eq hl hh]
      simp only [show γl * P.c P.qstar + (γh - γl) * P.c P.qstar ≤ γh * P.c P.qstar by
        linarith, ↓reduceIte]
    have h1 := hmax hdom
    simp only [Set.mem_ofPred_eq] at h1
    unfold obj760 at h1
    rw [Fobj760_eq hl hh, Fobj760_eq hl hh, hqHz, hqH', obj740_eq, obj740_eq] at h1
    have hsL := P.surplus_lt_qstar hq0 hqs.ne'
    have hobj : objL P α γl γh qL < objL P α γl γh P.qstar := by
      unfold objL
      have h5 := mul_lt_mul_of_pos_left hsL hα0
      have h6 : (1 - α) * ((γh - γl) / γl) * P.c P.qstar ≤
          (1 - α) * ((γh - γl) / γl) * P.c qL :=
        mul_le_mul_of_nonneg_left hcs.le (mul_nonneg (by linarith)
          (div_nonneg (by linarith) hl.le))
      linarith
    have h7 := mul_le_mul_of_nonneg_left hobj.le hσ
    have h8 : ih * (γh * P.c P.qstar) < ih * z := by
      rw [hzq]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hcs hh) hih
    nlinarith

/-- Nosal and Rocheteau (2011), p. 191: if the `H`-budget `B` satisfies `0 ≤ B ≤ c(q*)`, then
`c(q(B)) = B` (the take-it-or-leave-it buyer spends all his balances). -/
theorem c_tq_eq {B : ℝ} (hB : 0 ≤ B) (hBs : B ≤ P.c P.qstar) : P.c (tq P B) = B := by
  rcases hBs.lt_or_eq with h | h
  · rw [tq_of_lt h, P.c_cinv hB]
  · rw [tq_of_le h.ge, h]

/-- Nosal and Rocheteau (2011), p. 193 ("the constraint `d_H ≤ m` must be binding"): for `ı̂ > 0`,
at a solution of (7.60) the `H`-state payment is all the buyer's money, `d_H = m` (in real
balances, `φ_t d_H = z`). -/
theorem dH_binds (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh) (hσ : 0 ≤ σ)
    {ih : ℝ} (hih : 0 < ih) {z qL : ℝ} (hp : (z, qL) ∈ dom760 P γh)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (z, qL)) :
    dHof P γh⁻¹ γl⁻¹ z (P.c qL / γh⁻¹) = z := by
  have hh : 0 < γh := hl.trans hlh
  have hb := budget_le_of_isMaxOn hα0 hα1 hl hlh hσ hih hp hmax
  rw [← budget760 hl hh] at hb
  have hB : 0 ≤ budgetH γh⁻¹ γl⁻¹ z (P.c qL / γh⁻¹) :=
    le_trans (mul_nonneg (inv_pos.mpr hh).le hp.1)
      (budgetH_ge (phi_lt hl hlh).le (c_div_mem (inv_pos.mpr hh) hp.1 hp.2).2)
  unfold dHof qHof
  rw [c_tq_eq hB hb]
  unfold budgetH
  field_simp
  ring

/-! ## The first-order condition (7.61) -/

/-- Nosal and Rocheteau (2011), p. 193 ("If the constraint `d_L ≤ m` does not bind, then the
second term on the right side is 0"): at a solution of (7.60) with `c(q_L) < z/γ̄`,
`ı̂/σ = ((1 − α)/γ̲)(u'(q_H)/c'(q_H) − 1)` and the second term of (7.61) vanishes (this is (7.59),
so `q_L = q̂_L`). -/
theorem foc_761_interior (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl < γh) (hσ : 0 < σ) {ih z qL : ℝ} (hp : (z, qL) ∈ dom760 P γh)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (z, qL))
    (hqQ : qL < Qmax P γh⁻¹ z) :
    ih / σ = (1 - α) / γl * (ratio P (qH760 P γl γh z qL) - 1) ∧
      α / γh * (ratio P qL - 1) -
        (1 - α) / γh * ratio P (qH760 P γl γh z qL) * ((γh - γl) / γl) = 0 := by
  have hh : 0 < γh := hl.trans hlh
  have hz := pos_z_of_isMaxOn hl hlh hσ hp hmax
  have hq0 := pos_qL_of_isMaxOn hS hα0 hα1 hl hlh hσ hp hmax
  have hB := budgetH_pos_of_mem (P := P) (inv_pos.mpr hh) (phi_lt hl hlh) hz hp.2
  have hqH : qH760 P γl γh z qL = qHof P γh⁻¹ γl⁻¹ z (P.c qL / γh⁻¹) := rfl
  have hmaxF := isMaxOn_Fobj_of_isMaxOn hσ hmax hz.le
  have hF := (hmaxF.isLocalMax (Icc_mem_nhds hq0 hqQ)).hasDerivAt_eq_zero
    (hasDerivAt_Fobj (α := α) hS hq0 hB)
  rw [Fderiv_eq hS hq0, kappa_eq hl hh] at hF
  have hbr := (mul_eq_zero.mp hF).resolve_left (hS.deriv_c_pos hq0).ne'
  have hb : HasDerivAt (fun t => budgetH γh⁻¹ γl⁻¹ t (P.c qL / γh⁻¹)) γl⁻¹ z := by
    have h := ((hasDerivAt_id z).const_mul γl⁻¹).sub_const ((γl⁻¹ - γh⁻¹) * (P.c qL / γh⁻¹))
    rw [mul_one] at h
    exact h
  have hT := (hasDerivAt_tS_ratio hS hB).comp z hb
  have hf : HasDerivAt (fun t => obj760 P α σ γl γh ih t qL)
      (-ih + σ * ((1 - α) * ((ratio P (qH760 P γl γh z qL) - 1) * γl⁻¹))) z := by
    have h := ((hasDerivAt_id z).const_mul (-ih)).add ((((hT.sub_const
      ((γl⁻¹ - γh⁻¹) * (P.c qL / γh⁻¹))).const_mul (1 - α)).add_const
        (α * P.surplus qL)).const_mul σ)
    convert h using 1
    · rfl
    · rw [mul_one]
      rfl
  have hcl : P.c qL < γh⁻¹ * z :=
    (P.lt_cinv_iff (mul_nonneg (inv_pos.mpr hh).le hz.le) hq0.le).mp hqQ
  have hzz : γh * P.c qL < z := by
    have := mul_lt_mul_of_pos_left hcl hh
    rwa [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at this
  have hloc : IsLocalMax (fun t => obj760 P α σ γl γh ih t qL) z := by
    filter_upwards [Ioi_mem_nhds hzz] with t ht
    have hdom : (t, qL) ∈ dom760 P γh := (mem_dom760_iff hh).mpr
      ⟨by linarith [mul_nonneg hh.le (P.c_nonneg hq0.le), show γh * P.c qL < t from ht],
        hq0.le, by
        dsimp only
        have := mul_lt_mul_of_pos_left (show γh * P.c qL < t from ht) (inv_pos.mpr hh)
        rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul] at this
        exact this.le⟩
    exact hmax hdom
  have h0 := hloc.hasDerivAt_eq_zero hf
  refine ⟨?_, ?_⟩
  · rw [div_eq_iff hσ.ne', div_eq_mul_inv]
    linear_combination -h0
  · rw [hqH]
    linear_combination (1 / γh) * hbr

/-- Nosal and Rocheteau (2011), p. 193, eq. (7.61): at every solution of (7.60) with `ı̂ > 0`,
`ı̂/σ = ((1 − α)/γ̲)(u'(q_H)/c'(q_H) − 1) + (α/γ̄)(u'(q_L)/c'(q_L) − 1)
− ((1 − α)/γ̄)(u'(q_H)/c'(q_H))(γ̄ − γ̲)/γ̲`, whether or not `d_L ≤ m` binds. -/
theorem foc_761 (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh)
    (hσ : 0 < σ) {ih z qL : ℝ} (hp : (z, qL) ∈ dom760 P γh)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (z, qL)) :
    ih / σ = (1 - α) / γl * (ratio P (qH760 P γl γh z qL) - 1) + α / γh * (ratio P qL - 1) -
      (1 - α) / γh * ratio P (qH760 P γl γh z qL) * ((γh - γl) / γl) := by
  have hh : 0 < γh := hl.trans hlh
  rcases hp.2.2.lt_or_eq with hqQ | hqQ
  · obtain ⟨h1, h2⟩ := foc_761_interior hS hα0 hα1 hl hlh hσ hp hmax hqQ
    linarith
  have hz := pos_z_of_isMaxOn hl hlh hσ hp hmax
  have hy : 0 < γh⁻¹ * z := mul_pos (inv_pos.mpr hh) hz
  have hqL : qL = P.cinv (γh⁻¹ * z) := hqQ
  have hEq : ∀ t, 0 ≤ t → obj760 P α σ γl γh ih t (P.cinv (γh⁻¹ * t)) =
      -ih * t + σ * ((1 - α) * (tS P (γh⁻¹ * t) - (γh - γl) / γl * (γh⁻¹ * t)) +
        α * g P (γh⁻¹ * t)) := fun t ht => by
    unfold obj760
    rw [Fobj_diag hl hh ht]
  have hlin : HasDerivAt (fun t => γh⁻¹ * t) γh⁻¹ z := by
    have h := (hasDerivAt_id z).const_mul γh⁻¹
    rw [mul_one] at h
    exact h
  have hT := (hasDerivAt_tS_ratio hS hy).comp z hlin
  have hG := ((hS.hasDerivAt_u_cinv hy).sub (hasDerivAt_id (γh⁻¹ * z))).comp z hlin
  have hHd : HasDerivAt (fun t => -ih * t + σ * ((1 - α) * (tS P (γh⁻¹ * t) -
      (γh - γl) / γl * (γh⁻¹ * t)) + α * g P (γh⁻¹ * t)))
      (-ih + σ * ((1 - α) * ((ratio P (tq P (γh⁻¹ * z)) - 1) * γh⁻¹ - (γh - γl) / γl * γh⁻¹) +
        α * ((deriv P.u (P.cinv (γh⁻¹ * z)) / deriv P.c (P.cinv (γh⁻¹ * z)) - 1) * γh⁻¹))) z := by
    have h := ((hasDerivAt_id z).const_mul (-ih)).add ((((hT.sub
      (hlin.const_mul ((γh - γl) / γl))).const_mul (1 - α)).add (hG.const_mul α)).const_mul σ)
    convert h using 1
    · rfl
    · ring
  have hloc : IsLocalMax (fun t => -ih * t + σ * ((1 - α) * (tS P (γh⁻¹ * t) -
      (γh - γl) / γl * (γh⁻¹ * t)) + α * g P (γh⁻¹ * t))) z := by
    filter_upwards [Ioi_mem_nhds hz] with t ht
    have hdom : (t, P.cinv (γh⁻¹ * t)) ∈ dom760 P γh := (mem_dom760_iff hh).mpr
      ⟨le_of_lt ht, P.cinv_nonneg _, by
        dsimp only; rw [P.c_cinv (mul_nonneg (inv_pos.mpr hh).le (le_of_lt ht))]⟩
    have h1 : obj760 P α σ γl γh ih t (P.cinv (γh⁻¹ * t)) ≤ obj760 P α σ γl γh ih z qL :=
      hmax hdom
    rw [hEq t (le_of_lt ht), hqL, hEq z hz.le] at h1
    exact h1
  have h0 := hloc.hasDerivAt_eq_zero hHd
  have hqH : qH760 P γl γh z qL = tq P (γh⁻¹ * z) := by
    unfold qH760 qHof
    rw [hqL, P.c_cinv hy.le, mul_div_cancel_left₀ z (inv_ne_zero hh.ne')]
    unfold budgetH
    congr 1
    ring
  have hrL : ratio P qL = deriv P.u (P.cinv (γh⁻¹ * z)) / deriv P.c (P.cinv (γh⁻¹ * z)) := by
    rw [hqL]; rfl
  have key : ∀ rH rL : ℝ, (1 - α) / γl * (rH - 1) + α / γh * (rL - 1) -
      (1 - α) / γh * rH * ((γh - γl) / γl) =
      (1 - α) * ((rH - 1) * γh⁻¹ - (γh - γl) / γl * γh⁻¹) + α * ((rL - 1) * γh⁻¹) := by
    intro rH rL
    field_simp
    ring
  rw [hqH, hrL, key, div_eq_iff hσ.ne']
  linear_combination -h0

/-! ## Limits as `ı̂ → 0` -/

/-- Nosal and Rocheteau (2011), p. 193 ("As `ı̂` tends to 0, then `q_H` approaches `q*` and `q_L`
approaches `q̃_L < q*`"): for any choice of solutions of (7.60) at each `ı̂ > 0`, `q_L → q̃_L` (the
(7.41) quantity, `< q*`) and `q_H → q*` as `ı̂ → 0⁺`. -/
theorem tendsto_ihat_zero (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl < γh) (hσ : 0 < σ) (sel : ℝ → ℝ × ℝ)
    (hsel : ∀ ih, 0 < ih → sel ih ∈ dom760 P γh ∧
      IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (sel ih)) :
    Tendsto (fun ih => (sel ih).2) (𝓝[>] 0) (𝓝 (qL740 P α γl γh)) ∧
      Tendsto (fun ih => qH760 P γl γh (sel ih).1 (sel ih).2) (𝓝[>] 0) (𝓝 P.qstar) := by
  have hh : 0 < γh := hl.trans hlh
  set z1 := γl * P.c P.qstar + (γh - γl) * P.c (qL740 P α γl γh) with hz1
  obtain ⟨hd1, _, hv1⟩ := Fobj_at_case1 hS hα0 hα1 hl hlh (le_refl z1)
  have hz10 : 0 ≤ z1 := hd1.1
  have key : ∀ ih, 0 < ih → (1 - α) * P.surplus P.qstar + objL P α γl γh (qL740 P α γl γh) -
      ((1 - α) * P.surplus (qH760 P γl γh (sel ih).1 (sel ih).2) + objL P α γl γh (sel ih).2) ≤
        ih * z1 / σ := by
    intro ih hih
    obtain ⟨hd, hmax⟩ := hsel ih hih
    have h1 : obj760 P α σ γl γh ih z1 (qL740 P α γl γh) ≤
        obj760 P α σ γl γh ih (sel ih).1 (sel ih).2 := hmax hd1
    unfold obj760 at h1
    rw [hv1, Fobj760_eq hl hh, obj740_eq] at h1
    have h2 := mul_nonneg hih.le hd.1
    rw [le_div_iff₀ hσ]
    nlinarith
  have hsmall : ∀ ε, 0 < ε → ∀ᶠ ih in 𝓝[>] (0 : ℝ), 0 < ih ∧ ih * z1 / σ < ε := by
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε * σ / (z1 + 1) by positivity)] with ih hih
    refine ⟨hih.1, ?_⟩
    rw [div_lt_iff₀ hσ]
    have h2 : ih * (z1 + 1) < ε * σ := (lt_div_iff₀ (by linarith)).mp hih.2
    nlinarith [mul_nonneg hih.1.le hz10]
  have hq0 := (ratio_qL740 hS hα0 hα1 hl hlh).2.1
  have hmaxL := isMaxOn_objL hS hα0 hα1 hl hlh
  constructor
  · refine tendsto_of_value (objL_strictConcaveOn (P := P) hα0 hα1.le hl hlh.le) hq0.le hmaxL ?_
      (fun ε hε => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ih (hih : 0 < ih)
      exact (hsel ih hih).1.2.1
    · filter_upwards [hsmall ε hε] with ih hih
      have h1 := key ih hih.1
      have h2 := P.qstar_isMaxOn (Set.mem_Ici.mpr (tq_nonneg (P := P)
        (budgetH γh⁻¹ γl⁻¹ (sel ih).1 (P.c (sel ih).2 / γh⁻¹))))
      simp only [Set.mem_ofPred_eq] at h2
      have h3 : (1 - α) * P.surplus (qH760 P γl γh (sel ih).1 (sel ih).2) ≤
          (1 - α) * P.surplus P.qstar := mul_le_mul_of_nonneg_left h2 (by linarith)
      linarith [hih.2]
  · refine tendsto_of_value P.surplus_strictConcaveOn P.qstar_pos.le P.qstar_isMaxOn
      (Eventually.of_forall (fun ih => tq_nonneg (P := P) _)) (fun ε hε => ?_)
    filter_upwards [hsmall ((1 - α) * ε) (mul_pos (by linarith) hε)] with ih hih
    have h1 := key ih hih.1
    have h2 := hmaxL (Set.mem_Ici.mpr (hsel ih hih.1).1.2.1)
    simp only [Set.mem_ofPred_eq] at h2
    have h3 : (1 - α) * (P.surplus P.qstar - P.surplus (qH760 P γl γh (sel ih).1 (sel ih).2)) <
        (1 - α) * ε := by linarith [hih.2]
    have := lt_of_mul_lt_mul_left h3 (by linarith)
    linarith

/-- Nosal and Rocheteau (2011), p. 193 (omitted in the book): a choice of solutions of (7.60) for
every `ı̂ > 0` exists, so `tendsto_ihat_zero` is not vacuous. -/
theorem exists_selection (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh)
    (hσ : 0 ≤ σ) : ∃ sel : ℝ → ℝ × ℝ, ∀ ih, 0 < ih → sel ih ∈ dom760 P γh ∧
      IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (sel ih) := by
  have h : ∀ ih : ℝ, ∃ p : ℝ × ℝ, 0 < ih → p ∈ dom760 P γh ∧
      IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) p := by
    intro ih
    by_cases hih : 0 < ih
    · obtain ⟨p, hp, hmax⟩ := exists_isMaxOn_760 hα0 hα1 hl hlh hσ hih
      exact ⟨p, fun _ => ⟨hp, hmax⟩⟩
    · exact ⟨0, fun h => absurd h hih⟩
  choose sel hsel using h
  exact ⟨sel, hsel⟩

/-! ## The sign of the inflation–output correlation -/

/-- Nosal and Rocheteau (2011), pp. 186–187: with informed sellers, at every solution of (7.60)
(`ı̂ > 0`) output and payment are lower in the high-inflation state: `q_L ≤ q_H` and
`d_L ≤ d_H = m`. This is the opposite sign to Section 7.2 (informed buyers), where `q_H < q_L`. -/
theorem output_velocity_order (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl) (hlh : γl < γh)
    (hσ : 0 < σ) {ih : ℝ} (hih : 0 < ih) {z qL : ℝ} (hp : (z, qL) ∈ dom760 P γh)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => obj760 P α σ γl γh ih p.1 p.2) (dom760 P γh) (z, qL)) :
    qL ≤ qH760 P γl γh z qL ∧ P.c qL / γh⁻¹ ≤ dHof P γh⁻¹ γl⁻¹ z (P.c qL / γh⁻¹) := by
  have hh : 0 < γh := hl.trans hlh
  have hmaxF := isMaxOn_Fobj_of_isMaxOn hσ hmax hp.1
  have hqs := le_qstar_of_isMaxOn hα0 hα1 (inv_pos.mpr hh) (phi_lt hl hlh) hp.1 hp.2 hmaxF
  refine ⟨le_qHof (inv_pos.mpr hh) (phi_lt hl hlh) hp.1 hp.2 hqs, ?_⟩
  rw [dH_binds hα0 hα1 hl hlh hσ.le hih hp hmax]
  exact (c_div_mem (inv_pos.mpr hh) hp.1 hp.2).2

/-- Nosal and Rocheteau (2011), p. 187 and p. 193: in the limit `ı̂ → 0` the high-inflation
quantity is strictly below the low-inflation one, `q̃_L < q*`, so the negative correlation between
inflation and output is strict (when `γ̲ < γ̄`). -/
theorem limit_qL_lt_qH (hS : P.Smooth) (hα0 : 0 < α) (hα1 : α < 1) (hl : 0 < γl)
    (hlh : γl < γh) : qL740 P α γl γh < P.qstar :=
  (ratio_qL740 hS hα0 hα1 hl hlh).2.2

/-! ## Instances: `u = 2√q`, `c = q` -/

/-- Nosal and Rocheteau (2011), p. 187, (7.41) with `u = 2√q`, `c = q`, `α = 1/2`, `γ̲ = 1`,
`γ̄ = 2`: `q_L = 1/4` (and `q_H = q* = 1`). -/
theorem sqrtLinear_qL740 : qL740 Examples.sqrtLinear (1 / 2) 1 2 = 1 / 4 := by
  unfold qL740
  rw [sqrtLinear_qtilde (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Nosal and Rocheteau (2011), p. 187 and p. 193, at `ı̂ = 0` with `u = 2√q`, `c = q`, `α = 1/2`,
`γ̲ = 1`, `γ̄ = 2`, `σ = 1`: `(z, q_L)` solves (7.60) iff `q_L = 1/4` and `z ≥ 5/4`. -/
theorem sqrtLinear_ihat_zero {z qL : ℝ} (hp : (z, qL) ∈ dom760 Examples.sqrtLinear 2) :
    IsMaxOn (fun p : ℝ × ℝ => obj760 Examples.sqrtLinear (1 / 2) 1 1 2 0 p.1 p.2)
      (dom760 Examples.sqrtLinear 2) (z, qL) ↔ qL = 1 / 4 ∧ 5 / 4 ≤ z := by
  rw [isMaxOn_ihat_zero_iff Examples.sqrtLinear_smooth (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hp, sqrtLinear_qL740, Examples.sqrtLinear_qstar]
  change qL = 1 / 4 ∧ 1 * 1 + (2 - 1) * (1 / 4 : ℝ) ≤ z ↔ qL = 1 / 4 ∧ 5 / 4 ≤ z
  norm_num

/-- Nosal and Rocheteau (2011), p. 193, the limits with `u = 2√q`, `c = q`, `α = 1/2`, `γ̲ = 1`,
`γ̄ = 2`, `σ = 1`: solutions of (7.60) exist for every `ı̂ > 0`, and along any choice of them
`q_L → 1/4` and `q_H → 1` as `ı̂ → 0⁺`. -/
theorem sqrtLinear_tendsto : ∃ sel : ℝ → ℝ × ℝ,
    (∀ ih, 0 < ih → sel ih ∈ dom760 Examples.sqrtLinear 2 ∧
      IsMaxOn (fun p : ℝ × ℝ => obj760 Examples.sqrtLinear (1 / 2) 1 1 2 ih p.1 p.2)
        (dom760 Examples.sqrtLinear 2) (sel ih)) ∧
      Tendsto (fun ih => (sel ih).2) (𝓝[>] 0) (𝓝 (1 / 4)) ∧
      Tendsto (fun ih => qH760 Examples.sqrtLinear 1 2 (sel ih).1 (sel ih).2) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨sel, hsel⟩ := exists_selection (P := Examples.sqrtLinear) (α := 1 / 2) (σ := 1)
    (γl := 1) (γh := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := tendsto_ihat_zero Examples.sqrtLinear_smooth (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) sel hsel
  rw [sqrtLinear_qL740, Examples.sqrtLinear_qstar] at h
  exact ⟨sel, hsel, h⟩

end NosalRocheteau.InformationInflation.ScreeningEquilibrium
