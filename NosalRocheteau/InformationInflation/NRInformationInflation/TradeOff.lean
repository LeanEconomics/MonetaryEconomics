/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRInformationInflation.SignallingEquilibrium

/-!
# The inflation and output trade-off

Nosal and Rocheteau (2011), Chapter 7, Section 7.4 "The Inflation and Output Trade-Off",
pp. 177–184, eqs. (7.30)–(7.31), Fig. 7.5. (Fig. 7.6 is numerical and not formalised.)

Under `DMPrefs.Smooth`, with `0 < γ̲ < γ̄`, `k = γ̲/γ̄`, `α ∈ (0, 1)`, `σ > 0`:

* **Phillips curve and velocity (Fig. 7.5).** In equilibrium (`φ_{t−1} M = γ̄ c(q_L)`) the
  high-inflation state trades `q_L` and spends all money, `d_L = M`; the low-inflation state
  trades `q_H < q_L` and spends `d_H < M` (`phillips_velocity`). With `c(q) = q` the DM prices
  are `d_H/q_H = γ̲/φ_{t−1}` and `d_L/q_L = γ̄/φ_{t−1}` (`linear_prices`, `sqrtLinear_prices`).
* **Comparative statics in `α` (p. 179–180).** `Γ(α, q_L) = ı̂ − rhs(7.28)` (`Gam`) is affine in
  `α` with slope `Γ_α` (`GammaA`, `Gam_affine`, `hasDerivAt_Gam_alpha`) and strictly increasing
  in `q_L` (`Gam_strictMonoOn`). The book's "`Γ_α ≈ 1/γ̲ − 1/γ̄` for `ı̂` close to zero" becomes
  the bound `0 ≤ (1/γ̲ − 1/γ̄) − Γ_α ≤ ı̂/α` at the equilibrium (`GammaA_bound`) and the limit
  `Γ_α → 1/γ̲ − 1/γ̄` as `ı̂ → 0⁺` (`tendsto_GammaA`). The book's `dq_L/dα < 0` becomes a
  derivative-free comparative static: if `ı̂(α₁) < α₁(1/γ̲ − 1/γ̄)` then `q_L(α₂) < q_L(α₁)` for
  every `α₂ ∈ (α₁, 1)` (`qL_strictAnti_alpha`). `q_L → q*` as `ı̂ → 0⁺` (`tendsto_qLeq`).
* **Small `α` with `γ̲ = β` (pp. 180–181).** Then `ı̂ = α(1/β − 1/γ̄) → 0`, `q_L(α) → q*` and
  `q_H(α) → q̃_H = q_H(q*) < q*` (`tendsto_qLa`, `tendsto_qHa`, `qHt_lt_qstar`). The book's
  `dX/dα|_{α≈0⁺}` are right derivatives of the continuous extension at `α = 0`:
  `(q_H(α) − q̃_H)/α → 0` (`tendsto_slope_qHa`), output `Y = σ(α q_L + (1 − α) q_H)` has right
  derivative `σ(q* − q̃_H) > 0` (`tendsto_slope_Y`) and welfare
  `W = σ[α S(q_L) + (1 − α) S(q_H)]` has right derivative `σ[S(q*) − S(q̃_H)] > 0`
  (`tendsto_slope_W`). **Discontinuity at `α = 0`:** at `α = 0` the Friedman rule holds and the
  quantity is `q*` (`alpha_zero_q_eq_qstar`), while `q_H(α) → q̃_H < q*`
  (`discontinuity_at_zero`). Instance: `u = 2√q`, `c = q`, `β = 9/10`, `γ̄ = 11/10`, `σ = 1`
  (`sqrtLinear_slope_Y_pos`).
* **Friedman rule (pp. 183–184).** `R̄ = β⁻¹` with `α ∈ (0, 1)`, `γ̲ < γ̄` forces `γ̲ < β < γ̄`
  (`friedman_rule_gamma`). At `ı̂ = 0`, `q_L = q*` (`qLeq_friedman`) and `q_H` is the smallest
  root of (7.30), with `q_H < q*` (`qH_730`, `qH_730_smallest`); the separating allocation is
  efficient iff `γ̲ = β = γ̄` (7.31) (`efficient_iff_731`).
-/

namespace NosalRocheteau.InformationInflation.TradeOff

open Filter Topology Asymptotics NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.InformationInflation.SeparatingOffer
open NosalRocheteau.InformationInflation.Uninformed
open NosalRocheteau.InformationInflation.SignallingEquilibrium

variable {P : DMPrefs} {σ β α γL γH : ℝ}

/-! ### Phillips curve, velocity and prices -/

/-- Nosal and Rocheteau (2011), p. 177, Fig. 7.5 (T7.14): in equilibrium, with
`φ_{t−1} = γ̄ c(q_L)/M`, `q_L ∈ (0, q*]`, `M > 0`, the separating offers at `m = M` are: in the
high-inflation state (`φ_L = φ_{t−1}/γ̄`) `q = q_L` and `d_L = M` (all money is spent); in the
low-inflation state (`φ_H = φ_{t−1}/γ̲`) `q = q_H < q_L` and `d_H < M`. -/
theorem phillips_velocity (hL : 0 < γL) (hLH : γL < γH) {M q : ℝ} (hM : 0 < M) (hq0 : 0 < q)
    (hq : q ≤ P.qstar) :
    qL P (γH * P.c q / M / γH) M = q ∧ dL P (γH * P.c q / M / γH) M = M ∧
      qH P (γH * P.c q / M / γH) (γH * P.c q / M / γL) M < q ∧
      dH P (γH * P.c q / M / γH) (γH * P.c q / M / γL) M < M := by
  have hH : 0 < γH := hL.trans hLH
  have hc := P.c_pos hq0
  have hφ : 0 < γH * P.c q / M := div_pos (mul_pos hH hc) hM
  have hφL : 0 < γH * P.c q / M / γH := div_pos hφ hH
  have hLH' : γH * P.c q / M / γH < γH * P.c q / M / γL := div_lt_div_of_pos_left hφ hL hLH
  have hz : γH * P.c q / M / γH * M = P.c q := by field_simp
  have hqL : qL P (γH * P.c q / M / γH) M = q := by
    rw [qL, hz]
    exact tq_c ⟨hq0.le, hq⟩
  have hdL : dL P (γH * P.c q / M / γH) M = M := by
    rw [dL, hqL]
    field_simp
  have h1 := qH_mem_Ioo (P := P) hφL hLH' hM
  have h2 := dH_lt_dL (P := P) hφL hLH' hM
  rw [hqL] at h1
  rw [hdL] at h2
  exact ⟨hqL, hdL, h1.2, h2.1⟩

/-- Nosal and Rocheteau (2011), p. 179 (T7.15): with a linear cost `c(q) = q`, the DM prices of
the separating offers are `d_H/q_H = 1/φ_H = γ̲/φ_{t−1}` and `d_L/q_L = 1/φ_L = γ̄/φ_{t−1}`, so
the nominal price is proportional to the money growth rate. -/
theorem linear_prices (hc : ∀ q, 0 ≤ q → P.c q = q) (hL : 0 < γL) (hLH : γL < γH) {φ m : ℝ}
    (hφ : 0 < φ) (hm : 0 < m) :
    dH P (φ / γH) (φ / γL) m / qH P (φ / γH) (φ / γL) m = γL / φ ∧
      dL P (φ / γH) m / qL P (φ / γH) m = γH / φ := by
  have hH : 0 < γH := hL.trans hLH
  have hφL : 0 < φ / γH := div_pos hφ hH
  have hLH' : φ / γH < φ / γL := div_lt_div_of_pos_left hφ hL hLH
  have hqH := (qH_mem_Ioo (P := P) hφL hLH' hm).1
  have hqL := qL_pos (P := P) hφL hm
  constructor
  · rw [dH_eq hφL hLH'.le hm.le, hc _ hqH.le]
    field_simp
  · rw [dL, hc _ hqL.le]
    field_simp

/-- Nosal and Rocheteau (2011), p. 179 (T7.15), instance `u = 2√q`, `c = q`. -/
theorem sqrtLinear_prices (hL : 0 < γL) (hLH : γL < γH) {φ m : ℝ} (hφ : 0 < φ) (hm : 0 < m) :
    dH Examples.sqrtLinear (φ / γH) (φ / γL) m / qH Examples.sqrtLinear (φ / γH) (φ / γL) m =
        γL / φ ∧
      dL Examples.sqrtLinear (φ / γH) m / qL Examples.sqrtLinear (φ / γH) m = γH / φ :=
  linear_prices (fun _ _ => rfl) hL hLH hφ hm

/-! ### The equilibrium condition `Γ(α, q_L) = 0` -/

/-- Nosal and Rocheteau (2011), p. 179: `Γ(α, q_L) = β⁻¹ − ((1 − α)/γ̲ + α/γ̄) − rhs(7.28)`, so
that (7.28) is `Γ(α, q_L) = 0`. -/
noncomputable def Gam (P : DMPrefs) (σ β α γL γH qL : ℝ) : ℝ :=
  ihat β α γL γH - rhs728 P σ α γL γH qL

/-- Nosal and Rocheteau (2011), p. 180: the partial derivative `Γ_α = (1/γ̲ − 1/γ̄)
+ σ[(u'(q_H) − c'(q_H))/(γ̄u'(q_H) − γ̲c'(q_H)) − 1/γ̄](u'(q_L)/c'(q_L) − 1)`. -/
noncomputable def GammaA (P : DMPrefs) (σ γL γH qL : ℝ) : ℝ :=
  (1 / γL - 1 / γH) + σ * ((deriv P.u (qHof P (γL / γH) qL) - deriv P.c (qHof P (γL / γH) qL)) /
    (γH * deriv P.u (qHof P (γL / γH) qL) - γL * deriv P.c (qHof P (γL / γH) qL)) - 1 / γH) *
    (ratio P qL - 1)

/-- Nosal and Rocheteau (2011), p. 180: `Γ` is affine in `α`,
`Γ(α₂, q_L) = Γ(α₁, q_L) + (α₂ − α₁) Γ_α(q_L)`. -/
theorem Gam_affine (α₁ α₂ qL : ℝ) :
    Gam P σ β α₂ γL γH qL = Gam P σ β α₁ γL γH qL + (α₂ - α₁) * GammaA P σ γL γH qL := by
  simp only [Gam, GammaA, ihat, Rbar, rhs728]
  ring

/-- Nosal and Rocheteau (2011), p. 180: `∂Γ/∂α = Γ_α`. -/
theorem hasDerivAt_Gam_alpha (qL α : ℝ) :
    HasDerivAt (fun a => Gam P σ β a γL γH qL) (GammaA P σ γL γH qL) α := by
  have h : (fun a => Gam P σ β a γL γH qL) =
      fun a => Gam P σ β 0 γL γH qL + (a - 0) * GammaA P σ γL γH qL := by
    funext a
    exact Gam_affine 0 a qL
  rw [h]
  have := ((hasDerivAt_id α).sub_const 0).mul_const (GammaA P σ γL γH qL)
  simpa using this.const_add (Gam P σ β 0 γL γH qL)

/-- Nosal and Rocheteau (2011), p. 180: "`Γ` is increasing in `q_L`" (`Γ_{q_L} > 0` in the book):
`Γ(α, ·)` is strictly increasing on `(0, q*]`. -/
theorem Gam_strictMonoOn (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) :
    StrictMonoOn (Gam P σ β α γL γH) (Set.Ioc 0 P.qstar) := by
  intro x hx y hy hxy
  have := rhs728_strictAntiOn hS hσ hα0 hα1 hL hLH hx hy hxy
  simp only [Gam]
  linarith

/-- Nosal and Rocheteau (2011), p. 180: `Γ_α = (1/γ̲ − 1/γ̄) − σ(1 − R(q_H))(u'/c' − 1)/γ̄`. -/
theorem GammaA_eq (hL : 0 < γL) (hLH : γL < γH) (qL : ℝ) :
    GammaA P σ γL γH qL = (1 / γL - 1 / γH) -
      σ * (1 - Rfun P (γL / γH) (qHof P (γL / γH) qL)) / γH * (ratio P qL - 1) := by
  rw [GammaA, bracket_eq hL hLH]
  ring

/-- Nosal and Rocheteau (2011), p. 180, "`Γ_α ≈ 1/γ̲ − 1/γ̄` for `ı̂` close to zero", made exact:
at a root `q_L ∈ (0, q*)` of (7.28) with cost `ı̂ = ih ≥ 0`,
`0 ≤ (1/γ̲ − 1/γ̄) − Γ_α(q_L) ≤ ı̂/α`. -/
theorem GammaA_bound (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) {ih qL : ℝ} (hq : qL ∈ Set.Ioo 0 P.qstar)
    (hroot : ih = rhs728 P σ α γL γH qL) :
    0 ≤ (1 / γL - 1 / γH) - GammaA P σ γL γH qL ∧
      (1 / γL - 1 / γH) - GammaA P σ γL γH qL ≤ ih / α := by
  have hH : 0 < γH := hL.trans hLH
  have hk := k_lt_one hL hLH
  have hI := qHof_mem_Ioo hk ⟨hq.1.le, hq.2.le⟩ hq.1
  have hR0 := Rfun_nonneg hS hk hI.1 (hI.2.le.trans hq.2.le)
  have hR1 := Rfun_lt_one hS hk hI.1 (hI.2.le.trans hq.2.le)
  have hr := one_le_ratio hS hq.1 hq.2.le
  rw [GammaA_eq hL hLH]
  have hge := rhs728_ge hS hσ hα1 hL hLH hq.1 hq.2.le
  rw [← hroot] at hge
  set R := Rfun P (γL / γH) (qHof P (γL / γH) qL)
  constructor
  · have : 0 ≤ σ * (1 - R) / γH * (ratio P qL - 1) :=
      mul_nonneg (div_nonneg (mul_nonneg hσ.le (by linarith)) hH.le) (by linarith)
    linarith
  · have h1 : σ * (1 - R) / γH * (ratio P qL - 1) ≤ σ / γH * (ratio P qL - 1) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      apply div_le_div_of_nonneg_right _ hH.le
      nlinarith
    have h2 : σ / γH * (ratio P qL - 1) ≤ ih / α := by
      rw [le_div_iff₀ hα0]
      have : σ * α / γH * (ratio P qL - 1) = σ / γH * (ratio P qL - 1) * α := by ring
      linarith
    linarith

/-- Nosal and Rocheteau (2011), p. 180: at the equilibrium, `Γ_α > 0` whenever
`ı̂ < α (1/γ̲ − 1/γ̄)`. -/
theorem GammaA_pos (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) {ih qL : ℝ} (hq : qL ∈ Set.Ioo 0 P.qstar)
    (hroot : ih = rhs728 P σ α γL γH qL) (hsmall : ih < α * (1 / γL - 1 / γH)) :
    0 < GammaA P σ γL γH qL := by
  have hb := (GammaA_bound hS hσ hα0 hα1 hL hLH hq hroot).2
  have : ih / α < 1 / γL - 1 / γH := by
    rw [div_lt_iff₀ hα0]
    linarith
  linarith

/-- Nosal and Rocheteau (2011), p. 180, the limit form of "`Γ_α ≈ 1/γ̲ − 1/γ̄` for `ı̂` close to
zero": at the equilibrium `q_L(ı̂)`, `Γ_α → 1/γ̲ − 1/γ̄` as `ı̂ → 0⁺`. -/
theorem tendsto_GammaA (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < γL) (hLH : γL < γH) :
    Tendsto (fun ih => GammaA P σ γL γH (qLeq P σ α γL γH ih)) (𝓝[>] 0)
      (𝓝 (1 / γL - 1 / γH)) := by
  have hup : Tendsto (fun ih : ℝ => (1 / γL - 1 / γH) - ih / α) (𝓝[>] 0)
      (𝓝 (1 / γL - 1 / γH)) := by
    have hc : Continuous (fun ih : ℝ => (1 / γL - 1 / γH) - ih / α) := by fun_prop
    have := hc.tendsto 0
    simp only [zero_div, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hup tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ih (hih : 0 < ih)
    have hs := qLeq_spec (P := P) hS hσ hα0 hα1 hL hLH hih
    have := (GammaA_bound hS hσ hα0 hα1 hL hLH hs.1 hs.2).2
    linarith
  · filter_upwards [self_mem_nhdsWithin] with ih (hih : 0 < ih)
    have hs := qLeq_spec (P := P) hS hσ hα0 hα1 hL hLH hih
    have := (GammaA_bound hS hσ hα0 hα1 hL hLH hs.1 hs.2).1
    linarith

/-- Nosal and Rocheteau (2011), p. 180, `dq_L/dα = −Γ_α/Γ_{q_L} < 0`, derivative-free: if `Γ_α > 0`
at the equilibrium `q_L(α₁)`, then `q_L(α₂) < q_L(α₁)` for every `α₂ ∈ (α₁, 1]` with `ı̂(α₂) > 0`
(`ı̂` and the right side of (7.28) are evaluated at the respective `α`). -/
theorem qL_lt_of_GammaA_pos (hS : P.Smooth) (hσ : 0 < σ) (hL : 0 < γL) (hLH : γL < γH)
    {α₁ α₂ : ℝ} (h1 : 0 < α₁) (h12 : α₁ < α₂) (h2 : α₂ ≤ 1) (hi1 : 0 < ihat β α₁ γL γH)
    (hi2 : 0 < ihat β α₂ γL γH)
    (hG : 0 < GammaA P σ γL γH (qLeq P σ α₁ γL γH (ihat β α₁ γL γH))) :
    qLeq P σ α₂ γL γH (ihat β α₂ γL γH) < qLeq P σ α₁ γL γH (ihat β α₁ γL γH) := by
  set q₁ := qLeq P σ α₁ γL γH (ihat β α₁ γL γH)
  set q₂ := qLeq P σ α₂ γL γH (ihat β α₂ γL γH)
  have hs1 := qLeq_spec (P := P) hS hσ h1 (h12.le.trans h2) hL hLH hi1
  have hs2 := qLeq_spec (P := P) hS hσ (h1.trans h12) h2 hL hLH hi2
  have hG1 : Gam P σ β α₁ γL γH q₁ = 0 := by
    simp only [Gam]
    linarith [hs1.2]
  have hG2 : Gam P σ β α₂ γL γH q₂ = 0 := by
    simp only [Gam]
    linarith [hs2.2]
  have hpos : 0 < Gam P σ β α₂ γL γH q₁ := by
    rw [Gam_affine α₁ α₂ q₁, hG1, zero_add]
    exact mul_pos (by linarith) hG
  by_contra hle
  have := (Gam_strictMonoOn (β := β) hS hσ (h1.trans h12) h2 hL hLH).monotoneOn
    ⟨hs1.1.1, hs1.1.2.le⟩ ⟨hs2.1.1, hs2.1.2.le⟩ (not_lt.mp hle)
  linarith

/-- Nosal and Rocheteau (2011), p. 180, `ı̂` is strictly increasing in `α` (`1/γ̄ < 1/γ̲`). -/
theorem ihat_strictMono (hL : 0 < γL) (hLH : γL < γH) :
    StrictMono (fun a => ihat β a γL γH) := by
  intro a b hab
  have hinv : 1 / γH < 1 / γL := one_div_lt_one_div_of_lt hL hLH
  simp only [ihat, Rbar]
  rw [div_eq_mul_one_div (1 - a), div_eq_mul_one_div a, div_eq_mul_one_div (1 - b),
    div_eq_mul_one_div b]
  nlinarith

/-- Nosal and Rocheteau (2011), p. 180, "for `ı̂` close to zero, an increase in `α` reduces the
value of money and the output in all states", made exact: if `0 < ı̂(α₁) < α₁(1/γ̲ − 1/γ̄)` then
`q_L(α₂) < q_L(α₁)` for every `α₂ ∈ (α₁, 1]`. -/
theorem qL_strictAnti_alpha (hS : P.Smooth) (hσ : 0 < σ) (hL : 0 < γL) (hLH : γL < γH)
    {α₁ α₂ : ℝ} (h1 : 0 < α₁) (h12 : α₁ < α₂) (h2 : α₂ ≤ 1) (hi1 : 0 < ihat β α₁ γL γH)
    (hsmall : ihat β α₁ γL γH < α₁ * (1 / γL - 1 / γH)) :
    qLeq P σ α₂ γL γH (ihat β α₂ γL γH) < qLeq P σ α₁ γL γH (ihat β α₁ γL γH) := by
  have hi2 : 0 < ihat β α₂ γL γH := hi1.trans (ihat_strictMono hL hLH h12)
  have hs1 := qLeq_spec (P := P) hS hσ h1 (h12.le.trans h2) hL hLH hi1
  exact qL_lt_of_GammaA_pos hS hσ hL hLH h1 h12 h2 hi1 hi2
    (GammaA_pos hS hσ h1 (h12.le.trans h2) hL hLH hs1.1 hs1.2 hsmall)

/-! ### `q_L → q*` as `ı̂ → 0⁺` -/

/-- Nosal and Rocheteau (2011), p. 180: if `q(x) ∈ (0, q*]` and `u'(q(x))/c'(q(x)) → 1`, then
`q(x) → q*` (`u'/c'` is strictly decreasing with value `1` only at `q*`). -/
theorem tendsto_qstar_of_ratio (hS : P.Smooth) {ι : Type*} {l : Filter ι} {q : ι → ℝ}
    (hq : ∀ᶠ x in l, q x ∈ Set.Ioc 0 P.qstar) (hr : Tendsto (fun x => ratio P (q x)) l (𝓝 1)) :
    Tendsto q l (𝓝 P.qstar) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · set a' := max a (P.qstar / 2)
    have ha'0 : 0 < a' := lt_max_of_lt_right (half_pos P.qstar_pos)
    have ha's : a' < P.qstar := max_lt ha (half_lt_self P.qstar_pos)
    have h1 : 1 < ratio P a' := one_lt_ratio hS ha'0 ha's
    filter_upwards [hq, hr.eventually (gt_mem_nhds h1)] with x hx hx2
    refine lt_of_le_of_lt (le_max_left a (P.qstar / 2)) ?_
    by_contra hle
    have := (ratio_strictAntiOn hS).antitoneOn hx.1 ha'0 (not_lt.mp hle)
    linarith
  · filter_upwards [hq] with x hx
    exact hx.2.trans_lt hb

/-- Nosal and Rocheteau (2011), p. 180, from (7.28): at a root `q_L ∈ (0, q*)` with cost `ı̂`,
`u'(q_L)/c'(q_L) − 1 ≤ ı̂ γ̄/(σ R₀)`, `R₀ = R(q_H(q*)) > 0`, uniformly in `α ≥ 0`. -/
theorem ratio_sub_one_le (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 ≤ α)
    (hL : 0 < γL) (hLH : γL < γH) {ih qL : ℝ} (hq : qL ∈ Set.Ioo 0 P.qstar)
    (hroot : ih = rhs728 P σ α γL γH qL) :
    ratio P qL - 1 ≤ ih * γH / (σ * Rfun P (γL / γH) (qHof P (γL / γH) P.qstar)) := by
  have hH : 0 < γH := hL.trans hLH
  have hk := k_lt_one hL hLH
  have hIs := qHof_mem_Ioo hk ⟨P.qstar_pos.le, le_rfl⟩ P.qstar_pos
  have hI := qHof_mem_Ioo hk ⟨hq.1.le, hq.2.le⟩ hq.1
  have hR0 := Rfun_pos hS hk hIs.1 hIs.2
  have hmono : qHof P (γL / γH) qL ≤ qHof P (γL / γH) P.qstar :=
    (qHof_strictMonoOn hk.le).monotoneOn ⟨hq.1.le, hq.2.le⟩ ⟨P.qstar_pos.le, le_rfl⟩ hq.2.le
  have hRle : Rfun P (γL / γH) (qHof P (γL / γH) P.qstar) ≤
      Rfun P (γL / γH) (qHof P (γL / γH) qL) :=
    Rfun_antitoneOn hS hk ⟨hI.1, hI.2.le.trans hq.2.le⟩ ⟨hIs.1, hIs.2.le⟩ hmono
  have hR1 := Rfun_lt_one hS hk hI.1 (hI.2.le.trans hq.2.le)
  have hr := one_le_ratio hS hq.1 hq.2.le
  rw [rhs728_eq hL hLH] at hroot
  rw [le_div_iff₀ (mul_pos hσ hR0)]
  set R := Rfun P (γL / γH) (qHof P (γL / γH) qL)
  set R0 := Rfun P (γL / γH) (qHof P (γL / γH) P.qstar)
  have h1 : R0 ≤ (1 - α) * R + α := by nlinarith
  have h2 : ih * γH = σ * ((1 - α) * R + α) * (ratio P qL - 1) := by
    rw [hroot]
    field_simp
  rw [h2]
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hσ.le (by linarith : 0 ≤ ratio P qL - 1))
  nlinarith

/-- Nosal and Rocheteau (2011), p. 184: "from (7.28) the quantity traded in the high-inflation
state approaches the first-best level `q*` as `ı̂` approaches zero": `q_L(ı̂) → q*` as `ı̂ → 0⁺`. -/
theorem tendsto_qLeq (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) : Tendsto (qLeq P σ α γL γH) (𝓝[>] 0) (𝓝 P.qstar) := by
  have hk := k_lt_one hL hLH
  have hIs := qHof_mem_Ioo hk ⟨P.qstar_pos.le, le_rfl⟩ P.qstar_pos
  have hR0 := Rfun_pos hS hk hIs.1 hIs.2
  refine tendsto_qstar_of_ratio hS ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ih (hih : 0 < ih)
    have hs := qLeq_spec (P := P) hS hσ hα0 hα1 hL hLH hih
    exact ⟨hs.1.1, hs.1.2.le⟩
  · have hup : Tendsto (fun ih : ℝ => 1 + ih * γH / (σ * Rfun P (γL / γH)
        (qHof P (γL / γH) P.qstar))) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun ih : ℝ => 1 + ih * γH / (σ * Rfun P (γL / γH)
          (qHof P (γL / γH) P.qstar))) := by fun_prop
      have := hc.tendsto 0
      simp only [zero_mul, zero_div, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ih (hih : 0 < ih)
      have hs := qLeq_spec (P := P) hS hσ hα0 hα1 hL hLH hih
      exact one_le_ratio hS hs.1.1 hs.1.2.le
    · filter_upwards [self_mem_nhdsWithin] with ih (hih : 0 < ih)
      have hs := qLeq_spec (P := P) hS hσ hα0 hα1 hL hLH hih
      have := ratio_sub_one_le hS hσ hα0.le hL hLH hs.1 hs.2
      linarith

/-! ### The Friedman rule, (7.30)–(7.31) -/

/-- Nosal and Rocheteau (2011), p. 184 (T7.19): at the Friedman rule `R̄ = β⁻¹`, with
`α ∈ (0, 1)` and `0 < γ̲ < γ̄`, `γ̲ < β < γ̄`. -/
theorem friedman_rule_gamma (hβ : 0 < β) (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < γL)
    (hLH : γL < γH) (hFR : Rbar α γL γH = β⁻¹) : γL < β ∧ β < γH := by
  have hH : 0 < γH := hL.trans hLH
  have h := Rbar_mem_Ioo hα0 hα1 hL hLH
  rw [hFR] at h
  constructor
  · have := h.2
    rw [← one_div, one_div_lt_one_div hβ hL] at this
    exact this
  · have := h.1
    rw [← one_div, one_div_lt_one_div hH hβ] at this
    exact this

/-- Nosal and Rocheteau (2011), p. 184: at `ı̂ = 0` the equilibrium L quantity is `q*`, the unique
maximiser of (7.27). -/
theorem qLeq_friedman (hS : P.Smooth) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < γL)
    (hLH : γL < γH) :
    qLeq P σ α γL γH 0 = P.qstar ∧
      IsMaxOn (obj727 P σ α γL γH 0) (Set.Icc 0 P.qstar) (qLeq P σ α γL γH 0) := by
  have h := qLeq_of_nonpos (P := P) hS hσ hα0 hα1 hL hLH le_rfl
  refine ⟨h, ?_⟩
  rw [h]
  exact (obj727_isMaxOn_zero_iff hσ hα0 hα1 hL hLH ⟨P.qstar_pos.le, le_rfl⟩).mpr rfl

/-- Nosal and Rocheteau (2011), (7.30), p. 184 (T7.20): at the Friedman rule `q_H = q_H(q*)`
solves `u(q_H) − (γ̲/γ̄) c(q_H) = u(q*) − c(q*)` and `q_H < q*` (for `γ̲ < γ̄`). -/
theorem qH_730 (hL : 0 < γL) (hLH : γL < γH) :
    P.u (qHof P (γL / γH) P.qstar) - γL / γH * P.c (qHof P (γL / γH) P.qstar) =
        P.u P.qstar - P.c P.qstar ∧
      qHof P (γL / γH) P.qstar ∈ Set.Ioo 0 P.qstar := by
  have hk := k_lt_one hL hLH
  exact ⟨lhs717_qHof hk.le ⟨P.qstar_pos.le, le_rfl⟩,
    qHof_mem_Ioo hk ⟨P.qstar_pos.le, le_rfl⟩ P.qstar_pos⟩

/-- Nosal and Rocheteau (2011), (7.30), p. 184: `q_H(q*)` is the smallest nonnegative solution of
(7.30). -/
theorem qH_730_smallest (hL : 0 < γL) (hLH : γL < γH) {q : ℝ} (hq : 0 ≤ q)
    (h : P.u q - γL / γH * P.c q = P.u P.qstar - P.c P.qstar) :
    qHof P (γL / γH) P.qstar ≤ q :=
  qHof_le_of_root (k_lt_one hL hLH).le ⟨P.qstar_pos.le, le_rfl⟩ hq h

/-- Nosal and Rocheteau (2011), (7.31), p. 184 (T7.20): at the Friedman rule `R̄ = β⁻¹`, with
`0 < γ̲ ≤ γ̄`, the separating allocation `(q_L, q_H) = (q*, q_H(q*))` is
efficient, `q_H(q*) = q*`, iff `γ̲ = β = γ̄`. -/
theorem efficient_iff_731 (hβ : 0 < β) (hL : 0 < γL)
    (hLH : γL ≤ γH) (hFR : Rbar α γL γH = β⁻¹) :
    qHof P (γL / γH) P.qstar = P.qstar ↔ γL = β ∧ γH = β := by
  constructor
  · intro h
    rcases hLH.lt_or_eq with hlt | heq
    · exact absurd h (qH_730 (P := P) hL hlt).2.2.ne
    · subst heq
      have hR : Rbar α γL γL = 1 / γL := by
        unfold Rbar
        field_simp
        ring
      rw [hR, one_div] at hFR
      have := inv_injective hFR
      exact ⟨this, this⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, div_self hβ.ne']
    exact qHof_one ⟨P.qstar_pos.le, le_rfl⟩

/-! ### Small `α` with `γ̲ = β`: right derivatives and the discontinuity at `α = 0` -/

/-- Nosal and Rocheteau (2011), p. 180: a function of `α > 0` whose difference quotient
`(f(α) − c)/α` tends to `L` as `α → 0⁺` has, once extended by `c` at `α = 0`, the right
derivative `L` at `0` (the meaning of the book's `dX/dα|_{α≈0⁺}`). -/
theorem hasDerivWithinAt_update {f : ℝ → ℝ} {c L : ℝ}
    (h : Tendsto (fun a => (f a - c) / a) (𝓝[>] 0) (𝓝 L)) :
    HasDerivWithinAt (Function.update f 0 c) L (Set.Ioi 0) 0 := by
  have h0 : (0 : ℝ) ∉ Set.Ioi 0 := fun h => lt_irrefl (0 : ℝ) (Set.mem_Ioi.mp h)
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self h0]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  rw [slope_def_field, Function.update_of_ne ha.ne', Function.update_self, sub_zero]

/-- Nosal and Rocheteau (2011), p. 180: with `γ̲ = β`, `ı̂ = α (1/β − 1/γ̄)`. -/
theorem ihat_beta (hβ : 0 < β) (α γH : ℝ) : ihat β α β γH = α * (1 / β - 1 / γH) := by
  simp only [ihat, Rbar]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 180: the equilibrium L quantity as a function of `α` when
`γ̲ = β`. -/
noncomputable def qLa (P : DMPrefs) (σ β γH α : ℝ) : ℝ := qLeq P σ α β γH (ihat β α β γH)

/-- Nosal and Rocheteau (2011), p. 180: the equilibrium H quantity as a function of `α` when
`γ̲ = β`. -/
noncomputable def qHa (P : DMPrefs) (σ β γH α : ℝ) : ℝ := qHof P (β / γH) (qLa P σ β γH α)

/-- Nosal and Rocheteau (2011), p. 180 and (7.30), p. 184: the limit `q̃_H = q_H(q*)` of the H
quantity as `α → 0⁺`. -/
noncomputable def qHt (P : DMPrefs) (β γH : ℝ) : ℝ := qHof P (β / γH) P.qstar

/-- Nosal and Rocheteau (2011), p. 180: expected DM output `Y = σ[α q_L + (1 − α) q_H]`. -/
noncomputable def Ya (P : DMPrefs) (σ β γH α : ℝ) : ℝ :=
  σ * (α * qLa P σ β γH α + (1 - α) * qHa P σ β γH α)

/-- Nosal and Rocheteau (2011), p. 181: welfare `W = σ[α S(q_L) + (1 − α) S(q_H)]`. -/
noncomputable def Wa (P : DMPrefs) (σ β γH α : ℝ) : ℝ :=
  σ * (α * P.surplus (qLa P σ β γH α) + (1 - α) * P.surplus (qHa P σ β γH α))

/-- Nosal and Rocheteau (2011), p. 180: for `α ∈ (0, 1]`, `γ̲ = β < γ̄`, `q_L(α) ∈ (0, q*)` solves
(7.28) with `ı̂ = α(1/β − 1/γ̄) > 0`. -/
theorem qLa_spec (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    qLa P σ β γH α ∈ Set.Ioo 0 P.qstar ∧
      ihat β α β γH = rhs728 P σ α β γH (qLa P σ β γH α) := by
  have hH : 0 < γH := hβ.trans hβH
  have hi : 0 < ihat β α β γH := by
    rw [ihat_beta hβ]
    exact mul_pos hα0 (sub_pos.mpr (one_div_lt_one_div_of_lt hβ hβH))
  exact qLeq_spec hS hσ hα0 hα1 hβ hβH hi

/-- Nosal and Rocheteau (2011), p. 184: `q̃_H ∈ (0, q*)` for `β < γ̄`. -/
theorem qHt_lt_qstar (hβ : 0 < β) (hβH : β < γH) : qHt P β γH ∈ Set.Ioo 0 P.qstar :=
  (qH_730 hβ hβH).2

/-- Nosal and Rocheteau (2011), p. 180: `u'(q_L(α))/c'(q_L(α)) − 1 ≤ α C` with
`C = (1/β − 1/γ̄) γ̄/(σ R(q̃_H))`, for `α ∈ (0, 1]`. -/
theorem ratio_qLa_le (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    ratio P (qLa P σ β γH α) - 1 ≤
      α * ((1 / β - 1 / γH) * γH / (σ * Rfun P (β / γH) (qHt P β γH))) := by
  have hs := qLa_spec (P := P) hS hσ hβ hβH hα0 hα1
  have := ratio_sub_one_le hS hσ hα0.le hβ hβH hs.1 hs.2
  rw [ihat_beta hβ] at this
  rw [qHt]
  calc ratio P (qLa P σ β γH α) - 1
      ≤ α * (1 / β - 1 / γH) * γH / (σ * Rfun P (β / γH) (qHof P (β / γH) P.qstar)) := this
    _ = _ := by ring

/-- Nosal and Rocheteau (2011), p. 180: with `γ̲ = β`, `q_L(α) → q*` as `α → 0⁺`. -/
theorem tendsto_qLa (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    Tendsto (qLa P σ β γH) (𝓝[>] 0) (𝓝 P.qstar) := by
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  refine tendsto_qstar_of_ratio hS ?_ ?_
  · filter_upwards [hev] with a ha
    have hs := qLa_spec (P := P) hS hσ hβ hβH ha.1 ha.2.le
    exact ⟨hs.1.1, hs.1.2.le⟩
  · set C := (1 / β - 1 / γH) * γH / (σ * Rfun P (β / γH) (qHt P β γH))
    have hup : Tendsto (fun a : ℝ => 1 + a * C) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun a : ℝ => 1 + a * C) := by fun_prop
      have := hc.tendsto 0
      simp only [zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hev] with a ha
      have hs := qLa_spec (P := P) hS hσ hβ hβH ha.1 ha.2.le
      exact one_le_ratio hS hs.1.1 hs.1.2.le
    · filter_upwards [hev] with a ha
      have := ratio_qLa_le (P := P) hS hσ hβ hβH ha.1 ha.2.le
      linarith

/-- Nosal and Rocheteau (2011), p. 181: with `γ̲ = β`, `q_H(α) → q̃_H` as `α → 0⁺`. -/
theorem tendsto_qHa (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    Tendsto (qHa P σ β γH) (𝓝[>] 0) (𝓝 (qHt P β γH)) :=
  ((hasDerivAt_qHof hS (k_lt_one hβ hβH) P.qstar_pos le_rfl).continuousAt.tendsto).comp
    (tendsto_qLa hS hσ hβ hβH)

/-- Nosal and Rocheteau (2011), p. 180, "a change in `α` only has a second-order effect on the
buyer's surplus in the L-state": `0 ≤ S(q*) − S(q_L(α)) ≤ c'(q*) α C (q* − q_L(α))`. -/
theorem surplus_gap_le (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    0 ≤ P.surplus P.qstar - P.surplus (qLa P σ β γH α) ∧
      P.surplus P.qstar - P.surplus (qLa P σ β γH α) ≤
        deriv P.c P.qstar * (α * ((1 / β - 1 / γH) * γH / (σ * Rfun P (β / γH) (qHt P β γH)))) *
          (P.qstar - qLa P σ β γH α) := by
  have hs := qLa_spec (P := P) hS hσ hβ hβH hα0 hα1
  set q := qLa P σ β γH α
  have hq0 := hs.1.1
  have hqs := hs.1.2
  refine ⟨sub_nonneg.mpr (P.qstar_isMaxOn (Set.mem_Ici.mpr hq0.le)), ?_⟩
  have hconc := P.surplus_strictConcaveOn.concaveOn
  have hsl := hconc.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hq0.le)
    (Set.mem_Ici.mpr P.qstar_pos.le) hqs (hasDerivAt_SL hS hq0)
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hqs)] at hsl
  have hd : deriv P.u q - deriv P.c q ≤
      deriv P.c P.qstar * (α * ((1 / β - 1 / γH) * γH / (σ * Rfun P (β / γH) (qHt P β γH)))) := by
    rw [deriv_sub_eq hS hq0]
    have h1 := ratio_qLa_le (P := P) hS hσ hβ hβH hα0 hα1
    have h2 := hS.deriv_c_mono hq0 hqs.le
    have h3 := hS.deriv_c_pos hq0
    have h4 := one_le_ratio hS hq0 hqs.le
    calc deriv P.c q * (ratio P q - 1) ≤ deriv P.c P.qstar * (ratio P q - 1) :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (h3.le.trans h2)
  have := mul_le_mul_of_nonneg_right hd (sub_pos.mpr hqs).le
  linarith

/-- Nosal and Rocheteau (2011), p. 180: `(S(q_L(α)) − S(q*))/α → 0` as `α → 0⁺`. -/
theorem tendsto_slope_SL (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    Tendsto (fun a => (P.surplus (qLa P σ β γH a) - P.surplus P.qstar) / a) (𝓝[>] 0) (𝓝 0) := by
  set C := (1 / β - 1 / γH) * γH / (σ * Rfun P (β / γH) (qHt P β γH))
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  have hlow : Tendsto (fun a => -(deriv P.c P.qstar * C * (P.qstar - qLa P σ β γH a))) (𝓝[>] 0)
      (𝓝 0) := by
    have := ((tendsto_qLa (P := P) hS hσ hβ hβH).const_sub P.qstar).const_mul
      (deriv P.c P.qstar * C)
    rw [sub_self, mul_zero] at this
    simpa using this.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with a ha
    have h := (surplus_gap_le (P := P) hS hσ hβ hβH ha.1 ha.2.le).2
    rw [le_div_iff₀ ha.1]
    nlinarith
  · filter_upwards [hev] with a ha
    have h := (surplus_gap_le (P := P) hS hσ hβ hβH ha.1 ha.2.le).1
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) ha.1.le

/-- Nosal and Rocheteau (2011), p. 180: `S(q_L(α)) − S(q*) = o(α)` as `α → 0⁺`. -/
theorem surplus_qLa_isLittleO (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    (fun a => P.surplus (qLa P σ β γH a) - P.surplus P.qstar) =o[𝓝[>] 0] fun a => a := by
  rw [isLittleO_iff_tendsto']
  · exact tendsto_slope_SL hS hσ hβ hβH
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a) h0
    exact absurd h0 ha.ne'

/-- Nosal and Rocheteau (2011), p. 180: "`dq_H/dα|_{α≈0⁺} = 0`": `(q_H(α) − q̃_H)/α → 0` as
`α → 0⁺`, i.e. `q_H` extended by `q̃_H` at `0` has right derivative `0`. -/
theorem tendsto_slope_qHa (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    Tendsto (fun a => (qHa P σ β γH a - qHt P β γH) / a) (𝓝[>] 0) (𝓝 0) := by
  have hk := k_lt_one hβ hβH
  have hd := hasDerivAt_hinv hS hk (surplus_mem_Ioo (P := P) hk P.qstar_pos le_rfl)
  have hS' : Tendsto (fun a => P.surplus (qLa P σ β γH a)) (𝓝[>] 0) (𝓝 (P.surplus P.qstar)) :=
    (hasDerivAt_SL hS P.qstar_pos).continuousAt.tendsto.comp (tendsto_qLa hS hσ hβ hβH)
  have hO := hd.isBigO_sub.comp_tendsto hS'
  have ho := hO.trans_isLittleO (surplus_qLa_isLittleO hS hσ hβ hβH)
  exact ho.tendsto_div_nhds_zero

/-- Nosal and Rocheteau (2011), p. 181: `(S(q_H(α)) − S(q̃_H))/α → 0` as `α → 0⁺`. -/
theorem tendsto_slope_SH (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    Tendsto (fun a => (P.surplus (qHa P σ β γH a) - P.surplus (qHt P β γH)) / a) (𝓝[>] 0)
      (𝓝 0) := by
  have ht := (qHt_lt_qstar (P := P) hβ hβH).1
  have hO := (hasDerivAt_SL hS ht).isBigO_sub.comp_tendsto (tendsto_qHa hS hσ hβ hβH)
  have hlo : (fun a => qHa P σ β γH a - qHt P β γH) =o[𝓝[>] 0] fun a => a := by
    rw [isLittleO_iff_tendsto']
    · exact tendsto_slope_qHa hS hσ hβ hβH
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a) h0
      exact absurd h0 ha.ne'
  exact (hO.trans_isLittleO hlo).tendsto_div_nhds_zero

/-- Nosal and Rocheteau (2011), p. 180 (T7.17): "`dY/dα|_{α≈0⁺} = σ(q_L − q_H) > 0`": with
`γ̲ = β < γ̄`, `(Y(α) − σ q̃_H)/α → σ(q* − q̃_H) > 0` as `α → 0⁺`. -/
theorem tendsto_slope_Y (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    Tendsto (fun a => (Ya P σ β γH a - σ * qHt P β γH) / a) (𝓝[>] 0)
        (𝓝 (σ * (P.qstar - qHt P β γH))) ∧
      0 < σ * (P.qstar - qHt P β γH) := by
  refine ⟨?_, mul_pos hσ (sub_pos.mpr (qHt_lt_qstar hβ hβH).2)⟩
  have h1 := (tendsto_qLa (P := P) hS hσ hβ hβH).sub_const (qHt P β γH)
  have h2 : Tendsto (fun a : ℝ => 1 - a) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun a : ℝ => 1 - a) := by fun_prop
    have := hc.tendsto 0
    simp only [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := (h1.add (h2.mul (tendsto_slope_qHa hS hσ hβ hβH))).const_mul σ
  rw [one_mul, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  simp only [Ya]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 181 (T7.17): "`dW/dα|_{α≈0⁺} = σ[S(q_L) − S(q_H)] > 0`": with
`γ̲ = β < γ̄`, `(W(α) − σ S(q̃_H))/α → σ(S(q*) − S(q̃_H)) > 0` as `α → 0⁺`. -/
theorem tendsto_slope_W (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    Tendsto (fun a => (Wa P σ β γH a - σ * P.surplus (qHt P β γH)) / a) (𝓝[>] 0)
        (𝓝 (σ * (P.surplus P.qstar - P.surplus (qHt P β γH)))) ∧
      0 < σ * (P.surplus P.qstar - P.surplus (qHt P β γH)) := by
  have ht := qHt_lt_qstar (P := P) hβ hβH
  refine ⟨?_, mul_pos hσ (sub_pos.mpr (P.surplus_strictMonoOn ⟨ht.1.le, ht.2.le⟩
    ⟨P.qstar_pos.le, le_rfl⟩ ht.2))⟩
  have hSL : Tendsto (fun a => P.surplus (qLa P σ β γH a)) (𝓝[>] 0) (𝓝 (P.surplus P.qstar)) :=
    (hasDerivAt_SL hS P.qstar_pos).continuousAt.tendsto.comp (tendsto_qLa hS hσ hβ hβH)
  have h1 := hSL.sub_const (P.surplus (qHt P β γH))
  have h2 : Tendsto (fun a : ℝ => 1 - a) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun a : ℝ => 1 - a) := by fun_prop
    have := hc.tendsto 0
    simp only [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := (h1.add (h2.mul (tendsto_slope_SH hS hσ hβ hβH))).const_mul σ
  rw [one_mul, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  simp only [Wa]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), pp. 180–181 (T7.17), as one-sided derivatives: extending `Y`
and `W` at `α = 0` by their limits, the right derivatives at `0` are `σ(q* − q̃_H) > 0` and
`σ(S(q*) − S(q̃_H)) > 0`. -/
theorem hasDerivWithinAt_Y_W (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    HasDerivWithinAt (Function.update (Ya P σ β γH) 0 (σ * qHt P β γH))
        (σ * (P.qstar - qHt P β γH)) (Set.Ioi 0) 0 ∧
      HasDerivWithinAt (Function.update (Wa P σ β γH) 0 (σ * P.surplus (qHt P β γH)))
        (σ * (P.surplus P.qstar - P.surplus (qHt P β γH))) (Set.Ioi 0) 0 :=
  ⟨hasDerivWithinAt_update (tendsto_slope_Y hS hσ hβ hβH).1,
    hasDerivWithinAt_update (tendsto_slope_W hS hσ hβ hβH).1⟩

/-- Nosal and Rocheteau (2011), p. 181: at `α = 0` the money growth rate is deterministic,
`γ = γ̲ = β`, the Friedman rule holds (`R̄ = β⁻¹`) and every solution of the buyer's problem
(7.3) trades `q*`. -/
theorem alpha_zero_q_eq_qstar (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) {φ m : ℝ} (hφ : 0 < φ)
    (hm0 : 0 ≤ m) (hm : IsMaxOn (obj73 P β σ φ (Rbar 0 β γH * φ)) (Set.Ici 0) m) :
    Rbar 0 β γH = β⁻¹ ∧ tq P (Rbar 0 β γH * φ * m) = P.qstar := by
  have hR : Rbar 0 β γH = β⁻¹ := by
    simp only [Rbar, sub_zero, zero_div, add_zero, one_div]
  have hRp : 0 < Rbar 0 β γH := by
    rw [hR]
    exact inv_pos.mpr hβ
  exact ⟨hR, (uninformed_q_eq_qstar_iff hS hβ hσ hRp hφ hm0 hm).mpr hR⟩

/-- Nosal and Rocheteau (2011), p. 181 (T7.18): "the allocations and output levels are not
continuous at `α = 0`": with `γ̲ = β < γ̄`, `q_H(α) → q̃_H < q*` as `α → 0⁺`, whereas at `α = 0`
the quantity is `q*` (`alpha_zero_q_eq_qstar`); in particular `q_H(α) ↛ q*`. -/
theorem discontinuity_at_zero (hS : P.Smooth) (hσ : 0 < σ) (hβ : 0 < β) (hβH : β < γH) :
    Tendsto (qHa P σ β γH) (𝓝[>] 0) (𝓝 (qHt P β γH)) ∧ qHt P β γH < P.qstar ∧
      ¬ Tendsto (qHa P σ β γH) (𝓝[>] 0) (𝓝 P.qstar) := by
  have h := tendsto_qHa (P := P) hS hσ hβ hβH
  have hlt := (qHt_lt_qstar (P := P) hβ hβH).2
  exact ⟨h, hlt, fun h' => hlt.ne (tendsto_nhds_unique h h')⟩

/-- Nosal and Rocheteau (2011), pp. 180–182, instance `u = 2√q`, `c = q`, `σ = 1`, `β = γ̲ = 9/10`,
`γ̄ = 11/10` (Fig. 7.6): output rises with `α` at `α = 0⁺`. -/
theorem sqrtLinear_slope_Y_pos :
    Tendsto (fun a => (Ya Examples.sqrtLinear 1 (9 / 10) (11 / 10) a -
        1 * qHt Examples.sqrtLinear (9 / 10) (11 / 10)) / a) (𝓝[>] 0)
        (𝓝 (1 * (Examples.sqrtLinear.qstar - qHt Examples.sqrtLinear (9 / 10) (11 / 10)))) ∧
      0 < 1 * (Examples.sqrtLinear.qstar - qHt Examples.sqrtLinear (9 / 10) (11 / 10)) :=
  tendsto_slope_Y Examples.sqrtLinear_smooth one_pos (by norm_num) (by norm_num)

end NosalRocheteau.InformationInflation.TradeOff
