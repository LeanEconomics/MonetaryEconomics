/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.Equilibrium
import NREnvironment.Env

/-!
# Steady-state equilibria

Nosal and Rocheteau (2011), Chapter 4, Section 4.1.1, pp. 69–71, eqs. (4.17)–(4.18) (T4.7).

With `r = (1 − β)/β > 0` (`Env.rate`), the monetary steady state is characterised by (4.17),
`u'(q^ss)/c'(q^ss) = 1 + r/σ`: the left side is strictly decreasing (`ratio_strictAntiOn`), tends
to `∞` as `q → 0⁺` (`tendsto_ratio_atTop`) and equals `1` at `q*` (`ratio_qstar`), so `q^ss`
(`qss`, the money-demand quantity at `i = r`) is the unique positive root and lies in `(0, q*)`
(`existsUnique_qss`, `qss_mem`): output is inefficiently low. It is strictly increasing in `σ`,
strictly decreasing in `r`, and tends to `q*` as `r → 0⁺` (`qss_strictMonoOn_sigma`,
`qss_strictAntiOn_r`, `tendsto_qss`). The value of money is (4.18), `φ^ss = c(q^ss)/M`
(`phiss`): real balances `φ^ss M = c(q^ss)` and `q^ss` do not depend on `M`, and the price level
`1/φ^ss` is proportional to `M` (neutrality, `phiss_mul`, `phiss_neutral`, `inv_phiss`).

The steady states of (4.16) are exactly `φ = 0` (the non-monetary equilibrium) and `φ = φ^ss`
(`isSteady_iff`); both constant sequences are equilibria (`isEquilibrium_const_phiss`,
`isEquilibrium_const_zero`), and the monetary steady state satisfies the hypotheses of the
feasibility bound with its own value functions (`feasibility_hyps_phiss`). For `u = 2√q`, `c = q`:
`q^ss = (σ/(σ + r))²` (`sqrtLinear_qss`). Only `DMPrefs.Smooth` is used (`c = q` is covered).
-/

namespace NosalRocheteau.MoneyInEquilibrium.SteadyState

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt NosalRocheteau.MoneyInEquilibrium.MoneyDemand
open NosalRocheteau.MoneyInEquilibrium.Equilibrium

/-- Nosal and Rocheteau (2011), Ch 4, (4.17), p. 70: the steady-state quantity `q^ss`, the
take-it-or-leave-it money-demand quantity at the nominal rate `i = r`. -/
noncomputable def qss (P : DMPrefs) (σ r : ℝ) : ℝ := qD P σ r

/-- Nosal and Rocheteau (2011), Ch 4, (4.18), p. 70: the steady-state value of money
`φ^ss = c(q^ss)/M`. -/
noncomputable def phiss (P : DMPrefs) (σ r M : ℝ) : ℝ := P.c (qss P σ r) / M

variable {P : DMPrefs} {σ r : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, p. 70, Fig. 4.4: `u'(q*)/c'(q*) = 1`. -/
theorem ratio_qstar (hS : P.Smooth) : ratio P P.qstar = 1 := by
  rw [ratio, hS.deriv_u_qstar, div_self (hS.deriv_c_pos P.qstar_pos).ne']

/-- Nosal and Rocheteau (2011), Ch 4, p. 70, Fig. 4.4: `u'(q)/c'(q) → ∞` as `q → 0⁺`
("`u'(0)/c'(0) = ∞`"). -/
theorem tendsto_ratio_atTop (hS : P.Smooth) : Tendsto (ratio P) (𝓝[>] 0) atTop := by
  have hc1 := hS.deriv_c_pos (by norm_num : (0 : ℝ) < 1)
  refine tendsto_atTop_mono' _ ?_ (hS.deriv_u_tendsto.atTop_div_const hc1)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1),
    hS.deriv_u_tendsto.eventually_gt_atTop 0] with q hq hu
  exact div_le_div_of_nonneg_left hu.le (hS.deriv_c_pos hq.1) (hS.deriv_c_mono hq.1 hq.2.le)

/-- Nosal and Rocheteau (2011), Ch 4, (4.17), p. 70 (T4.7): for `σ, r > 0`, `0 < q^ss < q*`. -/
theorem qss_mem (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) : qss P σ r ∈ Set.Ioo 0 P.qstar :=
  (qD_mem hS hσ hr).1

/-- Nosal and Rocheteau (2011), Ch 4, (4.17), p. 70 (T4.7): `u'(q^ss)/c'(q^ss) = 1 + r/σ`. -/
theorem ratio_qss (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) : ratio P (qss P σ r) = 1 + r / σ :=
  ratio_qD hS hσ hr

/-- Nosal and Rocheteau (2011), Ch 4, (4.17), p. 70 (T4.7): `q^ss` is the unique positive solution
of (4.17). -/
theorem existsUnique_qss (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) :
    ∃! q, 0 < q ∧ ratio P q = 1 + r / σ :=
  ⟨qss P σ r, ⟨(qss_mem hS hσ hr).1, ratio_qss hS hσ hr⟩,
    fun _ hq => (eq_qD_iff hS hσ hr hq.1).mp hq.2⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 70 (T4.7, `∂q^ss/∂σ > 0`): `q^ss` is strictly increasing
in `σ`. -/
theorem qss_strictMonoOn_sigma (hS : P.Smooth) (hr : 0 < r) :
    StrictMonoOn (fun σ => qss P σ r) (Set.Ioi 0) :=
  qD_strictMonoOn_sigma hS hr

/-- Nosal and Rocheteau (2011), Ch 4, p. 70 (T4.7, `∂q^ss/∂r < 0`): `q^ss` is strictly decreasing
in `r`. -/
theorem qss_strictAntiOn_r (hS : P.Smooth) (hσ : 0 < σ) : StrictAntiOn (qss P σ) (Set.Ioi 0) :=
  qD_strictAntiOn hS hσ

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 (T4.7): `q^ss → q*` as `r → 0⁺`. -/
theorem tendsto_qss (hS : P.Smooth) (hσ : 0 < σ) : Tendsto (qss P σ) (𝓝[>] 0) (𝓝 P.qstar) :=
  tendsto_qD hS hσ

/-- Nosal and Rocheteau (2011), Ch 4, (4.18), p. 70: `φ^ss M = c(q^ss)`. -/
theorem phiss_mul {M : ℝ} (hM : 0 < M) : phiss P σ r M * M = P.c (qss P σ r) := by
  rw [phiss, div_mul_cancel₀ _ hM.ne']

/-- Nosal and Rocheteau (2011), Ch 4, (4.18), p. 70: `φ^ss > 0`. -/
theorem phiss_pos (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {M : ℝ} (hM : 0 < M) :
    0 < phiss P σ r M :=
  div_pos (P.c_pos (qss_mem hS hσ hr).1) hM

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 (T4.7, neutrality): aggregate real balances
`φ^ss M` are the same for every money stock `M > 0`, and so is the quantity traded
`c⁻¹(φ^ss M) = q^ss`. -/
theorem phiss_neutral (hS : P.Smooth) (hσ : 0 < σ) (hr : 0 < r) {M M' : ℝ} (hM : 0 < M)
    (hM' : 0 < M') :
    phiss P σ r M * M = phiss P σ r M' * M' ∧ P.cinv (phiss P σ r M * M) = qss P σ r := by
  rw [phiss_mul hM, phiss_mul hM', P.cinv_c (qss_mem hS hσ hr).1.le]
  exact ⟨rfl, rfl⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 (T4.7, neutrality): the price level `1/φ^ss` is
proportional to `M`. -/
theorem inv_phiss {M : ℝ} : (phiss P σ r M)⁻¹ = M / P.c (qss P σ r) := by
  rw [phiss, inv_div]

/-- Nosal and Rocheteau (2011), Ch 4, (4.16)–(4.18), pp. 69–70 (T4.7): for `0 < β < 1`,
`r = 1/β − 1`, `σ > 0`, `M > 0`, the steady states `φ ≥ 0` of (4.16) are exactly the
non-monetary one `φ = 0` and the monetary one `φ = φ^ss`. -/
theorem isSteady_iff (hS : P.Smooth) {β M x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ)
    (hM : 0 < M) (hx : 0 ≤ x) :
    x = Gamma P β σ M x ↔ x = 0 ∨ x = phiss P σ (Env.rate β) M := by
  have hr := Env.rate_pos hβ0 hβ1
  have hbr : β * (1 + Env.rate β) = 1 := by
    rw [Env.rate]; field_simp; ring
  have hq := qss_mem (P := P) hS hσ hr
  constructor
  · intro hfix
    rcases hx.lt_or_eq with hpos | hzero
    · right
      have hxM : 0 < x * M := mul_pos hpos hM
      rcases lt_or_ge (x * M) (P.c P.qstar) with hlt | hge
      · rw [Gamma_of_lt hS hxM hlt] at hfix
        have hr' : ratio P (P.cinv (x * M)) = 1 + Env.rate β / σ := by
          have h1 : β * (1 + σ * (ratio P (P.cinv (x * M)) - 1)) = 1 := by
            have := hfix
            field_simp at this
            nlinarith
          have h2 : 1 + σ * (ratio P (P.cinv (x * M)) - 1) = 1 + Env.rate β := by
            have hb : β ≠ 0 := hβ0.ne'
            have := h1.trans hbr.symm
            exact mul_left_cancel₀ hb this
          field_simp
          linarith
        have := (eq_qD_iff hS hσ hr (P.cinv_pos hxM)).mp hr'
        rw [phiss, qss, ← this, P.c_cinv hxM.le, mul_div_cancel_right₀ _ hM.ne']
      · rw [Gamma_of_le hS hxM.le hge] at hfix
        nlinarith
    · exact Or.inl hzero.symm
  · rintro (rfl | rfl)
    · rw [Gamma_zero]
    · have hxM := phiss_mul (P := P) (σ := σ) (r := Env.rate β) hM
      have hcpos := P.c_pos hq.1
      have hlt : P.c (qss P σ (Env.rate β)) < P.c P.qstar :=
        P.c_strictMonoOn (Set.mem_Ici.mpr hq.1.le) (Set.mem_Ici.mpr P.qstar_pos.le) hq.2
      rw [Gamma_of_lt hS (by rw [hxM]; exact hcpos) (by rw [hxM]; exact hlt), hxM,
        P.cinv_c hq.1.le, ratio_qss hS hσ hr]
      have hs : σ * (1 + Env.rate β / σ - 1) = Env.rate β := by field_simp; ring
      rw [hs]
      linear_combination -(phiss P σ (Env.rate β) M) * hbr

/-- Nosal and Rocheteau (2011), Ch 4, pp. 69–70: the constant sequence `φ_t = φ^ss` is an
equilibrium. -/
theorem isEquilibrium_const_phiss (hS : P.Smooth) {β M : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hσ : 0 < σ) (hM : 0 < M) :
    IsEquilibrium P β σ M (fun _ => phiss P σ (Env.rate β) M) := fun _ =>
  ⟨(phiss_pos hS hσ (Env.rate_pos hβ0 hβ1) hM).le,
    (isSteady_iff hS hβ0 hβ1 hσ hM (phiss_pos hS hσ (Env.rate_pos hβ0 hβ1) hM).le).mpr
      (Or.inr rfl)⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 69: the non-monetary equilibrium `φ_t = 0`. -/
theorem isEquilibrium_const_zero {β M : ℝ} : IsEquilibrium P β σ M (fun _ => 0) := fun _ =>
  ⟨le_rfl, Gamma_zero.symm⟩

/-- Nosal and Rocheteau (2011), Ch 4, p. 69 (non-vacuity of T4.6): at the monetary steady state
the buyer's values `V = σ S(c(q^ss))/(1 − β)` and `W = −c(q^ss) + β V` satisfy all hypotheses of
`Equilibrium.feasibility_bound` (the option of holding no money is not better, `W ≥ 0`, by
optimality of `c(q^ss)` in the money-demand problem); hence `φ^ss M ≤ σ (u(q*) − c(q*))/(1 − β)`. -/
theorem feasibility_hyps_phiss (hS : P.Smooth) {β M : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hσ : 0 < σ) (hM : 0 < M) :
    ∃ V W : ℕ → ℝ,
      (∀ t, V t = σ * tS P (phiss P σ (Env.rate β) M * M) + phiss P σ (Env.rate β) M * M + W t) ∧
      (∀ t, W t = -(phiss P σ (Env.rate β) M * M) + β * V (t + 1)) ∧
      (∀ t, β * W (t + 1) ≤ W t) ∧ (∃ B, ∀ t, |V t| ≤ B ∧ |W t| ≤ B) := by
  have hr := Env.rate_pos hβ0 hβ1
  set z := phiss P σ (Env.rate β) M * M with hz
  set S := tS P z with hSdef
  have h1b : (0 : ℝ) < 1 - β := by linarith
  set V := σ * S / (1 - β) with hV
  set W := -z + β * V with hW
  -- optimality: `−r z + σ S(z) ≥ 0`
  have hopt : 0 ≤ -(Env.rate β) * z + σ * S := by
    have hzq : z = P.c (qD P σ (Env.rate β)) := by rw [hz, phiss_mul hM]; rfl
    have hmax := (tioli_isMaxOn_iff hS hσ hr (P.c_nonneg (qD_mem hS hσ hr).1.1.le)).mpr rfl
    have h0 : demandObj (tS P) σ (Env.rate β) 0 ≤ demandObj (tS P) σ (Env.rate β)
        (P.c (qD P σ (Env.rate β))) := hmax (Set.mem_Ici.mpr le_rfl)
    simp only [demandObj, mul_zero, zero_add, tS, (tioli P).Sb_zero] at h0
    rw [hSdef, hzq]
    exact h0
  have hWnn : 0 ≤ W := by
    have hbr : β / (1 - β) = 1 / Env.rate β := Env.beta_div_one_sub hβ0 hβ1
    have : W = (-(Env.rate β) * z + σ * S) / Env.rate β := by
      rw [hW, hV, mul_div_assoc', mul_comm β, mul_div_assoc, hbr]
      field_simp
    rw [this]
    exact div_nonneg hopt hr.le
  refine ⟨fun _ => V, fun _ => W, fun _ => ?_, fun _ => rfl, fun _ => ?_,
    ⟨|V| + |W|, fun _ => ⟨by simp, by simp⟩⟩⟩
  · rw [hW, hV]
    field_simp
    ring
  · nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, example `u = 2√q`, `c = q`: `q^ss = (σ/(σ + r))²`
and `φ^ss = (σ/(σ + r))²/M`. -/
theorem sqrtLinear_qss (hσ : 0 < σ) (hr : 0 < r) {M : ℝ} :
    qss Examples.sqrtLinear σ r = (σ / (σ + r)) ^ 2 ∧
      phiss Examples.sqrtLinear σ r M = (σ / (σ + r)) ^ 2 / M := by
  have h := sqrtLinear_qD hσ hr
  refine ⟨h, ?_⟩
  change qss Examples.sqrtLinear σ r / M = _
  rw [qss, h]

end NosalRocheteau.MoneyInEquilibrium.SteadyState
