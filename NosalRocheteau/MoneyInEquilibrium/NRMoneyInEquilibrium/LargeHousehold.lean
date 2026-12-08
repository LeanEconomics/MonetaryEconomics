/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.SteadyState

/-!
# Shi's (1997) large-household model

Nosal and Rocheteau (2011), Chapter 4, Appendix, pp. 94–97, eqs. (4.54)–(4.60) (T4.20).

A household has a unit measure of buyers and of sellers who pool their money at the end of each
period. Buyers make take-it-or-leave-it offers `(q, d)` valued by sellers at the common marginal
value of money `Φ`, so (4.54) `Φ d = c(q)`, subject to (4.55) `d ≤ m`; the household solves
(4.56) `V(m) = max {σ [u(q) − c(Q)] + β V(m₊₁)}` with (4.57) `m₊₁ − m = σ (D − d)`. With the
multiplier `λ` of (4.55) and `q = c⁻¹(Φ d)`, the book writes the problem as the Lagrangian
`σ [u(c⁻¹(Φ d)) − c(Q)] + β V(m + σ (D − d)) + σ λ (m − d)` (`householdObj`). We prove its
partial derivatives: in `d` it is `σ [Φ u'(q)/c'(q) − β V'(m₊₁) − λ]`, so with `φ = β V'(m₊₁)` the
first-order condition is exactly (4.58) `u'(q)/c'(q) = (λ + φ)/Φ` (`hasDerivAt_householdObj_d`,
`foc_d_iff`); in `m` it is `β V'(m₊₁) + σ λ`, the right side of the envelope condition (4.60)
(`hasDerivAt_householdObj_m`). The envelope theorem itself (`V'(m) = φ₋₁/β` equals this partial
derivative) is not proved: as the book does, the first-order conditions are taken as the
definition of equilibrium.

A steady-state, symmetric, monetary equilibrium (p. 97, `IsShiEq`) is `(q, λ, d, φ)` with
`Φ = φ = φ₋₁`, `m = M`, `(D, Q) = (d, q)`, satisfying (4.54), (4.58), (4.59) `λ (d − M) = 0`,
(4.60) `φ₋₁/β = σ λ + φ`, and `φ > 0`. For `0 < β < 1`, `r = 1/β − 1`, `σ, M > 0` it exists and
is unique (`isShiEq_iff`): `r φ = σ λ`, so `λ > 0` and `d = M`; `u'(q)/c'(q) = 1 + r/σ`, the
condition (4.17) of Section 4.1, so `q = q^ss < q*` (`ratio_of_isShiEq`, `lt_qstar_of_isShiEq`);
and `φ = c(q^ss)/M = φ^ss`. Comparative statics in `r` and `σ` are those of `q^ss`
(`SteadyState.qss_strictAntiOn_r`, `SteadyState.qss_strictMonoOn_sigma`). Example
`u = 2√q`, `c = q`: `q = (σ/(σ + r))²`, `φ = q/M` (`sqrtLinear_isShiEq`).
-/

namespace NosalRocheteau.MoneyInEquilibrium.LargeHousehold

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand NosalRocheteau.MoneyInEquilibrium.SteadyState

/-- Nosal and Rocheteau (2011), Ch 4, Appendix, p. 96: the household's Lagrangian
`σ [u(c⁻¹(Φ d)) − c(Q)] + β V(m + σ (D − d)) + σ λ (m − d)` of (4.56)–(4.57) with (4.54) as
`q = c⁻¹(Φ d)` and multiplier `λ` on (4.55). -/
noncomputable def householdObj (P : DMPrefs) (σ β Φ Q D lam : ℝ) (V : ℝ → ℝ) (m d : ℝ) : ℝ :=
  σ * (P.u (P.cinv (Φ * d)) - P.c Q) + β * V (m + σ * (D - d)) + σ * lam * (m - d)

/-- Nosal and Rocheteau (2011), Ch 4, Appendix, p. 97: a steady-state, symmetric, monetary
equilibrium `(q, λ, d, φ)` with `Φ = φ₋₁ = φ`, `m = M`, `(D, Q) = (d, q)`: (4.54) `φ d = c(q)`,
(4.58) `u'(q)/c'(q) = (λ + φ)/φ`, (4.59) `λ (d − M) = 0`, (4.60) `φ/β = σ λ + φ`, and `φ > 0`
(and `q ≥ 0`). -/
def IsShiEq (P : DMPrefs) (β σ M q lam d φ : ℝ) : Prop :=
  0 ≤ q ∧ φ * d = P.c q ∧ ratio P q = (lam + φ) / φ ∧ lam * (d - M) = 0 ∧
    φ / β = σ * lam + φ ∧ 0 < φ

variable {P : DMPrefs}

/-- Nosal and Rocheteau (2011), Ch 4, (4.58), p. 96: the derivative of the household's Lagrangian
with respect to the payment `d` (`Φ d > 0`, `V` differentiable at `m₊₁ = m + σ (D − d)` with
derivative `V₁`) is `σ [Φ u'(q)/c'(q) − β V₁ − λ]`, `q = c⁻¹(Φ d)`. -/
theorem hasDerivAt_householdObj_d (hS : P.Smooth) {σ β Φ Q D lam m d V1 : ℝ} {V : ℝ → ℝ}
    (hy : 0 < Φ * d) (hV : HasDerivAt V V1 (m + σ * (D - d))) :
    HasDerivAt (fun d => householdObj P σ β Φ Q D lam V m d)
      (σ * (Φ * ratio P (P.cinv (Φ * d)) - β * V1 - lam)) d := by
  have h1 : HasDerivAt (fun d => P.u (P.cinv (Φ * d))) (ratio P (P.cinv (Φ * d)) * Φ) d := by
    have hin : HasDerivAt (fun d => Φ * d) Φ d := by
      simpa using (hasDerivAt_id d).const_mul Φ
    exact (hS.hasDerivAt_u_cinv hy).comp d hin
  have h2 : HasDerivAt (fun d => m + σ * (D - d)) (-σ) d := by
    have := (((hasDerivAt_const d D).sub (hasDerivAt_id d)).const_mul σ).const_add m
    exact this.congr_deriv (by ring)
  have h3 : HasDerivAt (fun d => V (m + σ * (D - d))) (V1 * -σ) d := hV.comp d h2
  have h4 : HasDerivAt (fun d => σ * lam * (m - d)) (σ * lam * (0 - 1)) d :=
    ((hasDerivAt_const d m).sub (hasDerivAt_id d)).const_mul (σ * lam)
  have := (((h1.sub (hasDerivAt_const d (P.c Q))).const_mul σ).add (h3.const_mul β)).add h4
  exact this.congr_deriv (by ring)

/-- Nosal and Rocheteau (2011), Ch 4, (4.58), p. 96: for `σ, Φ > 0`, with `φ = β V₁ = β V'(m₊₁)`,
the first-order condition in `d` holds iff `u'(q)/c'(q) = (λ + φ)/Φ`, `q = c⁻¹(Φ d)`. -/
theorem foc_d_iff {σ Φ lam φ q : ℝ} (hσ : 0 < σ) (hΦ : 0 < Φ) :
    σ * (Φ * ratio P q - φ - lam) = 0 ↔ ratio P q = (lam + φ) / Φ := by
  rw [mul_eq_zero, or_iff_right hσ.ne', eq_div_iff hΦ.ne']
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.60), p. 96: the derivative of the household's Lagrangian
with respect to its money holdings `m` is `β V'(m₊₁) + σ λ`, the right side of the envelope
condition `φ₋₁/β = V'(m) = φ + σ λ`. -/
theorem hasDerivAt_householdObj_m {σ β Φ Q D lam m d V1 : ℝ} {V : ℝ → ℝ}
    (hV : HasDerivAt V V1 (m + σ * (D - d))) :
    HasDerivAt (fun m => householdObj P σ β Φ Q D lam V m d) (β * V1 + σ * lam) m := by
  have h2 : HasDerivAt (fun m => m + σ * (D - d)) 1 m := by
    simpa using (hasDerivAt_id m).add_const (σ * (D - d))
  have h3 : HasDerivAt (fun m => V (m + σ * (D - d))) (V1 * 1) m := hV.comp m h2
  have h4 : HasDerivAt (fun m => σ * lam * (m - d)) (σ * lam * 1) m := by
    simpa using ((hasDerivAt_id m).sub_const d).const_mul (σ * lam)
  have := ((hasDerivAt_const m (σ * (P.u (P.cinv (Φ * d)) - P.c Q))).add
    (h3.const_mul β)).add h4
  exact this.congr_deriv (by ring)

variable {β σ M : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, Appendix, p. 97 (T4.20): in a steady-state symmetric
monetary equilibrium, `r φ = σ λ` (from (4.60)), hence `λ > 0`, `d = M` (from (4.59)) and
`u'(q)/c'(q) = 1 + λ/φ = 1 + r/σ` (from (4.58)), with `r = 1/β − 1`. -/
theorem ratio_of_isShiEq (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) {q lam d φ : ℝ}
    (h : IsShiEq P β σ M q lam d φ) :
    lam = Env.rate β * φ / σ ∧ 0 < lam ∧ d = M ∧ ratio P q = 1 + Env.rate β / σ := by
  obtain ⟨_, _, hrat, hcs, henv, hφ⟩ := h
  have hr := Env.rate_pos hβ0 hβ1
  have hlam : lam = Env.rate β * φ / σ := by
    rw [Env.rate, eq_div_iff hσ.ne']
    rw [div_eq_iff hβ0.ne'] at henv
    field_simp
    linarith
  have hlpos : 0 < lam := by rw [hlam]; positivity
  have hd : d = M := by
    have := (mul_eq_zero.mp hcs).resolve_left hlpos.ne'
    linarith
  refine ⟨hlam, hlpos, hd, ?_⟩
  rw [hrat, hlam]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), Ch 4, Appendix, p. 97 (T4.20): for `0 < β < 1`, `σ > 0`, `M > 0`
the steady-state symmetric monetary equilibrium exists and is unique:
`q = q^ss` (the solution of (4.17)), `λ = r φ/σ`, `d = M` and `φ = c(q^ss)/M = φ^ss`. -/
theorem isShiEq_iff (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) (hM : 0 < M)
    {q lam d φ : ℝ} :
    IsShiEq P β σ M q lam d φ ↔
      q = qss P σ (Env.rate β) ∧ lam = Env.rate β * φ / σ ∧ d = M ∧
        φ = phiss P σ (Env.rate β) M := by
  have hr := Env.rate_pos hβ0 hβ1
  constructor
  · intro h
    obtain ⟨hlam, _, hd, hrat⟩ := ratio_of_isShiEq hβ0 hβ1 hσ h
    obtain ⟨hq0, hφd, _, _, _, hφ⟩ := h
    have hcq : 0 < P.c q := by rw [← hφd, hd]; exact mul_pos hφ hM
    have hq : 0 < q := by
      rcases hq0.lt_or_eq with hlt | heq
      · exact hlt
      · rw [← heq, P.c_zero] at hcq
        exact absurd hcq (lt_irrefl 0)
    have hqe : q = qss P σ (Env.rate β) := (eq_qD_iff hS hσ hr hq).mp hrat
    refine ⟨hqe, hlam, hd, ?_⟩
    rw [phiss, ← hqe, ← hφd, hd, mul_div_cancel_right₀ _ hM.ne']
  · rintro ⟨hq, hlam, hd, hφ⟩
    have hqs := qss_mem (P := P) hS hσ hr
    have hφpos : 0 < φ := by rw [hφ]; exact phiss_pos hS hσ hr hM
    refine ⟨hq ▸ hqs.1.le, ?_, ?_, ?_, ?_, hφpos⟩
    · rw [hd, hφ, hq, phiss_mul hM]
    · rw [hq, ratio_qss hS hσ hr, hlam]
      field_simp
      ring
    · rw [hd, sub_self, mul_zero]
    · rw [hlam, Env.rate]
      field_simp
      ring

/-- Nosal and Rocheteau (2011), Ch 4, Appendix, p. 97 (T4.20, existence): the equilibrium
`(q^ss, r φ^ss/σ, M, φ^ss)`. -/
theorem isShiEq_qss (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) (hM : 0 < M) :
    IsShiEq P β σ M (qss P σ (Env.rate β))
      (Env.rate β * phiss P σ (Env.rate β) M / σ) M (phiss P σ (Env.rate β) M) :=
  (isShiEq_iff hS hβ0 hβ1 hσ hM).mpr ⟨rfl, rfl, rfl, rfl⟩

/-- Nosal and Rocheteau (2011), Ch 4, Appendix, p. 97: for all `r > 0` the quantities traded are
inefficiently low, `0 < q < q*`. -/
theorem lt_qstar_of_isShiEq (hS : P.Smooth) (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ)
    (hM : 0 < M) {q lam d φ : ℝ} (h : IsShiEq P β σ M q lam d φ) : 0 < q ∧ q < P.qstar := by
  have hq := ((isShiEq_iff hS hβ0 hβ1 hσ hM).mp h).1
  rw [hq]
  exact qss_mem hS hσ (Env.rate_pos hβ0 hβ1)

/-- Nosal and Rocheteau (2011), Ch 4, Appendix, p. 97, example `u = 2√q`, `c = q` (non-vacuity):
the equilibrium is `q = (σ/(σ + r))²`, `λ = r φ/σ`, `d = M`, `φ = (σ/(σ + r))²/M`. -/
theorem sqrtLinear_isShiEq (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) (hM : 0 < M) :
    IsShiEq Examples.sqrtLinear β σ M ((σ / (σ + Env.rate β)) ^ 2)
      (Env.rate β * ((σ / (σ + Env.rate β)) ^ 2 / M) / σ) M
      ((σ / (σ + Env.rate β)) ^ 2 / M) := by
  have h := sqrtLinear_qss (M := M) hσ (Env.rate_pos hβ0 hβ1)
  have := isShiEq_qss Examples.sqrtLinear_smooth hβ0 hβ1 hσ hM
  rwa [h.1, h.2] at this

/-- Nosal and Rocheteau (2011), Ch 4, Appendix, p. 97, power family `u = q^(1−a)/(1−a)`,
`c = q^(1+b)/(1+b)` with `b > 0` (non-vacuity, strictly convex cost): a steady-state symmetric
monetary equilibrium exists. -/
theorem powerPrefs_exists_isShiEq {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) (hM : 0 < M) :
    ∃ q lam d φ, IsShiEq (Examples.powerPrefs a b ha0 ha1 hb.le) β σ M q lam d φ :=
  ⟨_, _, _, _, isShiEq_qss (Examples.powerPrefs_smooth a b ha0 ha1 hb.le) hβ0 hβ1 hσ hM⟩

end NosalRocheteau.MoneyInEquilibrium.LargeHousehold
