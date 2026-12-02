/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import DiscretionCommitment.Discretion
import BLBTANK.Core

/-!
# One discretionary linear–quadratic framework with an inequality motive

Bilbiie, *Heterogeneous Agent Macroeconomics*, Ch 8, pp. 4–6, 15–18, 21: every optimal-policy
problem of the chapter minimises, period by period and taking expectations as given,
`π_t² + A x_t² + B γ_t²` subject to the Phillips curve `π_t = β E_t π_{t+1} + κ x_t + v_t`,
where inequality is affine in the gap, `γ_t = g x_t + h_t`, with `h` exogenous. This module
states that problem once and reduces it to Galí's discretionary problem
(`Gali.DiscretionCommitment.Discretion.DiscretionEq`) by completing the square:

`π² + A x² + B (g x + h)² = π² + ϑ (x + s h)² + A B h²/ϑ`, `ϑ = A + B g²`, `s = B g/ϑ`,

so the problem is Galí's with weight `ϑ`, gap `x + s h` and composite cost-push shock
`v − κ s h`. The four policy cases of the chapter (THANK, exogenous transfers, exogenous
government spending, and — through the same period lemma — exogenous interest rates) are
instances.

Rational expectations are the `ExpectationSystem` of Galí's `DiscretionCommitment` project
(linear, monotone, constant-preserving `E_t` with the tower property). `toCochrane` repackages
it as the (field-for-field identical) `ExpectationSystem` of Cochrane's `KeynesianStickyPrices`,
so that the Bilbiie Ch 3/Ch 4 results (stated for the latter) apply to the same operator.

## Main results

* `dlq_loss_decomp`: the completed square.
* `dlq_period_iff`: for `ϑ > 0`, `(π, x)` minimises the period loss on the line
  `π = κ x + υ` iff it is on the line and `κ π + A x + B g (g x + h) = 0` (necessary and
  sufficient).
* `dlq_iff_foc`, `dlq_iff_gali`: a discretionary equilibrium is exactly the NKPC plus that
  first-order condition at every date, and exactly Galí's discretionary equilibrium of the
  transformed problem.
* `dlq_iff_msv`, `dlq_msv_isEq`: with `v`, `h` bounded AR(1) of common persistence `p < 1`,
  the bounded discretionary equilibrium exists and is unique, in closed form.
* `dlq_unique_of_foc`: any bounded pair satisfying the NKPC and the first-order condition is
  the unique bounded discretionary equilibrium (the verification step used for every closed
  form of the chapter).
-/

namespace Bilbiie.OptimalPolicy

open Gali.DiscretionCommitment Gali.DiscretionCommitment.LossAndCostPush
  Gali.DiscretionCommitment.Discretion

/-- Bilbiie, Ch 8, p. 4 and p. 15: the period loss with an inequality term,
`π² + A x² + B γ²` with `γ = g x + h`. -/
def ineqLoss (A B g infl x h : ℝ) : ℝ := infl ^ 2 + A * x ^ 2 + B * (g * x + h) ^ 2

/-- Bilbiie, Ch 8, p. 5: the effective weight on the gap, `ϑ = A + B g²`. -/
def ineqWeight (A B g : ℝ) : ℝ := A + B * g ^ 2

/-- Bilbiie, Ch 8, p. 15: the shift of the gap that completes the square, `s = B g/ϑ`. -/
noncomputable def ineqShift (A B g : ℝ) : ℝ := B * g / ineqWeight A B g

/-- Bilbiie, Ch 8, pp. 4, 15 (completing the square): for `ϑ = A + B g² ≠ 0`,
`π² + A x² + B (g x + h)² = π² + ϑ (x + s h)² + A B h²/ϑ`. -/
theorem dlq_loss_decomp {A B g : ℝ} (hϑ : ineqWeight A B g ≠ 0) (infl x h : ℝ) :
    ineqLoss A B g infl x h = infl ^ 2 + ineqWeight A B g * (x + ineqShift A B g * h) ^ 2 +
      A * B * h ^ 2 / ineqWeight A B g := by
  unfold ineqShift
  unfold ineqWeight at *
  unfold ineqLoss
  field_simp
  ring

/-- Bilbiie, Ch 8, pp. 5, 15 (the period problem, necessary and sufficient): for
`ϑ = A + B g² > 0`, `(π, x)` minimises `π² + A x² + B (g x + h)²` on the line
`π = κ x + υ` iff it is on the line and satisfies the first-order condition
`κ π + A x + B g (g x + h) = 0`. Proved by reduction to Galí's period problem. -/
theorem dlq_period_iff {A B g κ υ h infl x : ℝ} (hϑ : 0 < ineqWeight A B g) :
    (infl = κ * x + υ ∧ ∀ infl' x', infl' = κ * x' + υ →
        ineqLoss A B g infl x h ≤ ineqLoss A B g infl' x' h) ↔
      (infl = κ * x + υ ∧ κ * infl + A * x + B * g * (g * x + h) = 0) := by
  have hne := hϑ.ne'
  set ϑ := ineqWeight A B g with hϑdef
  set s := ineqShift A B g with hsdef
  have hL := dlq_loss_decomp hne
  have key := @period_problem_iff κ ϑ (υ - κ * s * h) infl (x + s * h) hϑ
  have hfoc : x + s * h = -(κ / ϑ) * infl ↔ κ * infl + A * x + B * g * (g * x + h) = 0 := by
    rw [hsdef, ineqShift, ← hϑdef]
    constructor
    · intro h1
      field_simp at h1
      simp only [hϑdef, ineqWeight] at h1
      linear_combination h1
    · intro h1
      field_simp
      simp only [hϑdef, ineqWeight]
      linear_combination h1
  constructor
  · rintro ⟨hc, hmin⟩
    have h2 := key.mp ⟨by rw [hc]; ring, fun infl' x' hc' => by
      have := hmin infl' (x' - s * h) (by rw [hc']; ring)
      rw [hL, hL] at this
      have e : x' - s * h + s * h = x' := by ring
      rw [e] at this
      linarith⟩
    exact ⟨hc, hfoc.mp h2.2⟩
  · rintro ⟨hc, hf⟩
    have h2 := key.mpr ⟨by rw [hc]; ring, hfoc.mpr hf⟩
    refine ⟨hc, fun infl' x' hc' => ?_⟩
    have := h2.2 infl' (x' + s * h) (by rw [hc']; ring)
    rw [hL infl x h, hL infl' x' h]
    linarith

variable {Ω : Type*} (𝔼 : ExpectationSystem Ω)

/-- The Galí expectation system repackaged as the (field-for-field identical) expectation system
of Cochrane's `KeynesianStickyPrices` project, on which the Bilbiie Ch 3 and Ch 4 results are
stated. -/
def toCochrane : Cochrane.KeynesianStickyPrices.ExpectationSystem Ω where
  E := 𝔼.E
  const := 𝔼.const
  mono := 𝔼.mono
  tower := 𝔼.tower
  known := 𝔼.known

/-- Bilbiie, Ch 8, pp. 5, 15, 21: a **discretionary equilibrium** of the inequality-augmented
problem. The Phillips curve `π_t = β E_t π_{t+1} + κ x_t + v_t` holds and, at each date and in
each state, `(π_t, x_t)` minimises `π² + A x² + B (g x + h_t)²` on the line
`π = κ x + (β E_t π_{t+1} + v_t)`, taking expectations as given. -/
def IneqDiscretionEq (β κ A B g : ℝ) (v h x infl : ℕ → Ω → ℝ) : Prop :=
  NKPC 𝔼 β κ x v infl ∧ ∀ t ω, ∀ infl' x' : ℝ,
    infl' = κ * x' + (β * 𝔼.E t (infl (t + 1)) ω + v t ω) →
      ineqLoss A B g (infl t ω) (x t ω) (h t ω) ≤ ineqLoss A B g infl' x' (h t ω)

/-- Bilbiie, Ch 8, pp. 5, 15: the first-order (targeting) condition
`κ π_t + A x_t + B g γ_t = 0`, `γ_t = g x_t + h_t`, at every date. -/
def IneqFOC (κ A B g : ℝ) (h x infl : ℕ → Ω → ℝ) : Prop :=
  ∀ t, κ • infl t + A • x t + (B * g) • (g • x t + h t) = 0

/-- AR(1) processes with a common persistence form a vector space: `a v + b h` is AR(1). -/
theorem dlq_isAR1_lin {p a b : ℝ} {v h : ℕ → Ω → ℝ} (hv : 𝔼.IsAR1 p v) (hh : 𝔼.IsAR1 p h) :
    𝔼.IsAR1 p (fun t => a • v t + b • h t) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · simp only [map_add, map_smul, hv.1 t, hh.1 t]
  · simp only [map_add, map_smul, hv.2 t, hh.2 t, smul_smul, smul_add]
    rw [mul_comm a p, mul_comm b p]

/-- Linear combinations of bounded processes are bounded. -/
theorem dlq_bounded_lin {a b : ℝ} {v h : ℕ → Ω → ℝ} (hv : BoundedProc v) (hh : BoundedProc h) :
    BoundedProc (fun t => a • v t + b • h t) := by
  obtain ⟨M, hM⟩ := hv
  obtain ⟨N, hN⟩ := hh
  refine ⟨|a| * M + |b| * N, fun t ω => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * v t ω + b * h t ω| ≤ |a * v t ω| + |b * h t ω| := abs_add_le _ _
    _ = |a| * |v t ω| + |b| * |h t ω| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * M + |b| * N := add_le_add (mul_le_mul_of_nonneg_left (hM t ω) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hN t ω) (abs_nonneg _))

/-- Bilbiie, Ch 8, pp. 5, 15 (**necessary and sufficient**): for `ϑ = A + B g² > 0` a
discretionary equilibrium is exactly a pair satisfying the Phillips curve and the first-order
condition `κ π_t + A x_t + B g (g x_t + h_t) = 0` at every date. -/
theorem dlq_iff_foc {β κ A B g : ℝ} (hϑ : 0 < ineqWeight A B g) {v h x infl : ℕ → Ω → ℝ} :
    IneqDiscretionEq 𝔼 β κ A B g v h x infl ↔
      NKPC 𝔼 β κ x v infl ∧ IneqFOC κ A B g h x infl := by
  have hpt : ∀ (hn : NKPC 𝔼 β κ x v infl) t ω,
      infl t ω = κ * x t ω + (β * 𝔼.E t (infl (t + 1)) ω + v t ω) := fun hn t ω => by
    have := congrFun (hn t) ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  constructor
  · rintro ⟨hn, hmin⟩
    refine ⟨hn, fun t => funext fun ω => ?_⟩
    have := ((dlq_period_iff hϑ).mp ⟨hpt hn t ω, hmin t ω⟩).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact this
  · rintro ⟨hn, hf⟩
    refine ⟨hn, fun t ω => ((dlq_period_iff hϑ).mpr ⟨hpt hn t ω, ?_⟩).2⟩
    have := congrFun (hf t) ω
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this

/-- Bilbiie, Ch 8, pp. 5, 15 (**reduction to Galí**): the inequality-augmented discretionary
equilibrium is exactly Galí's discretionary equilibrium with weight `ϑ = A + B g²`, gap
`x + s h` and composite cost-push shock `v − κ s h`, `s = B g/ϑ`. -/
theorem dlq_iff_gali {β κ A B g : ℝ} (hϑ : 0 < ineqWeight A B g) {v h x infl : ℕ → Ω → ℝ} :
    IneqDiscretionEq 𝔼 β κ A B g v h x infl ↔
      DiscretionEq 𝔼 β κ (ineqWeight A B g)
        (fun t => v t - (κ * ineqShift A B g) • h t)
        (fun t => x t + ineqShift A B g • h t) infl := by
  have hne := hϑ.ne'
  rw [dlq_iff_foc 𝔼 hϑ, discretionEq_iff 𝔼 hϑ]
  have hN : NKPC 𝔼 β κ x v infl ↔ NKPC 𝔼 β κ (fun t => x t + ineqShift A B g • h t)
      (fun t => v t - (κ * ineqShift A B g) • h t) infl := by
    refine forall_congr' fun t => ?_
    rw [funext_iff, funext_iff]
    refine forall_congr' fun ω => ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> intro e <;> linear_combination e
  have hT : IneqFOC κ A B g h x infl ↔
      TargetingRule κ (ineqWeight A B g) (fun t => x t + ineqShift A B g • h t) infl := by
    refine forall_congr' fun t => ?_
    rw [funext_iff, funext_iff]
    refine forall_congr' fun ω => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ineqShift]
    unfold ineqWeight at hne ⊢
    constructor
    · intro e
      field_simp
      linear_combination e
    · intro e
      field_simp at e
      linear_combination e
  rw [hN, hT]

/-- Bilbiie, Ch 8, pp. 15–16, 21 (**existence and uniqueness with AR(1) shocks**): for
`ϑ = A + B g² > 0`, `0 ≤ β < 1` and bounded AR(1) `v`, `h` with common persistence `p < 1`,
bounded `(x, π)` form a discretionary equilibrium iff
`π = Ψ_π ũ`, `x = Ψ_x ũ − s h` with `ũ = v − κ s h` and Galí's
`Ψ_π = ϑ/(κ² + ϑ(1 − βp))`, `Ψ_x = −κ/(κ² + ϑ(1 − βp))`. -/
theorem dlq_iff_msv {β κ A B g p : ℝ} (hϑ : 0 < ineqWeight A B g) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hp1 : p < 1) {v h x infl : ℕ → Ω → ℝ} (hv : 𝔼.IsAR1 p v)
    (hh : 𝔼.IsAR1 p h) (hvb : BoundedProc v) (hhb : BoundedProc h) (hxb : BoundedProc x)
    (hpb : BoundedProc infl) :
    IneqDiscretionEq 𝔼 β κ A B g v h x infl ↔
      infl = (fun t => psiPi β κ (ineqWeight A B g) p •
          (v t - (κ * ineqShift A B g) • h t)) ∧
        x = (fun t => psiX β κ (ineqWeight A B g) p •
          (v t - (κ * ineqShift A B g) • h t) - ineqShift A B g • h t) := by
  set s := ineqShift A B g
  have hu : 𝔼.IsAR1 p (fun t => v t - (κ * s) • h t) := by
    have := dlq_isAR1_lin 𝔼 (a := 1) (b := -(κ * s)) hv hh
    simpa only [one_smul, neg_smul, ← sub_eq_add_neg] using this
  have hub : BoundedProc (fun t => v t - (κ * s) • h t) := by
    have := dlq_bounded_lin (Ω := Ω) (a := 1) (b := -(κ * s)) hvb hhb
    simpa only [one_smul, neg_smul, ← sub_eq_add_neg] using this
  have hxb' : BoundedProc (fun t => x t + s • h t) := by
    have := dlq_bounded_lin (Ω := Ω) (a := 1) (b := s) hxb hhb
    simpa only [one_smul] using this
  rw [dlq_iff_gali 𝔼 hϑ, discretionEq_iff_msv 𝔼 hϑ hβ0 hβ1 hp1 hu hub hxb' hpb]
  refine and_congr Iff.rfl ⟨fun e => funext fun t => ?_, fun e => funext fun t => ?_⟩
  · have := congrFun e t
    rw [← this]
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [e]
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Bilbiie, Ch 8, pp. 15–16 (**existence**): under the hypotheses of `dlq_iff_msv`, the
closed-form pair is a discretionary equilibrium. -/
theorem dlq_msv_isEq {β κ A B g p : ℝ} (hϑ : 0 < ineqWeight A B g) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hp1 : p < 1) {v h : ℕ → Ω → ℝ} (hv : 𝔼.IsAR1 p v) (hh : 𝔼.IsAR1 p h) :
    IneqDiscretionEq 𝔼 β κ A B g v h
      (fun t => psiX β κ (ineqWeight A B g) p •
          (v t - (κ * ineqShift A B g) • h t) - ineqShift A B g • h t)
      (fun t => psiPi β κ (ineqWeight A B g) p • (v t - (κ * ineqShift A B g) • h t)) := by
  set s := ineqShift A B g
  have hu : 𝔼.IsAR1 p (fun t => v t - (κ * s) • h t) := by
    have := dlq_isAR1_lin 𝔼 (a := 1) (b := -(κ * s)) hv hh
    simpa only [one_smul, neg_smul, ← sub_eq_add_neg] using this
  rw [dlq_iff_gali 𝔼 hϑ]
  have := discretion_msv_isEq 𝔼 (κ := κ) hϑ hβ0 hβ1 hp1 hu
  convert this using 2
  simp only [s]
  ring

/-- Bilbiie, Ch 8, pp. 15–16, 21 (**verification**): if a bounded candidate pair `(xc, infc)`
satisfies the Phillips curve and the first-order condition, then every bounded discretionary
equilibrium equals it, and it is one (AR(1) `v`, `h` with common persistence `p < 1`). -/
theorem dlq_unique_of_foc {β κ A B g p : ℝ} (hϑ : 0 < ineqWeight A B g) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hp1 : p < 1) {v h x infl xc infc : ℕ → Ω → ℝ} (hv : 𝔼.IsAR1 p v)
    (hh : 𝔼.IsAR1 p h) (hvb : BoundedProc v) (hhb : BoundedProc h) (hxb : BoundedProc x)
    (hpb : BoundedProc infl) (hxcb : BoundedProc xc) (hicb : BoundedProc infc)
    (hcN : NKPC 𝔼 β κ xc v infc) (hcF : IneqFOC κ A B g h xc infc) :
    IneqDiscretionEq 𝔼 β κ A B g v h x infl ↔ x = xc ∧ infl = infc := by
  have hc := (dlq_iff_msv 𝔼 hϑ hβ0 hβ1 hp1 hv hh hvb hhb hxcb hicb).mp
    ((dlq_iff_foc 𝔼 hϑ).mpr ⟨hcN, hcF⟩)
  rw [dlq_iff_msv 𝔼 hϑ hβ0 hβ1 hp1 hv hh hvb hhb hxb hpb, hc.1, hc.2]
  exact and_comm

end Bilbiie.OptimalPolicy
