/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NREnvironment.Examples
import NREnvironment.Env
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Shi–Trejos–Wright model of indivisible money

Nosal and Rocheteau (2011), Chapter 5, Appendix, pp. 122–125, eqs. (5.39)–(5.45) (T5.16, T5.17).

Continuous time, money holdings in `{0, 1}`, single-coincidence meetings at Poisson rate `σ`,
money supply `M ∈ (0, 1)`; a buyer meets a seller at rate `s = σ(1 − M)` (`s_pos`).

* (5.39)–(5.42): with take-it-or-leave-it offers (5.41), the flow Bellman equations hold iff
  `V₀ = 0`, `V₁ = c(q)` and `c(q) = s u(q)/(r + s)` (`bellman_iff`). For `r > 0` there is a unique
  `q > 0` solving (5.42) (`existsUnique_542`, `qSTW`), and the solutions `q ≥ 0` are exactly `0`
  (the nonmonetary equilibrium) and `qSTW` (`eq_542_iff`). Comparative statics: `∂q/∂σ > 0`,
  `∂q/∂M < 0`, `∂q/∂r < 0` (`qSTW_strictMonoOn_sigma`, `qSTW_strictAntiOn_M`,
  `qSTW_strictAntiOn_r`); (5.42) is the condition (5.7) of Section 5.1.1 with `s` for `σ`
  (`eq_542_iff_57`).
* (5.43)–(5.45): with `c(q) = q`, `V₀ = 0`, `V₁ = q`, (5.43) is the ODE
  `q̇ = f(q) = (r + s) q − s u(q)` (`eq_545_iff`, and (5.44) holds trivially, `eq_544`). The phase
  line `f` passes through the origin and is strictly convex (`f_zero`, `f_strictConvexOn`), is
  negative on `(0, q^ss)` and positive beyond (`f_neg_iff`, `f_pos_iff`), so `q^ss` is its unique
  positive zero (`f_eq_zero_iff`).
* Dynamics (any solution with `HasDerivAt` on `[0, ∞)`, no existence theorem needed): from
  `q(0) ∈ (0, q^ss)` with `q ≥ 0`, the value of money never rises above `q(0)` (`le_init`), is
  nonincreasing (`antitoneOn`), strictly decreasing as long as it is positive
  (`strictly_decreasing_while_pos`, `strictAntiOn_of_pos`), and tends to `0` (`tendsto_zero`).
  From `q(0) > q^ss` it grows at least linearly, is unbounded and the match surplus turns
  negative (`linear_lower_bound`, `tendsto_atTop`, `eventually_surplus_neg`).
* Instance `u = 2√q`, `c = q`, `r = s = 1` (`q^ss = 1`): for every `q₀ ∈ (0, 1)` the explicit
  solution `q(t) = (max(1 − (1 − √q₀) e^t, 0))²` (`sqrtPath`) solves (5.45) for all `t`
  (`sqrtPath_hasDerivAt`), a continuum of nonstationary equilibria; it reaches `0` in finite
  time and stays there (`sqrtPath_eq_zero`), so the decline is not strict for all `t`
  (`sqrtPath_not_strictAntiOn`).
-/

namespace NosalRocheteau.PropertiesOfMoney.ShiTrejosWright

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs

variable {P : DMPrefs}

/-! ### Steady states (5.39)–(5.42) -/

/-- Nosal and Rocheteau (2011), p. 123: the buyer's meeting rate `s = σ(1 − M)` is positive for
`σ > 0` and `M < 1`. -/
theorem s_pos {σ M : ℝ} (hσ : 0 < σ) (hM1 : M < 1) : 0 < σ * (1 - M) :=
  mul_pos hσ (by linarith)

/-- Nosal and Rocheteau (2011), pp. 123–124, eqs. (5.39)–(5.42): for `r > 0` and `s, σM ≥ 0`,
the flow Bellman equations (5.39)–(5.40) with the take-it-or-leave-it offer (5.41) hold iff
`V₀ = 0`, `V₁ = c(q)` and `c(q) = s u(q)/(r + s)` (5.42). -/
theorem bellman_iff {r s σM V₁ V₀ q : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    (r * V₁ = s * (P.u q + V₀ - V₁) ∧ r * V₀ = σM * (-P.c q + V₁ - V₀) ∧ P.c q = V₁ - V₀) ↔
      (V₀ = 0 ∧ V₁ = P.c q ∧ P.c q = s / (r + s) * P.u q) := by
  have hrs : 0 < r + s := by linarith
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hV0 : V₀ = 0 := by
      have : r * V₀ = 0 := by rw [h2, h3]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hr.ne'
      · exact h
    have hV1 : V₁ = P.c q := by rw [h3, hV0, sub_zero]
    refine ⟨hV0, hV1, ?_⟩
    rw [hV0, hV1] at h1
    field_simp
    linarith
  · rintro ⟨h0, h1, h2⟩
    rw [h0, h1]
    refine ⟨?_, by ring, by ring⟩
    rw [h2]
    field_simp
    ring

/-- Nosal and Rocheteau (2011), p. 124: the meeting-rate factor `s/(r + s)` lies in `(0, 1)`. -/
theorem kSTW_mem {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : 0 < s / (r + s) ∧ s / (r + s) ≤ 1 :=
  ⟨Env.sigma_div_pos hr.le hs, (Env.sigma_div_lt_one hr hs).le⟩

/-- Nosal and Rocheteau (2011), p. 124: the monetary steady state `q`, the unique positive root
of (5.42) `c(q) = s u(q)/(r + s)`, `s = σ(1 − M)`. -/
noncomputable def qSTW (P : DMPrefs) (r σ M : ℝ) : ℝ := P.qhat (σ * (1 - M) / (r + σ * (1 - M)))

/-- Nosal and Rocheteau (2011), p. 124 (T5.16): `qSTW > 0` solves (5.42). -/
theorem qSTW_spec {r σ M : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hM1 : M < 1) :
    0 < qSTW P r σ M ∧
      P.c (qSTW P r σ M) = σ * (1 - M) / (r + σ * (1 - M)) * P.u (qSTW P r σ M) := by
  have hk := kSTW_mem hr (s_pos hσ hM1)
  exact P.qhat_spec (P.exists_root_of_le_one hk.1 hk.2)

/-- Nosal and Rocheteau (2011), p. 124 (T5.16): (5.42) has a unique solution `q > 0`: a unique
steady-state monetary equilibrium. -/
theorem existsUnique_542 {r σ M : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hM1 : M < 1) :
    ∃! q, 0 < q ∧ P.c q = σ * (1 - M) / (r + σ * (1 - M)) * P.u q :=
  ⟨qSTW P r σ M, qSTW_spec hr hσ hM1, fun _ ⟨hq, e⟩ => P.eq_qhat hq e⟩

/-- Nosal and Rocheteau (2011), p. 124 (T5.16): the solutions `q ≥ 0` of (5.42) are exactly `0`
(there always exists a nonmonetary equilibrium) and the monetary steady state `qSTW`. -/
theorem eq_542_iff {r σ M q : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hM1 : M < 1) (hq : 0 ≤ q) :
    P.c q = σ * (1 - M) / (r + σ * (1 - M)) * P.u q ↔ q = 0 ∨ q = qSTW P r σ M := by
  constructor
  · intro h
    rcases hq.lt_or_eq with hpos | hzero
    · exact Or.inr (P.eq_qhat hpos h)
    · exact Or.inl hzero.symm
  · rintro (h | h)
    · rw [h, P.c_zero, P.u_zero, mul_zero]
    · rw [h]; exact (qSTW_spec hr hσ hM1).2

/-- Nosal and Rocheteau (2011), p. 124 ("the two models have the same equilibrium condition"):
in terms of real balances `φ = c(q)`, (5.42) is (5.7), `φ = s/(r + s) u ∘ c⁻¹(φ)`, with
`s = σ(1 − M)` in place of `σ`. -/
theorem eq_542_iff_57 {k q : ℝ} (hq : 0 ≤ q) :
    P.c q = k * P.u q ↔ P.c q = k * P.u (P.cinv (P.c q)) := by
  rw [P.cinv_c hq]

/-- Nosal and Rocheteau (2011), p. 124 (T5.16): `∂q/∂σ > 0`. -/
theorem qSTW_strictMonoOn_sigma {r M : ℝ} (hr : 0 < r) (hM1 : M < 1) :
    StrictMonoOn (fun σ => qSTW P r σ M) (Set.Ioi 0) := by
  intro σ₁ (h1 : 0 < σ₁) σ₂ (h2 : 0 < σ₂) h12
  have hs1 := s_pos h1 hM1
  have hs2 := s_pos h2 hM1
  have hss : σ₁ * (1 - M) < σ₂ * (1 - M) := mul_lt_mul_of_pos_right h12 (by linarith)
  have hk := Env.sigma_div_strictMonoOn hr (Set.mem_Ioi.mpr hs1) (Set.mem_Ioi.mpr hs2) hss
  have hk2 := kSTW_mem hr hs2
  exact (P.qhat_strictMono (kSTW_mem hr hs1).1 hk (P.exists_root_of_le_one hk2.1 hk2.2)).2

/-- Nosal and Rocheteau (2011), p. 124 (T5.16): `∂q/∂M < 0` on `M ∈ (0, 1)`: unlike in
Section 5.1.1, the quantity traded depends on the money supply. -/
theorem qSTW_strictAntiOn_M {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    StrictAntiOn (fun M => qSTW P r σ M) (Set.Ioo 0 1) := by
  intro M₁ h1 M₂ h2 h12
  have hs1 := s_pos hσ h1.2
  have hs2 := s_pos hσ h2.2
  have hss : σ * (1 - M₂) < σ * (1 - M₁) := mul_lt_mul_of_pos_left (by linarith) hσ
  have hk := Env.sigma_div_strictMonoOn hr (Set.mem_Ioi.mpr hs2) (Set.mem_Ioi.mpr hs1) hss
  have hk1 := kSTW_mem hr hs1
  exact (P.qhat_strictMono (kSTW_mem hr hs2).1 hk (P.exists_root_of_le_one hk1.1 hk1.2)).2

/-- Nosal and Rocheteau (2011), p. 124 (T5.16): `∂q/∂r < 0`. -/
theorem qSTW_strictAntiOn_r {σ M : ℝ} (hσ : 0 < σ) (hM1 : M < 1) :
    StrictAntiOn (fun r => qSTW P r σ M) (Set.Ioi 0) := by
  intro r₁ (h1 : 0 < r₁) r₂ (h2 : 0 < r₂) h12
  have hs := s_pos hσ hM1
  have hk := Env.sigma_div_strictAntiOn hs (Set.mem_Ici.mpr h1.le) (Set.mem_Ici.mpr h2.le) h12
  have hk1 := kSTW_mem h1 hs
  exact (P.qhat_strictMono (kSTW_mem h2 hs).1 hk (P.exists_root_of_le_one hk1.1 hk1.2)).2

/-! ### Dynamics (5.43)–(5.45) -/

/-- Nosal and Rocheteau (2011), p. 124, eq. (5.45): the right side of the ODE,
`f(q) = (r + s) q − s u(q)`, with `s = σ(1 − M)`. -/
noncomputable def f (P : DMPrefs) (r s q : ℝ) : ℝ := (r + s) * q - s * P.u q

/-- Nosal and Rocheteau (2011), p. 124, eqs. (5.43) and (5.45): with `V₀ = 0` and `V₁ = q`, the
buyer's flow Bellman equation `r V₁ = s(u(q) + V₀ − V₁) + V̇₁` holds iff `V̇₁ = f(q)`. -/
theorem eq_545_iff {r s q v : ℝ} : r * q = s * (P.u q + 0 - q) + v ↔ v = f P r s q := by
  unfold f
  constructor <;> intro h <;> linarith

/-- Nosal and Rocheteau (2011), p. 124, eq. (5.44): with `V₀ = 0` (so `V̇₀ = 0`), `V₁ = q` and
`c(q) = q`, the seller's flow Bellman equation holds identically. -/
theorem eq_544 (r σM q : ℝ) : r * (0 : ℝ) = σM * (-q + q - 0) + 0 := by ring

/-- Nosal and Rocheteau (2011), p. 124: the phase line goes through the origin, `f(0) = 0`. -/
theorem f_zero {r s : ℝ} : f P r s 0 = 0 := by simp [f, P.u_zero]

/-- Nosal and Rocheteau (2011), p. 124 (T5.17): the phase line `f` is strictly convex on
`[0, ∞)` for `s > 0`. -/
theorem f_strictConvexOn {r s : ℝ} (hs : 0 < s) : StrictConvexOn ℝ (Set.Ici 0) (f P r s) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h := P.u_strictConcaveOn.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have h' := mul_lt_mul_of_pos_left h hs
  unfold f
  nlinarith [h']

/-- Nosal and Rocheteau (2011), p. 124: with `c(q) = q`, `f(q) = (r + s)(c(q) − s u(q)/(r + s))`
for `q ≥ 0`. -/
theorem f_eq (hc : ∀ q, 0 ≤ q → P.c q = q) {r s q : ℝ} (hr : 0 < r) (hs : 0 < s) (hq : 0 ≤ q) :
    f P r s q = (r + s) * (P.c q - s / (r + s) * P.u q) := by
  rw [hc q hq, f]
  have : r + s ≠ 0 := by linarith
  field_simp

/-- Nosal and Rocheteau (2011), p. 125, Fig. 5.7: with `c(q) = q`, for `q > 0`, `f(q) < 0` iff
`q < q^ss`. -/
theorem f_neg_iff (hc : ∀ q, 0 ≤ q → P.c q = q) {r s q : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hq : 0 < q) : f P r s q < 0 ↔ q < P.qhat (s / (r + s)) := by
  have hk := kSTW_mem hr hs
  rw [← P.c_lt_mul_u_iff_lt_qhat hq (P.exists_root_of_le_one hk.1 hk.2), f_eq hc hr hs hq.le]
  constructor
  · intro h
    by_contra hge
    push Not at hge
    have : 0 ≤ (r + s) * (P.c q - s / (r + s) * P.u q) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- Nosal and Rocheteau (2011), p. 125, Fig. 5.7: with `c(q) = q`, for `q > 0`, `f(q) > 0` iff
`q > q^ss`. -/
theorem f_pos_iff (hc : ∀ q, 0 ≤ q → P.c q = q) {r s q : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hq : 0 < q) : 0 < f P r s q ↔ P.qhat (s / (r + s)) < q := by
  have hk := kSTW_mem hr hs
  have hiff := P.c_le_mul_u_iff_le_qhat hq (P.exists_root_of_le_one hk.1 hk.2)
  rw [f_eq hc hr hs hq.le]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := hiff.mpr hle
    have : (r + s) * (P.c q - s / (r + s) * P.u q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  · intro h
    have : ¬ P.c q ≤ s / (r + s) * P.u q := fun h' => absurd (hiff.mp h') (not_le.mpr h)
    push Not at this
    exact mul_pos (by linarith) (by linarith)

/-- Nosal and Rocheteau (2011), p. 125, Fig. 5.7 (T5.17): with `c(q) = q`, the zeros `q ≥ 0` of
the phase line are `0` and the unique positive zero `q^ss = q̂(s/(r + s))`, the steady state. -/
theorem f_eq_zero_iff (hc : ∀ q, 0 ≤ q → P.c q = q) {r s q : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hq : 0 ≤ q) : f P r s q = 0 ↔ q = 0 ∨ q = P.qhat (s / (r + s)) := by
  constructor
  · intro h
    rcases hq.lt_or_eq with hpos | hzero
    · right
      rcases lt_trichotomy q (P.qhat (s / (r + s))) with hlt | heq | hgt
      · exact absurd h ((f_neg_iff hc hr hs hpos).mpr hlt).ne
      · exact heq
      · exact absurd h ((f_pos_iff hc hr hs hpos).mpr hgt).ne'
    · exact Or.inl hzero.symm
  · rintro (h | h)
    · rw [h, f_zero]
    · have hk := kSTW_mem hr hs
      have hsp := P.qhat_spec (P.exists_root_of_le_one hk.1 hk.2)
      rw [h, f_eq hc hr hs hsp.1.le, hsp.2, sub_self, mul_zero]

/-- Nosal and Rocheteau (2011), p. 125: `f(q) ≤ 0` on `[0, q^ss]`. -/
theorem f_nonpos (hc : ∀ q, 0 ≤ q → P.c q = q) {r s q : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hq : 0 ≤ q) (hqs : q ≤ P.qhat (s / (r + s))) : f P r s q ≤ 0 := by
  rcases hq.lt_or_eq with hpos | hzero
  · rcases hqs.lt_or_eq with hlt | heq
    · exact ((f_neg_iff hc hr hs hpos).mpr hlt).le
    · exact ((f_eq_zero_iff hc hr hs hq).mpr (Or.inr heq)).le
  · rw [← hzero, f_zero]

variable {r s : ℝ} {q : ℝ → ℝ}

/-- Nosal and Rocheteau (2011), p. 125: a differentiable path is continuous on `[a, b] ⊆ [0, ∞)`. -/
theorem continuousOn_of_deriv (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t) {a b : ℝ}
    (ha : 0 ≤ a) : ContinuousOn q (Set.Icc a b) := fun t ht =>
  (hd t (ha.trans ht.1)).continuousAt.continuousWithinAt

/-- Nosal and Rocheteau (2011), p. 125, Fig. 5.7 (T5.17): with `c(q) = q`, a solution of (5.45)
starting in `(0, q^ss)` never rises above its initial value. -/
theorem le_init (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t)
    (h0 : q 0 ∈ Set.Ioo 0 (P.qhat (s / (r + s)))) {t : ℝ} (ht : 0 ≤ t) : q t ≤ q 0 := by
  refine image_le_of_deriv_right_lt_deriv_boundary' (f' := fun x => f P r s (q x))
    (B := fun _ => q 0) (B' := fun _ => 0) (continuousOn_of_deriv hd le_rfl)
    (fun x hx => (hd x hx.1).hasDerivWithinAt) le_rfl continuousOn_const
    (fun x _ => hasDerivWithinAt_const _ _ _) (fun x _ hx => ?_) ⟨ht, le_rfl⟩
  have hx' : q x = q 0 := hx
  change f P r s (q x) < 0
  rw [hx']
  exact (f_neg_iff hc hr hs h0.1).mpr h0.2

/-- Nosal and Rocheteau (2011), p. 125 (T5.17): with `c(q) = q`, a nonnegative solution of (5.45)
starting in `(0, q^ss)` is nonincreasing on `[0, ∞)`: the value of money decreases over time. -/
theorem antitoneOn (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ q t)
    (h0 : q 0 ∈ Set.Ioo 0 (P.qhat (s / (r + s)))) : AntitoneOn q (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ici] at ht
    exact (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at ht
    have ht' : 0 ≤ t := le_of_lt ht
    rw [(hd t ht').deriv]
    exact f_nonpos hc hr hs (hnn t ht') ((le_init hc hr hs hd h0 ht').trans h0.2.le)

/-- Nosal and Rocheteau (2011), p. 125 (T5.17): with `c(q) = q`, a nonnegative solution of (5.45)
starting in `(0, q^ss)` is strictly decreasing as long as it is positive. -/
theorem strictly_decreasing_while_pos (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ q t)
    (h0 : q 0 ∈ Set.Ioo 0 (P.qhat (s / (r + s)))) {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ < t₂)
    (hpos : 0 < q t₂) : q t₂ < q t₁ := by
  have hanti := antitoneOn hc hr hs hd hnn h0
  refine strictAntiOn_of_deriv_neg (convex_Icc t₁ t₂) (continuousOn_of_deriv hd h1)
    (fun x hx => ?_) ⟨le_rfl, h12.le⟩ ⟨h12.le, le_rfl⟩ h12
  rw [interior_Icc] at hx
  have hx0 : 0 ≤ x := h1.trans hx.1.le
  rw [(hd x hx0).deriv]
  have hqx : q t₂ ≤ q x :=
    hanti (Set.mem_Ici.mpr hx0) (Set.mem_Ici.mpr (h1.trans h12.le)) hx.2.le
  exact (f_neg_iff hc hr hs (hpos.trans_le hqx)).mpr ((le_init hc hr hs hd h0 hx0).trans_lt h0.2)

/-- Nosal and Rocheteau (2011), p. 125 (T5.17): with `c(q) = q`, a solution of (5.45) starting in
`(0, q^ss)` that stays positive is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_of_pos (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t) (hpos : ∀ t, 0 ≤ t → 0 < q t)
    (h0 : q 0 ∈ Set.Ioo 0 (P.qhat (s / (r + s)))) : StrictAntiOn q (Set.Ici 0) :=
  fun _ h1 t₂ _ h12 => strictly_decreasing_while_pos hc hr hs hd (fun t ht => (hpos t ht).le) h0
    h1 h12 (hpos t₂ (h1.trans h12.le))

/-- Nosal and Rocheteau (2011), p. 125 (T5.17): with `c(q) = q`, a solution of (5.45) starting in
`(0, q^ss)` comes arbitrarily close to `0`. -/
theorem exists_lt (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t)
    (h0 : q 0 ∈ Set.Ioo 0 (P.qhat (s / (r + s)))) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 ≤ t ∧ q t < ε := by
  by_contra hcon
  push Not at hcon
  -- `q` stays in `[ε, q 0]`, where `f ≤ -δ < 0`
  have hε0 : ε ≤ q 0 := hcon 0 le_rfl
  set δ := -max (f P r s ε) (f P r s (q 0)) with hδ
  have hfε : f P r s ε < 0 := (f_neg_iff hc hr hs hε).mpr (hε0.trans_lt h0.2)
  have hf0 : f P r s (q 0) < 0 := (f_neg_iff hc hr hs h0.1).mpr h0.2
  have hδpos : 0 < δ := by rw [hδ, neg_pos]; exact max_lt hfε hf0
  have hbound : ∀ x, 0 ≤ x → f P r s (q x) ≤ -δ := by
    intro x hx
    rw [hδ, neg_neg]
    exact (f_strictConvexOn hs).convexOn.le_max_of_mem_Icc (Set.mem_Ici.mpr hε.le)
      (Set.mem_Ici.mpr h0.1.le) ⟨hcon x hx, le_init hc hr hs hd h0 hx⟩
  set T := q 0 / δ + 1
  have hT : 0 ≤ T := by
    have := div_nonneg h0.1.le hδpos.le
    simp only [T]
    linarith
  have hlin : q T ≤ q 0 - δ * T :=
    image_le_of_deriv_right_le_deriv_boundary (f' := fun x => f P r s (q x))
      (B := fun x => q 0 - δ * x) (B' := fun _ => -δ) (continuousOn_of_deriv hd le_rfl)
      (fun x hx => (hd x hx.1).hasDerivWithinAt) (by simp)
      ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn)
      (fun x _ => by
        have := ((hasDerivAt_id x).const_mul δ).const_sub (q 0)
        simp only [mul_one] at this
        exact this.hasDerivWithinAt)
      (fun x hx => hbound x hx.1) ⟨hT, le_rfl⟩
  have : δ * T = q 0 + δ := by
    simp only [T]
    field_simp
  have := hcon T hT
  linarith

/-- Nosal and Rocheteau (2011), p. 125, Fig. 5.7 (T5.17): with `c(q) = q`, a nonnegative solution
of (5.45) starting in `(0, q^ss)` tends to `0`: it converges to the nonmonetary equilibrium. -/
theorem tendsto_zero (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ q t)
    (h0 : q 0 ∈ Set.Ioo 0 (P.qhat (s / (r + s)))) : Tendsto q atTop (𝓝 0) := by
  have hanti := antitoneOn hc hr hs hd hnn h0
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact ha.trans_le (hnn t ht)
  · obtain ⟨t₀, ht₀, hlt⟩ := exists_lt hc hr hs hd h0 ha
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact (hanti (Set.mem_Ici.mpr ht₀) (Set.mem_Ici.mpr (ht₀.trans ht)) ht).trans_lt hlt

/-- Nosal and Rocheteau (2011), p. 125: with `c(q) = q`, above the steady state the phase line is
at least its value at any larger starting point: `f(y) ≥ f(q₀)` for `y ≥ q₀ > q^ss`. -/
theorem f_le_of_ge (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s) {q₀ y : ℝ}
    (h0 : P.qhat (s / (r + s)) < q₀) (hy : q₀ ≤ y) : f P r s q₀ ≤ f P r s y := by
  have hk := kSTW_mem hr hs
  have hsp := P.qhat_spec (P.exists_root_of_le_one hk.1 hk.2)
  set qs := P.qhat (s / (r + s))
  have hfs : f P r s qs = 0 := (f_eq_zero_iff hc hr hs hsp.1.le).mpr (Or.inr rfl)
  have hf0 : 0 < f P r s q₀ := (f_pos_iff hc hr hs (hsp.1.trans h0)).mpr h0
  rcases hy.lt_or_eq with hlt | heq
  · have hd : 0 < y - qs := by linarith
    have ha : 0 ≤ (y - q₀) / (y - qs) := div_nonneg (by linarith) hd.le
    have hb : 0 ≤ (q₀ - qs) / (y - qs) := div_nonneg (by linarith) hd.le
    have hab : (y - q₀) / (y - qs) + (q₀ - qs) / (y - qs) = 1 := by field_simp; ring
    have key := (f_strictConvexOn (P := P) (r := r) hs).convexOn.2 (Set.mem_Ici.mpr hsp.1.le)
      (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ y)) ha hb hab
    have hpt : ((y - q₀) / (y - qs)) • qs + ((q₀ - qs) / (y - qs)) • y = q₀ := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [hpt] at key
    simp only [smul_eq_mul, hfs, mul_zero, zero_add] at key
    have hb1 : (q₀ - qs) / (y - qs) ≤ 1 := by rw [div_le_one hd]; linarith
    have hfy : 0 < f P r s y := by
      by_contra hneg
      push Not at hneg
      nlinarith
    nlinarith
  · rw [heq]

/-- Nosal and Rocheteau (2011), p. 125 (T5.17): with `c(q) = q`, a solution of (5.45) starting at
`q₀ > q^ss` grows at least linearly: `q(t) ≥ q₀ + f(q₀) t/2`. -/
theorem linear_lower_bound (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t) (h0 : P.qhat (s / (r + s)) < q 0)
    {t : ℝ} (ht : 0 ≤ t) : q 0 + f P r s (q 0) / 2 * t ≤ q t := by
  have hk := kSTW_mem hr hs
  have hsp := P.qhat_spec (P.exists_root_of_le_one hk.1 hk.2)
  have hf0 : 0 < f P r s (q 0) := (f_pos_iff hc hr hs (hsp.1.trans h0)).mpr h0
  refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun x => q 0 + f P r s (q 0) / 2 * x)
    (f' := fun _ => f P r s (q 0) / 2) (B := q) (B' := fun x => f P r s (q x))
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn)
    (fun x _ => by
      have := ((hasDerivAt_id x).const_mul (f P r s (q 0) / 2)).const_add (q 0)
      simp only [mul_one] at this
      exact this.hasDerivWithinAt) (by simp) (continuousOn_of_deriv hd le_rfl)
    (fun x hx => (hd x hx.1).hasDerivWithinAt) (fun x hx he => ?_) ⟨ht, le_rfl⟩
  have he' : q 0 + f P r s (q 0) / 2 * x = q x := he
  change f P r s (q 0) / 2 < f P r s (q x)
  have hge : q 0 ≤ q x := by rw [← he']; nlinarith [hx.1]
  have := f_le_of_ge hc hr hs h0 hge
  linarith

/-- Nosal and Rocheteau (2011), p. 125 (T5.17): with `c(q) = q`, a solution of (5.45) starting
above `q^ss` is unbounded: the value of money would become unbounded. -/
theorem tendsto_atTop (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t) (h0 : P.qhat (s / (r + s)) < q 0) :
    Tendsto q atTop atTop := by
  have hk := kSTW_mem hr hs
  have hsp := P.qhat_spec (P.exists_root_of_le_one hk.1 hk.2)
  have hf0 : 0 < f P r s (q 0) := (f_pos_iff hc hr hs (hsp.1.trans h0)).mpr h0
  have hlin : Tendsto (fun t => q 0 + f P r s (q 0) / 2 * t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by positivity))
  refine tendsto_atTop_mono' _ ?_ hlin
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact linear_lower_bound hc hr hs hd h0 ht

/-- Nosal and Rocheteau (2011), p. 125 (T5.17): with `c(q) = q`, along a solution of (5.45)
starting above `q^ss` the match surplus `u(q) − c(q)` eventually becomes negative. -/
theorem eventually_surplus_neg (hc : ∀ q, 0 ≤ q → P.c q = q) (hr : 0 < r) (hs : 0 < s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (f P r s (q t)) t) (h0 : P.qhat (s / (r + s)) < q 0) :
    ∀ᶠ t in atTop, P.surplus (q t) < 0 := by
  filter_upwards [(tendsto_atTop hc hr hs hd h0).eventually_gt_atTop P.qbar] with t ht
  exact P.surplus_neg ht

/-! ### The instance `u = 2√q`, `c = q`, `r = s = 1` -/

/-- Nosal and Rocheteau (2011), p. 125 (instance): `(max(x, 0))²` has derivative `2 max(x, 0)`
everywhere. -/
theorem hasDerivAt_sq_max (x : ℝ) :
    HasDerivAt (fun y : ℝ => max y 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h : (fun y : ℝ => max y 0 ^ 2) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y (hy : y < 0)
      simp [max_eq_right hy.le]
    rw [max_eq_right hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h
  · subst hx
    have h1 : HasDerivWithinAt (fun y : ℝ => max y 0 ^ 2) 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
        (fun y (hy : y ≤ 0) => by simp [max_eq_right hy]) (by simp)
    have h2 : HasDerivWithinAt (fun y : ℝ => max y 0 ^ 2) 0 (Set.Ici 0) 0 := by
      have h : HasDerivWithinAt (fun y : ℝ => y ^ 2) 0 (Set.Ici 0) 0 := by
        convert (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt using 1
        norm_num
      exact h.congr (fun y (hy : 0 ≤ y) => by simp [max_eq_left hy]) (by simp)
    have := h1.union h2
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
    rw [max_self, mul_zero]
    exact this
  · have h : (fun y : ℝ => max y 0 ^ 2) =ᶠ[𝓝 x] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
      simp [max_eq_left hy.le]
    rw [max_eq_left hx.le]
    have : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      convert hasDerivAt_pow 2 x using 1
      norm_num
    exact this.congr_of_eventuallyEq h

/-- Nosal and Rocheteau (2011), p. 125 (instance): the explicit path
`q(t) = (max(1 − (1 − p₀) e^t, 0))²`, `p₀ = √q(0)`. -/
noncomputable def sqrtPath (p₀ t : ℝ) : ℝ := max (1 - (1 - p₀) * Real.exp t) 0 ^ 2

/-- Nosal and Rocheteau (2011), p. 125 (instance): with `u = 2√q`, `c = q`, `r = s = 1` the steady
state is `q^ss = q̂(1/2) = 1`. -/
theorem sqrtLinear_qss : Examples.sqrtLinear.qhat (1 / (1 + 1)) = 1 := by
  refine (Examples.sqrtLinear.eq_qhat one_pos ?_).symm
  change (1 : ℝ) = 1 / (1 + 1) * (2 * Real.sqrt 1)
  rw [Real.sqrt_one]
  norm_num

/-- Nosal and Rocheteau (2011), p. 125, eq. (5.45) (instance): for every `p₀`, `sqrtPath p₀`
solves `q̇ = 2q − 2√q`, i.e. (5.45) with `u = 2√q`, `r = s = 1`, at every `t`. -/
theorem sqrtPath_hasDerivAt (p₀ t : ℝ) :
    HasDerivAt (sqrtPath p₀) (f Examples.sqrtLinear 1 1 (sqrtPath p₀ t)) t := by
  set g : ℝ → ℝ := fun t => 1 - (1 - p₀) * Real.exp t with hg
  have hgd : HasDerivAt g (-((1 - p₀) * Real.exp t)) t := by
    have := ((Real.hasDerivAt_exp t).const_mul (1 - p₀)).const_sub 1
    simpa using this
  have hcomp := (hasDerivAt_sq_max (g t)).comp t hgd
  have hval : f Examples.sqrtLinear 1 1 (sqrtPath p₀ t) =
      2 * max (g t) 0 * -((1 - p₀) * Real.exp t) := by
    have hm : 0 ≤ max (g t) 0 := le_max_right _ _
    change (1 + 1) * max (g t) 0 ^ 2 - 1 * (2 * Real.sqrt (max (g t) 0 ^ 2)) = _
    rw [Real.sqrt_sq hm]
    have he : -((1 - p₀) * Real.exp t) = g t - 1 := by simp only [hg]; ring
    rw [he]
    rcases le_total (g t) 0 with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  rw [hval]
  exact hcomp

/-- Nosal and Rocheteau (2011), p. 125 (instance, a continuum of nonstationary equilibria): for
every `q₀ ∈ (0, q^ss) = (0, 1)` there is a nonnegative solution of (5.45) with `q(0) = q₀`. -/
theorem sqrt_continuum {q₀ : ℝ} (hq : q₀ ∈ Set.Ioo 0 1) :
    ∃ q : ℝ → ℝ, q 0 = q₀ ∧ (∀ t, HasDerivAt q (f Examples.sqrtLinear 1 1 (q t)) t) ∧
      ∀ t, 0 ≤ q t := by
  refine ⟨sqrtPath (Real.sqrt q₀), ?_, sqrtPath_hasDerivAt _, fun t => sq_nonneg _⟩
  have hs := Real.sqrt_nonneg q₀
  simp only [sqrtPath, Real.exp_zero, mul_one, sub_sub_cancel, max_eq_left hs,
    Real.sq_sqrt hq.1.le]

/-- Nosal and Rocheteau (2011), p. 125 (instance): for `p₀ ∈ (0, 1)`, `sqrtPath p₀` reaches `0` at
`T = log(1/(1 − p₀)) > 0` and stays there. -/
theorem sqrtPath_eq_zero {p₀ : ℝ} (hp : p₀ ∈ Set.Ioo 0 1) {t : ℝ}
    (ht : Real.log (1 / (1 - p₀)) ≤ t) : sqrtPath p₀ t = 0 := by
  have h1 : 0 < 1 - p₀ := by linarith [hp.2]
  have hexp : 1 / (1 - p₀) ≤ Real.exp t := by
    rw [← Real.exp_log (by positivity : 0 < 1 / (1 - p₀))]
    exact Real.exp_le_exp.mpr ht
  have : 1 ≤ (1 - p₀) * Real.exp t := by
    rw [div_le_iff₀ h1] at hexp
    linarith
  simp only [sqrtPath, max_eq_right (by linarith : 1 - (1 - p₀) * Real.exp t ≤ 0)]
  norm_num

/-- Nosal and Rocheteau (2011), p. 125 (instance): for `p₀ ∈ (0, 1)` the absorption time
`log(1/(1 − p₀))` is positive. -/
theorem log_pos_absorb {p₀ : ℝ} (hp : p₀ ∈ Set.Ioo 0 1) : 0 < Real.log (1 / (1 - p₀)) := by
  have h1 : 0 < 1 - p₀ := by linarith [hp.2]
  exact Real.log_pos (by rw [lt_div_iff₀ h1]; linarith [hp.1])

/-- Nosal and Rocheteau (2011), p. 125 (instance): the solution `sqrtPath (1/2)` starts at
`q(0) = 1/4 ∈ (0, q^ss)`, solves (5.45) everywhere and is nonnegative, but is not strictly
decreasing on `[0, ∞)`: the value of money decreases (weakly) and is absorbed at `0` in finite
time. -/
theorem sqrtPath_not_strictAntiOn :
    sqrtPath (1 / 2) 0 = 1 / 4 ∧
      sqrtPath (1 / 2) 0 ∈ Set.Ioo 0 (Examples.sqrtLinear.qhat (1 / (1 + 1))) ∧
      (∀ t, HasDerivAt (sqrtPath (1 / 2)) (f Examples.sqrtLinear 1 1 (sqrtPath (1 / 2) t)) t) ∧
      ¬ StrictAntiOn (sqrtPath (1 / 2)) (Set.Ici 0) := by
  have h0 : sqrtPath (1 / 2) 0 = 1 / 4 := by
    simp only [sqrtPath, Real.exp_zero]
    norm_num
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hT := log_pos_absorb hp
  refine ⟨h0, ?_, sqrtPath_hasDerivAt _, fun hanti => ?_⟩
  · rw [h0, sqrtLinear_qss]; norm_num
  · have := hanti (Set.mem_Ici.mpr hT.le) (Set.mem_Ici.mpr (by linarith))
      (lt_add_one (Real.log (1 / (1 - 1 / 2))))
    rw [sqrtPath_eq_zero hp le_rfl, sqrtPath_eq_zero hp (by linarith)] at this
    exact lt_irrefl _ this

end NosalRocheteau.PropertiesOfMoney.ShiTrejosWright
