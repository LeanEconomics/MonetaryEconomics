/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.PhaseLine
import NREnvironment.Examples

/-!
# Example (4.19): a monotone phase line and paths to autarky

Nosal and Rocheteau (2011), Chapter 4, Section 4.1.2, pp. 71–72, eq. (4.19) and Fig. 4.5 (T4.9).

**Link to (4.16).** For `u(q) = q^(1−a)/(1 − a)` and `c(q) = q` with `0 < a < 1`
(`prefs`, the `DMPrefs` instance `Examples.powerPrefs a 0`), `q* = 1`, `c⁻¹(y) = y` and
`u'(q)/c'(q) = q^(−a)` (`prefs_c`, `prefs_cinv`, `prefs_ratio`), so the general phase line
`Equilibrium.Gamma` of (4.16) IS the printed (4.19) `PhaseLine.eq419` on `[0, ∞)`
(`Gamma_eq_eq419`), and the equilibria of the example are exactly the nonnegative solutions of
(4.19) (`isEquilibrium_iff`). The preferences satisfy `DMPrefs.Smooth` and the second-order mixin
`PhaseLine.C2Prefs` (`prefs_C2`), so the generic toolkit of `PhaseLine` applies.

**Shape of the phase line.** For `0 < β`, `0 < σ ≤ 1`, `M > 0`:
* `Γ` is strictly increasing on `[0, ∞)` (`eq419_strictMonoOn`);
* strictly concave on `[0, 1/M]` (`eq419_strictConcaveOn`), i.e. convex in the book's
  `(φ_t, φ_{t+1})` plane where `φ_{t+1} M < 1`, and linear with slope `β` above `1/M`; it is
  NOT concave on all of `[0, ∞)`: the slope jumps up from `β (1 − σ a)` to `β` at the kink
  (`eq419_not_concaveOn`). The book's wording ("convex ... when `φ_{t+1} M < 1` and linear
  otherwise") is exact; "concave" for the whole line would be false.
* the monetary steady state is `φ^ss = (1 + r/σ)^(−1/a)/M` (`phiss_eq`).

**Dynamics (Fig. 4.5).** Every `φ_0 ∈ [0, φ^ss]` starts an equilibrium (`exists_equilibrium`,
a continuum); if `0 < φ_0 < φ^ss` the path is strictly decreasing to `0` and the price level
`1/φ_t` strictly increases (`tendsto_zero`, `price_level_strictMono`); if `φ_0 = φ^ss` it is
stationary (`eq_phiss_of_eq`); if `φ_0 > φ^ss` it is strictly increasing, unbounded and violates
the feasibility bound of T4.6 (`unbounded`). Hence the monetary steady state is the unique
equilibrium that satisfies the feasibility bound and in which money does not lose its value
asymptotically (`unique_nonvanishing`, `existsUnique_nonvanishing`).

The printed condition `a < 1` must be `0 < a < 1` (`PhaseLine.eq419_lt_self_of_nonpos`, chain A).
-/

namespace NosalRocheteau.MoneyInEquilibrium.Example419

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand NosalRocheteau.MoneyInEquilibrium.Equilibrium
open NosalRocheteau.MoneyInEquilibrium.SteadyState NosalRocheteau.MoneyInEquilibrium.PhaseLine

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: the preferences of the example,
`u(q) = q^(1−a)/(1 − a)`, `c(q) = q`, with `0 < a < 1`. -/
noncomputable def prefs (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) : DMPrefs :=
  Examples.powerPrefs a 0 ha0 ha1 le_rfl

variable {a : ℝ} {ha0 : 0 < a} {ha1 : a < 1}

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: `c(q) = q`. -/
theorem prefs_c (q : ℝ) : (prefs a ha0 ha1).c q = q := by
  change (1 + 0 : ℝ)⁻¹ * q ^ ((1 : ℝ) + 0) = q
  simp

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: `c⁻¹(y) = y` for `y ≥ 0`. -/
theorem prefs_cinv {y : ℝ} (hy : 0 ≤ y) : (prefs a ha0 ha1).cinv y = y := by
  have h := (prefs a ha0 ha1).cinv_c hy
  rwa [prefs_c] at h

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: `u'(q) = q^(−a)` for `q > 0`. -/
theorem prefs_deriv_u {q : ℝ} (hq : 0 < q) : deriv (prefs a ha0 ha1).u q = q ^ (-a) :=
  (Examples.powerPrefs_hasDerivAt_u ha0 ha1 le_rfl hq).deriv

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: `c'(q) = 1` for `q > 0`. -/
theorem prefs_deriv_c {q : ℝ} (hq : 0 < q) : deriv (prefs a ha0 ha1).c q = 1 := by
  exact (Examples.powerPrefs_hasDerivAt_c ha0 ha1 le_rfl hq).deriv.trans (Real.rpow_zero q)

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: `u'(q)/c'(q) = q^(−a)` for `q > 0`. -/
theorem prefs_ratio {q : ℝ} (hq : 0 < q) : ratio (prefs a ha0 ha1) q = q ^ (-a) := by
  rw [ratio, prefs_deriv_u hq, prefs_deriv_c hq, div_one]

/-- Nosal and Rocheteau (2011), Ch 4, p. 71: the example satisfies `DMPrefs.Smooth`. -/
theorem prefs_smooth : (prefs a ha0 ha1).Smooth :=
  Examples.powerPrefs_smooth a 0 ha0 ha1 le_rfl

/-- Nosal and Rocheteau (2011), Ch 4, p. 71: `q* = 1` in example (4.19). -/
theorem prefs_qstar : (prefs a ha0 ha1).qstar = 1 :=
  Examples.powerPrefs_qstar ha0 ha1 le_rfl

/-- Nosal and Rocheteau (2011), Ch 4, appendix, p. 93 (second-order mixin for (4.19)):
`u''(q) = −a q^(−a−1) < 0`, `c'' = 0`. -/
noncomputable def prefs_C2 (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    C2Prefs (prefs a ha0 ha1) where
  u2 q := -a * q ^ (-a - 1)
  c2 _ := 0
  hasDerivAt_deriv_u q hq := by
    have h : HasDerivAt (fun y : ℝ => y ^ (-a)) (-a * q ^ (-a - 1)) q :=
      Real.hasDerivAt_rpow_const (Or.inl hq.ne')
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hq] with y (hy : 0 < y)
    exact prefs_deriv_u hy
  hasDerivAt_deriv_c q hq := by
    refine (hasDerivAt_const q (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hq] with y (hy : 0 < y)
    exact prefs_deriv_c hy
  u2_neg q hq := by
    have := Real.rpow_pos_of_pos hq (-a - 1)
    nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, (4.16) and (4.19), pp. 68 and 71: the general phase line
of (4.16) for the preferences of the example is the printed (4.19) on `[0, ∞)`. -/
theorem Gamma_eq_eq419 {β σ M x : ℝ} (hM : 0 < M) (hx : 0 ≤ x) :
    Gamma (prefs a ha0 ha1) β σ M x = eq419 a β σ M x := by
  have h1a : (1 : ℝ) - a ≠ 0 := by linarith
  rcases hx.lt_or_eq with hx | rfl
  · have hxM : 0 < x * M := mul_pos hx hM
    rw [Gamma, prefs_cinv hxM.le, prefs_ratio hxM, eq419]
    split_ifs with h
    · have h1 : 1 < (x * M) ^ (-a) :=
        Real.one_lt_rpow_of_pos_of_lt_one_of_neg hxM h (neg_neg_of_pos ha0)
      rw [max_eq_left (by linarith), mul_assoc σ, rpow_identity hx hM]
      ring
    · have h1 : (x * M) ^ (-a) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (not_lt.mp h) (by linarith)
      rw [max_eq_right (by linarith)]
      ring
  · simp [Gamma, eq419, Real.zero_rpow h1a]

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: the equilibria of the example are the
nonnegative solutions of (4.19). -/
theorem isEquilibrium_iff {β σ M : ℝ} (hM : 0 < M) {φ : ℕ → ℝ} :
    IsEquilibrium (prefs a ha0 ha1) β σ M φ ↔ (∀ t, 0 ≤ φ t) ∧ IsPath (eq419 a β σ M) φ := by
  constructor
  · intro h
    refine ⟨fun t => (h t).1, fun t => ?_⟩
    rw [← Gamma_eq_eq419 hM (h (t + 1)).1]
    exact (h t).2
  · rintro ⟨hnn, hp⟩ t
    refine ⟨hnn t, ?_⟩
    rw [Gamma_eq_eq419 hM (hnn (t + 1))]
    exact hp t

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: the nonlinear branch of (4.19),
`β[(1 − σ) x + σ x^(1−a) M^(−a)]`. -/
noncomputable def branch (a β σ M x : ℝ) : ℝ := β * ((1 - σ) * x + σ * x ^ (1 - a) * M ^ (-a))

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: the nonlinear branch is strictly increasing
on `[0, ∞)` for `β > 0`, `0 < σ ≤ 1`, `M > 0`. -/
theorem branch_strictMonoOn {β σ M : ℝ} (ha1' : a < 1) (hβ : 0 < β) (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hM : 0 < M) : StrictMonoOn (branch a β σ M) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  have h1 : x ^ (1 - a) < y ^ (1 - a) := Real.rpow_lt_rpow hx hxy (by linarith)
  have hMa : 0 < M ^ (-a) := Real.rpow_pos_of_pos hM _
  have h2 : σ * x ^ (1 - a) * M ^ (-a) < σ * y ^ (1 - a) * M ^ (-a) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1 hσ0) hMa
  have h3 : (1 - σ) * x ≤ (1 - σ) * y := mul_le_mul_of_nonneg_left hxy.le (by linarith)
  unfold branch
  exact mul_lt_mul_of_pos_left (by linarith) hβ

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: at the kink `x = 1/M` the nonlinear branch
equals `β/M`, so (4.19) is continuous there. -/
theorem branch_inv {β σ M : ℝ} (hM : 0 < M) : branch a β σ M M⁻¹ = β * M⁻¹ := by
  have hi : 0 < M⁻¹ := inv_pos.mpr hM
  rw [branch, mul_assoc σ, rpow_identity hi hM, inv_mul_cancel₀ hM.ne', Real.one_rpow]
  ring

/-- Nosal and Rocheteau (2011), Ch 4, (4.19), p. 71: on `[0, 1/M]` the phase line is the
nonlinear branch. -/
theorem eq419_eq_branch {β σ M x : ℝ} (hM : 0 < M) (hx : x ≤ M⁻¹) :
    eq419 a β σ M x = branch a β σ M x := by
  unfold eq419
  split_ifs with h
  · rfl
  · have : x = M⁻¹ := le_antisymm hx (by rw [inv_le_iff_one_le_mul₀ hM]; linarith)
    rw [this, branch_inv hM]

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, Fig. 4.5 (T4.9): for `0 < a < 1`, `β > 0`,
`0 < σ ≤ 1`, `M > 0`, the phase line (4.19) is strictly increasing on `[0, ∞)`. -/
theorem eq419_strictMonoOn {β σ M : ℝ} (ha1' : a < 1) (hβ : 0 < β) (hσ0 : 0 < σ)
    (hσ1 : σ ≤ 1) (hM : 0 < M) : StrictMonoOn (eq419 a β σ M) (Set.Ici 0) := by
  have hb := branch_strictMonoOn ha1' hβ hσ0 hσ1 hM
  have hi : 0 < M⁻¹ := inv_pos.mpr hM
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  by_cases hyM : y ≤ M⁻¹
  · rw [eq419_eq_branch hM (hxy.le.trans hyM), eq419_eq_branch hM hyM]
    exact hb hx hy hxy
  · push Not at hyM
    have hey : eq419 a β σ M y = β * y := by
      unfold eq419
      have : ¬ y * M < 1 := by
        rw [not_lt]; have := (inv_lt_iff_one_lt_mul₀ hM).mp hyM; linarith
      simp only [this, ↓reduceIte]
    rw [hey]
    by_cases hxM : x ≤ M⁻¹
    · rw [eq419_eq_branch hM hxM]
      rcases hxM.lt_or_eq with hlt | heq
      · have := hb hx hi.le hlt
        rw [branch_inv hM] at this
        nlinarith
      · rw [heq, branch_inv hM]; nlinarith
    · push Not at hxM
      have : ¬ x * M < 1 := by
        rw [not_lt]; have := (inv_lt_iff_one_lt_mul₀ hM).mp hxM; linarith
      unfold eq419
      simp only [this, ↓reduceIte]
      nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 (T4.9): the phase line of (4.16) is increasing on
`[0, ∞)` in example (4.19). -/
theorem Gamma_monotoneOn {β σ M : ℝ} (hβ : 0 < β) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hM : 0 < M) :
    MonotoneOn (Gamma (prefs a ha0 ha1) β σ M) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rw [Gamma_eq_eq419 hM hx, Gamma_eq_eq419 hM hy]
  exact (eq419_strictMonoOn ha1 hβ hσ0 hσ1 hM).monotoneOn hx hy hxy

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, Fig. 4.5 (T4.9): for `0 < a < 1`, `β, σ > 0`,
`M > 0`, the phase line (4.19) is strictly concave on `[0, 1/M]` (convex in the book's
`(φ_t, φ_{t+1})` plane where `φ_{t+1} M < 1`). -/
theorem eq419_strictConcaveOn {β σ M : ℝ} (ha0' : 0 < a) (ha1' : a < 1) (hβ : 0 < β)
    (hσ0 : 0 < σ) (hM : 0 < M) : StrictConcaveOn ℝ (Set.Icc 0 M⁻¹) (eq419 a β σ M) := by
  have hr := Real.strictConcaveOn_rpow (p := 1 - a) (by linarith) (by linarith)
  have hk : 0 < β * σ * M ^ (-a) := by have := Real.rpow_pos_of_pos hM (-a); positivity
  refine ⟨convex_Icc 0 M⁻¹, fun x hx y hy hxy s t hs ht hst => ?_⟩
  have hmem : s • x + t • y ∈ Set.Icc 0 M⁻¹ := convex_Icc 0 M⁻¹ hx hy hs.le ht.le hst
  rw [eq419_eq_branch hM hx.2, eq419_eq_branch hM hy.2, eq419_eq_branch hM hmem.2]
  have h := hr.2 (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) hxy hs ht hst
  simp only [smul_eq_mul] at h ⊢
  unfold branch
  have := mul_lt_mul_of_pos_left h hk
  nlinarith

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, Fig. 4.5 (precision of T4.9): for `0 < a < 1`,
`β, σ > 0`, `M > 0`, the phase line (4.19) is NOT concave on `[0, ∞)`: with `x = 1/(2M)`,
`y = 3/(2M)`, `Γ((x + y)/2) < (Γ(x) + Γ(y))/2` (the slope jumps up at the kink `1/M`); this
holds for every `a > 0`. -/
theorem eq419_not_concaveOn {β σ M : ℝ} (ha0' : 0 < a) (hβ : 0 < β)
    (hσ0 : 0 < σ) (hM : 0 < M) : ¬ ConcaveOn ℝ (Set.Ici 0) (eq419 a β σ M) := by
  intro hc
  have hi : 0 < M⁻¹ := inv_pos.mpr hM
  have hx : (0 : ℝ) ≤ M⁻¹ / 2 := by positivity
  have hy : (0 : ℝ) ≤ 3 * M⁻¹ / 2 := by positivity
  have h := hc.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have hmid : 1 / 2 * (M⁻¹ / 2) + 1 / 2 * (3 * M⁻¹ / 2) = M⁻¹ := by ring
  rw [hmid, eq419_eq_branch (x := M⁻¹) hM le_rfl, branch_inv hM,
    eq419_eq_branch (x := M⁻¹ / 2) hM (by linarith)] at h
  have hey : eq419 a β σ M (3 * M⁻¹ / 2) = β * (3 * M⁻¹ / 2) := by
    unfold eq419
    have : ¬ 3 * M⁻¹ / 2 * M < 1 := by
      rw [not_lt, show 3 * M⁻¹ / 2 * M = 3 / 2 * (M⁻¹ * M) by ring, inv_mul_cancel₀ hM.ne']
      norm_num
    simp only [this, ↓reduceIte]
  rw [hey] at h
  have hx0 : 0 < M⁻¹ / 2 := by positivity
  have hp : (M⁻¹ / 2) ^ (1 - a) * M ^ (-a) = M⁻¹ / 2 * (1 / 2) ^ (-a) := by
    rw [rpow_identity hx0 hM, show M⁻¹ / 2 * M = 1 / 2 * (M⁻¹ * M) by ring,
      inv_mul_cancel₀ hM.ne', mul_one]
  have hgt : 1 < (1 / 2 : ℝ) ^ (-a) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num) (by norm_num) (neg_neg_of_pos ha0')
  unfold branch at h
  rw [mul_assoc σ, hp] at h
  have hk : 0 < β * σ * (M⁻¹ / 2) := by positivity
  nlinarith [mul_lt_mul_of_pos_left hgt hk]

variable {β σ M : ℝ}

/-- Nosal and Rocheteau (2011), Ch 4, (4.17)–(4.19), pp. 70–71: in example (4.19) the monetary
steady state is `φ^ss = (1 + r/σ)^(−1/a)/M`. -/
theorem phiss_eq (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hM : 0 < M) :
    phiss (prefs a ha0 ha1) σ (Env.rate β) M = (1 + Env.rate β / σ) ^ (-1 / a) / M := by
  obtain ⟨-, hfix⟩ := eq419_fixed ha0 hβ0 hβ1 hσ0 hM
  have hk : 0 < 1 + Env.rate β / σ := by
    have := div_pos (Env.rate_pos hβ0 hβ1) hσ0; linarith
  have hx0 : 0 < (1 + Env.rate β / σ) ^ (-1 / a) / M := div_pos (Real.rpow_pos_of_pos hk _) hM
  have hG : (1 + Env.rate β / σ) ^ (-1 / a) / M =
      Gamma (prefs a ha0 ha1) β σ M ((1 + Env.rate β / σ) ^ (-1 / a) / M) := by
    rw [Gamma_eq_eq419 hM hx0.le, hfix]
  rcases (isSteady_iff prefs_smooth hβ0 hβ1 hσ0 hM hx0.le).mp hG with h | h
  · exact absurd h hx0.ne'
  · exact h.symm

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, Fig. 4.5 (T4.9): every `φ_0 ∈ [0, φ^ss]` starts an
equilibrium of example (4.19): a continuum of equilibria. -/
theorem exists_equilibrium (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hM : 0 < M) {y : ℝ}
    (hy : y ∈ Set.Icc 0 (phiss (prefs a ha0 ha1) σ (Env.rate β) M)) :
    ∃ φ : ℕ → ℝ, φ 0 = y ∧ IsEquilibrium (prefs a ha0 ha1) β σ M φ :=
  tioli_exists_equilibrium prefs_smooth (prefs_C2 a ha0 ha1) hβ0 hβ1 hσ0 hM hy

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, Fig. 4.5 (T4.9): in example (4.19), every
equilibrium with `0 < φ_0 < φ^ss` is strictly decreasing and tends to `0`. -/
theorem tendsto_zero (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hM : 0 < M)
    {φ : ℕ → ℝ} (he : IsEquilibrium (prefs a ha0 ha1) β σ M φ)
    (hφ0 : φ 0 ∈ Set.Ioo 0 (phiss (prefs a ha0 ha1) σ (Env.rate β) M)) :
    StrictAnti φ ∧ Tendsto φ atTop (𝓝 0) :=
  tioli_tendsto_zero prefs_smooth (prefs_C2 a ha0 ha1) hβ0 hβ1 hσ0 hM
    (Gamma_monotoneOn hβ0 hσ0 hσ1 hM) he hφ0

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 (T4.9): along these equilibria the price level
`1/φ_t` is strictly increasing (inflation with a constant money supply). -/
theorem price_level_strictMono (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hM : 0 < M) {φ : ℕ → ℝ} (he : IsEquilibrium (prefs a ha0 ha1) β σ M φ)
    (hφ0 : φ 0 ∈ Set.Ioo 0 (phiss (prefs a ha0 ha1) σ (Env.rate β) M)) :
    StrictMono fun t => (φ t)⁻¹ := by
  have hanti := (tendsto_zero hβ0 hβ1 hσ0 hσ1 hM he hφ0).1
  have hpos : ∀ t, 0 < φ t := by
    rcases he.eq_zero_or_pos hβ0 hσ0.le with h | h
    · exact absurd (h 0) hφ0.1.ne'
    · exact h
  intro s t hst
  exact (inv_lt_inv₀ (hpos s) (hpos t)).mpr (hanti hst)

/-- Nosal and Rocheteau (2011), Ch 4, p. 71 (T4.9): in example (4.19), an equilibrium with
`φ_0 = φ^ss` is stationary (`Γ` is strictly increasing, hence injective). -/
theorem eq_phiss_of_eq (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hM : 0 < M)
    {φ : ℕ → ℝ} (he : IsEquilibrium (prefs a ha0 ha1) β σ M φ)
    (hφ0 : φ 0 = phiss (prefs a ha0 ha1) σ (Env.rate β) M) (t : ℕ) :
    φ t = phiss (prefs a ha0 ha1) σ (Env.rate β) M := by
  have hss := phiss_pos prefs_smooth hσ0 (Env.rate_pos hβ0 hβ1) hM (P := prefs a ha0 ha1)
  have hfix : eq419 a β σ M (phiss (prefs a ha0 ha1) σ (Env.rate β) M) =
      phiss (prefs a ha0 ha1) σ (Env.rate β) M := by
    rw [← Gamma_eq_eq419 hM hss.le]
    exact ((isSteady_iff prefs_smooth hβ0 hβ1 hσ0 hM hss.le).mpr (Or.inr rfl)).symm
  have hmono := eq419_strictMonoOn ha1 hβ0 hσ0 hσ1 hM
  induction t with
  | zero => exact hφ0
  | succ n ih =>
    have h1 := (he n).2
    rw [ih, Gamma_eq_eq419 hM (he (n + 1)).1, ← hfix] at h1
    exact (hmono.injOn (Set.mem_Ici.mpr (he (n + 1)).1) (Set.mem_Ici.mpr hss.le) h1.symm)

/-- Nosal and Rocheteau (2011), Ch 4, p. 71, Fig. 4.5 (T4.9): in example (4.19), every
equilibrium with `φ_0 > φ^ss` is strictly increasing and unbounded, and violates the feasibility
bound `φ_t M ≤ σ (u(q*) − c(q*))/(1 − β)` (`Equilibrium.feasibility_bound`, T4.6). -/
theorem unbounded (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hM : 0 < M)
    {φ : ℕ → ℝ} (he : IsEquilibrium (prefs a ha0 ha1) β σ M φ)
    (hφ0 : phiss (prefs a ha0 ha1) σ (Env.rate β) M < φ 0) :
    StrictMono φ ∧ Tendsto φ atTop atTop ∧
      ∃ t, σ * (prefs a ha0 ha1).surplus (prefs a ha0 ha1).qstar / (1 - β) < φ t * M :=
  tioli_unbounded prefs_smooth (prefs_C2 a ha0 ha1) hβ0 hβ1 hσ0 hM
    ((Gamma_monotoneOn hβ0 hσ0 hσ1 hM).mono Set.Icc_subset_Ici_self) he hφ0

/-- Nosal and Rocheteau (2011), Ch 4, p. 72 (T4.9): in example (4.19), an equilibrium that
satisfies the feasibility bound of T4.6 and along which money does not lose its value
asymptotically is the monetary steady state. -/
theorem unique_nonvanishing (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hM : 0 < M) {φ : ℕ → ℝ} (he : IsEquilibrium (prefs a ha0 ha1) β σ M φ)
    (hF : ∀ t, φ t * M ≤ σ * (prefs a ha0 ha1).surplus (prefs a ha0 ha1).qstar / (1 - β))
    (hv : ¬ Tendsto φ atTop (𝓝 0)) (t : ℕ) :
    φ t = phiss (prefs a ha0 ha1) σ (Env.rate β) M := by
  rcases lt_trichotomy (φ 0) (phiss (prefs a ha0 ha1) σ (Env.rate β) M) with hlt | heq | hgt
  · rcases (he 0).1.lt_or_eq with hpos | hzero
    · exact absurd (tendsto_zero hβ0 hβ1 hσ0 hσ1 hM he ⟨hpos, hlt⟩).2 hv
    · rcases he.eq_zero_or_pos hβ0 hσ0.le with h | h
      · exact absurd (tendsto_const_nhds.congr (fun s => (h s).symm)) hv
      · exact absurd hzero.symm (h 0).ne'
  · exact eq_phiss_of_eq hβ0 hβ1 hσ0 hσ1 hM he heq t
  · obtain ⟨-, -, s, hs⟩ := unbounded hβ0 hβ1 hσ0 hσ1 hM he hgt
    exact absurd (hF s) (not_le.mpr hs)

/-- Nosal and Rocheteau (2011), Ch 4, p. 72 (T4.9): in example (4.19) there is a unique
equilibrium satisfying the feasibility bound in which the value of money does not vanish
asymptotically: the monetary steady state. -/
theorem existsUnique_nonvanishing (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hM : 0 < M) :
    ∃! φ : ℕ → ℝ, IsEquilibrium (prefs a ha0 ha1) β σ M φ ∧
      (∀ t, φ t * M ≤ σ * (prefs a ha0 ha1).surplus (prefs a ha0 ha1).qstar / (1 - β)) ∧
      ¬ Tendsto φ atTop (𝓝 0) := by
  have hr := Env.rate_pos hβ0 hβ1
  have hss := phiss_pos prefs_smooth hσ0 hr hM (P := prefs a ha0 ha1)
  refine ⟨fun _ => phiss (prefs a ha0 ha1) σ (Env.rate β) M,
    ⟨isEquilibrium_const_phiss prefs_smooth hβ0 hβ1 hσ0 hM, fun _ => ?_, ?_⟩, ?_⟩
  · obtain ⟨V, W, hV, hW, hW0, hB⟩ := feasibility_hyps_phiss prefs_smooth hβ0 hβ1 hσ0 hM
      (P := prefs a ha0 ha1)
    exact feasibility_bound (φ := fun _ => phiss (prefs a ha0 ha1) σ (Env.rate β) M) hβ0.le hβ1
      hσ0.le hM.le (fun _ => hss.le) hV hW hW0 hB 0
  · intro h
    exact hss.ne' (tendsto_nhds_unique tendsto_const_nhds h)
  · rintro ψ ⟨he, hF, hv⟩
    exact funext (unique_nonvanishing hβ0 hβ1 hσ0 hσ1 hM he hF hv)

end NosalRocheteau.MoneyInEquilibrium.Example419
