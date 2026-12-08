/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FiscalConstraints.TidyR8OUDebtRgEqual
import FiscalConstraints.TidyR9BrownianStrongLaw

/-!
# The boundary case `r = g` almost surely: debt (6.5) with an OU surplus and a non-zero mean

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 6, §6.4.1, p. 197 ("Suppose we
generate the surplus by an AR(1), `ds_t = −η(s_t − s̄) + σ_s dz_s`. ... So at some point the
future debt-to-GDP ratio following (6.5) will eventually exceed any bound"), with the debt
equation (6.4)–(6.5), p. 196, at `a = r − g = 0`: `b_t = b_0 − ∫_0^t s_u du`.

TidyR8OUDebtRgEqual proves the book's claim at `r = g` when `s̄ ≤ 0`. This module settles the
remaining mean `s̄ ≠ 0` almost surely, using the strong law `W_t / t → 0`
(`TidyR9BrownianStrongLaw.tendsto_bmReal_div`).

## Path control (deterministic, every continuous path `w`)

* `abs_ouNoise_le`: `|Y_t| ≤ 2 sup_{[0,t]}|w|` for the OU noise `Y = ouNoise η w`, `η > 0`.
* `tendsto_ouNoise_div`: if `w_t / t → 0` then `Y_t / t → 0`.
* `integral_ouNoise`: `η∫_0^t Y_u du = w_t − Y_t` (the noise SDE in integral form).
* `ouDebt_zero_eq`: at `r = g`,
  `b_t = b_0 − s̄t − (s_0 − s̄)∫_0^t e^{−ηu}du − (σ/η)(w_t − Y_t)`.
* **`tendsto_ouDebt_zero_div`**: if `w_t / t → 0` then `b_t / t → −s̄`.

## Almost surely (`η > 0`, any `σ`, `s_0`, `b_0`; `W` pre-Brownian, continuous, `W_0 = 0`)

* **`rgEqual_tendsto_div`**: `b_t / t → −s̄` a.s. (the strong law for debt at `r = g`).
* **`rgEqual_tendsto_atBot`** (`s̄ > 0`): `b_t → −∞` a.s.; hence `rgEqual_bddAbove`
  (`sup_{t ≥ 0} b_t < ∞` a.s.), **`rgEqual_book_claim_false`** (the book's "debt will
  eventually exceed any bound" fails almost surely), and **`rgEqual_tendsto_prob_bounded`**
  (`P(b_t ≤ M for all t ≥ 0) → 1` as `M → ∞`; each probability is `< 1` by
  `TidyR7OrnsteinUhlenbeck.ouDebtProc_not_sustainable`).
* **`rgEqual_tendsto_atTop`** (`s̄ < 0`): `b_t → +∞` a.s.; hence `rgEqual_bddBelow`
  (`inf_{t ≥ 0} b_t > −∞` a.s.: debt is almost surely bounded below).
* Non-vacuity on bmPath: `bmPath_rgEqual_tendsto_atBot`, `bmPath_rgEqual_prob_bounded`,
  `bmPath_rgEqual_tendsto_atTop`.
-/

namespace Cochrane.FiscalConstraints.TidyR9OURgEqualAS

open Real MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.FiscalConstraints.TidyR7OUPath Cochrane.FiscalConstraints.TidyR7OrnsteinUhlenbeck
open Cochrane.FiscalConstraints.TidyR7BrownianTools Cochrane.FiscalConstraints.TidyR8OURestart
open Cochrane.FiscalConstraints.TidyR8OUDebtRgEqual
open Cochrane.FiscalConstraints.TidyR9BrownianStrongLaw
open scoped ENNReal NNReal

/-! ### Deterministic path control -/

/-- Cochrane (2023), p. 197 (tool): `∫_0^t e^{ηu}du = (e^{ηt} − 1)/η` for `η ≠ 0`. -/
theorem integral_exp_mul_eq {η : ℝ} (hη : η ≠ 0) (t : ℝ) :
    ∫ u in (0 : ℝ)..t, exp (η * u) = (exp (η * t) - 1) / η := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u => exp (η * u) / η) (exp (η * x)) x := fun x _ => by
    have h := ((hasDerivAt_id' x).const_mul η).exp.div_const η
    refine h.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun u => exp (η * u)).intervalIntegrable 0 t)]
  simp only [mul_zero, exp_zero]
  ring

/-- **Cochrane (2023), p. 197: path control of the OU noise.** For `η > 0`, `t ≥ 0` and a
continuous path `w` with `|w_u| ≤ K` on `[0, t]`, the OU noise satisfies `|Y_t| ≤ 2K`
(`Y_t = w_t − ηe^{−ηt}∫_0^t e^{ηu}w_u du`, `TidyR7OUPath.ouNoise`). -/
theorem abs_ouNoise_le {η : ℝ} (hη : 0 < η) {w : ℝ → ℝ} (hw : Continuous w) {t K : ℝ}
    (ht : 0 ≤ t) (hK : ∀ u ∈ Set.Icc (0 : ℝ) t, |w u| ≤ K) : |ouNoise η w t| ≤ 2 * K := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 ⟨le_rfl, ht⟩)
  have hI : |ouPrim η w t| ≤ ∫ u in (0 : ℝ)..t, K * exp (η * u) := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
    refine intervalIntegral.integral_mono_on ht
      ((by fun_prop : Continuous fun u => exp (η * u) * w u).abs.intervalIntegrable 0 t)
      ((by fun_prop : Continuous fun u => K * exp (η * u)).intervalIntegrable 0 t)
      fun u hu => ?_
    rw [abs_mul, abs_of_pos (exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK u hu) (exp_pos _).le
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_eq hη.ne'] at hI
  have he : exp (-η * t) * exp (η * t) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  have hpos : 0 < exp (-η * t) := exp_pos _
  have h1 : exp (-η * t) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have h2 : |η * (exp (-η * t) * ouPrim η w t)| ≤ K := by
    rw [abs_mul, abs_mul, abs_of_pos hη, abs_of_pos hpos]
    have e : η * (exp (-η * t) * (K * ((exp (η * t) - 1) / η)))
        = K * (exp (-η * t) * exp (η * t)) - K * exp (-η * t) := by
      field_simp
    calc η * (exp (-η * t) * |ouPrim η w t|)
        ≤ η * (exp (-η * t) * (K * ((exp (η * t) - 1) / η))) := by gcongr
      _ = K - K * exp (-η * t) := by rw [e, he, mul_one]
      _ ≤ K := by nlinarith
  have hwt := hK t ⟨ht, le_rfl⟩
  calc |ouNoise η w t| = |w t - η * (exp (-η * t) * ouPrim η w t)| := rfl
    _ ≤ |w t| + |η * (exp (-η * t) * ouPrim η w t)| := abs_sub _ _
    _ ≤ 2 * K := by linarith

/-- Cochrane (2023), p. 197 (tool): if `w` is continuous and `w_t / t → 0`, then for every
`ε > 0` there is `C ≥ 0` with `|w_u| ≤ C + εt` whenever `0 ≤ u ≤ t`. -/
theorem exists_bound_of_tendsto_div {w : ℝ → ℝ} (hw : Continuous w)
    (h : Tendsto (fun t => w t / t) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → ∀ u ∈ Set.Icc (0 : ℝ) t, |w u| ≤ C + ε * t := by
  obtain ⟨T0, hT0⟩ := (Metric.tendsto_nhds.1 h ε hε).exists_forall_of_atTop
  set T1 := max T0 1
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T1)).exists_bound_of_continuousOn
    hw.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht u hu => ?_⟩
  have hεt : 0 ≤ ε * t := mul_nonneg hε.le ht
  rcases le_or_gt u T1 with h1 | h1
  · have := hC u ⟨hu.1, h1⟩
    rw [Real.norm_eq_abs] at this
    linarith [le_max_left C 0]
  · have hu0 : 0 < u := lt_of_lt_of_le one_pos ((le_max_right T0 1).trans h1.le)
    have hd := hT0 u ((le_max_left T0 1).trans h1.le)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hu0, div_lt_iff₀ hu0] at hd
    have : ε * u ≤ ε * t := mul_le_mul_of_nonneg_left hu.2 hε.le
    linarith [le_max_right C 0]

/-- Cochrane (2023), p. 197 (tool): if for every `ε > 0` eventually `|g_t| ≤ C + εt` for some
`C`, then `g_t / t → 0`. -/
theorem tendsto_div_of_bound {g : ℝ → ℝ}
    (h : ∀ ε, 0 < ε → ∃ C, ∀ᶠ t in atTop, |g t| ≤ C + ε * t) :
    Tendsto (fun t => g t / t) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC⟩ := h (ε / 2) (by positivity)
  filter_upwards [hC, eventually_gt_atTop (max 0 (2 * |C| / ε))] with t hCt ht
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have hCt' : 2 * |C| < t * ε := (div_lt_iff₀ hε).1 (lt_of_le_of_lt (le_max_right _ _) ht)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht0, div_lt_iff₀ ht0]
  linarith [le_abs_self C]

/-- **Cochrane (2023), p. 197: the OU noise is `o(t)` along every path that is.** For `η > 0`
and a continuous path `w` with `w_t / t → 0`, the OU noise satisfies `Y_t / t → 0`. -/
theorem tendsto_ouNoise_div {η : ℝ} (hη : 0 < η) {w : ℝ → ℝ} (hw : Continuous w)
    (h : Tendsto (fun t => w t / t) atTop (𝓝 0)) :
    Tendsto (fun t => ouNoise η w t / t) atTop (𝓝 0) := by
  refine tendsto_div_of_bound fun ε hε => ?_
  obtain ⟨C, -, hC⟩ := exists_bound_of_tendsto_div hw h (half_pos hε)
  refine ⟨2 * C, (eventually_ge_atTop 0).mono fun t ht => ?_⟩
  have := abs_ouNoise_le hη hw ht (hC t ht)
  linarith

/-- **Cochrane (2023), p. 197: the integrated OU noise.** For every continuous path `w` and
every `η`, `η∫_0^t Y_u du = w_t − Y_t` (the integral form of `dY = −ηY dt + dw`,
`TidyR7OUPath.ouPath_integral_eq` with `s̄ = s_0 = 0`, `σ = 1`). -/
theorem integral_ouNoise {η : ℝ} {w : ℝ → ℝ} (hw : Continuous w) (t : ℝ) :
    η * ∫ u in (0 : ℝ)..t, ouNoise η w u = w t - ouNoise η w t := by
  have h := ouPath_integral_eq (η := η) (sbar := 0) (s0 := 0) (σ := 1) hw t
  have e : ouPath η 0 0 1 w = ouNoise η w := by
    funext u
    simp [ouPath, ouMean]
  rw [e] at h
  simp only [sub_zero, one_mul, zero_sub] at h
  linarith

/-- **Cochrane (2023), (6.5), p. 197: debt at `r = g` in closed form.** For `η ≠ 0` and every
continuous path `w`,
`b_t = b_0 − s̄t − (s_0 − s̄)∫_0^t e^{−ηu}du − (σ/η)(w_t − Y_t)`. -/
theorem ouDebt_zero_eq {η : ℝ} (hη : η ≠ 0) (sbar s0 σ b0 : ℝ) {w : ℝ → ℝ}
    (hw : Continuous w) (t : ℝ) :
    ouDebt 0 η sbar s0 σ b0 w t = b0 - sbar * t
      - (s0 - sbar) * (∫ u in (0 : ℝ)..t, exp (-η * u)) - σ / η * (w t - ouNoise η w t) := by
  rw [ouDebt_eq 0 b0 hw, debtMean_zero_eq]
  have hN : debtNoise 0 η w t = ∫ u in (0 : ℝ)..t, ouNoise η w u := by
    simp [debtNoise]
  have hI : (∫ u in (0 : ℝ)..t, ouNoise η w u) = (w t - ouNoise η w t) / η := by
    rw [eq_div_iff hη]
    linarith [integral_ouNoise (η := η) hw t]
  rw [hN, hI]
  ring

/-- **Cochrane (2023), (6.5), p. 197: the slope of debt at `r = g`.** For `η > 0` and every
continuous path `w` with `w_t / t → 0`, `b_t / t → −s̄`. -/
theorem tendsto_ouDebt_zero_div {η : ℝ} (hη : 0 < η) (sbar s0 σ b0 : ℝ) {w : ℝ → ℝ}
    (hw : Continuous w) (h : Tendsto (fun t => w t / t) atTop (𝓝 0)) :
    Tendsto (fun t => ouDebt 0 η sbar s0 σ b0 w t / t) atTop (𝓝 (-sbar)) := by
  have hY := tendsto_ouNoise_div hη hw h
  have hF : Tendsto (fun t => (∫ u in (0 : ℝ)..t, exp (-η * u)) / t) atTop (𝓝 0) := by
    refine tendsto_div_of_bound fun ε hε => ⟨1 / η, (eventually_ge_atTop 0).mono fun t ht => ?_⟩
    obtain ⟨h0, h1⟩ := integral_exp_neg_le hη ht
    rw [abs_of_nonneg h0]
    nlinarith
  have hb0 : Tendsto (fun t : ℝ => b0 / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun t => b0 / t - sbar
      - (s0 - sbar) * ((∫ u in (0 : ℝ)..t, exp (-η * u)) / t)
      - σ / η * (w t / t - ouNoise η w t / t)) atTop
      (𝓝 (0 - sbar - (s0 - sbar) * 0 - σ / η * (0 - 0))) :=
    ((hb0.sub tendsto_const_nhds).sub (hF.const_mul _)).sub ((h.sub hY).const_mul _)
  rw [show (0 : ℝ) - sbar - (s0 - sbar) * 0 - σ / η * (0 - 0) = -sbar by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' := ht.ne'
  have hη' := hη.ne'
  rw [ouDebt_zero_eq hη' sbar s0 σ b0 hw t]
  field_simp

/-- Cochrane (2023), p. 197 (tool): if `b_t / t → c < 0` then `b_t → −∞`. -/
theorem tendsto_atBot_of_div {b : ℝ → ℝ} {c : ℝ} (hc : c < 0)
    (h : Tendsto (fun t => b t / t) atTop (𝓝 c)) : Tendsto b atTop atBot := by
  refine (tendsto_id.atTop_mul_neg hc h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [id]
  field_simp

/-- Cochrane (2023), p. 197 (tool): if `b_t / t → c > 0` then `b_t → +∞`. -/
theorem tendsto_atTop_of_div {b : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun t => b t / t) atTop (𝓝 c)) : Tendsto b atTop atTop := by
  refine (tendsto_id.atTop_mul_pos hc h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [id]
  field_simp

/-- Cochrane (2023), p. 197 (tool): a continuous path tending to `−∞` is bounded above on
`[0, ∞)`. -/
theorem bddAbove_image_Ici_of_tendsto_atBot {b : ℝ → ℝ} (hb : Continuous b)
    (h : Tendsto b atTop atBot) : BddAbove (b '' Set.Ici 0) := by
  obtain ⟨T, hT⟩ := (h.eventually (eventually_le_atBot 0)).exists_forall_of_atTop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image hb.continuousOn
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases le_or_gt t T with h1 | h1
  · exact le_max_of_le_left (hC ⟨t, ⟨ht, h1⟩, rfl⟩)
  · exact le_max_of_le_right (hT t h1.le)

/-- Cochrane (2023), p. 197 (tool): a continuous path tending to `+∞` is bounded below on
`[0, ∞)`. -/
theorem bddBelow_image_Ici_of_tendsto_atTop {b : ℝ → ℝ} (hb : Continuous b)
    (h : Tendsto b atTop atTop) : BddBelow (b '' Set.Ici 0) := by
  obtain ⟨T, hT⟩ := (h.eventually (eventually_ge_atTop 0)).exists_forall_of_atTop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddBelow_image hb.continuousOn
  refine ⟨min C 0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases le_or_gt t T with h1 | h1
  · exact min_le_of_left_le (hC ⟨t, ⟨ht, h1⟩, rfl⟩)
  · exact min_le_of_right_le (hT t h1.le)

/-! ### Almost surely -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Cochrane (2023), (6.5), p. 197: every debt path is continuous in `t`. -/
theorem continuous_ouDebtProc (hcont : ∀ ω, Continuous fun t => W t ω) (a η sbar s0 σ b0 : ℝ)
    (ω : Ω) : Continuous fun t => ouDebtProc a η sbar s0 σ b0 W t ω :=
  continuous_iff_continuousAt.2 fun t =>
    (ouDebtProc_hasDerivAt hcont a η sbar s0 σ b0 ω t).continuousAt

/-- **Cochrane (2023), (6.5), p. 197: the strong law for debt at `r = g`.** For `η > 0`, any
`s̄`, `s_0`, `σ`, `b_0`, and a pre-Brownian driving motion with measurable values, continuous
paths and `W_0 = 0`: almost surely `b_t / t → −s̄`. -/
theorem rgEqual_tendsto_div (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {η : ℝ} (hη : 0 < η)
    (sbar s0 σ b0 : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t => ouDebtProc 0 η sbar s0 σ b0 W t ω / t) atTop (𝓝 (-sbar)) := by
  filter_upwards [tendsto_bmReal_div hB hW (ae_of_all _ hcont) hW0] with ω hω
  exact tendsto_ouDebt_zero_div hη sbar s0 σ b0 (continuous_bmReal (hcont ω)) hω

/-- **Cochrane (2023), p. 197, at `r = g` with `s̄ > 0`: debt tends to `−∞` almost surely**
(`η > 0`, any `σ`, `s_0`, `b_0`). -/
theorem rgEqual_tendsto_atBot (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {η sbar : ℝ} (hη : 0 < η)
    (hs : 0 < sbar) (s0 σ b0 : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t => ouDebtProc 0 η sbar s0 σ b0 W t ω) atTop atBot := by
  filter_upwards [rgEqual_tendsto_div hB hW hcont hW0 hη sbar s0 σ b0] with ω hω
  exact tendsto_atBot_of_div (neg_lt_zero.2 hs) hω

/-- **Cochrane (2023), p. 197, at `r = g` with `s̄ < 0`: debt tends to `+∞` almost surely**
(`η > 0`, any `σ`, `s_0`, `b_0`). -/
theorem rgEqual_tendsto_atTop (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {η sbar : ℝ} (hη : 0 < η)
    (hs : sbar < 0) (s0 σ b0 : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t => ouDebtProc 0 η sbar s0 σ b0 W t ω) atTop atTop := by
  filter_upwards [rgEqual_tendsto_div hB hW hcont hW0 hη sbar s0 σ b0] with ω hω
  exact tendsto_atTop_of_div (neg_pos.2 hs) hω

/-- **Cochrane (2023), p. 197, at `r = g` with `s̄ > 0`: `sup_{t ≥ 0} b_t < ∞` almost
surely.** -/
theorem rgEqual_bddAbove (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {η sbar : ℝ} (hη : 0 < η)
    (hs : 0 < sbar) (s0 σ b0 : ℝ) :
    ∀ᵐ ω ∂P, BddAbove ((fun t => ouDebtProc 0 η sbar s0 σ b0 W t ω) '' Set.Ici 0) := by
  filter_upwards [rgEqual_tendsto_atBot hB hW hcont hW0 hη hs s0 σ b0] with ω hω
  exact bddAbove_image_Ici_of_tendsto_atBot (continuous_ouDebtProc hcont 0 η sbar s0 σ b0 ω) hω

/-- **Cochrane (2023), p. 197, at `r = g` with `s̄ < 0`: `inf_{t ≥ 0} b_t > −∞` almost surely**
(debt is almost surely bounded below). -/
theorem rgEqual_bddBelow (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {η sbar : ℝ} (hη : 0 < η)
    (hs : sbar < 0) (s0 σ b0 : ℝ) :
    ∀ᵐ ω ∂P, BddBelow ((fun t => ouDebtProc 0 η sbar s0 σ b0 W t ω) '' Set.Ici 0) := by
  filter_upwards [rgEqual_tendsto_atTop hB hW hcont hW0 hη hs s0 σ b0] with ω hω
  exact bddBelow_image_Ici_of_tendsto_atTop (continuous_ouDebtProc hcont 0 η sbar s0 σ b0 ω) hω

/-- **Cochrane (2023), p. 197, corrected at `r = g` with `s̄ > 0`: the claim "debt will
eventually exceed any bound" is false almost surely.** It is not true that, almost surely,
`b_t` exceeds every level at arbitrarily late dates (`η > 0`, any `σ`, `s_0`, `b_0`). -/
theorem rgEqual_book_claim_false (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {η sbar : ℝ} (hη : 0 < η)
    (hs : 0 < sbar) (s0 σ b0 : ℝ) :
    ¬ ∀ᵐ ω ∂P, ∀ M : ℝ, ∃ᶠ t in atTop, M < ouDebtProc 0 η sbar s0 σ b0 W t ω := by
  intro hae
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hF : ∀ᵐ ω ∂P, False := by
    filter_upwards [hae, rgEqual_tendsto_atBot hB hW hcont hW0 hη hs s0 σ b0] with ω h1 h2
    obtain ⟨t, ht1, ht2⟩ := ((h1 0).and_eventually (h2.eventually (eventually_le_atBot 0))).exists
    linarith
  rw [ae_iff] at hF
  simp only [not_false_eq_true, Set.ofPred_true, measure_univ] at hF
  exact one_ne_zero hF

/-- **Cochrane (2023), p. 197, at `r = g` with `s̄ > 0`: debt limits are respected with
probability tending to one.** `P(b_t ≤ M for all t ≥ 0) → 1` as `M → ∞` (`η > 0`, any `σ`,
`s_0`, `b_0`); for `σ ≠ 0` each of these probabilities is `< 1`
(`TidyR7OrnsteinUhlenbeck.ouDebtProc_not_sustainable`). -/
theorem rgEqual_tendsto_prob_bounded (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) {η sbar : ℝ} (hη : 0 < η)
    (hs : 0 < sbar) (s0 σ b0 : ℝ) :
    Tendsto (fun M => P {ω | ∀ t, 0 ≤ t → ouDebtProc 0 η sbar s0 σ b0 W t ω ≤ M}) atTop
      (𝓝 1) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  set S : ℝ → Set Ω := fun M => {ω | ∀ t, 0 ≤ t → ouDebtProc 0 η sbar s0 σ b0 W t ω ≤ M}
    with hS
  have hmono : Monotone S := fun M M' h ω hω t ht => (hω t ht).trans h
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
  have hU : P (⋃ M, S M) = 1 := by
    have hae : ∀ᵐ ω ∂P, ω ∈ ⋃ M, S M := by
      filter_upwards [rgEqual_bddAbove hB hW hcont hW0 hη hs s0 σ b0] with ω hω
      obtain ⟨M, hM⟩ := hω
      exact Set.mem_iUnion.2 ⟨M, fun t ht => hM ⟨t, ht, rfl⟩⟩
    have h0 : P (⋃ M, S M)ᶜ = 0 := ae_iff.1 hae
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = P ((⋃ M, S M) ∪ (⋃ M, S M)ᶜ) := by
          rw [Set.union_compl_self, measure_univ]
      _ ≤ P (⋃ M, S M) + P (⋃ M, S M)ᶜ := measure_union_le _ _
      _ = P (⋃ M, S M) := by rw [h0, add_zero]
  rw [hU] at hlim
  exact hlim

/-! ### Non-vacuity on the constructed Brownian motion -/

open Cochrane.FiscalConstraints.TidyR7BrownianExist
  Cochrane.FiscalConstraints.TidyR7BrownianSchauder

/-- Cochrane (2023), p. 197 (non-vacuity): on bmPath, at `r = g` with `η = σ = 1`, `s̄ = 1`,
debt tends to `−∞` almost surely, for every `s_0`, `b_0`. -/
theorem bmPath_rgEqual_tendsto_atBot (s0 b0 : ℝ) :
    ∀ᵐ ω ∂gaussSeq, Tendsto (fun t => ouDebtProc 0 1 1 s0 1 b0 bmPath t ω) atTop atBot :=
  rgEqual_tendsto_atBot isPreBrownianReal_bmPath measurable_bmPath continuous_bmPath bmPath_zero
    one_pos one_pos s0 1 b0

/-- Cochrane (2023), p. 197 (non-vacuity): on bmPath, at `r = g` with `η = σ = 1`, `s̄ = 1`,
`P(b_t ≤ M for all t ≥ 0) → 1` as `M → ∞`. -/
theorem bmPath_rgEqual_prob_bounded (s0 b0 : ℝ) :
    Tendsto (fun M => gaussSeq {ω | ∀ t, 0 ≤ t → ouDebtProc 0 1 1 s0 1 b0 bmPath t ω ≤ M})
      atTop (𝓝 1) :=
  rgEqual_tendsto_prob_bounded isPreBrownianReal_bmPath measurable_bmPath continuous_bmPath
    bmPath_zero one_pos one_pos s0 1 b0

/-- Cochrane (2023), p. 197 (non-vacuity): on bmPath, at `r = g` with `η = σ = 1`, `s̄ = −1`,
debt tends to `+∞` almost surely, for every `s_0`, `b_0`. -/
theorem bmPath_rgEqual_tendsto_atTop (s0 b0 : ℝ) :
    ∀ᵐ ω ∂gaussSeq, Tendsto (fun t => ouDebtProc 0 1 (-1) s0 1 b0 bmPath t ω) atTop atTop :=
  rgEqual_tendsto_atTop isPreBrownianReal_bmPath measurable_bmPath continuous_bmPath bmPath_zero
    one_pos (by norm_num) s0 1 b0

end Cochrane.FiscalConstraints.TidyR9OURgEqualAS
