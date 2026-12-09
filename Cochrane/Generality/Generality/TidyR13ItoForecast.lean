/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Generality.TidyR12SDEProductRule

/-!
# Forecasts of a linear Itô process solve the deterministic linear ODE

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 3, §3.6.3, pp. 76–78,
eqs. (3.42), (3.44), (3.48). The book writes the linearised flow and bond identities as
`dx = (a(x − c) + g)dt + σ dz` and uses that, because `E_t dz = 0`, conditional expectations
`E_u x_τ` follow the drift equation in `τ`. This module proves that for Itô processes with
mean-square continuous (possibly unbounded) coefficients.

## Main results

* `linForecast a u y₀ G τ = e^{aτ}(e^{−au}y₀ + ∫_u^τ e^{−aθ}G(θ)dθ)`, the solution of
  `y' = ay + G`, `y(u) = y₀`: `linForecast_self`, `hasDerivAt_linForecast` (at every `τ` for
  continuous `G`), `exp_mul_linForecast`, `tendsto_linForecast_of_nat` (the transversality
  limit along the integers gives it along the reals).
* `condExp_dtSum`, **`condExp_dtInt`** (conditional Fubini for the mean-square time integral):
  if `F_θ` is a version of `E_u G_θ` with a.s. continuous paths on `[u, τ]`, then
  `E_u ∫_u^τ G_θ dθ = ∫_u^τ F_θ dθ` a.s. No joint measurability is needed: the dyadic Riemann
  sums converge in `L²`, conditional expectation is an `L¹` contraction, and the forecast
  Riemann sums converge path by path.
* `itoIntegrand_det`, `itoProcess_det`: deterministic `C¹` functions are Itô processes.
* **`condExp_linear_ito`**: if `x` is an Itô process on `[u, τ]` (`0 ≤ u ≤ τ`) with drift
  `a(x − c) + g`, any square-integrable mean-square continuous diffusion, and `G_θ` is a version
  of `E_u g_θ` with a.s. continuous paths, then a.s.
  `E_u x_τ = c + e^{aτ}(e^{−au}(x_u − c) + ∫_u^τ e^{−aθ}G_θ dθ)`.
  Proof: the conditional product rule (`TidyR12SDEProductRule.condExp_product_rule_ms`) for
  `x·e^{−aθ}` cancels the `a x` term; `condExp_dtInt` takes the forecast of the rest.
-/

namespace Cochrane.Generality.TidyR13ItoForecast

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.Generality.TidyR7StieltjesSums Cochrane.Generality.TidyR7BrownianTools
  Cochrane.Generality.TidyR7BrownianQV Cochrane.Generality.TidyR7ItoL2
  Cochrane.Generality.TidyR7ItoIntegral Cochrane.Generality.TidyR7ItoUnbounded
  Cochrane.Generality.TidyR7ItoProducts Cochrane.Generality.TidyR7ItoProcess
  Cochrane.Generality.TidyR7ItoProductRule Cochrane.Generality.TidyR7ItoBondStep
  Cochrane.Generality.TidyR12SDEProcess Cochrane.Generality.TidyR12SDEProductRule
open scoped ENNReal NNReal

/-! ## The deterministic linear ODE -/

/-- Cochrane (2023), §3.6.3, (3.42) and (3.48), pp. 76–78: the solution from date `u` of the
linear forecast equation `y' = ay + G`, `y(u) = y₀`:
`y(τ) = e^{aτ}(e^{−au}y₀ + ∫_u^τ e^{−aθ}G(θ)dθ)`. -/
noncomputable def linForecast (a u y0 : ℝ) (G : ℝ → ℝ) (τ : ℝ) : ℝ :=
  Real.exp (a * τ) * (Real.exp (-(a * u)) * y0 + ∫ θ in u..τ, Real.exp (-(a * θ)) * G θ)

/-- Cochrane (2023), §3.6.3, pp. 76–78: the forecast path starts at the current value,
`y(u) = y₀`. -/
theorem linForecast_self (a u y0 : ℝ) (G : ℝ → ℝ) : linForecast a u y0 G u = y0 := by
  rw [linForecast, intervalIntegral.integral_same, add_zero, ← mul_assoc, ← Real.exp_add]
  simp

/-- Cochrane (2023), §3.6.3, (3.42) and (3.48), pp. 76–78: for continuous `G` the forecast path
solves `y'(τ) = a y(τ) + G(τ)` at every date `τ` (`HasDerivAt`, two-sided). -/
theorem hasDerivAt_linForecast {G : ℝ → ℝ} (hG : Continuous G) (a u y0 τ : ℝ) :
    HasDerivAt (linForecast a u y0 G) (a * linForecast a u y0 G τ + G τ) τ := by
  have hc : Continuous fun θ => Real.exp (-(a * θ)) * G θ := by fun_prop
  have h1 : HasDerivAt (fun τ => Real.exp (a * τ)) (Real.exp (a * τ) * a) τ := by
    have h := ((hasDerivAt_id τ).const_mul a).exp
    simp only [id, mul_one] at h
    exact h
  have h2 : HasDerivAt
      (fun τ => Real.exp (-(a * u)) * y0 + ∫ θ in u..τ, Real.exp (-(a * θ)) * G θ)
      (Real.exp (-(a * τ)) * G τ) τ :=
    (hc.integral_hasStrictDerivAt u τ).hasDerivAt.const_add _
  have e : Real.exp (a * τ) * Real.exp (-(a * τ)) = 1 := by rw [← Real.exp_add]; simp
  refine (h1.mul h2).congr_deriv ?_
  simp only [linForecast]
  linear_combination (G τ) * e

/-- Cochrane (2023), §3.6.3, (3.43), p. 76: the discounted forecast,
`e^{−aT}y(T) = e^{−au}y₀ + ∫_u^T e^{−aθ}G(θ)dθ`. -/
theorem exp_mul_linForecast (a u y0 : ℝ) (G : ℝ → ℝ) (T : ℝ) :
    Real.exp (-(a * T)) * linForecast a u y0 G T =
      Real.exp (-(a * u)) * y0 + ∫ θ in u..T, Real.exp (-(a * θ)) * G θ := by
  rw [linForecast, ← mul_assoc, ← Real.exp_add]
  simp

/-- Cochrane (2023), §3.6.3, (3.43), p. 76 (the transversality condition): if
`e^{−aθ}G(θ)` is integrable on `(u, ∞)`, the discounted forecast converges, so its limit along
the integers is its limit along the reals: `e^{−an}y(n) → 0` gives `e^{−aT}y(T) → 0`. -/
theorem tendsto_linForecast_of_nat {a u y0 : ℝ} {G : ℝ → ℝ}
    (hG : IntegrableOn (fun θ => Real.exp (-(a * θ)) * G θ) (Set.Ioi u))
    (h : Tendsto (fun n : ℕ => Real.exp (-(a * n)) * linForecast a u y0 G n) atTop (𝓝 0)) :
    Tendsto (fun T => Real.exp (-(a * T)) * linForecast a u y0 G T) atTop (𝓝 0) := by
  have hL : Tendsto (fun T => Real.exp (-(a * T)) * linForecast a u y0 G T) atTop
      (𝓝 (Real.exp (-(a * u)) * y0 + ∫ θ in Set.Ioi u, Real.exp (-(a * θ)) * G θ)) := by
    simp only [exp_mul_linForecast]
    exact (intervalIntegral_tendsto_integral_Ioi u hG tendsto_id).const_add _
  have hN := hL.comp tendsto_natCast_atTop_atTop
  have e := tendsto_nhds_unique hN h
  rwa [e] at hL

/-- Cochrane (2023), §3.6.3, p. 77: `∫_u^τ a e^{−aθ}dθ = e^{−au} − e^{−aτ}`. -/
theorem integral_mul_exp_neg (a u τ : ℝ) :
    ∫ θ in u..τ, a * Real.exp (-(a * θ)) = Real.exp (-(a * u)) - Real.exp (-(a * τ)) := by
  have hd : ∀ θ, HasDerivAt (fun θ => -Real.exp (-(a * θ))) (a * Real.exp (-(a * θ))) θ := by
    intro θ
    have hlin := (hasDerivAt_id θ).const_mul (-a)
    simp only [id, mul_one, neg_mul] at hlin
    exact hlin.exp.neg.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    ((by fun_prop : Continuous fun θ => a * Real.exp (-(a * θ))).intervalIntegrable _ _)]
  ring

/-! ## Conditional Fubini for the mean-square time integral -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-- Cochrane (2023), §3.6.3, p. 77 (`E_t∫ = ∫E_t` for Riemann sums): for a partition of
`[u, τ]` and versions `F_θ` of `E_u G_θ`, a.s.
`E_u[Σ G_{t_i}Δt_i] = Σ F_{t_i}Δt_i`. -/
theorem condExp_dtSum {G F : ℝ → Ω → ℝ} {u τ : ℝ}
    (hGi : ∀ θ ∈ Set.Icc u τ, Integrable (G θ) μ)
    (hF : ∀ θ ∈ Set.Icc u τ, F θ =ᵐ[μ] μ[G θ | 𝓕 u]) (p : Partition u τ) :
    μ[dtSum G p | 𝓕 u] =ᵐ[μ] fun x => riemannSum p (fun θ => F θ x) := by
  have e : dtSum G p = ∑ i ∈ Finset.range p.n, (p.t (i + 1) - p.t i) • G (p.t i) := by
    funext ω
    simp only [dtSum, riemannSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e]
  have h1 := condExp_finsetSum (μ := μ) (s := Finset.range p.n)
    (f := fun i => (p.t (i + 1) - p.t i) • G (p.t i))
    (fun i hi => (hGi _ (t_mem p (Finset.mem_range.1 hi).le)).smul _) (𝓕 u)
  have h2 : ∀ᵐ x ∂μ, ∀ i ∈ Finset.range p.n,
      μ[(p.t (i + 1) - p.t i) • G (p.t i) | 𝓕 u] x = (p.t (i + 1) - p.t i) * F (p.t i) x := by
    rw [Filter.eventually_all_finset]
    intro i hi
    filter_upwards [condExp_smul (μ := μ) (p.t (i + 1) - p.t i) (G (p.t i)) (𝓕 u),
      hF _ (t_mem p (Finset.mem_range.1 hi).le)] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, Finset.sum_apply, riemannSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hx2 i hi, mul_comm]

/-- **Cochrane (2023), §3.6.3, p. 77 (`E_t∫_t^∞ … = ∫_t^∞ E_t …` on a finite interval):
conditional Fubini for the mean-square time integral.** If `G` is a mean-square continuous
process on `[u, τ]` and `F_θ` is a version of `E_u G_θ` (`θ ∈ [u, τ]`) whose paths are a.s.
continuous on `[u, τ]`, then a.s. `E_u[∫_u^τ G_θ dθ] = ∫_u^τ F_θ dθ`. -/
theorem condExp_dtInt [IsProbabilityMeasure μ] {G F : ℝ → Ω → ℝ} {u τ : ℝ} (huτ : u ≤ τ)
    (hG : MSIntegrand μ 𝓕 G u τ) (hF : ∀ θ ∈ Set.Icc u τ, F θ =ᵐ[μ] μ[G θ | 𝓕 u])
    (hFc : ∀ᵐ x ∂μ, ContinuousOn (fun θ => F θ x) (Set.Icc u τ)) :
    μ[dtInt μ 𝓕 G u τ | 𝓕 u] =ᵐ[μ] fun x => ∫ θ in u..τ, F θ x := by
  rcases huτ.lt_or_eq with hlt | heq
  · have hL2 := L2Tendsto_dyadic_dt hlt hG
    have hZi : ∀ k, Integrable (dtSum G (dyadic hlt k)) μ := fun k =>
      (hL2.1 k).integrable one_le_two
    have hLi : Integrable (dtInt μ 𝓕 G u τ) μ := hL2.2.1.integrable one_le_two
    have h1 := tendsto_integral_abs_condExp (m := 𝓕 u) hZi hLi (integrable_zero Ω ℝ μ)
      (by rw [condExp_zero]) (by simpa using tendsto_integral_abs_of_L2Tendsto hL2)
    have hm : TendstoInMeasure μ (fun k => μ[dtSum G (dyadic hlt k) | 𝓕 u]) atTop
        (μ[dtInt μ 𝓕 G u τ | 𝓕 u]) := by
      refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
      have e : ∀ k, eLpNorm (μ[dtSum G (dyadic hlt k) | 𝓕 u] - μ[dtInt μ 𝓕 G u τ | 𝓕 u]) 1 μ =
          ENNReal.ofReal
            (∫ x, |μ[dtSum G (dyadic hlt k) | 𝓕 u] x - μ[dtInt μ 𝓕 G u τ | 𝓕 u] x| ∂μ) := by
        intro k
        rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
          (integrable_condExp.sub integrable_condExp)]
        · simp only [Pi.sub_apply, Real.norm_eq_abs]
        · exact (integrable_condExp.sub integrable_condExp).aestronglyMeasurable
      simp only [e]
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal h1
    obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
    have hGi : ∀ θ ∈ Set.Icc u τ, Integrable (G θ) μ := fun θ hθ =>
      (hG.memLp θ hθ).integrable one_le_two
    have hk : ∀ᵐ x ∂μ, ∀ k, μ[dtSum G (dyadic hlt k) | 𝓕 u] x =
        riemannSum (dyadic hlt k) (fun θ => F θ x) :=
      ae_all_iff.2 fun k => condExp_dtSum hGi hF (dyadic hlt k)
    filter_upwards [hae, hk, hFc] with x h1 h2 h3
    have hR := tendsto_riemannSum h3 _ (tendsto_mesh_dyadic hlt)
    simp only [← h2] at hR
    exact tendsto_nhds_unique h1 (hR.comp hns.tendsto_atTop)
  · subst heq
    rw [dtInt_of_le le_rfl, condExp_zero]
    exact ae_of_all _ fun x => by simp

/-! ## Deterministic factors -/

/-- Cochrane (2023), §3.6.3, p. 77 (the discount factor `e^{−aθ}` as an integrand): a continuous
deterministic function is an admissible Itô integrand on every `[s, t]`. -/
theorem itoIntegrand_det {f : ℝ → ℝ} (hf : Continuous f) (s t : ℝ) :
    ∃ C, ItoIntegrand μ 𝓕 (fun θ _ => f θ) s t C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Set.Icc s t))
  exact ⟨C, fun _ _ => stronglyMeasurable_const,
    fun θ hθ _ => by simpa [Real.norm_eq_abs] using hC θ hθ,
    ae_of_all _ fun _ => hf.continuousOn⟩

/-- Cochrane (2023), §3.6.3, p. 77 (the discount factor `e^{−aθ}` as an Itô process): a
deterministic function `f` with continuous derivative `f'` is an Itô process on `[s, t]`,
`0 ≤ s`, with drift `f'` and no diffusion. -/
theorem itoProcess_det (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) {s t : ℝ} (hs : 0 ≤ s) {f f' : ℝ → ℝ}
    (hf : ∀ θ, HasDerivAt f (f' θ) θ) (hf' : Continuous f') :
    ∃ Ca CH, ItoProcess μ 𝓕 W (fun θ _ => f θ) (fun θ _ => f' θ) (fun _ _ => 0) s t Ca CH := by
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Ca, ha⟩ := itoIntegrand_det (μ := μ) (𝓕 := 𝓕) hf' s t
  obtain ⟨CH, hH⟩ := itoIntegrand_det (μ := μ) (𝓕 := 𝓕) (f := fun _ => (0 : ℝ))
    continuous_const s t
  refine ⟨Ca, CH, fun _ _ => stronglyMeasurable_const, memLp_const _, ha, hH, fun θ hθ => ?_⟩
  have hz := itoInt_const hB hW h𝓕 hs hθ.1 (c := fun _ => (0 : ℝ)) stronglyMeasurable_const
    (C := 0) (fun _ => by simp)
  have hFTC : ∫ r in s..θ, f' r = f θ - f s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
      (hf'.intervalIntegrable _ _)
  filter_upwards [hz] with ω hω
  change f θ = f s + (∫ r in s..θ, f' r) + itoInt μ 𝓕 W (fun _ _ => 0) s θ ω
  rw [hω, hFTC]
  ring

/-! ## The forecast of a linear Itô process -/

/-- **Cochrane (2023), §3.6.3, (3.42), (3.44), (3.48), pp. 76–78: expected paths of a linear Itô
process obey the drift equation.** Let `x` be an Itô process on `[u, τ]`, `0 ≤ u ≤ τ`, with
mean-square continuous coefficients (`TidyR12SDEProcess.ItoProcessMS`), drift `a(x − c) + g` and
any diffusion `H`, and let `G_θ` be a version of `E_u g_θ` (`θ ∈ [u, τ]`) with a.s. continuous
paths on `[u, τ]`. Then a.s.
`E_u x_τ = c + e^{aτ}(e^{−au}(x_u − c) + ∫_u^τ e^{−aθ}G_θ dθ)`, i.e. `c + linForecast`. -/
theorem condExp_linear_ito (hB : IsPreBrownianReal W μ) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration μ W 𝓕) {a c u τ : ℝ} (hu : 0 ≤ u) (huτ : u ≤ τ)
    {X g H G : ℝ → Ω → ℝ}
    (hX : ItoProcessMS μ 𝓕 W X (fun θ y => a * (X θ y - c) + g θ y) H u τ)
    (hG : ∀ θ ∈ Set.Icc u τ, G θ =ᵐ[μ] μ[g θ | 𝓕 u])
    (hGc : ∀ᵐ x ∂μ, ContinuousOn (fun θ => G θ x) (Set.Icc u τ)) :
    μ[X τ | 𝓕 u] =ᵐ[μ] fun x => c + linForecast a u (X u x - c) (fun θ => G θ x) τ := by
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  have hXu : StronglyMeasurable[𝓕 u] (X u) := hX.adapted u ⟨le_rfl, huτ⟩
  have iXu : Integrable (X u) μ := hX.init.integrable one_le_two
  have iXτ : Integrable (X τ) μ := (hX.memLp hB hW h𝓕 hu ⟨huτ, le_rfl⟩).integrable one_le_two
  rcases huτ.lt_or_eq with hlt | heq
  swap
  · subst heq
    rw [condExp_of_stronglyMeasurable (𝓕.le u) hXu iXu]
    exact ae_of_all _ fun x => by simp [linForecast_self]
  have hd : ∀ θ, HasDerivAt (fun θ => Real.exp (-(a * θ))) (-(a * Real.exp (-(a * θ)))) θ := by
    intro θ
    have hlin := (hasDerivAt_id θ).const_mul (-a)
    simp only [id, mul_one, neg_mul] at hlin
    exact hlin.exp.congr_deriv (by ring)
  obtain ⟨CY, hYb⟩ := itoIntegrand_det (μ := μ) (𝓕 := 𝓕)
    (f := fun θ => Real.exp (-(a * θ))) (by fun_prop) u τ
  obtain ⟨Cb, CK, hY⟩ := itoProcess_det (s := u) (t := τ) hB hW h𝓕 hu hd (by fun_prop)
  have hPR := condExp_product_rule_ms hB hW h𝓕 hu hlt hX hY hYb
  set K : ℝ → Ω → ℝ := fun θ ω => Real.exp (-(a * θ)) * (g θ ω - a * c) with hK
  have m1 := MSIntegrand.mul_itoIntegrand (hX.toMS hB hW h𝓕 hu) hY.drift
  have m2 := msIntegrand_itoIntegrand_mul hYb hX.drift
  have eK : (fun θ ω => X θ ω * -(a * Real.exp (-(a * θ))) +
      Real.exp (-(a * θ)) * (a * (X θ ω - c) + g θ ω)) = K := by
    funext θ ω
    simp only [hK]
    ring
  have mK : MSIntegrand μ 𝓕 K u τ := by
    rw [← eK]
    exact TidyR7ItoBondStep.MSIntegrand.add m1 m2
  have hadd : dtInt μ 𝓕 K u τ =ᵐ[μ]
      dtInt μ 𝓕 (fun θ ω => X θ ω * -(a * Real.exp (-(a * θ)))) u τ +
        dtInt μ 𝓕 (fun θ ω => Real.exp (-(a * θ)) * (a * (X θ ω - c) + g θ ω)) u τ := by
    rw [← eK]
    exact dtInt_add m1 m2
  have h0 : dtInt μ 𝓕 (fun θ ω => H θ ω * 0) u τ =ᵐ[μ] 0 :=
    dtInt_of_eq_zero fun _ _ _ => mul_zero _
  have hR : μ[fun ω => dtInt μ 𝓕 (fun θ ω => X θ ω * -(a * Real.exp (-(a * θ)))) u τ ω
      + dtInt μ 𝓕 (fun θ ω => Real.exp (-(a * θ)) * (a * (X θ ω - c) + g θ ω)) u τ ω
      + dtInt μ 𝓕 (fun θ ω => H θ ω * 0) u τ ω | 𝓕 u] =ᵐ[μ] μ[dtInt μ 𝓕 K u τ | 𝓕 u] := by
    refine condExp_congr_ae ?_
    filter_upwards [hadd, h0] with ω h1 h2
    rw [h1, Pi.add_apply, h2, Pi.zero_apply, add_zero]
  -- the forecast of `K`
  have hgi : ∀ θ ∈ Set.Icc u τ, Integrable (g θ) μ := by
    intro θ hθ
    have h := ((hX.drift.memLp θ hθ).integrable one_le_two).sub
      ((((hX.memLp hB hW h𝓕 hu hθ).integrable one_le_two).sub
        (integrable_const c)).const_mul a)
    refine h.congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply]
    ring
  have hKv : ∀ θ ∈ Set.Icc u τ, (fun x => Real.exp (-(a * θ)) * (G θ x - a * c)) =ᵐ[μ]
      μ[K θ | 𝓕 u] := by
    intro θ hθ
    have e : K θ = Real.exp (-(a * θ)) • (g θ - fun _ => a * c) := by
      funext ω
      simp [hK, smul_eq_mul]
    rw [e]
    filter_upwards [condExp_smul (μ := μ) (Real.exp (-(a * θ))) (g θ - fun _ => a * c) (𝓕 u),
      condExp_sub (m := 𝓕 u) (hgi θ hθ) (integrable_const (a * c)), hG θ hθ] with x h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, condExp_const (𝓕.le u), smul_eq_mul]
  have hKc : ∀ᵐ x ∂μ, ContinuousOn (fun θ => Real.exp (-(a * θ)) * (G θ x - a * c))
      (Set.Icc u τ) := by
    filter_upwards [hGc] with x hx
    exact ((by fun_prop : Continuous fun θ => Real.exp (-(a * θ))).continuousOn).mul
      (hx.sub continuousOn_const)
  have hF := condExp_dtInt huτ mK hKv hKc
  -- the left side
  have eL : (fun ω => X τ ω * Real.exp (-(a * τ)) - X u ω * Real.exp (-(a * u))) =
      Real.exp (-(a * τ)) • X τ - Real.exp (-(a * u)) • X u := by
    funext ω
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hL : μ[fun ω => X τ ω * Real.exp (-(a * τ)) - X u ω * Real.exp (-(a * u)) | 𝓕 u]
      =ᵐ[μ] fun x => Real.exp (-(a * τ)) * μ[X τ | 𝓕 u] x - Real.exp (-(a * u)) * X u x := by
    rw [eL]
    filter_upwards [condExp_sub (m := 𝓕 u) (iXτ.smul (Real.exp (-(a * τ))))
      (iXu.smul (Real.exp (-(a * u)))),
      condExp_smul (μ := μ) (Real.exp (-(a * τ))) (X τ) (𝓕 u)] with x h1 h2
    rw [h1, Pi.sub_apply, h2, condExp_of_stronglyMeasurable (𝓕.le u)
      (hXu.const_smul _) (iXu.smul _)]
    simp [smul_eq_mul]
  filter_upwards [hPR, hR, hF, hL, hGc] with x e1 e2 e3 e4 hx
  have key : Real.exp (-(a * τ)) * μ[X τ | 𝓕 u] x - Real.exp (-(a * u)) * X u x =
      ∫ θ in u..τ, Real.exp (-(a * θ)) * (G θ x - a * c) :=
    e4.symm.trans (e1.trans (e2.trans e3))
  have hi1 : IntervalIntegrable (fun θ => Real.exp (-(a * θ)) * G θ x) volume u τ :=
    (((by fun_prop : Continuous fun θ => Real.exp (-(a * θ))).continuousOn).mul
      hx).intervalIntegrable_of_Icc huτ
  have hi2 : IntervalIntegrable (fun θ => c * (a * Real.exp (-(a * θ)))) volume u τ :=
    (by fun_prop : Continuous fun θ => c * (a * Real.exp (-(a * θ)))).intervalIntegrable _ _
  have hsplit : ∫ θ in u..τ, Real.exp (-(a * θ)) * (G θ x - a * c) =
      (∫ θ in u..τ, Real.exp (-(a * θ)) * G θ x) - c * ∫ θ in u..τ, a * Real.exp (-(a * θ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    ring
  rw [hsplit, integral_mul_exp_neg] at key
  have e : Real.exp (a * τ) * Real.exp (-(a * τ)) = 1 := by rw [← Real.exp_add]; simp
  simp only [linForecast]
  linear_combination (Real.exp (a * τ)) * key + (c - μ[X τ | 𝓕 u] x) * e

end Cochrane.Generality.TidyR13ItoForecast
