/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR11StochWerningLocalRep

/-!
# Which innovations occur, without `π_t ∈ L²`

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, pp. 474–476:
for the same interest-rate path there remain "multiple forward-stable equilibrium inflation
paths, indexed by the free constant `C`" (p. 475), and the fiscal theorist picks one "by the
fiscal innovation at time `t = 0`" (p. 476). TidyR9StochWerningInnovations
(`swinnov_eqm_rep`) showed that every regular `L¹`-bounded equilibrium of the trap experiment on
the Brownian filtration WITH `π_t ∈ L²` is `wPi(0) + e^{−λ^b t}(c + ∫_0^t H dW)`. Here the
hypothesis `π_t ∈ L²` is removed: every regular `L¹`-bounded equilibrium is of this form, with
the localised Itô integral of TidyR11StochWerningLocalRep and `∫_0^T H² < ∞` almost surely.
The selection "do not explode" of p. 474 read as `L¹` boundedness (`TidyR7StochWerning.BddL1`)
therefore still selects the pairs `(c, H)`, now with `H` only locally square integrable.

## Main results

* **`swleqm_rep`**: every regular `L¹`-bounded equilibrium for `augment P (bmFiltrationReal W)`
  is `π_t = wPi(0)_t + e^{−λ^b t}(c + ∫_0^t H dW)`,
  `x_t = wX(0)_t + (λ^f/κ)e^{−λ^b t}(c + ∫_0^t H dW)` a.s. for every `t ≥ 0`, with
  `c = E[π_0] − wPi(0)_0`, `H` jointly measurable, localised by the hitting times of
  `M_t = e^{λ^b t}(π_t − wPi(0)_t)`, and `∫_0^T H² < ∞` a.s. for every `T`.
* `swleqm_rep_unique`: `H` is unique (`dt × dP`-a.e. on every `[0, T]`).
* `swleqm_rep_natural`: the same for equilibria of `bmFiltrationReal W` itself.
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningLocalEqm

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR7StochWerningTrap
open Cochrane.ZeroBound.TidyR8StochWerningMartingale
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
  Cochrane.ZeroBound.TidyR10DoobAugment Cochrane.ZeroBound.TidyR13MRepIntegral
  Cochrane.ZeroBound.TidyR13MRepMonetarism Cochrane.ZeroBound.TidyR9StochWerningInnovations
  Cochrane.ZeroBound.TidyR11StochWerningLocalStop Cochrane.ZeroBound.TidyR11StochWerningLocalRep
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Cochrane (2023), §20.2.2, pp. 474–476: which innovation processes occur, `L¹` only.** Let
`W` be pre-Brownian with measurable values and EVERY path continuous, `𝓕 = bmFiltrationReal W`,
`𝓖 = augment P 𝓕`, `σ, κ > 0`. In every regular `L¹`-bounded stochastic equilibrium `(x, π)`
of the trap experiment for `𝓖` (no square integrability assumed),
`π_t = wPi(0)_t + e^{−λ^b t}(c + ∫_0^t H dW)` and
`x_t = wX(0)_t + (λ^f/κ)e^{−λ^b t}(c + ∫_0^t H dW)` a.s. for every `t ≥ 0`, where
`c = E[π_0] − wPi(0)_0`, `∫ H dW` is the localised integral
(`TidyR11StochWerningLocalRep.swlLocInt`) along the hitting times `τ_n` of
`M_t = e^{λ^b t}(π_t − wPi(0)_t)`, `H` is jointly measurable with `∫_0^T H² < ∞` a.s. for every
`T`, and `M_{t ∧ τ_n} − M_0 = ∫_0^t 1_{u ≤ τ_n} H dW`. Removes the hypothesis `π_t ∈ L²` of
`TidyR9StochWerningInnovations.swinnov_eqm_rep`. -/
theorem swleqm_rep (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    {T u g : ℝ} {x π : ℝ → Ω → ℝ} (hx : Regular (augment P (bmFiltrationReal W hW)) x)
    (hxb : BddL1 P x) (hπ : Regular (augment P (bmFiltrationReal W hW)) π) (hπb : BddL1 P π)
    (h : IsStochEqm σ ρ κ P (augment P (bmFiltrationReal W hW)) (fun _ => 0) (trapStep u T)
      (trapStep g T) (fun _ _ => 0) x π) :
    ∃ H : ℝ → Ω → ℝ, Measurable (Function.uncurry H) ∧
      SwlLocalising P (bmFiltrationReal W hW) H (fun n => swlHit (fun t ω =>
        Real.exp (lamb ρ κ σ * t) * (π t ω - wPi σ κ ρ T u g 0 t)) n) ∧
      (∀ n t, 0 ≤ t → mrepInt P (bmFiltrationReal W hW) W (swlCut H (swlHit (fun t ω =>
        Real.exp (lamb ρ κ σ * t) * (π t ω - wPi σ κ ρ T u g 0 t)) n)) 0 t =ᵐ[P]
        fun ω => swlStop (fun t ω => Real.exp (lamb ρ κ σ * t) * (π t ω - wPi σ κ ρ T u g 0 t))
          n t ω - (π 0 ω - wPi σ κ ρ T u g 0 0)) ∧
      (∀ T', ∀ᵐ ω ∂P, IntegrableOn (fun u => H u ω ^ 2) (Set.Ioc 0 T')) ∧
      (∀ t, 0 ≤ t → π t =ᵐ[P] fun ω => wPi σ κ ρ T u g 0 t + Real.exp (-(lamb ρ κ σ * t)) *
        ((∫ ω, π 0 ω ∂P) - wPi σ κ ρ T u g 0 0 + swlLocInt P (bmFiltrationReal W hW) W H
          (fun n => swlHit (fun t ω => Real.exp (lamb ρ κ σ * t) *
            (π t ω - wPi σ κ ρ T u g 0 t)) n) t ω)) ∧
      ∀ t, 0 ≤ t → x t =ᵐ[P] fun ω => wX σ κ ρ T u g 0 t + lamf ρ κ σ / κ *
        (Real.exp (-(lamb ρ κ σ * t)) * ((∫ ω, π 0 ω ∂P) - wPi σ κ ρ T u g 0 0 +
          swlLocInt P (bmFiltrationReal W hW) W H (fun n => swlHit (fun t ω =>
            Real.exp (lamb ρ κ σ * t) * (π t ω - wPi σ κ ρ T u g 0 t)) n) t ω)) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hMc, hMm, hmart, -, hrepπ, hrepx⟩ := martingale_of_isStochEqm hσ hκ hx hxb hπ hπb h
  set M : ℝ → Ω → ℝ := fun t ω => Real.exp (lamb ρ κ σ * t) * (π t ω - wPi σ κ ρ T u g 0 t)
    with hMdef
  obtain ⟨Kπ, hKπ⟩ := hπb
  have hMi : ∀ t, 0 ≤ t → Integrable (M t) P := fun t ht =>
    ((hKπ t ht).1.sub (integrable_const _)).const_mul _
  obtain ⟨H, hHm, hloc, hstop, -, hrep, hsq⟩ := swlrep_martingale_rep hB hW
    (bmFiltrationReal_isBM hB hW) hcont (fun T' hT' => mrep_bmFiltrationReal_le hW hT') hMc hMm
    hMi hmart
  have hM0 : ∀ ω, M 0 ω = π 0 ω - wPi σ κ ρ T u g 0 0 := fun ω => by
    simp only [hMdef, mul_zero, Real.exp_zero, one_mul]
  have hc : ∫ ω, M 0 ω ∂P = (∫ ω, π 0 ω ∂P) - wPi σ κ ρ T u g 0 0 := by
    simp only [hM0]
    rw [integral_sub (hKπ 0 le_rfl).1 (integrable_const _), integral_const, smul_eq_mul,
      probReal_univ, one_mul]
  refine ⟨H, hHm, hloc, fun n t ht => ?_, hsq, fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [hstop n t ht] with ω hω
    rw [hω, hM0]
  · filter_upwards [hrep t ht] with ω hω
    rw [hrepπ t ω, hω, hc]
  · filter_upwards [hrepx t ht, hrep t ht] with ω h1 hω
    rw [h1, hω, hc]

/-- **Cochrane (2023), §20.2.2, pp. 474–476: the localised loading is unique.** With
`M_t = e^{λ^b t}(π_t − wPi(0)_t)` for a regular equilibrium as in `swleqm_rep`, two integrands
`H, H'` whose cuts at the hitting times of `M` are in the extended class and represent
`M_{t ∧ τ_n} − M_0` are equal `dt × dP`-a.e. on `(0, T'] × Ω` for every `T'`. -/
theorem swleqm_rep_unique (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    {σ ρ κ T u g : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) {π : ℝ → Ω → ℝ}
    (hπc : ∀ ω, Continuous fun t => π t ω) {H H' : ℝ → Ω → ℝ}
    (hH : ∀ n T', MRepIntegrand P (bmFiltrationReal W hW) (swlCut H (swlHit (fun t ω =>
      Real.exp (lamb ρ κ σ * t) * (π t ω - wPi σ κ ρ T u g 0 t)) n)) 0 T')
    (hH' : ∀ n T', MRepIntegrand P (bmFiltrationReal W hW) (swlCut H' (swlHit (fun t ω =>
      Real.exp (lamb ρ κ σ * t) * (π t ω - wPi σ κ ρ T u g 0 t)) n)) 0 T')
    (hrep : ∀ n t, 0 ≤ t → mrepInt P (bmFiltrationReal W hW) W (swlCut H (swlHit (fun t ω =>
      Real.exp (lamb ρ κ σ * t) * (π t ω - wPi σ κ ρ T u g 0 t)) n)) 0 t =ᵐ[P]
      fun ω => swlStop (fun t ω => Real.exp (lamb ρ κ σ * t) * (π t ω - wPi σ κ ρ T u g 0 t))
        n t ω - (π 0 ω - wPi σ κ ρ T u g 0 0))
    (hrep' : ∀ n t, 0 ≤ t → mrepInt P (bmFiltrationReal W hW) W (swlCut H' (swlHit (fun t ω =>
      Real.exp (lamb ρ κ σ * t) * (π t ω - wPi σ κ ρ T u g 0 t)) n)) 0 t =ᵐ[P]
      fun ω => swlStop (fun t ω => Real.exp (lamb ρ κ σ * t) * (π t ω - wPi σ κ ρ T u g 0 t))
        n t ω - (π 0 ω - wPi σ κ ρ T u g 0 0)) (T' : ℝ) :
    Function.uncurry H =ᵐ[mrepMeasure P 0 T'] Function.uncurry H' := by
  have hWc := wPi_continuous σ κ ρ T u g 0 hκ hσ
  have hMc : ∀ ω, Continuous fun t => Real.exp (lamb ρ κ σ * t) *
      (π t ω - wPi σ κ ρ T u g 0 t) := fun ω =>
    (by fun_prop : Continuous fun t : ℝ => Real.exp (lamb ρ κ σ * t)).mul ((hπc ω).sub hWc)
  have hM0 : ∀ ω, Real.exp (lamb ρ κ σ * 0) * (π 0 ω - wPi σ κ ρ T u g 0 0) =
      π 0 ω - wPi σ κ ρ T u g 0 0 := fun ω => by simp
  refine swlrep_unique hB hW (bmFiltrationReal_isBM hB hW) hMc hH hH' (fun n t ht => ?_)
    (fun n t ht => ?_) T'
  · filter_upwards [hrep n t ht] with ω hω
    rw [hω, hM0]
  · filter_upwards [hrep' n t ht] with ω hω
    rw [hω, hM0]

/-- **Cochrane (2023), §20.2.2, pp. 474–476: which innovations occur, `L¹` only, natural
filtration.** The conclusion of `swleqm_rep` for regular `L¹`-bounded equilibria of
`bmFiltrationReal W` itself (they are equilibria of the completed filtration). -/
theorem swleqm_rep_natural (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    {T u g : ℝ} {x π : ℝ → Ω → ℝ} (hx : Regular (bmFiltrationReal W hW) x)
    (hxb : BddL1 P x) (hπ : Regular (bmFiltrationReal W hW) π) (hπb : BddL1 P π)
    (h : IsStochEqm σ ρ κ P (bmFiltrationReal W hW) (fun _ => 0) (trapStep u T)
      (trapStep g T) (fun _ _ => 0) x π) :
    ∃ H : ℝ → Ω → ℝ, Measurable (Function.uncurry H) ∧
      SwlLocalising P (bmFiltrationReal W hW) H (fun n => swlHit (fun t ω =>
        Real.exp (lamb ρ κ σ * t) * (π t ω - wPi σ κ ρ T u g 0 t)) n) ∧
      (∀ n t, 0 ≤ t → mrepInt P (bmFiltrationReal W hW) W (swlCut H (swlHit (fun t ω =>
        Real.exp (lamb ρ κ σ * t) * (π t ω - wPi σ κ ρ T u g 0 t)) n)) 0 t =ᵐ[P]
        fun ω => swlStop (fun t ω => Real.exp (lamb ρ κ σ * t) * (π t ω - wPi σ κ ρ T u g 0 t))
          n t ω - (π 0 ω - wPi σ κ ρ T u g 0 0)) ∧
      (∀ T', ∀ᵐ ω ∂P, IntegrableOn (fun u => H u ω ^ 2) (Set.Ioc 0 T')) ∧
      (∀ t, 0 ≤ t → π t =ᵐ[P] fun ω => wPi σ κ ρ T u g 0 t + Real.exp (-(lamb ρ κ σ * t)) *
        ((∫ ω, π 0 ω ∂P) - wPi σ κ ρ T u g 0 0 + swlLocInt P (bmFiltrationReal W hW) W H
          (fun n => swlHit (fun t ω => Real.exp (lamb ρ κ σ * t) *
            (π t ω - wPi σ κ ρ T u g 0 t)) n) t ω)) ∧
      ∀ t, 0 ≤ t → x t =ᵐ[P] fun ω => wX σ κ ρ T u g 0 t + lamf ρ κ σ / κ *
        (Real.exp (-(lamb ρ κ σ * t)) * ((∫ ω, π 0 ω ∂P) - wPi σ κ ρ T u g 0 0 +
          swlLocInt P (bmFiltrationReal W hW) W H (fun n => swlHit (fun t ω =>
            Real.exp (lamb ρ κ σ * t) * (π t ω - wPi σ κ ρ T u g 0 t)) n) t ω)) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  exact swleqm_rep hB hW hcont hσ hκ (swinnov_regular_augment hx) hxb
    (swinnov_regular_augment hπ) hπb (swinnov_isStochEqm_augment h)

end Cochrane.ZeroBound.TidyR11StochWerningLocalEqm
