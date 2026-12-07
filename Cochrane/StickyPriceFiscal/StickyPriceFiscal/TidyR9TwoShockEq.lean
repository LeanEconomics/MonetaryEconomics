/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import StickyPriceFiscal.TidyR7StochCTUnique
import StickyPriceFiscal.TidyR10TwoBMExist

/-!
# The stochastic continuous-time equilibrium with two independent shocks

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 5, §5.7, §5.7.1 and §5.7.3,
pp. 162–172, (5.85)–(5.96) and (5.111).

`TidyR7StochCTUnique` solves the model with ONE Brownian motion driving both shocks,
`dε_m = σ_i dW`, `dε_s = σ_s dW`. The book's shocks are separate: here the surplus shock is
`dε_s = σ_s dW¹` and the monetary shock `dε_i = σ_i dW²`, with `W¹`, `W²` two Brownian motions
admissible for ONE filtration `𝓕` (`TidyR10TwoBMExist.TwoBMFiltration`: the pair of increments
is independent of the joint past). An equilibrium (`StochCTEq2`) is a triple `(x, π, v)` of
regular adapted processes satisfying `E_t dx = σ(i − π)dt`, `E_t dπ = (ρπ − κx)dt` (with
arbitrary expectational errors), `dv = (rv + i − π − s̃)dt` on every path, and `v₀ = 0`, with
`i = σ_i W²` and `s̃ = σ_s W¹`.

## Main results

* **Linearity**: `condExp_incr_lin` (`E_t[·]`-equations are preserved by linear combinations),
  `StochCTEq.two` (a `W¹`-equilibrium driven by the surplus shock alone plus a `W²`-equilibrium
  driven by the monetary shock alone is a two-shock equilibrium) and `StochCTEq2.sub_two` (a
  two-shock equilibrium minus a monetary-shock equilibrium is a surplus-shock equilibrium).
* **`stochCTEq2_exists`**: the path-by-path solution `x2Proc`, `pi2Proc`, `v2Proc`, the single-W
  solution of `TidyR7StochCTBrownian` for each driver added up, is an equilibrium.
* **`stochCTEq2_unique`**: every two-shock equilibrium equals it a.s. at every date (reduced to
  `TidyR7StochCTUnique.stochCTEq_unique` for the driver `W¹`).
* **`responses_ito2`**: a Wiener integral per driver,
  `π_T = ∫_0^T R^s_π(T − u) dW¹_u + ∫_0^T R^i_π(T − u) dW²_u` (and the same for `x`, `v`).
* **(5.111) with two shocks**, `inflation_innovation_5_111`: on every path
  `π_T − π_t − ∫_t^T(ρπ − κx) = −β_sσ_s(W¹_T − W¹_t) − β_iσ_i(W²_T − W²_t)` with
  `β_s = (r + λ₂)/r` (`betaS`) and `β_i = −1` (`betaI`); `x2_innovation` for output.
* **Link to one motion**: `stochCTEq2_same_iff` (with `W¹ = W²` the two-shock equilibrium is the
  single-W one) and `x2Proc_same`, `pi2Proc_same`, `v2Proc_same` (the two-shock solution is the
  single-W solution); `pi2Proc_sigmaI_zero` (no monetary shock: only `W¹` enters).
* Non-vacuity on the constructed pair `bmPath₁`, `bmPath₂` of `twoGauss`: `twoGauss_stochCTEq2`.
-/

namespace Cochrane.StickyPriceFiscal.TidyR9TwoShockEq

open Real MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.StickyPriceFiscal.TidyR7BrownianTools Cochrane.StickyPriceFiscal.TidyR7BrownianQV
open Cochrane.StickyPriceFiscal.TidyR7ItoIntegral Cochrane.StickyPriceFiscal.TidyR7BrownianExist
open Cochrane.StickyPriceFiscal.TidyR7StochCTPath Cochrane.StickyPriceFiscal.TidyR7StochCTBrownian
open Cochrane.StickyPriceFiscal.TidyR7StochCTUnique Cochrane.StickyPriceFiscal.TidyR10TwoBMExist
open Cochrane.StickyPriceFiscal.CTSimple
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W W₁ W₂ : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-! ### Zero shocks -/

/-- Cochrane (2023), (5.89), p. 162: with `σ_i = 0` the rate process is `0`. -/
theorem iProc_zero (W : ℝ≥0 → Ω → ℝ) (u : ℝ) (ω : Ω) : iProc 0 W u ω = 0 := by
  simp [iProc, iPath]

/-- Cochrane (2023), (5.90), p. 163: with `σ_s = 0` the surplus process is `0`. -/
theorem sProc_zero (W : ℝ≥0 → Ω → ℝ) (u : ℝ) (ω : Ω) : sProc 0 W u ω = 0 := by
  simp [sProc, sPath]

/-- Cochrane (2023), (5.93), p. 166: with `σ_s = 0` the value of debt is `0`. -/
theorem vProc_zero (r σ κ ρ : ℝ) (W : ℝ≥0 → Ω → ℝ) (u : ℝ) (ω : Ω) :
    vProc r σ κ ρ 0 W u ω = 0 := by
  simp [vProc, vPath]

/-- Cochrane (2023), (5.89), p. 162: the rate process has continuous paths. -/
theorem continuous_iProc (hcont : ∀ ω, Continuous fun t => W t ω) (c : ℝ) (ω : Ω) :
    Continuous fun u => iProc c W u ω := by
  simp only [iProc, iPath]
  exact (continuous_bmReal (hcont ω)).const_mul c

/-- Cochrane (2023), (5.90), p. 163: the surplus process has continuous paths. -/
theorem continuous_sProc (hcont : ∀ ω, Continuous fun t => W t ω) (c : ℝ) (ω : Ω) :
    Continuous fun u => sProc c W u ω := by
  simp only [sProc, sPath]
  exact (continuous_bmReal (hcont ω)).const_mul c

/-! ### Linearity of the `E_t[·]` equations -/

/-- Cochrane (2023), (5.85)–(5.86), p. 162: **the book's `E_t d`-equations are linear.** For
regular `X, Y, G, H` with `E_t[X_T − X_t] = E_t∫_t^T G` and `E_t[Y_T − Y_t] = E_t∫_t^T H`,
`E_t[(aX + bY)_T − (aX + bY)_t] = E_t∫_t^T (aG + bH)` a.s. -/
theorem condExp_incr_lin [IsProbabilityMeasure P] {X Y G H : ℝ → Ω → ℝ} (hX : RegProc P X)
    (hY : RegProc P Y) (hG : RegProc P G) (hH : RegProc P H) {t T : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) (a b : ℝ)
    (h1 : P[fun ω => X T ω - X t ω | 𝓕 t] =ᵐ[P] P[fun ω => ∫ u in t..T, G u ω | 𝓕 t])
    (h2 : P[fun ω => Y T ω - Y t ω | 𝓕 t] =ᵐ[P] P[fun ω => ∫ u in t..T, H u ω | 𝓕 t]) :
    P[fun ω => (a * X T ω + b * Y T ω) - (a * X t ω + b * Y t ω) | 𝓕 t]
      =ᵐ[P] P[fun ω => ∫ u in t..T, (a * G u ω + b * H u ω) | 𝓕 t] := by
  have iX : Integrable (fun ω => X T ω - X t ω) P :=
    (hX.2.2.1 T (ht.trans htT)).sub (hX.2.2.1 t ht)
  have iY : Integrable (fun ω => Y T ω - Y t ω) P :=
    (hY.2.2.1 T (ht.trans htT)).sub (hY.2.2.1 t ht)
  have iG := (fubini_proc (A := Set.univ) hG ht htT).1
  have iH := (fubini_proc (A := Set.univ) hH ht htT).1
  have eL : (fun ω => (a * X T ω + b * Y T ω) - (a * X t ω + b * Y t ω))
      = a • (fun ω => X T ω - X t ω) + b • (fun ω => Y T ω - Y t ω) := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have eR : (fun ω => ∫ u in t..T, (a * G u ω + b * H u ω))
      = a • (fun ω => ∫ u in t..T, G u ω) + b • (fun ω => ∫ u in t..T, H u ω) := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_add (((hG.1 ω).const_mul a).intervalIntegrable t T)
      (((hH.1 ω).const_mul b).intervalIntegrable t T), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [eL, eR]
  filter_upwards [condExp_add (iX.smul a) (iY.smul b) (𝓕 t),
    condExp_add (iG.smul a) (iH.smul b) (𝓕 t),
    condExp_smul (μ := P) a (fun ω => X T ω - X t ω) (𝓕 t),
    condExp_smul (μ := P) b (fun ω => Y T ω - Y t ω) (𝓕 t),
    condExp_smul (μ := P) a (fun ω => ∫ u in t..T, G u ω) (𝓕 t),
    condExp_smul (μ := P) b (fun ω => ∫ u in t..T, H u ω) (𝓕 t), h1, h2]
    with ω e1 e2 e3 e4 e5 e6 e7 e8
  rw [e1, e2, Pi.add_apply, Pi.add_apply, e3, e4, e5, e6]
  simp only [Pi.smul_apply, smul_eq_mul, e7, e8]

/-! ### The two-shock equilibrium -/

variable (P 𝓕 W₁ W₂) (r σ κ ρ σi σs : ℝ) (x infl v : ℝ → Ω → ℝ)

/-- **Cochrane (2023), (5.85)–(5.90), pp. 162–166, with the book's two separate shocks: a
stochastic equilibrium** with `dε_s = σ_s dW¹` and `dε_i = σ_i dW²`: regular processes
`x, π, v` adapted to the common filtration `𝓕`, satisfying `E_t dx = σ(i − π)dt` and
`E_t dπ = (ρπ − κx)dt` (with ANY expectational errors), the debt equation
`dv = (rv + i − π − s̃)dt` with no error term on every path, and `v₀ = 0`, where `i = σ_i W²`
and `s̃ = σ_s W¹`. -/
structure StochCTEq2 where
  regX : RegProc P x
  regPi : RegProc P infl
  regV : RegProc P v
  adaptX : ∀ t, 0 ≤ t → AEStronglyMeasurable[𝓕 t] (x t) P
  adaptPi : ∀ t, 0 ≤ t → AEStronglyMeasurable[𝓕 t] (infl t) P
  adaptV : ∀ t, 0 ≤ t → AEStronglyMeasurable[𝓕 t] (v t) P
  isCurve : ∀ t T, 0 ≤ t → t ≤ T → P[fun ω => x T ω - x t ω | 𝓕 t]
    =ᵐ[P] P[fun ω => ∫ u in t..T, σ * (iProc σi W₂ u ω - infl u ω) | 𝓕 t]
  phillips : ∀ t T, 0 ≤ t → t ≤ T → P[fun ω => infl T ω - infl t ω | 𝓕 t]
    =ᵐ[P] P[fun ω => ∫ u in t..T, (ρ * infl u ω - κ * x u ω) | 𝓕 t]
  debt : ∀ ω t T, v T ω - v t ω
    = ∫ u in t..T, (r * v u ω + iProc σi W₂ u ω - infl u ω - sProc σs W₁ u ω)
  v0 : ∀ ω, v 0 ω = 0

/-- Cochrane (2023), (5.92), p. 164, two shocks: output, the surplus-shock solution on `W¹` plus
the monetary-shock solution on `W²`. -/
noncomputable def x2Proc (t : ℝ) (ω : Ω) : ℝ :=
  xProc r σ κ ρ 0 σs W₁ t ω + xProc r σ κ ρ σi 0 W₂ t ω

/-- Cochrane (2023), (5.94)–(5.96), pp. 164–166, two shocks: inflation, the surplus-shock
solution on `W¹` plus the monetary-shock solution on `W²`. -/
noncomputable def pi2Proc (t : ℝ) (ω : Ω) : ℝ :=
  piProc r σ κ ρ 0 σs W₁ t ω + piProc r σ κ ρ σi 0 W₂ t ω

/-- Cochrane (2023), (5.93), p. 166, two shocks: the value of debt, the surplus-shock solution on
`W¹` plus the monetary-shock solution on `W²` (which is `0`, `v2Proc_eq`). -/
noncomputable def v2Proc (t : ℝ) (ω : Ω) : ℝ :=
  vProc r σ κ ρ σs W₁ t ω + vProc r σ κ ρ 0 W₂ t ω

/-- Cochrane (2023), (5.111), p. 169: the inflation loading on the surplus shock,
`β_s = (r + λ₂)/r` (`dδ_π` contains `−β_s dε_s`). -/
noncomputable def betaS : ℝ := (r + lam2 ρ κ σ) / r

/-- Cochrane (2023), (5.111), p. 169: the inflation loading on the monetary shock in the model of
§5.7.1, `β_i = −1` (`dδ_π` contains `−β_i dε_i = dε_i`). -/
def betaI : ℝ := -1

variable {P 𝓕 W₁ W₂ r σ κ ρ σi σs x infl v}

/-- Cochrane (2023), (5.93), p. 166: the monetary shock does not move the value of debt, so
`v2Proc` is the single-W debt process of the surplus shock. -/
theorem v2Proc_eq : v2Proc W₁ W₂ r σ κ ρ σs = vProc r σ κ ρ σs W₁ := by
  funext t ω
  simp [v2Proc, vProc_zero]

/-- Cochrane (2023), (5.111), p. 169: `−β_sσ_s` is the fiscal loading `A = −(r + λ₂)σ_s/r` of
`TidyR7StochCTPath.fiscalLoad`. -/
theorem fiscalLoad_eq_betaS (hr : r ≠ 0) :
    fiscalLoad r σ κ ρ σs = -(betaS r σ κ ρ * σs) := by
  simp only [fiscalLoad, betaS]
  field_simp

/-- **Cochrane (2023), §5.7.1 and §5.7.3, pp. 164–170: superposition.** If `(x¹, π¹, v¹)` is an
equilibrium driven by the surplus shock `σ_s W¹` alone (`σ_i = 0`) and `(x², π², v²)` one
driven by the monetary shock `σ_i W²` alone (`σ_s = 0`), both for the common filtration `𝓕`,
then `(x¹ + x², π¹ + π², v¹ + v²)` is a two-shock equilibrium. -/
theorem StochCTEq.two [IsProbabilityMeasure P] (hcont₁ : ∀ ω, Continuous fun t => W₁ t ω)
    (hcont₂ : ∀ ω, Continuous fun t => W₂ t ω)
    (hI : RegProc P (iProc σi W₂)) {x₁ π₁ v₁ x₂ π₂ v₂ : ℝ → Ω → ℝ}
    (E₁ : StochCTEq P W₁ 𝓕 r σ κ ρ 0 σs x₁ π₁ v₁)
    (E₂ : StochCTEq P W₂ 𝓕 r σ κ ρ σi 0 x₂ π₂ v₂) :
    StochCTEq2 P W₁ W₂ 𝓕 r σ κ ρ σi σs (fun t ω => x₁ t ω + x₂ t ω)
      (fun t ω => π₁ t ω + π₂ t ω) (fun t ω => v₁ t ω + v₂ t ω) := by
  have e11 : ∀ (F G : ℝ → Ω → ℝ), (fun t ω => 1 * F t ω + 1 * G t ω) = fun t ω => F t ω + G t ω :=
    fun F G => by
      funext t ω
      ring
  have hG₁ : RegProc P fun u ω => σ * (iProc 0 W₁ u ω - π₁ u ω) :=
    (E₁.regPi.lin E₁.regPi 0 (-σ)).congr (by funext u ω; simp only [iProc_zero]; ring)
  have hH₁ : RegProc P fun u ω => σ * (iProc σi W₂ u ω - π₂ u ω) :=
    (hI.lin E₂.regPi σ (-σ)).congr (by funext u ω; ring)
  have hG₂ : RegProc P fun u ω => ρ * π₁ u ω - κ * x₁ u ω :=
    (E₁.regPi.lin E₁.regX ρ (-κ)).congr (by funext u ω; ring)
  have hH₂ : RegProc P fun u ω => ρ * π₂ u ω - κ * x₂ u ω :=
    (E₂.regPi.lin E₂.regX ρ (-κ)).congr (by funext u ω; ring)
  refine ⟨(E₁.regX.lin E₂.regX 1 1).congr (e11 _ _), (E₁.regPi.lin E₂.regPi 1 1).congr (e11 _ _),
    (E₁.regV.lin E₂.regV 1 1).congr (e11 _ _),
    fun t ht => (E₁.adaptX t ht).add (E₂.adaptX t ht),
    fun t ht => (E₁.adaptPi t ht).add (E₂.adaptPi t ht),
    fun t ht => (E₁.adaptV t ht).add (E₂.adaptV t ht), fun t T ht htT => ?_,
    fun t T ht htT => ?_, fun ω t T => ?_, fun ω => by simp [E₁.v0 ω, E₂.v0 ω]⟩
  · have h := condExp_incr_lin E₁.regX E₂.regX hG₁ hH₁ ht htT 1 1 (E₁.isCurve t T ht htT)
      (E₂.isCurve t T ht htT)
    have eL : (fun ω => (1 * x₁ T ω + 1 * x₂ T ω) - (1 * x₁ t ω + 1 * x₂ t ω))
        = fun ω => (x₁ T ω + x₂ T ω) - (x₁ t ω + x₂ t ω) := by
      funext ω
      ring
    have eR : (fun ω => ∫ u in t..T, (1 * (σ * (iProc 0 W₁ u ω - π₁ u ω))
        + 1 * (σ * (iProc σi W₂ u ω - π₂ u ω))))
        = fun ω => ∫ u in t..T, σ * (iProc σi W₂ u ω - (π₁ u ω + π₂ u ω)) := by
      funext ω
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [iProc_zero]
      ring
    rw [eL, eR] at h
    exact h
  · have h := condExp_incr_lin E₁.regPi E₂.regPi hG₂ hH₂ ht htT 1 1 (E₁.phillips t T ht htT)
      (E₂.phillips t T ht htT)
    have eL : (fun ω => (1 * π₁ T ω + 1 * π₂ T ω) - (1 * π₁ t ω + 1 * π₂ t ω))
        = fun ω => (π₁ T ω + π₂ T ω) - (π₁ t ω + π₂ t ω) := by
      funext ω
      ring
    have eR : (fun ω => ∫ u in t..T, (1 * (ρ * π₁ u ω - κ * x₁ u ω)
        + 1 * (ρ * π₂ u ω - κ * x₂ u ω)))
        = fun ω => ∫ u in t..T, (ρ * (π₁ u ω + π₂ u ω) - κ * (x₁ u ω + x₂ u ω)) := by
      funext ω
      refine intervalIntegral.integral_congr fun u _ => ?_
      ring
    rw [eL, eR] at h
    exact h
  · have d1 := E₁.debt ω t T
    have d2 := E₂.debt ω t T
    have c1 : Continuous fun u => r * v₁ u ω + iProc 0 W₁ u ω - π₁ u ω - sProc σs W₁ u ω :=
      ((((E₁.regV.1 ω).const_mul r).add (continuous_iProc hcont₁ 0 ω)).sub
        (E₁.regPi.1 ω)).sub (continuous_sProc hcont₁ σs ω)
    have c2 : Continuous fun u => r * v₂ u ω + iProc σi W₂ u ω - π₂ u ω - sProc 0 W₂ u ω :=
      ((((E₂.regV.1 ω).const_mul r).add (continuous_iProc hcont₂ σi ω)).sub
        (E₂.regPi.1 ω)).sub (continuous_sProc hcont₂ 0 ω)
    have e := intervalIntegral.integral_add (c1.intervalIntegrable (μ := volume) t T)
      (c2.intervalIntegrable t T)
    have e2 : (∫ u in t..T, (r * (v₁ u ω + v₂ u ω) + iProc σi W₂ u ω - (π₁ u ω + π₂ u ω)
        - sProc σs W₁ u ω)) = ∫ u in t..T, ((r * v₁ u ω + iProc 0 W₁ u ω - π₁ u ω
          - sProc σs W₁ u ω) + (r * v₂ u ω + iProc σi W₂ u ω - π₂ u ω - sProc 0 W₂ u ω)) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [iProc_zero, sProc_zero]
      ring
    rw [e2, e, ← d1, ← d2]
    ring

/-- **Cochrane (2023), §5.7.1 and §5.7.3, pp. 164–170: subtracting the monetary-shock
equilibrium.** If `(x, π, v)` is a two-shock equilibrium and `(x², π², v²)` an equilibrium driven
by the monetary shock `σ_i W²` alone, then `(x − x², π − π², v − v²)` is an equilibrium driven by
the surplus shock `σ_s W¹` alone. -/
theorem StochCTEq2.sub_two [IsProbabilityMeasure P] (hcont₁ : ∀ ω, Continuous fun t => W₁ t ω)
    (hcont₂ : ∀ ω, Continuous fun t => W₂ t ω) (hI : RegProc P (iProc σi W₂))
    {x₂ π₂ v₂ : ℝ → Ω → ℝ} (E : StochCTEq2 P W₁ W₂ 𝓕 r σ κ ρ σi σs x infl v)
    (E₂ : StochCTEq P W₂ 𝓕 r σ κ ρ σi 0 x₂ π₂ v₂) :
    StochCTEq P W₁ 𝓕 r σ κ ρ 0 σs (fun t ω => x t ω - x₂ t ω)
      (fun t ω => infl t ω - π₂ t ω) (fun t ω => v t ω - v₂ t ω) := by
  have e11 : ∀ (F G : ℝ → Ω → ℝ),
      (fun t ω => 1 * F t ω + (-1) * G t ω) = fun t ω => F t ω - G t ω := fun F G => by
    funext t ω
    ring
  have hG₁ : RegProc P fun u ω => σ * (iProc σi W₂ u ω - infl u ω) :=
    (hI.lin E.regPi σ (-σ)).congr (by funext u ω; ring)
  have hH₁ : RegProc P fun u ω => σ * (iProc σi W₂ u ω - π₂ u ω) :=
    (hI.lin E₂.regPi σ (-σ)).congr (by funext u ω; ring)
  have hG₂ : RegProc P fun u ω => ρ * infl u ω - κ * x u ω :=
    (E.regPi.lin E.regX ρ (-κ)).congr (by funext u ω; ring)
  have hH₂ : RegProc P fun u ω => ρ * π₂ u ω - κ * x₂ u ω :=
    (E₂.regPi.lin E₂.regX ρ (-κ)).congr (by funext u ω; ring)
  refine ⟨(E.regX.lin E₂.regX 1 (-1)).congr (e11 _ _),
    (E.regPi.lin E₂.regPi 1 (-1)).congr (e11 _ _), (E.regV.lin E₂.regV 1 (-1)).congr (e11 _ _),
    fun t ht => (E.adaptX t ht).sub (E₂.adaptX t ht),
    fun t ht => (E.adaptPi t ht).sub (E₂.adaptPi t ht),
    fun t ht => (E.adaptV t ht).sub (E₂.adaptV t ht), fun t T ht htT => ?_,
    fun t T ht htT => ?_, fun ω t T => ?_, fun ω => by simp [E.v0 ω, E₂.v0 ω]⟩
  · have h := condExp_incr_lin E.regX E₂.regX hG₁ hH₁ ht htT 1 (-1) (E.isCurve t T ht htT)
      (E₂.isCurve t T ht htT)
    have eL : (fun ω => (1 * x T ω + (-1) * x₂ T ω) - (1 * x t ω + (-1) * x₂ t ω))
        = fun ω => (x T ω - x₂ T ω) - (x t ω - x₂ t ω) := by
      funext ω
      ring
    have eR : (fun ω => ∫ u in t..T, (1 * (σ * (iProc σi W₂ u ω - infl u ω))
        + (-1) * (σ * (iProc σi W₂ u ω - π₂ u ω))))
        = fun ω => ∫ u in t..T, σ * (iProc 0 W₁ u ω - (infl u ω - π₂ u ω)) := by
      funext ω
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [iProc_zero]
      ring
    rw [eL, eR] at h
    exact h
  · have h := condExp_incr_lin E.regPi E₂.regPi hG₂ hH₂ ht htT 1 (-1) (E.phillips t T ht htT)
      (E₂.phillips t T ht htT)
    have eL : (fun ω => (1 * infl T ω + (-1) * π₂ T ω) - (1 * infl t ω + (-1) * π₂ t ω))
        = fun ω => (infl T ω - π₂ T ω) - (infl t ω - π₂ t ω) := by
      funext ω
      ring
    have eR : (fun ω => ∫ u in t..T, (1 * (ρ * infl u ω - κ * x u ω)
        + (-1) * (ρ * π₂ u ω - κ * x₂ u ω)))
        = fun ω => ∫ u in t..T, (ρ * (infl u ω - π₂ u ω) - κ * (x u ω - x₂ u ω)) := by
      funext ω
      refine intervalIntegral.integral_congr fun u _ => ?_
      ring
    rw [eL, eR] at h
    exact h
  · have d1 := E.debt ω t T
    have d2 := E₂.debt ω t T
    have c1 : Continuous fun u => r * v u ω + iProc σi W₂ u ω - infl u ω - sProc σs W₁ u ω :=
      ((((E.regV.1 ω).const_mul r).add (continuous_iProc hcont₂ σi ω)).sub
        (E.regPi.1 ω)).sub (continuous_sProc hcont₁ σs ω)
    have c2 : Continuous fun u => r * v₂ u ω + iProc σi W₂ u ω - π₂ u ω - sProc 0 W₂ u ω :=
      ((((E₂.regV.1 ω).const_mul r).add (continuous_iProc hcont₂ σi ω)).sub
        (E₂.regPi.1 ω)).sub (continuous_sProc hcont₂ 0 ω)
    have e := intervalIntegral.integral_sub (c1.intervalIntegrable (μ := volume) t T)
      (c2.intervalIntegrable t T)
    have e2 : (∫ u in t..T, (r * (v u ω - v₂ u ω) + iProc 0 W₁ u ω - (infl u ω - π₂ u ω)
        - sProc σs W₁ u ω)) = ∫ u in t..T, ((r * v u ω + iProc σi W₂ u ω - infl u ω
          - sProc σs W₁ u ω) - (r * v₂ u ω + iProc σi W₂ u ω - π₂ u ω - sProc 0 W₂ u ω)) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [iProc_zero, sProc_zero]
      ring
    rw [e2, e, ← d1, ← d2]
    ring

/-- **Cochrane (2023), §5.7.1, pp. 164–166, with separate shocks `dε_s = σ_s dW¹`,
`dε_i = σ_i dW²`: existence.** For `r, κ, σ > 0` the path-by-path solution
`(x2Proc, pi2Proc, v2Proc)` (one Wiener-integral solution per driver, added up) is a two-shock
equilibrium for any common admissible filtration of the two motions. -/
theorem stochCTEq2_exists (hB₁ : IsPreBrownianReal W₁ P) (hB₂ : IsPreBrownianReal W₂ P)
    (hW₁ : ∀ t, Measurable (W₁ t)) (hW₂ : ∀ t, Measurable (W₂ t))
    (h : TwoBMFiltration P W₁ W₂ 𝓕) (hcont₁ : ∀ ω, Continuous fun t => W₁ t ω)
    (hcont₂ : ∀ ω, Continuous fun t => W₂ t ω) (hW0₁ : ∀ ω, W₁ 0 ω = 0)
    (hW0₂ : ∀ ω, W₂ 0 ω = 0) (hr : 0 < r) (hκ : 0 < κ) (hσ : 0 < σ) :
    StochCTEq2 P W₁ W₂ 𝓕 r σ κ ρ σi σs (x2Proc W₁ W₂ r σ κ ρ σi σs)
      (pi2Proc W₁ W₂ r σ κ ρ σi σs) (v2Proc W₁ W₂ r σ κ ρ σs) := by
  have : IsProbabilityMeasure P := hB₁.isGaussianProcess.isProbabilityMeasure
  exact StochCTEq.two hcont₁ hcont₂ (regProc_iProc hB₂ hW₂ h.bm2 hcont₂ hW0₂ σi)
    (stochCTEq_exists (ρ := ρ) (σi := 0) (σs := σs) hB₁ hW₁ h.bm1 hcont₁ hW0₁ hr hκ hσ)
    (stochCTEq_exists (ρ := ρ) (σi := σi) (σs := 0) hB₂ hW₂ h.bm2 hcont₂ hW0₂ hr hκ hσ)

/-- **Cochrane (2023), §5.7.1, pp. 164–166, with separate shocks: uniqueness.** For
`r, κ, σ > 0`, every two-shock equilibrium (regular, adapted to the common filtration) equals the
path-by-path solution: for every `t ≥ 0`, a.s. `x_t = x2Proc_t`, `π_t = pi2Proc_t`,
`v_t = v2Proc_t`. -/
theorem stochCTEq2_unique (hB₁ : IsPreBrownianReal W₁ P) (hB₂ : IsPreBrownianReal W₂ P)
    (hW₁ : ∀ t, Measurable (W₁ t)) (hW₂ : ∀ t, Measurable (W₂ t))
    (h : TwoBMFiltration P W₁ W₂ 𝓕) (hcont₁ : ∀ ω, Continuous fun t => W₁ t ω)
    (hcont₂ : ∀ ω, Continuous fun t => W₂ t ω) (hW0₁ : ∀ ω, W₁ 0 ω = 0)
    (hW0₂ : ∀ ω, W₂ 0 ω = 0) (hr : 0 < r) (hκ : 0 < κ) (hσ : 0 < σ)
    (E : StochCTEq2 P W₁ W₂ 𝓕 r σ κ ρ σi σs x infl v) {t : ℝ} (ht : 0 ≤ t) :
    x t =ᵐ[P] x2Proc W₁ W₂ r σ κ ρ σi σs t ∧ infl t =ᵐ[P] pi2Proc W₁ W₂ r σ κ ρ σi σs t ∧
      v t =ᵐ[P] v2Proc W₁ W₂ r σ κ ρ σs t := by
  have : IsProbabilityMeasure P := hB₁.isGaussianProcess.isProbabilityMeasure
  have E₂ := stochCTEq_exists (ρ := ρ) (σi := σi) (σs := 0) hB₂ hW₂ h.bm2 hcont₂ hW0₂ hr hκ hσ
  have E₁ := E.sub_two hcont₁ hcont₂ (regProc_iProc hB₂ hW₂ h.bm2 hcont₂ hW0₂ σi) E₂
  obtain ⟨h1, h2, h3⟩ := stochCTEq_unique hB₁ hW₁ h.bm1 hcont₁ hW0₁ hr hκ hσ E₁ ht
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1] with ω hω
    simp only [x2Proc]
    linarith
  · filter_upwards [h2] with ω hω
    simp only [pi2Proc]
    linarith
  · filter_upwards [h3] with ω hω
    simp only [v2Proc]
    linarith

/-- **Cochrane (2023), (5.96), p. 166, and §5.7.4, with separate shocks: a Wiener integral per
driver.** For `T ≥ 0`, a.s.
`π_T = ∫_0^T R^s_π(T − u) dW¹_u + ∫_0^T R^i_π(T − u) dW²_u` and the same for `x`, where `R^s`,
`R^i` are the deterministic responses to a surplus and to a monetary shock; and
`v_T = ∫_0^T R^s_v(T − u) dW¹_u` (debt does not respond to the monetary shock). -/
theorem responses_ito2 (hB₁ : IsPreBrownianReal W₁ P) (hB₂ : IsPreBrownianReal W₂ P)
    (hW₁ : ∀ t, Measurable (W₁ t)) (hW₂ : ∀ t, Measurable (W₂ t))
    (h : TwoBMFiltration P W₁ W₂ 𝓕) (hcont₁ : ∀ ω, Continuous fun t => W₁ t ω)
    (hcont₂ : ∀ ω, Continuous fun t => W₂ t ω) (hW0₁ : ∀ ω, W₁ 0 ω = 0)
    (hW0₂ : ∀ ω, W₂ 0 ω = 0) {T : ℝ} (hT : 0 ≤ T) :
    pi2Proc W₁ W₂ r σ κ ρ σi σs T =ᵐ[P] (fun ω =>
      itoInt P 𝓕 W₁ (fun u _ => respPi r σ κ ρ 0 σs (T - u)) 0 T ω
        + itoInt P 𝓕 W₂ (fun u _ => respPi r σ κ ρ σi 0 (T - u)) 0 T ω) ∧
    x2Proc W₁ W₂ r σ κ ρ σi σs T =ᵐ[P] (fun ω =>
      itoInt P 𝓕 W₁ (fun u _ => respX r σ κ ρ 0 σs (T - u)) 0 T ω
        + itoInt P 𝓕 W₂ (fun u _ => respX r σ κ ρ σi 0 (T - u)) 0 T ω) ∧
    v2Proc W₁ W₂ r σ κ ρ σs T =ᵐ[P] itoInt P 𝓕 W₁ (fun u _ => respV r σ κ ρ σs (T - u)) 0 T := by
  obtain ⟨a1, a2, a3⟩ := responses_ito (r := r) (σ := σ) (κ := κ) (ρ := ρ) (σi := 0) (σs := σs)
    hB₁ hW₁ h.bm1 hcont₁ hW0₁ hT
  obtain ⟨b1, b2, -⟩ := responses_ito (r := r) (σ := σ) (κ := κ) (ρ := ρ) (σi := σi) (σs := 0)
    hB₂ hW₂ h.bm2 hcont₂ hW0₂ hT
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [a1, b1] with ω h1 h2
    simp only [pi2Proc, h1, h2]
  · filter_upwards [a2, b2] with ω h1 h2
    simp only [x2Proc, h1, h2]
  · rw [v2Proc_eq]
    exact a3

/-- **Cochrane (2023), (5.86), (5.111), pp. 162 and 169–172, with separate shocks: the
two-dimensional inflation innovation.** For `r ≠ 0`, `κ, σ > 0`, on every path and for all
`t, T`, `π_T − π_t − ∫_t^T(ρπ − κx) = −β_sσ_s(W¹_T − W¹_t) − β_iσ_i(W²_T − W²_t)`, i.e.
`dπ − E_t dπ = −β_s dε_s − β_i dε_i` with `β_s = (r + λ₂)/r` and `β_i = −1`. -/
theorem inflation_innovation_5_111 (hr : r ≠ 0) (hκ : 0 < κ) (hσ : 0 < σ)
    (hcont₁ : ∀ ω, Continuous fun t => W₁ t ω) (hcont₂ : ∀ ω, Continuous fun t => W₂ t ω)
    (t T : ℝ) (ω : Ω) :
    pi2Proc W₁ W₂ r σ κ ρ σi σs T ω - pi2Proc W₁ W₂ r σ κ ρ σi σs t ω
      - (∫ u in t..T, (ρ * pi2Proc W₁ W₂ r σ κ ρ σi σs u ω
        - κ * x2Proc W₁ W₂ r σ κ ρ σi σs u ω))
      = -(betaS r σ κ ρ * σs) * incr W₁ t T ω - betaI * σi * incr W₂ t T ω := by
  have a := (expectational_errors (r := r) (ρ := ρ) (σi := 0) (σs := σs) hκ hσ hcont₁ t T ω).2
  have b := (expectational_errors (r := r) (ρ := ρ) (σi := σi) (σs := 0) hκ hσ hcont₂ t T ω).2
  have c1 : Continuous fun u => ρ * piProc r σ κ ρ 0 σs W₁ u ω - κ * xProc r σ κ ρ 0 σs W₁ u ω :=
    ((continuous_piPath (continuous_bmReal (hcont₁ ω))).const_mul ρ).sub
      ((continuous_xPath (continuous_bmReal (hcont₁ ω))).const_mul κ)
  have c2 : Continuous fun u => ρ * piProc r σ κ ρ σi 0 W₂ u ω
      - κ * xProc r σ κ ρ σi 0 W₂ u ω :=
    ((continuous_piPath (continuous_bmReal (hcont₂ ω))).const_mul ρ).sub
      ((continuous_xPath (continuous_bmReal (hcont₂ ω))).const_mul κ)
  have e := intervalIntegral.integral_add (c1.intervalIntegrable (μ := volume) t T)
    (c2.intervalIntegrable t T)
  have e2 : (∫ u in t..T, (ρ * pi2Proc W₁ W₂ r σ κ ρ σi σs u ω
      - κ * x2Proc W₁ W₂ r σ κ ρ σi σs u ω))
      = ∫ u in t..T, ((ρ * piProc r σ κ ρ 0 σs W₁ u ω - κ * xProc r σ κ ρ 0 σs W₁ u ω)
        + (ρ * piProc r σ κ ρ σi 0 W₂ u ω - κ * xProc r σ κ ρ σi 0 W₂ u ω)) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [pi2Proc, x2Proc]
    ring
  have l1 : respPi r σ κ ρ 0 σs 0 = -(betaS r σ κ ρ * σs) := by
    rw [respPi_zero, zero_add, fiscalLoad_eq_betaS hr]
  have l2 : respPi r σ κ ρ σi 0 0 = -(betaI * σi) := by
    simp [respPi_zero, fiscalLoad, betaI]
  rw [e2, e]
  simp only [pi2Proc]
  rw [l1] at a
  rw [l2] at b
  linear_combination a + b

/-- **Cochrane (2023), (5.85), p. 162, with separate shocks: the output innovation.** On every
path, `x_T − x_t − ∫_t^T σ(i − π) = R^s_x(0)(W¹_T − W¹_t) + R^i_x(0)(W²_T − W²_t)` with `i = σ_i W²`
(`κ, σ > 0`). -/
theorem x2_innovation (hκ : 0 < κ) (hσ : 0 < σ) (hcont₁ : ∀ ω, Continuous fun t => W₁ t ω)
    (hcont₂ : ∀ ω, Continuous fun t => W₂ t ω) (t T : ℝ) (ω : Ω) :
    x2Proc W₁ W₂ r σ κ ρ σi σs T ω - x2Proc W₁ W₂ r σ κ ρ σi σs t ω
      - (∫ u in t..T, σ * (iProc σi W₂ u ω - pi2Proc W₁ W₂ r σ κ ρ σi σs u ω))
      = respX r σ κ ρ 0 σs 0 * incr W₁ t T ω + respX r σ κ ρ σi 0 0 * incr W₂ t T ω := by
  have a := (expectational_errors (r := r) (ρ := ρ) (σi := 0) (σs := σs) hκ hσ hcont₁ t T ω).1
  have b := (expectational_errors (r := r) (ρ := ρ) (σi := σi) (σs := 0) hκ hσ hcont₂ t T ω).1
  have c1 : Continuous fun u => σ * (iProc 0 W₁ u ω - piProc r σ κ ρ 0 σs W₁ u ω) :=
    ((continuous_iProc hcont₁ 0 ω).sub
      (continuous_piPath (continuous_bmReal (hcont₁ ω)))).const_mul σ
  have c2 : Continuous fun u => σ * (iProc σi W₂ u ω - piProc r σ κ ρ σi 0 W₂ u ω) :=
    ((continuous_iProc hcont₂ σi ω).sub
      (continuous_piPath (continuous_bmReal (hcont₂ ω)))).const_mul σ
  have e := intervalIntegral.integral_add (c1.intervalIntegrable (μ := volume) t T)
    (c2.intervalIntegrable t T)
  have e2 : (∫ u in t..T, σ * (iProc σi W₂ u ω - pi2Proc W₁ W₂ r σ κ ρ σi σs u ω))
      = ∫ u in t..T, (σ * (iProc 0 W₁ u ω - piProc r σ κ ρ 0 σs W₁ u ω)
        + σ * (iProc σi W₂ u ω - piProc r σ κ ρ σi 0 W₂ u ω)) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [pi2Proc, iProc_zero]
    ring
  rw [e2, e]
  simp only [x2Proc]
  linear_combination a + b

/-! ### The link to one Brownian motion -/

/-- Cochrane (2023), §5.7.1, pp. 164–166: **with `W¹ = W² = W` a two-shock equilibrium is exactly
an equilibrium of `TidyR7StochCTUnique`** (both shocks on one motion). -/
theorem stochCTEq2_same_iff :
    StochCTEq2 P W W 𝓕 r σ κ ρ σi σs x infl v ↔ StochCTEq P W 𝓕 r σ κ ρ σi σs x infl v :=
  ⟨fun h => ⟨h.regX, h.regPi, h.regV, h.adaptX, h.adaptPi, h.adaptV, h.isCurve, h.phillips,
    h.debt, h.v0⟩, fun h => ⟨h.regX, h.regPi, h.regV, h.adaptX, h.adaptPi, h.adaptV, h.isCurve,
    h.phillips, h.debt, h.v0⟩⟩

/-- Cochrane (2023), (5.92), p. 164: with `W¹ = W² = W` the two-shock output is the single-W
output (superposition on one motion). -/
theorem x2Proc_same : x2Proc W W r σ κ ρ σi σs = xProc r σ κ ρ σi σs W := by
  funext t ω
  simp only [x2Proc, xProc, xPath, fiscalLoad]
  ring

/-- Cochrane (2023), (5.94)–(5.96), pp. 164–166: with `W¹ = W² = W` the two-shock inflation is
the single-W inflation. -/
theorem pi2Proc_same : pi2Proc W W r σ κ ρ σi σs = piProc r σ κ ρ σi σs W := by
  funext t ω
  simp only [pi2Proc, piProc, piPath, fiscalLoad]
  ring

/-- Cochrane (2023), (5.93), p. 166: with `W¹ = W² = W` the two-shock debt is the single-W
debt. -/
theorem v2Proc_same : v2Proc W W r σ κ ρ σs = vProc r σ κ ρ σs W := v2Proc_eq

/-- Cochrane (2023), §5.7.1, p. 166: with no monetary shock (`σ_i = 0`) only the surplus motion
`W¹` enters inflation. -/
theorem pi2Proc_sigmaI_zero : pi2Proc W₁ W₂ r σ κ ρ 0 σs = piProc r σ κ ρ 0 σs W₁ := by
  funext t ω
  simp [pi2Proc, piProc, piPath, fiscalLoad]

/-! ### Non-vacuity -/

/-- **Cochrane (2023), §5.7.1, pp. 164–166, with separate shocks (non-vacuity on the constructed
pair `bmPath₁`, `bmPath₂` of `twoGauss`, joint natural filtration `twoBMF`)**: for `r, κ, σ > 0`
the two-shock equilibrium exists, every two-shock equilibrium equals it, and its inflation
innovation is `−β_sσ_s dW¹ − β_iσ_i dW²` on every path. -/
theorem twoGauss_stochCTEq2 (hr : 0 < r) (hκ : 0 < κ) (hσ : 0 < σ) :
    StochCTEq2 twoGauss bmPath₁ bmPath₂ twoBMF r σ κ ρ σi σs
        (x2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs) (pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs)
        (v2Proc bmPath₁ bmPath₂ r σ κ ρ σs) ∧
      (∀ x' infl' v' : ℝ → (ℕ → ℝ) × (ℕ → ℝ) → ℝ,
        StochCTEq2 twoGauss bmPath₁ bmPath₂ twoBMF r σ κ ρ σi σs x' infl' v' → ∀ t, 0 ≤ t →
          x' t =ᵐ[twoGauss] x2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs t ∧
          infl' t =ᵐ[twoGauss] pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs t ∧
          v' t =ᵐ[twoGauss] v2Proc bmPath₁ bmPath₂ r σ κ ρ σs t) ∧
      ∀ ω t T, pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs T ω
        - pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs t ω
        - (∫ u in t..T, (ρ * pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs u ω
          - κ * x2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs u ω))
        = -(betaS r σ κ ρ * σs) * incr bmPath₁ t T ω - betaI * σi * incr bmPath₂ t T ω := by
  have hB₁ := isBrownianReal_bmPath₁.toIsPreBrownianReal
  have hB₂ := isBrownianReal_bmPath₂.toIsPreBrownianReal
  have h := twoBMFiltration_bmPath_isTwoBM
  have c₁ : ∀ ω, Continuous fun t => bmPath₁ t ω := fun ω => continuous_bmPath ω.1
  have c₂ : ∀ ω, Continuous fun t => bmPath₂ t ω := fun ω => continuous_bmPath ω.2
  have z₁ : ∀ ω, bmPath₁ 0 ω = 0 := fun ω => bmPath_zero ω.1
  have z₂ : ∀ ω, bmPath₂ 0 ω = 0 := fun ω => bmPath_zero ω.2
  exact ⟨stochCTEq2_exists hB₁ hB₂ measurable_bmPath₁ measurable_bmPath₂ h c₁ c₂ z₁ z₂ hr hκ hσ,
    fun _ _ _ E t ht => stochCTEq2_unique hB₁ hB₂ measurable_bmPath₁ measurable_bmPath₂ h c₁ c₂
      z₁ z₂ hr hκ hσ E ht,
    fun ω t T => inflation_innovation_5_111 hr.ne' hκ hσ c₁ c₂ t T ω⟩

end Cochrane.StickyPriceFiscal.TidyR9TwoShockEq
