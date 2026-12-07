/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import StickyPriceFiscal.TidyR9TwoShockInnovation
import StickyPriceFiscal.TidyR8StochCTRules

/-!
# Long-term debt, policy rules and coordination with two independent shocks

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 5, §§5.7.3–5.7.5,
pp. 169–179, (5.105)–(5.114).

`TidyR8StochCTRules` treats §§5.7.3–5.7.5 with one Brownian motion. Here the book's two
structural shocks are separate: the surplus shock `dε_s = σ_s dW¹` drives the surplus
disturbance (5.113) and the monetary shock `dε_i = σ_i dW²` drives the policy rate (5.107),
(5.112), with `W¹`, `W²` independent and one common filtration `𝓕`
(`TidyR10TwoBMExist.TwoBMFiltration`). Every process is solved path by path, one Wiener integral
per driver.

## Main results

* **(5.113)** `us_incr` (on every path `du_s = −η_s u_s dt + σ_s dW¹`), `us_ito`
  (`u_{s,T} = ∫_0^T σ_s e^{−η_s(T−u)} dW¹_u` a.s.).
* **(5.107), (5.112), (5.105) under the joint information**: `rate_ito_two`,
  `bond_valuation_two` (`q_t = −E_t∫_t^∞ e^{−(r+ω)(τ−t)}i_τ dτ` with `E_t` conditioning on BOTH
  shocks) and `bond_unique_two` (uniqueness among regular processes adapted to the joint
  filtration).
* **Brackets with two shocks**, `brackets_two`: `[q, W¹] = 0`, `[q, W²] = δ t`,
  `[q, u_s] = 0`, `[i, u_s] = 0` and `[u_s, W¹] = σ_s t` (`dW¹dW² = 0`): the monetary block does
  not covary with the fiscal disturbance.
* **The elimination (p. 172) and (5.111) for `π` itself**: `indistinguishable_of_ae_eq`
  (continuous processes equal a.s. at every date have a.s. equal paths) and **`elim_stoch_two`**:
  under the hypotheses of `TidyR8StochCTRules.elim_stoch`, if the target `π*` has innovation
  `−β_sσ_s dW¹ − β_iσ_i dW²`, then `v = v*`, `π = π*` and, on almost every path,
  `dπ − (drift)dt = −β_s dε_s − β_i dε_i`; **`betas_identified_after_elim`**: that pair of
  loadings is unique.
* **Fiscal policy chooses unexpected inflation — two numbers (p. 177)**, **`fiscal_two_levers`**:
  given the rate, two solutions of the `E_t` IS curve and of the Phillips curve with innovation
  `−β_sσ_s dW¹ − β_iσ_i dW²` (same `π₀`) coincide if their pairs `(β_s, β_i)` coincide, and
  conversely solutions that coincide have the same pair; `one_motion_one_lever` (with one motion
  the pairs `(β_s, β_i)` and `(β_s + σ_i, β_i − σ_s)` give the same Phillips curve: only one
  lever).
* Non-vacuity on `twoGauss`: `twoGauss_us_bond`, `twoGauss_brackets`,
  `twoGauss_two_levers_hypotheses`, `twoGauss_elim`.
-/

namespace Cochrane.StickyPriceFiscal.TidyR9TwoShockRules

open Real MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.StickyPriceFiscal.TidyR7StieltjesSums Cochrane.StickyPriceFiscal.TidyR7BrownianTools
open Cochrane.StickyPriceFiscal.TidyR7BrownianQV Cochrane.StickyPriceFiscal.TidyR7ItoIntegral
open Cochrane.StickyPriceFiscal.TidyR7BrownianExist
open Cochrane.StickyPriceFiscal.TidyR7StochCTPath Cochrane.StickyPriceFiscal.TidyR7StochCTBrownian
open Cochrane.StickyPriceFiscal.TidyR7StochCTUnique Cochrane.StickyPriceFiscal.TidyR8StochKernel
open Cochrane.StickyPriceFiscal.TidyR8StochCTRules Cochrane.StickyPriceFiscal.TidyR10TwoBMExist
open Cochrane.StickyPriceFiscal.TidyR9TwoShockEq Cochrane.StickyPriceFiscal.TidyR9TwoShockInnovation
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-! ### The surplus disturbance (5.113) on the surplus motion -/

/-- Cochrane (2023), (5.113), p. 170: the surplus disturbance `u_s = σ_sY^{η_s}` driven by the
surplus motion `W¹` (`dε_s = σ_s dW¹`). -/
noncomputable def usProc (σs ηs : ℝ) (W₁ : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  uiPath σs ηs (fun u => bmReal W₁ u ω) t

/-- **Cochrane (2023), (5.113), p. 170, on every path**: over every `[a, b]`,
`u_{s,b} − u_{s,a} = −η_s∫_a^b u_s + σ_s(W¹_b − W¹_a)`. -/
theorem us_incr (hcont₁ : ∀ ω, Continuous fun t => W₁ t ω) (σs ηs a b : ℝ) (ω : Ω) :
    usProc σs ηs W₁ b ω - usProc σs ηs W₁ a ω
      = -ηs * (∫ u in a..b, usProc σs ηs W₁ u ω) + σs * incr W₁ a b ω := by
  have hI := ouNoise_incr ηs (continuous_bmReal (hcont₁ ω)) a b
  simp only [usProc, uiPath, incr]
  rw [intervalIntegral.integral_const_mul]
  linear_combination σs * hI

/-- **Cochrane (2023), (5.113), p. 170: the surplus disturbance is a Wiener integral on the
surplus motion.** For `T ≥ 0`, a.s. `u_{s,T} = ∫_0^T σ_s e^{−η_s(T−u)} dW¹_u`, the integral for
the common filtration `𝓕`. -/
theorem us_ito (hB₁ : IsPreBrownianReal W₁ P) (hW₁ : ∀ t, Measurable (W₁ t))
    (h : TwoBMFiltration P W₁ W₂ 𝓕) (hcont₁ : ∀ ω, Continuous fun t => W₁ t ω)
    (hW0₁ : ∀ ω, W₁ 0 ω = 0) (σs ηs : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    usProc σs ηs W₁ T =ᵐ[P] itoInt P 𝓕 W₁ (fun u _ => σs * exp (-(ηs * (T - u)))) 0 T := by
  have e : usProc σs ηs W₁ T = kerProc W₁ 0 σs ηs T := by
    funext ω
    simp [usProc, uiPath, kerProc]
  have e2 : (fun u (_ : Ω) => σs * exp (-(ηs * (T - u)))) = fun u _ => kerFn 0 σs ηs (T - u) := by
    funext u _
    simp [kerFn]
  rw [e, e2]
  exact kerProc_ae_eq_itoInt hB₁ hW₁ h.bm1 hcont₁ hW0₁ 0 σs ηs hT

/-! ### The rate and the bond price on the monetary motion, joint information -/

/-- **Cochrane (2023), (5.107), (5.112), p. 169, with the monetary shock on `W²`**: for
`ζ ≠ η`, `T ≥ 0`, a.s. `i_T = ∫_0^T σ_iR_i(T − u) dW²_u`, the Itô integral for the common
filtration of both shocks. -/
theorem rate_ito_two (hB₂ : IsPreBrownianReal W₂ P) (hW₂ : ∀ t, Measurable (W₂ t))
    (h : TwoBMFiltration P W₁ W₂ 𝓕) (hcont₂ : ∀ ω, Continuous fun t => W₂ t ω)
    (hW0₂ : ∀ ω, W₂ 0 ω = 0) {σi θ ζ η : ℝ} (hζη : ζ - η ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    rateProc σi θ ζ η W₂ T =ᵐ[P] itoInt P 𝓕 W₂ (fun u _ => σi * rateIRF θ ζ η (T - u)) 0 T :=
  rate_ito hB₂ hW₂ h.bm2 hcont₂ hW0₂ hζη hT

/-- **Cochrane (2023), (5.105), p. 169, with two shocks: the bond price is the expected
discounted rate path given the information on BOTH shocks.** For `R = r + ω > 0`, `η, ζ ≥ 0`,
`t ≥ 0`, with the rate on the monetary motion `W²`, `−E_t∫_t^T e^{−R(τ−t)}i_τ dτ → q_t` in `L¹`,
`E_t` conditioning on the common filtration `𝓕`. -/
theorem bond_valuation_two (hB₂ : IsPreBrownianReal W₂ P) (hW₂ : ∀ t, Measurable (W₂ t))
    (h : TwoBMFiltration P W₁ W₂ 𝓕) (hcont₂ : ∀ ω, Continuous fun t => W₂ t ω)
    (hW0₂ : ∀ ω, W₂ 0 ω = 0) {R c₁ η c₂ ζ : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hζ : 0 ≤ ζ) {t : ℝ}
    (ht : 0 ≤ t) :
    Tendsto (fun T => ∫ ω, |-P[fun ω => ∫ τ in t..T, exp (-(R * (τ - t)))
      * rate2Proc c₁ η c₂ ζ W₂ τ ω | 𝓕 t] ω - bondProc R c₁ η c₂ ζ W₂ t ω| ∂P) atTop (𝓝 0) :=
  bond_valuation_L1 hB₂ hW₂ h.bm2 hcont₂ hW0₂ hR hη hζ ht

/-- **Cochrane (2023), (5.105), p. 169, with two shocks: uniqueness of the bond price among
processes adapted to the information on both shocks.** For `R > 0`, `η, ζ ≥ 0`, every regular
process `q'` adapted to the common filtration `𝓕` with
`E_t[q'_T − q'_t] = E_t∫_t^T(Rq' + i)` equals `q` a.s. at every date `t ≥ 0`: the extra fiscal
information cannot support another bond price. -/
theorem bond_unique_two (hB₂ : IsPreBrownianReal W₂ P) (hW₂ : ∀ t, Measurable (W₂ t))
    (h : TwoBMFiltration P W₁ W₂ 𝓕) (hcont₂ : ∀ ω, Continuous fun t => W₂ t ω)
    (hW0₂ : ∀ ω, W₂ 0 ω = 0) {R c₁ η c₂ ζ : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    {q' : ℝ → Ω → ℝ} (hq' : RegProc P q') (ha : ∀ t, 0 ≤ t → AEStronglyMeasurable[𝓕 t] (q' t) P)
    (heq : ∀ t T, 0 ≤ t → t ≤ T → P[fun ω => q' T ω - q' t ω | 𝓕 t]
      =ᵐ[P] P[fun ω => ∫ u in t..T, (R * q' u ω + rate2Proc c₁ η c₂ ζ W₂ u ω) | 𝓕 t])
    {t : ℝ} (ht : 0 ≤ t) : q' t =ᵐ[P] bondProc R c₁ η c₂ ζ W₂ t :=
  bond_unique hB₂ hW₂ h.bm2 hcont₂ hW0₂ hR hη hζ hq' ha heq ht

/-! ### Brackets with two shocks -/

/-- **Cochrane (2023), (5.105), (5.107), (5.113), (5.114), pp. 169–170, with independent shocks:
brackets.** For `R + η ≠ 0`, `R + ζ ≠ 0`, `0 ≤ s < t`, a.s. along the dyadic partitions of
`[s, t]`: `Σ ΔqΔW¹ → 0`, `Σ ΔqΔW² → δ(t − s)`, `Σ Δq Δu_s → 0`, `Σ Δi Δu_s → 0` and
`Σ Δu_s ΔW¹ → σ_s(t − s)`, with `q` the bond price and `i` the two-mode rate on `W²`, `u_s` the
surplus disturbance on `W¹`, and `δ` the bond loading (5.114). -/
theorem brackets_two (hB₁ : IsPreBrownianReal W₁ P) (hB₂ : IsPreBrownianReal W₂ P)
    (hW₁ : ∀ t, Measurable (W₁ t)) (hW₂ : ∀ t, Measurable (W₂ t))
    (h : TwoBMFiltration P W₁ W₂ 𝓕) (hcont₁ : ∀ ω, Continuous fun t => W₁ t ω)
    (hcont₂ : ∀ ω, Continuous fun t => W₂ t ω) {R c₁ η c₂ ζ σs ηs : ℝ} (h1 : R + η ≠ 0)
    (h2 : R + ζ ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∀ᵐ ω ∂P,
      Tendsto (fun k => crossSum (dyadic hst k) (fun u => bondProc R c₁ η c₂ ζ W₂ u ω)
        (fun u => bmReal W₁ u ω)) atTop (𝓝 0) ∧
      Tendsto (fun k => crossSum (dyadic hst k) (fun u => bondProc R c₁ η c₂ ζ W₂ u ω)
        (fun u => bmReal W₂ u ω)) atTop (𝓝 (bondLoading R c₁ η c₂ ζ * (t - s))) ∧
      Tendsto (fun k => crossSum (dyadic hst k) (fun u => bondProc R c₁ η c₂ ζ W₂ u ω)
        (fun u => usProc σs ηs W₁ u ω)) atTop (𝓝 0) ∧
      Tendsto (fun k => crossSum (dyadic hst k) (fun u => rate2Proc c₁ η c₂ ζ W₂ u ω)
        (fun u => usProc σs ηs W₁ u ω)) atTop (𝓝 0) ∧
      Tendsto (fun k => crossSum (dyadic hst k) (fun u => usProc σs ηs W₁ u ω)
        (fun u => bmReal W₁ u ω)) atTop (𝓝 (σs * (t - s))) := by
  set δ := bondLoading R c₁ η c₂ ζ
  -- the `C¹` parts
  set Fq : Ω → ℝ → ℝ := fun ω u => bondProc R c₁ η c₂ ζ W₂ u ω - δ * bmReal W₂ u ω
  set Fq' : Ω → ℝ → ℝ := fun ω u => R * bondProc R c₁ η c₂ ζ W₂ u ω + rate2Proc c₁ η c₂ ζ W₂ u ω
  have hFq : ∀ ω x, HasDerivAt (Fq ω) (Fq' ω x) x := fun ω x =>
    bond_sub_hasDerivAt h1 h2 (continuous_bmReal (hcont₂ ω)) x
  have hFq' : ∀ ω, Continuous (Fq' ω) := fun ω => by
    have hw := continuous_bmReal (hcont₂ ω)
    have := continuous_ouNoise η hw
    have := continuous_ouNoise ζ hw
    simp only [Fq', bondProc, rate2Proc, bondPath, rate2Path]
    fun_prop
  set Fu : Ω → ℝ → ℝ := fun ω u => -σs * (bmReal W₁ u ω - ouNoise ηs (fun v => bmReal W₁ v ω) u)
  set Fu' : Ω → ℝ → ℝ := fun ω u => -σs * (ηs * ouNoise ηs (fun v => bmReal W₁ v ω) u)
  have hFu : ∀ ω x, HasDerivAt (Fu ω) (Fu' ω x) x := fun ω x =>
    (hasDerivAt_sub_ouNoise ηs (continuous_bmReal (hcont₁ ω)) x).const_mul (-σs)
  have hFu' : ∀ ω, Continuous (Fu' ω) := fun ω =>
    ((continuous_ouNoise ηs (continuous_bmReal (hcont₁ ω))).const_mul _).const_mul _
  set Fi : Ω → ℝ → ℝ := fun ω u => -c₁ * (bmReal W₂ u ω - ouNoise η (fun v => bmReal W₂ v ω) u)
    + -c₂ * (bmReal W₂ u ω - ouNoise ζ (fun v => bmReal W₂ v ω) u)
  set Fi' : Ω → ℝ → ℝ := fun ω u => -c₁ * (η * ouNoise η (fun v => bmReal W₂ v ω) u)
    + -c₂ * (ζ * ouNoise ζ (fun v => bmReal W₂ v ω) u)
  have hFi : ∀ ω x, HasDerivAt (Fi ω) (Fi' ω x) x := fun ω x =>
    HasDerivAt.add ((hasDerivAt_sub_ouNoise η (continuous_bmReal (hcont₂ ω)) x).const_mul (-c₁))
      ((hasDerivAt_sub_ouNoise ζ (continuous_bmReal (hcont₂ ω)) x).const_mul (-c₂))
  have hFi' : ∀ ω, Continuous (Fi' ω) := fun ω =>
    (((continuous_ouNoise η (continuous_bmReal (hcont₂ ω))).const_mul _).const_mul _).add
      (((continuous_ouNoise ζ (continuous_bmReal (hcont₂ ω))).const_mul _).const_mul _)
  have hz : ∀ ω x, HasDerivAt ((fun (_ : Ω) (_ : ℝ) => (0 : ℝ)) ω)
      ((fun (_ : Ω) (_ : ℝ) => (0 : ℝ)) ω x) x := fun _ _ => hasDerivAt_const _ _
  have hz' : ∀ ω, Continuous ((fun (_ : Ω) (_ : ℝ) => (0 : ℝ)) ω) := fun _ => continuous_const
  have k1 := tendsto_crossSum_two hB₁ hB₂ hW₁ hW₂ h hcont₁ hcont₂ hs hst 0 δ 1 0 hFq hFq' hz hz'
  have k2 := tendsto_crossSum_two hB₁ hB₂ hW₁ hW₂ h hcont₁ hcont₂ hs hst 0 δ 0 1 hFq hFq' hz hz'
  have k3 := tendsto_crossSum_two hB₁ hB₂ hW₁ hW₂ h hcont₁ hcont₂ hs hst 0 δ σs 0 hFq hFq' hFu
    hFu'
  have k4 := tendsto_crossSum_two hB₁ hB₂ hW₁ hW₂ h hcont₁ hcont₂ hs hst 0 (c₁ + c₂) σs 0 hFi
    hFi' hFu hFu'
  have k5 := tendsto_crossSum_two hB₁ hB₂ hW₁ hW₂ h hcont₁ hcont₂ hs hst σs 0 1 0 hFu hFu' hz hz'
  filter_upwards [k1, k2, k3, k4, k5] with ω l1 l2 l3 l4 l5
  have eq : (fun u => bondProc R c₁ η c₂ ζ W₂ u ω)
      = fun u => 0 * bmReal W₁ u ω + δ * bmReal W₂ u ω + Fq ω u := funext fun u => by
    simp only [Fq]
    ring
  have ei : (fun u => rate2Proc c₁ η c₂ ζ W₂ u ω)
      = fun u => 0 * bmReal W₁ u ω + (c₁ + c₂) * bmReal W₂ u ω + Fi ω u := funext fun u => by
    simp only [Fi, rate2Proc, rate2Path]
    ring
  have eu : (fun u => usProc σs ηs W₁ u ω)
      = fun u => σs * bmReal W₁ u ω + 0 * bmReal W₂ u ω + Fu ω u := funext fun u => by
    simp only [Fu, usProc, uiPath]
    ring
  have ew1 : (fun u => bmReal W₁ u ω) = fun u => 1 * bmReal W₁ u ω + 0 * bmReal W₂ u ω
      + (fun (_ : Ω) (_ : ℝ) => (0 : ℝ)) ω u := funext fun u => by ring
  have ew2 : (fun u => bmReal W₂ u ω) = fun u => 0 * bmReal W₁ u ω + 1 * bmReal W₂ u ω
      + (fun (_ : Ω) (_ : ℝ) => (0 : ℝ)) ω u := funext fun u => by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eq, ew1]
    convert l1 using 2
    ring
  · rw [eq, ew2]
    convert l2 using 2
    ring
  · rw [eq, eu]
    convert l3 using 2
    ring
  · rw [ei, eu]
    convert l4 using 2
    ring
  · rw [eu, ew1]
    convert l5 using 2
    ring

/-! ### The elimination and (5.111) for inflation itself -/

/-- Cochrane (2023), p. 172 (from "`v = v*`, `π = π*` at every date" to equal paths): if `X`, `Y`
have continuous paths and `X_t = Y_t` a.s. for every `t ≥ 0`, then a.s. `X_t = Y_t` for all
`t ≥ 0` simultaneously (through the countable dense set of rational dates). -/
theorem indistinguishable_of_ae_eq {X Y : ℝ → Ω → ℝ} (hX : ∀ ω, Continuous fun t => X t ω)
    (hY : ∀ ω, Continuous fun t => Y t ω) (h : ∀ t, 0 ≤ t → X t =ᵐ[P] Y t) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → X t ω = Y t ω := by
  have hq : ∀ᵐ ω ∂P, ∀ q : ℚ, X (max (q : ℝ) 0) ω = Y (max (q : ℝ) 0) ω :=
    ae_all_iff.2 fun q => h _ (le_max_right _ _)
  filter_upwards [hq] with ω hω t ht
  have hc : (fun u => X (max u 0) ω) = fun u => Y (max u 0) ω :=
    Continuous.ext_on Rat.denseRange_cast
      ((hX ω).comp (continuous_id.max continuous_const))
      ((hY ω).comp (continuous_id.max continuous_const)) (by
        rintro _ ⟨q, rfl⟩
        exact hω q)
  have := congrFun hc t
  simp only [max_eq_left ht] at this
  exact this

/-- **Cochrane (2023), (5.106), (5.109)–(5.111), p. 172, with the book's two shocks: the
elimination of the starred variables and the two-dimensional inflation innovation.** Under the
hypotheses of `TidyR8StochCTRules.elim_stoch` (regular processes, `π, π*, v, v*` adapted to the
common filtration, shared bond-price innovation, (5.110), `v*₀ = v₀`, `r > 0`), if the target
moves on every path as `dπ* = D dt − β_sσ_s dW¹ − β_iσ_i dW²` (5.111), then
* `v* = v` and `π* = π` a.s. at every date `t ≥ 0`, and
* on almost every path, for all `0 ≤ t, T`,
  `π_T − π_t = ∫_t^T D − β_sσ_s(W¹_T − W¹_t) − β_iσ_i(W²_T − W²_t)`: the inflation innovation is
  `dδ_π = −β_s dε_s − β_i dε_i`, two-dimensional. -/
theorem elim_stoch_two [IsProbabilityMeasure P] {r : ℝ} (hr : 0 < r)
    {v vs infl infls D : ℝ → Ω → ℝ}
    (hv : RegProc P v) (hvs : RegProc P vs) (hπ : RegProc P infl) (hπs : RegProc P infls)
    (hvm : ∀ t, 0 ≤ t → AEStronglyMeasurable[𝓕 t] (v t) P)
    (hvsm : ∀ t, 0 ≤ t → AEStronglyMeasurable[𝓕 t] (vs t) P)
    (hπm : ∀ t, 0 ≤ t → AEStronglyMeasurable[𝓕 t] (infl t) P)
    (hπsm : ∀ t, 0 ≤ t → AEStronglyMeasurable[𝓕 t] (infls t) P)
    (hdebt : ∀ ω t T, (vs T ω - v T ω) - (vs t ω - v t ω)
      = ∫ u in t..T, (r * (vs u ω - v u ω) - (infls u ω - infl u ω)))
    (htarget : ∀ t T, 0 ≤ t → t ≤ T →
      P[fun ω => (infls T ω - infl T ω) - (infls t ω - infl t ω) | 𝓕 t] =ᵐ[P] 0)
    (h0 : ∀ ω, vs 0 ω = v 0 ω) {βs βi σs σi : ℝ}
    (hinn : ∀ ω t T, infls T ω - infls t ω = (∫ u in t..T, D u ω)
      + (-(βs * σs) * incr W₁ t T ω - βi * σi * incr W₂ t T ω)) :
    (∀ t, 0 ≤ t → vs t =ᵐ[P] v t ∧ infls t =ᵐ[P] infl t) ∧
      ∀ᵐ ω ∂P, ∀ t T, 0 ≤ t → 0 ≤ T → infl T ω - infl t ω = (∫ u in t..T, D u ω)
        + (-(βs * σs) * incr W₁ t T ω - βi * σi * incr W₂ t T ω) := by
  have hel : ∀ t, 0 ≤ t → vs t =ᵐ[P] v t ∧ infls t =ᵐ[P] infl t := fun t ht =>
    elim_stoch hr hv hvs hπ hπs hvm hvsm hπm hπsm hdebt htarget h0 ht
  refine ⟨hel, ?_⟩
  filter_upwards [indistinguishable_of_ae_eq hπs.1 hπ.1 fun t ht => (hel t ht).2] with ω hω t T
    ht hT
  rw [← hω t ht, ← hω T hT]
  exact hinn ω t T

/-- **Cochrane (2023), (5.111), p. 172: the pair `(β_s, β_i)` in `dδ_π = −β_s dε_s − β_i dε_i`
is unique.** If on almost every path inflation satisfies, for all `0 ≤ t, T`, the two forms
`π_T − π_t = ∫_t^T D − β_sσ_sΔW¹ − β_iσ_iΔW²` and
`π_T − π_t = ∫_t^T D' − β'_sσ_sΔW¹ − β'_iσ_iΔW²` with continuous drifts `D`, `D'`, and
`σ_s, σ_i ≠ 0`, then `β_s = β'_s` and `β_i = β'_i` (the bracket of `π` with each shock,
`TidyR9TwoShockInnovation.loadings_unique_of_paths`). -/
theorem betas_identified_after_elim (hB₁ : IsPreBrownianReal W₁ P)
    (hB₂ : IsPreBrownianReal W₂ P) (hW₁ : ∀ t, Measurable (W₁ t)) (hW₂ : ∀ t, Measurable (W₂ t))
    (h : TwoBMFiltration P W₁ W₂ 𝓕) (hcont₁ : ∀ ω, Continuous fun t => W₁ t ω)
    (hcont₂ : ∀ ω, Continuous fun t => W₂ t ω) (hW0₁ : ∀ ω, W₁ 0 ω = 0)
    (hW0₂ : ∀ ω, W₂ 0 ω = 0) {infl D D' : ℝ → Ω → ℝ} (hD : ∀ ω, Continuous fun u => D u ω)
    (hD' : ∀ ω, Continuous fun u => D' u ω) {σs σi βs βi βs' βi' : ℝ} (hσs : σs ≠ 0)
    (hσi : σi ≠ 0)
    (h1 : ∀ᵐ ω ∂P, ∀ t T, 0 ≤ t → 0 ≤ T → infl T ω - infl t ω = (∫ u in t..T, D u ω)
      + (-(βs * σs) * incr W₁ t T ω - βi * σi * incr W₂ t T ω))
    (h2 : ∀ᵐ ω ∂P, ∀ t T, 0 ≤ t → 0 ≤ T → infl T ω - infl t ω = (∫ u in t..T, D' u ω)
      + (-(βs' * σs) * incr W₁ t T ω - βi' * σi * incr W₂ t T ω)) :
    βs = βs' ∧ βi = βi' := by
  have hF : ∀ ω x, HasDerivAt (fun u => ∫ v in (0 : ℝ)..u, D v ω) (D x ω) x := fun ω x =>
    ((hD ω).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hF' : ∀ ω x, HasDerivAt (fun u => ∫ v in (0 : ℝ)..u, D' v ω) (D' x ω) x := fun ω x =>
    ((hD' ω).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hb0 : ∀ ω, bmReal W₁ 0 ω = 0 ∧ bmReal W₂ 0 ω = 0 := fun ω => by
    simp [bmReal, hW0₁ ω, hW0₂ ω]
  have key := loadings_unique_of_paths hB₁ hB₂ hW₁ hW₂ h hcont₁ hcont₂
    (a₁ := -(βs * σs)) (a₂ := -(βi * σi)) (a₁' := -(βs' * σs)) (a₂' := -(βi' * σi))
    (F := fun ω u => ∫ v in (0 : ℝ)..u, D v ω) (F' := fun ω u => ∫ v in (0 : ℝ)..u, D' v ω)
    (D := fun ω x => D x ω) (D' := fun ω x => D' x ω) hF (fun ω => hD ω) hF' (fun ω => hD' ω)
    (by
      filter_upwards [h1, h2] with ω e1 e2 u hu
      have a := e1 0 u le_rfl hu.1
      have b := e2 0 u le_rfl hu.1
      simp only [incr, (hb0 ω).1, (hb0 ω).2, sub_zero] at a b
      linarith)
  exact ⟨mul_right_cancel₀ hσs (by linarith [key.1]), mul_right_cancel₀ hσi (by linarith [key.2])⟩

/-! ### Fiscal policy chooses unexpected inflation: two numbers -/

/-- **Cochrane (2023), §5.7.5, p. 177 ("fiscal policy chooses only unexpected inflation"), with
the book's two shocks: two levers.** Let `I` be a regular rate process, `κ, σ > 0`,
`σ_s, σ_i ≠ 0`, and `(x, π)`, `(x', π')` regular processes adapted to the common filtration
satisfying the `E_t` IS curve `E_t[x_T − x_t] = E_t∫_t^T σ(I − π)` and the Phillips curve on every
path with the innovations `−β_sσ_sdW¹ − β_iσ_idW²` and `−β'_sσ_sdW¹ − β'_iσ_idW²`, with the same
`π₀`. Then
* if `(β_s, β_i) = (β'_s, β'_i)`, `π_t = π'_t` and `x_t = x'_t` a.s. at every date
  (`TidyR8StochCTRules.pinned_by_innovation`), and
* if `π_t = π'_t` and `x_t = x'_t` a.s. at every date, then `(β_s, β_i) = (β'_s, β'_i)`: fiscal
  policy sets the two loadings separately, and each pair gives a different equilibrium. -/
theorem fiscal_two_levers (hB₁ : IsPreBrownianReal W₁ P) (hB₂ : IsPreBrownianReal W₂ P)
    (hW₁ : ∀ t, Measurable (W₁ t)) (hW₂ : ∀ t, Measurable (W₂ t))
    (h : TwoBMFiltration P W₁ W₂ 𝓕) {σ κ ρ σs σi βs βi βs' βi' : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
    (hσs : σs ≠ 0) (hσi : σi ≠ 0) {I x infl x' infl' : ℝ → Ω → ℝ} (hI : RegProc P I)
    (hx : RegProc P x) (hπ : RegProc P infl) (hx' : RegProc P x') (hπ' : RegProc P infl')
    (hxm : ∀ t, 0 ≤ t → AEStronglyMeasurable[𝓕 t] (x t) P)
    (hπm : ∀ t, 0 ≤ t → AEStronglyMeasurable[𝓕 t] (infl t) P)
    (hxm' : ∀ t, 0 ≤ t → AEStronglyMeasurable[𝓕 t] (x' t) P)
    (hπm' : ∀ t, 0 ≤ t → AEStronglyMeasurable[𝓕 t] (infl' t) P)
    (hIS : ∀ t T, 0 ≤ t → t ≤ T → P[fun ω => x T ω - x t ω | 𝓕 t]
      =ᵐ[P] P[fun ω => ∫ u in t..T, σ * (I u ω - infl u ω) | 𝓕 t])
    (hIS' : ∀ t T, 0 ≤ t → t ≤ T → P[fun ω => x' T ω - x' t ω | 𝓕 t]
      =ᵐ[P] P[fun ω => ∫ u in t..T, σ * (I u ω - infl' u ω) | 𝓕 t])
    (hPC : ∀ ω t T, infl T ω - infl t ω = (∫ u in t..T, (ρ * infl u ω - κ * x u ω))
      + (-(βs * σs) * incr W₁ t T ω - βi * σi * incr W₂ t T ω))
    (hPC' : ∀ ω t T, infl' T ω - infl' t ω = (∫ u in t..T, (ρ * infl' u ω - κ * x' u ω))
      + (-(βs' * σs) * incr W₁ t T ω - βi' * σi * incr W₂ t T ω))
    (h0 : ∀ ω, infl 0 ω = infl' 0 ω) :
    ((βs, βi) = (βs', βi') → ∀ t, 0 ≤ t → infl t =ᵐ[P] infl' t ∧ x t =ᵐ[P] x' t) ∧
      ((∀ t, 0 ≤ t → infl t =ᵐ[P] infl' t ∧ x t =ᵐ[P] x' t) → (βs, βi) = (βs', βi')) := by
  have : IsProbabilityMeasure P := hB₁.isGaussianProcess.isProbabilityMeasure
  refine ⟨fun hβ t ht => ?_, fun hsame => ?_⟩
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hβ
    simp only at e1 e2
    subst e1 e2
    refine pinned_by_innovation (𝓕 := 𝓕) (ρ := ρ) hκ hσ hI hx hπ hx' hπ' hxm hπm hxm' hπm' hIS hIS'
      (δ := fun u ω => -(βs * σs) * bmReal W₁ u ω - βi * σi * bmReal W₂ u ω)
      (fun ω t T => ?_) (fun ω t T => ?_) h0 ht
    · rw [hPC ω t T]
      simp only [incr]
      ring
    · rw [hPC' ω t T]
      simp only [incr]
      ring
  · have iπ := indistinguishable_of_ae_eq hπ.1 hπ'.1 fun t ht => (hsame t ht).1
    have ix := indistinguishable_of_ae_eq hx.1 hx'.1 fun t ht => (hsame t ht).2
    have heq : (fun ω => -(βs * σs) * incr W₁ 0 1 ω - βi * σi * incr W₂ 0 1 ω)
        =ᵐ[P] fun ω => -(βs' * σs) * incr W₁ 0 1 ω - βi' * σi * incr W₂ 0 1 ω := by
      filter_upwards [iπ, ix] with ω e1 e2
      have a := hPC ω 0 1
      have b := hPC' ω 0 1
      have hint : (∫ u in (0 : ℝ)..1, (ρ * infl u ω - κ * x u ω))
          = ∫ u in (0 : ℝ)..1, (ρ * infl' u ω - κ * x' u ω) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le zero_le_one] at hu
        rw [e1 u hu.1, e2 u hu.1]
      rw [e1 1 zero_le_one, e1 0 le_rfl] at a
      linarith
    obtain ⟨b1, b2⟩ := betas_identified hB₁ hB₂ hW₁ hW₂ h hσs hσi le_rfl one_pos heq
    rw [b1, b2]

/-- **Cochrane (2023), §5.7.5, p. 177, and (5.111) with ONE motion (`W¹ = W² = W`): only one
lever.** For `σ_s ≠ 0`, any `(x, π)` whose Phillips curve has the innovation
`−β_sσ_s dW − β_iσ_i dW` has, on every path, exactly the same Phillips curve with the DIFFERENT
pair `(β_s + σ_i, β_i − σ_s)`: with one motion fiscal policy chooses only the combination
`β_sσ_s + β_iσ_i`, so the converse half of `fiscal_two_levers` fails. -/
theorem one_motion_one_lever {W : ℝ≥0 → Ω → ℝ} {κ ρ σs σi βs βi : ℝ} (hσs : σs ≠ 0)
    {x infl : ℝ → Ω → ℝ}
    (hPC : ∀ ω t T, infl T ω - infl t ω = (∫ u in t..T, (ρ * infl u ω - κ * x u ω))
      + (-(βs * σs) * incr W t T ω - βi * σi * incr W t T ω)) :
    (βs + σi, βi - σs) ≠ (βs, βi) ∧ ∀ ω t T, infl T ω - infl t ω
      = (∫ u in t..T, (ρ * infl u ω - κ * x u ω))
        + (-((βs + σi) * σs) * incr W t T ω - (βi - σs) * σi * incr W t T ω) := by
  obtain ⟨hne, hall⟩ := one_motion_not_identified (Ω := Ω) (σi := σi) hσs βs βi
  exact ⟨hne, fun ω t T => by rw [hPC ω t T, hall W t T ω]⟩

/-! ### Non-vacuity -/

/-- **Cochrane (2023), (5.105), (5.113), pp. 169–170 (non-vacuity on `twoGauss`)**: on the
constructed pair `bmPath₁`, `bmPath₂` with the joint natural filtration `twoBMF`, the surplus
disturbance is its Wiener integral on `W¹` at `T = 1`, and the bond price driven by the rate of
Figs. 5.11–5.13 on `W²` (`r + ω > 0`) is the expected discounted rate path given both shocks. -/
theorem twoGauss_us_bond {σs ηs R σi : ℝ} (hR : 0 < R) {t : ℝ} (ht : 0 ≤ t) :
    usProc σs ηs bmPath₁ 1 =ᵐ[twoGauss]
      itoInt twoGauss twoBMF bmPath₁ (fun u _ => σs * exp (-(ηs * (1 - u)))) 0 1 ∧
    Tendsto (fun T => ∫ ω, |-twoGauss[fun ω => ∫ τ in t..T, exp (-(R * (τ - t)))
      * rate2Proc (σi * (1 / (1 - 3 / 10))) (3 / 10) (σi * (1 / 4 - 1 / (1 - 3 / 10))) 1
        bmPath₂ τ ω | twoBMF t] ω
      - bondProc R (σi * (1 / (1 - 3 / 10))) (3 / 10) (σi * (1 / 4 - 1 / (1 - 3 / 10))) 1
        bmPath₂ t ω| ∂twoGauss) atTop (𝓝 0) :=
  ⟨us_ito isBrownianReal_bmPath₁.toIsPreBrownianReal measurable_bmPath₁
    twoBMFiltration_bmPath_isTwoBM (fun ω => continuous_bmPath ω.1) (fun ω => bmPath_zero ω.1)
    σs ηs zero_le_one,
    bond_valuation_two isBrownianReal_bmPath₂.toIsPreBrownianReal measurable_bmPath₂
      twoBMFiltration_bmPath_isTwoBM (fun ω => continuous_bmPath ω.2) (fun ω => bmPath_zero ω.2)
      hR (by norm_num) zero_le_one ht⟩

/-- **Cochrane (2023), (5.105)–(5.114), pp. 169–170 (non-vacuity of `brackets_two` on
`twoGauss`)**: for `R + η ≠ 0`, `R + ζ ≠ 0`, the five brackets over `[0, 1]` hold a.s. on the
constructed pair. -/
theorem twoGauss_brackets {R c₁ η c₂ ζ σs ηs : ℝ} (h1 : R + η ≠ 0) (h2 : R + ζ ≠ 0) :
    ∀ᵐ ω ∂twoGauss,
      Tendsto (fun k => crossSum (dyadic one_pos k) (fun u => bondProc R c₁ η c₂ ζ bmPath₂ u ω)
        (fun u => bmReal bmPath₁ u ω)) atTop (𝓝 0) ∧
      Tendsto (fun k => crossSum (dyadic one_pos k) (fun u => bondProc R c₁ η c₂ ζ bmPath₂ u ω)
        (fun u => bmReal bmPath₂ u ω)) atTop (𝓝 (bondLoading R c₁ η c₂ ζ * (1 - 0))) ∧
      Tendsto (fun k => crossSum (dyadic one_pos k) (fun u => bondProc R c₁ η c₂ ζ bmPath₂ u ω)
        (fun u => usProc σs ηs bmPath₁ u ω)) atTop (𝓝 0) ∧
      Tendsto (fun k => crossSum (dyadic one_pos k) (fun u => rate2Proc c₁ η c₂ ζ bmPath₂ u ω)
        (fun u => usProc σs ηs bmPath₁ u ω)) atTop (𝓝 0) ∧
      Tendsto (fun k => crossSum (dyadic one_pos k) (fun u => usProc σs ηs bmPath₁ u ω)
        (fun u => bmReal bmPath₁ u ω)) atTop (𝓝 (σs * (1 - 0))) :=
  brackets_two isBrownianReal_bmPath₁.toIsPreBrownianReal
    isBrownianReal_bmPath₂.toIsPreBrownianReal measurable_bmPath₁ measurable_bmPath₂
    twoBMFiltration_bmPath_isTwoBM (fun ω => continuous_bmPath ω.1)
    (fun ω => continuous_bmPath ω.2) h1 h2 le_rfl one_pos

/-- **Cochrane (2023), §5.7.5, p. 177 (non-vacuity of `fiscal_two_levers` on `twoGauss`)**: for
`r, κ, σ > 0`, the two-shock equilibrium of `TidyR9TwoShockEq` satisfies its hypotheses with
`(β_s, β_i) = (betaS, betaI)`: the rate `σ_i W²`, output and inflation are regular, `x`, `π` are
adapted, the `E_t` IS curve holds and the Phillips curve holds on every path with innovation
`−β_sσ_s dW¹ − β_iσ_i dW²`. -/
theorem twoGauss_two_levers_hypotheses {r σ κ ρ σi σs : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hσ : 0 < σ) :
    RegProc twoGauss (iProc σi bmPath₂) ∧
      RegProc twoGauss (x2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs) ∧
      RegProc twoGauss (pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs) ∧
      (∀ t, 0 ≤ t → AEStronglyMeasurable[twoBMF t] (x2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs t)
        twoGauss) ∧
      (∀ t, 0 ≤ t → AEStronglyMeasurable[twoBMF t] (pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs t)
        twoGauss) ∧
      (∀ t T, 0 ≤ t → t ≤ T → twoGauss[fun ω => x2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs T ω
          - x2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs t ω | twoBMF t]
        =ᵐ[twoGauss] twoGauss[fun ω => ∫ u in t..T, σ * (iProc σi bmPath₂ u ω
          - pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs u ω) | twoBMF t]) ∧
      ∀ ω t T, pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs T ω
          - pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs t ω
        = (∫ u in t..T, (ρ * pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs u ω
          - κ * x2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs u ω))
          + (-(betaS r σ κ ρ * σs) * incr bmPath₁ t T ω - betaI * σi * incr bmPath₂ t T ω) := by
  obtain ⟨E, -, hinn⟩ := twoGauss_stochCTEq2 (ρ := ρ) (σi := σi) (σs := σs) hr hκ hσ
  refine ⟨regProc_iProc isBrownianReal_bmPath₂.toIsPreBrownianReal measurable_bmPath₂
    twoBMFiltration_bmPath_isTwoBM.bm2 (fun ω => continuous_bmPath ω.2)
    (fun ω => bmPath_zero ω.2) σi, E.regX, E.regPi, E.adaptX, E.adaptPi, E.isCurve,
    fun ω t T => ?_⟩
  have := hinn ω t T
  linarith

/-- **Cochrane (2023), p. 172 (non-vacuity of `elim_stoch_two` on `twoGauss`)**: for
`r, κ, σ > 0`, the two-shock equilibrium with the target equal to it (`v* = v`, `π* = π`,
drift `D = ρπ − κx`) satisfies every hypothesis of `elim_stoch_two` with
`(β_s, β_i) = (betaS, betaI)`; its conclusion is then the two-dimensional (5.111) for `π`. -/
theorem twoGauss_elim {r σ κ ρ σi σs : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hσ : 0 < σ) :
    (∀ t, 0 ≤ t → v2Proc bmPath₁ bmPath₂ r σ κ ρ σs t =ᵐ[twoGauss]
        v2Proc bmPath₁ bmPath₂ r σ κ ρ σs t ∧
      pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs t =ᵐ[twoGauss]
        pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs t) ∧
    ∀ᵐ ω ∂twoGauss, ∀ t T, 0 ≤ t → 0 ≤ T → pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs T ω
        - pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs t ω
      = (∫ u in t..T, (ρ * pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs u ω
          - κ * x2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs u ω))
        + (-(betaS r σ κ ρ * σs) * incr bmPath₁ t T ω - betaI * σi * incr bmPath₂ t T ω) := by
  have := isProbabilityMeasure_twoGauss
  obtain ⟨E, -, hinn⟩ := twoGauss_stochCTEq2 (ρ := ρ) (σi := σi) (σs := σs) hr hκ hσ
  refine elim_stoch_two (𝓕 := twoBMF) hr E.regV E.regV E.regPi E.regPi E.adaptV E.adaptV
    E.adaptPi E.adaptPi (fun ω t T => by simp) (fun t T _ _ => ?_) (fun _ => rfl)
    (fun ω t T => ?_)
  · have e : (fun ω => (pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs T ω
        - pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs T ω)
        - (pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs t ω
          - pi2Proc bmPath₁ bmPath₂ r σ κ ρ σi σs t ω)) = 0 := by
      funext ω
      simp
    rw [e, condExp_zero]
  · have := hinn ω t T
    linarith

end Cochrane.StickyPriceFiscal.TidyR9TwoShockRules
