/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Generality.TidyR11JumpDiffStep
import Generality.TidyR7ItoDiscountFactor

/-!
# A1.5 with jumps and diffusion together: `E_t[d(ΛV)]` and the valuation it gives

Cochrane (2023), *The Fiscal Theory of the Price Level*, Online Appendix A1.5, "Continuous time
with long-term debt", pp. 565–566 (the basic pricing relation `E_t[d(Λ_tW_t)] = 0`, its expanded
form `E_t[dΛ/Λ + dW/W + dΛdW/(ΛW)] = 0`, `E_t[d(Λ_tV_t)] = −Λ_ts_t dt` and
`V_tΛ_t = ∫_t^∞ Λ_τs_τ dτ`), and Chapter 3, §3.6.3, eqs. (3.44)–(3.45), pp. 76–77 (`dz_t` "can be
a compensated jump or a diffusion").

The one-Brownian-motion version is `TidyR7ItoDiscountFactor` (Itô processes, no jumps); the
pure-jump version is `TidyR7JumpDiscountFactor` (bounded-variation return, `Λ = A + M`). Here both
are present at once, using the jump-diffusion product step of
`TidyR11JumpDiffStep.JumpDiffData` (copied from the Monetarism project). The Brownian motion is
`Z` (the book's `dz`).

## Setting

On `[s, t]`, `0 ≤ s < t`: the discount factor `Λ = A + M_d + M_c` (`A` adapted càdlàg of bounded
variation, `M_d` a càdlàg martingale of bounded variation, `M_c = ∫K dZ` a driftless Itô process
with every path continuous) and the value of debt (or, with no surplus, the cumulative return
`W`) `V = V_bv + V_c` (`V_bv` adapted càdlàg of bounded variation, `V_c = ∫σ_V dZ` driftless Itô,
every path continuous), with the integrability hypotheses of `TidyR11JumpDiffStep.JumpDiffData`.
The full covariation over `(s, t]` is
`[Λ, V]_t − [Λ, V]_s = ∫_s^t σ_VK du + Σ_{s<u≤t} ΔΛ_uΔV_u` (`TidyR11JumpDiffStep.fullCov`).

## Main results

* `a15_step` (**`E_t[d(ΛV)]` with jumps and diffusion**): a.s.
  `E_s[Λ_tV_t − Λ_sV_s] = E_s∫_{(s,t]} Λ_− dV_bv + E_s∫_{(s,t]} V_− dA + E_s([Λ, V]_t − [Λ, V]_s)`:
  the drift terms plus the FULL covariation, diffusive bracket plus jump covariation.
* `a15_pricing_iff`: `E_s[Λ_tW_t − Λ_sW_s] = 0` iff the three terms sum to zero in conditional
  mean: the book's `dΛ dW` is the full covariation `σ_Λσ_W dt + ΔΛΔW`.
* `a15_bookForm_iff`: the bracket-free step (dropping `dΛ dW`) holds iff `E_s` of the full
  covariation vanishes; `a15_pricing_bookForm_iff`: when `ΛW` is priced, the bracket-free pricing
  equation holds iff `E_s` of the full covariation vanishes.
* `JumpDiffValuation` (**a jump-diffusion model of A1.5 on `[s, t]`**): `Λ` and `V` as above and
  the pricing condition in the book's expanded form `E_t[dΛ/Λ + dV/V + dΛdV/(ΛV)] = −(s/V)dt`,
  multiplied by `ΛV` and integrated: the drift terms plus the full covariation have conditional
  mean `−E_s∫_s^t Λ_us_u du`. `JumpDiffValuation.step`: `E_s[Λ_tV_t − Λ_sV_s] = −E_s∫_s^tΛs`;
  `JumpDiffValuation.iff_step`: the expanded-form condition is equivalent to that step;
  `JumpDiffValuation.valuation` (**the (1.28)-type identity on `[s, t]`**):
  `Λ_sV_s = E_s[Λ_tV_t] + E_s∫_s^t Λ_us_u du` a.s.; `JumpDiffValuation.valuation_return`
  (no surplus): `Λ_sW_s = E_s[Λ_tW_t]`; `JumpDiffValuation.bookForm_iff`: the bracket-free
  version of the pricing condition holds iff `E_s` of the full covariation vanishes.

Non-vacuity: `TidyR11A15JumpPriced` (a positive pure-jump `Λ` and `W` with `ΛW` priced at every
date and a jump covariation `≥ 1/8` on every path) and `TidyR11A15JumpDiffCoinBM` (a Brownian
motion with an independent coin: `JumpDiffValuation` holds iff `2cd + e² = 0`, so the diffusive
and jump covariations cancel, with the jump covariation `1` on every path).
-/

namespace Cochrane.Generality.TidyR11A15JumpDiff

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.Generality.TidyR7StieltjesIntegral Cochrane.Generality.TidyR7StieltjesSums
  Cochrane.Generality.TidyR7ProductStep Cochrane.Generality.TidyR7ProductStepJump
  Cochrane.Generality.TidyR7BrownianTools Cochrane.Generality.TidyR7BrownianQV
  Cochrane.Generality.TidyR7ItoProcess Cochrane.Generality.TidyR11JumpDiffStep
  Cochrane.Generality.TidyR7ItoDiscountFactor
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ mΩ}
  {Z : ℝ≥0 → Ω → ℝ} {s t : ℝ} {Vbv Vc A Md Mc σV K : ℝ → Ω → ℝ} {Cσ CK : ℝ}

/-! ## The A1.5 product step with jumps and diffusion -/

/-- Cochrane (2023), A1.5, p. 566: `Λ_tV_t − Λ_sV_s = V_tΛ_t − V_sΛ_s` (the order of the factors
in the product step of `TidyR11JumpDiffStep.JumpDiffData`). -/
theorem lamV_comm (Λ V : ℝ → Ω → ℝ) :
    (fun ω => Λ t ω * V t ω - Λ s ω * V s ω) = fun ω => V t ω * Λ t ω - V s ω * Λ s ω :=
  funext fun ω => by ring

/-- **Cochrane (2023), A1.5, p. 566, with jumps and diffusion: `E_t[d(ΛV)]` is the drift terms
plus the full covariation.** For `Λ = A + M_d + M_c` and `V = V_bv + V_c` as in
`TidyR11JumpDiffStep.JumpDiffData` (Brownian motion `Z`, `0 ≤ s < t`), a.s.
`E_s[Λ_tV_t − Λ_sV_s] = E_s∫_{(s,t]} Λ_− dV_bv + E_s∫_{(s,t]} V_− dA`
`+ E_s[∫_s^t σ_VK du + Σ_{s<u≤t} ΔΛ_uΔV_u]`.
The A1.5 reading of `TidyR11JumpDiffStep.JumpDiffData.jump_diff_step_fullCov`. -/
theorem a15_step (hd : JumpDiffData μ 𝓕 Z s t Vbv Vc A Md Mc σV K Cσ CK)
    (hZ : IsPreBrownianReal Z μ) (hZm : ∀ t, Measurable (Z t)) (h𝓕 : BMFiltration μ Z 𝓕)
    (hs : 0 ≤ s) (hst : s < t) :
    μ[fun ω => addProc A (addProc Md Mc) t ω * addProc Vbv Vc t ω -
        addProc A (addProc Md Mc) s ω * addProc Vbv Vc s ω | 𝓕 s] =ᵐ[μ]
      μ[intLeft s t (addProc A (addProc Md Mc)) Vbv | 𝓕 s]
        + μ[intLeft s t (addProc Vbv Vc) A | 𝓕 s]
        + μ[fullCov s t σV K (addProc A (addProc Md Mc)) (addProc Vbv Vc) | 𝓕 s] := by
  have : IsProbabilityMeasure μ := hZ.isGaussianProcess.isProbabilityMeasure
  rw [lamV_comm]
  exact hd.jump_diff_step_fullCov hZ hZm h𝓕 hs hst

/-- **Cochrane (2023), A1.5, p. 566, with jumps and diffusion: `E_t[d(Λ_tW_t)] = 0` iff the drift
terms and the full covariation sum to zero.** a.s. `E_s[Λ_tW_t − Λ_sW_s] = 0` iff
`E_s∫Λ_− dW_bv + E_s∫W_− dA + E_s[∫σ_WK du + ΣΔΛΔW] = 0` a.s.: the book's expanded form
`E_t[dΛ/Λ + dW/W + dΛdW/(ΛW)] = 0` with `dΛ dW` read as `σ_Λσ_W dt + ΔΛΔW`. -/
theorem a15_pricing_iff (hd : JumpDiffData μ 𝓕 Z s t Vbv Vc A Md Mc σV K Cσ CK)
    (hZ : IsPreBrownianReal Z μ) (hZm : ∀ t, Measurable (Z t)) (h𝓕 : BMFiltration μ Z 𝓕)
    (hs : 0 ≤ s) (hst : s < t) :
    μ[fun ω => addProc A (addProc Md Mc) t ω * addProc Vbv Vc t ω -
        addProc A (addProc Md Mc) s ω * addProc Vbv Vc s ω | 𝓕 s] =ᵐ[μ] 0 ↔
      μ[intLeft s t (addProc A (addProc Md Mc)) Vbv | 𝓕 s]
        + μ[intLeft s t (addProc Vbv Vc) A | 𝓕 s]
        + μ[fullCov s t σV K (addProc A (addProc Md Mc)) (addProc Vbv Vc) | 𝓕 s] =ᵐ[μ] 0 :=
  ⟨fun h => (a15_step hd hZ hZm h𝓕 hs hst).symm.trans h,
    fun h => (a15_step hd hZ hZm h𝓕 hs hst).trans h⟩

/-- **Cochrane (2023), A1.5, p. 566, with jumps and diffusion: dropping `dΛ dV` is right iff the
full covariation has conditional mean zero.** The bracket-free step
`E_s[Λ_tV_t − Λ_sV_s] = E_s∫Λ_− dV_bv + E_s∫V_− dA` holds a.s. iff
`E_s[∫_s^t σ_VK du + Σ_{s<u≤t} ΔΛ_uΔV_u] = 0` a.s.: neither part need vanish on its own.
The A1.5 reading of `TidyR11JumpDiffStep.JumpDiffData.jd_book_iff`. -/
theorem a15_bookForm_iff (hd : JumpDiffData μ 𝓕 Z s t Vbv Vc A Md Mc σV K Cσ CK)
    (hZ : IsPreBrownianReal Z μ) (hZm : ∀ t, Measurable (Z t)) (h𝓕 : BMFiltration μ Z 𝓕)
    (hs : 0 ≤ s) (hst : s < t) :
    (μ[fun ω => addProc A (addProc Md Mc) t ω * addProc Vbv Vc t ω -
        addProc A (addProc Md Mc) s ω * addProc Vbv Vc s ω | 𝓕 s] =ᵐ[μ]
      μ[intLeft s t (addProc A (addProc Md Mc)) Vbv | 𝓕 s]
        + μ[intLeft s t (addProc Vbv Vc) A | 𝓕 s]) ↔
      μ[fullCov s t σV K (addProc A (addProc Md Mc)) (addProc Vbv Vc) | 𝓕 s] =ᵐ[μ] 0 := by
  have : IsProbabilityMeasure μ := hZ.isGaussianProcess.isProbabilityMeasure
  rw [lamV_comm]
  exact hd.jd_book_iff hZ hZm h𝓕 hs hst

/-- **Cochrane (2023), A1.5, p. 566, with jumps and diffusion: when `ΛW` is priced, the
bracket-free pricing equation holds iff the full covariation has conditional mean zero.** If
`E_s[Λ_tW_t − Λ_sW_s] = 0` a.s., then `E_s∫Λ_− dW_bv + E_s∫W_− dA = 0` a.s. (the book's
`E_t[dΛ/Λ + dW/W] = 0`, dropping `dΛdW/(ΛW)`) iff `E_s[∫σ_WK du + ΣΔΛΔW] = 0` a.s. -/
theorem a15_pricing_bookForm_iff (hd : JumpDiffData μ 𝓕 Z s t Vbv Vc A Md Mc σV K Cσ CK)
    (hZ : IsPreBrownianReal Z μ) (hZm : ∀ t, Measurable (Z t)) (h𝓕 : BMFiltration μ Z 𝓕)
    (hs : 0 ≤ s) (hst : s < t)
    (hp : μ[fun ω => addProc A (addProc Md Mc) t ω * addProc Vbv Vc t ω -
        addProc A (addProc Md Mc) s ω * addProc Vbv Vc s ω | 𝓕 s] =ᵐ[μ] 0) :
    (μ[intLeft s t (addProc A (addProc Md Mc)) Vbv | 𝓕 s]
        + μ[intLeft s t (addProc Vbv Vc) A | 𝓕 s] =ᵐ[μ] 0) ↔
      μ[fullCov s t σV K (addProc A (addProc Md Mc)) (addProc Vbv Vc) | 𝓕 s] =ᵐ[μ] 0 := by
  have h := a15_step hd hZ hZm h𝓕 hs hst
  constructor
  · intro h0
    filter_upwards [h, hp, h0] with ω h1 h2 h3
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3 ⊢
    linarith
  · intro h0
    filter_upwards [h, hp, h0] with ω h1 h2 h3
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3 ⊢
    linarith

/-! ## A jump-diffusion model of A1.5 on `[s, t]` -/

variable (μ 𝓕 Z s t Vbv Vc A Md Mc σV K Cσ CK) (sp : ℝ → Ω → ℝ)

/-- **Cochrane (2023), A1.5, pp. 565–566, and §3.6.3, (3.44), pp. 76–77: a jump-diffusion model
of the discount factor and the value of debt on `[s, t]`.** The discount factor
`Λ = A + M_d + M_c` and the value of debt `V = V_bv + V_c` are jump-diffusions in the sense of
`TidyR11JumpDiffStep.JumpDiffData` (both may jump, both may diffuse), `s` is the surplus, and the
pricing condition is the book's expanded form `E_t[dΛ/Λ + dV/V + dΛdV/(ΛV)] = −(s/V) dt`
multiplied by `ΛV` and integrated over `[s, t]`, with `dΛ dV` the full covariation:
`E_s∫Λ_− dV_bv + E_s∫V_− dA + E_s[∫σ_VK du + ΣΔΛΔV] = −E_s∫_s^t Λ_us_u du` a.s. Also `Λ_sV_s`
and `Λ_tV_t` are integrable. With `s = 0`, `V` is the cumulative return `W` and the condition is
`E_t[d(ΛW)] = 0`. -/
structure JumpDiffValuation where
  data : JumpDiffData μ 𝓕 Z s t Vbv Vc A Md Mc σV K Cσ CK
  pricing : μ[intLeft s t (addProc A (addProc Md Mc)) Vbv | 𝓕 s]
      + μ[intLeft s t (addProc Vbv Vc) A | 𝓕 s]
      + μ[fullCov s t σV K (addProc A (addProc Md Mc)) (addProc Vbv Vc) | 𝓕 s] =ᵐ[μ]
    μ[fun ω => -∫ u in s..t, addProc A (addProc Md Mc) u ω * sp u ω | 𝓕 s]
  int_s : Integrable (fun ω => addProc A (addProc Md Mc) s ω * addProc Vbv Vc s ω) μ
  int_t : Integrable (fun ω => addProc A (addProc Md Mc) t ω * addProc Vbv Vc t ω) μ

variable {μ 𝓕 Z s t Vbv Vc A Md Mc σV K Cσ CK sp}

namespace JumpDiffValuation

/-- **Cochrane (2023), A1.5, p. 566: `E_t[d(Λ_tV_t)] = −Λ_ts_t dt` with jumps and diffusion.**
In a `JumpDiffValuation`, a.s. `E_s[Λ_tV_t − Λ_sV_s] = −E_s∫_s^t Λ_us_u du`: the expanded
pricing condition and the product step `a15_step` give the book's line. -/
theorem step (hm : JumpDiffValuation μ 𝓕 Z s t Vbv Vc A Md Mc σV K Cσ CK sp)
    (hZ : IsPreBrownianReal Z μ) (hZm : ∀ t, Measurable (Z t)) (h𝓕 : BMFiltration μ Z 𝓕)
    (hs : 0 ≤ s) (hst : s < t) :
    μ[fun ω => addProc A (addProc Md Mc) t ω * addProc Vbv Vc t ω -
        addProc A (addProc Md Mc) s ω * addProc Vbv Vc s ω | 𝓕 s] =ᵐ[μ]
      μ[fun ω => -∫ u in s..t, addProc A (addProc Md Mc) u ω * sp u ω | 𝓕 s] :=
  (a15_step hm.data hZ hZm h𝓕 hs hst).trans hm.pricing

/-- **Cochrane (2023), A1.5, p. 566: the expanded pricing condition is equivalent to
`E_t[d(Λ_tV_t)] = −Λ_ts_t dt`.** Given the jump-diffusion data and the integrability of
`Λ_sV_s`, `Λ_tV_t`: `JumpDiffValuation` holds iff a.s.
`E_s[Λ_tV_t − Λ_sV_s] = −E_s∫_s^t Λ_us_u du` (the book's "hence" in both directions). -/
theorem iff_step (hd : JumpDiffData μ 𝓕 Z s t Vbv Vc A Md Mc σV K Cσ CK)
    (hZ : IsPreBrownianReal Z μ) (hZm : ∀ t, Measurable (Z t)) (h𝓕 : BMFiltration μ Z 𝓕)
    (hs : 0 ≤ s) (hst : s < t)
    (hi_s : Integrable (fun ω => addProc A (addProc Md Mc) s ω * addProc Vbv Vc s ω) μ)
    (hi_t : Integrable (fun ω => addProc A (addProc Md Mc) t ω * addProc Vbv Vc t ω) μ) :
    JumpDiffValuation μ 𝓕 Z s t Vbv Vc A Md Mc σV K Cσ CK sp ↔
      μ[fun ω => addProc A (addProc Md Mc) t ω * addProc Vbv Vc t ω -
          addProc A (addProc Md Mc) s ω * addProc Vbv Vc s ω | 𝓕 s] =ᵐ[μ]
        μ[fun ω => -∫ u in s..t, addProc A (addProc Md Mc) u ω * sp u ω | 𝓕 s] :=
  ⟨fun hm => hm.step hZ hZm h𝓕 hs hst, fun h =>
    { data := hd
      pricing := (a15_step hd hZ hZm h𝓕 hs hst).symm.trans h
      int_s := hi_s
      int_t := hi_t }⟩

/-- Cochrane (2023), A1.5, p. 566: in a `JumpDiffValuation`, `Λ_sV_s` is `𝓕_s`-measurable
(`A`, `M_d`, `V_bv` are adapted by the jump-step data, `M_c`, `V_c` by the Itô data). -/
theorem stronglyMeasurable_lamV_s (hm : JumpDiffValuation μ 𝓕 Z s t Vbv Vc A Md Mc σV K Cσ CK sp)
    (hst : s ≤ t) :
    StronglyMeasurable[𝓕 s]
      (fun ω => addProc A (addProc Md Mc) s ω * addProc Vbv Vc s ω) := by
  have hs : s ∈ Set.Icc s t := ⟨le_rfl, hst⟩
  have hA := hm.data.cA.B_adapted s hs
  have hMd := hm.data.cM.B_adapted s hs
  have hMc := hm.data.Mc_ito.adapted s hs
  have hVb := hm.data.bv.B_adapted s hs
  have hVc := hm.data.Bc_ito.adapted s hs
  exact (hA.add (hMd.add hMc)).mul (hVb.add hVc)

/-- **Cochrane (2023), A1.5, p. 566, (1.28)-type valuation on `[s, t]` with jumps and
diffusion.** In a `JumpDiffValuation`, a.s.
`Λ_sV_s = E_s[Λ_tV_t] + E_s∫_s^t Λ_us_u du`: the finite-horizon form of
`V_tΛ_t = ∫_t^∞ Λ_τs_τ dτ` (`TidyR7ItoDiscountFactor.rec_of_incr`). -/
theorem valuation (hm : JumpDiffValuation μ 𝓕 Z s t Vbv Vc A Md Mc σV K Cσ CK sp)
    (hZ : IsPreBrownianReal Z μ) (hZm : ∀ t, Measurable (Z t)) (h𝓕 : BMFiltration μ Z 𝓕)
    (hs : 0 ≤ s) (hst : s < t) :
    (fun ω => addProc A (addProc Md Mc) s ω * addProc Vbv Vc s ω) =ᵐ[μ]
      μ[fun ω => addProc A (addProc Md Mc) t ω * addProc Vbv Vc t ω | 𝓕 s]
        + μ[fun ω => ∫ u in s..t, addProc A (addProc Md Mc) u ω * sp u ω | 𝓕 s] := by
  have : IsProbabilityMeasure μ := hZ.isGaussianProcess.isProbabilityMeasure
  exact rec_of_incr (Y := fun u ω => addProc A (addProc Md Mc) u ω * addProc Vbv Vc u ω)
    (F := fun ω => ∫ u in s..t, addProc A (addProc Md Mc) u ω * sp u ω)
    (hm.step hZ hZm h𝓕 hs hst) (hm.stronglyMeasurable_lamV_s hst.le) hm.int_s hm.int_t

/-- **Cochrane (2023), A1.5, p. 566: with no surplus (`V = W`, the cumulative return), the
model prices `ΛW` over `[s, t]`.** In a `JumpDiffValuation` with `s = 0`, a.s.
`Λ_sW_s = E_s[Λ_tW_t]`. -/
theorem valuation_return
    (hm : JumpDiffValuation μ 𝓕 Z s t Vbv Vc A Md Mc σV K Cσ CK (fun _ _ => 0))
    (hZ : IsPreBrownianReal Z μ) (hZm : ∀ t, Measurable (Z t)) (h𝓕 : BMFiltration μ Z 𝓕)
    (hs : 0 ≤ s) (hst : s < t) :
    (fun ω => addProc A (addProc Md Mc) s ω * addProc Vbv Vc s ω) =ᵐ[μ]
      μ[fun ω => addProc A (addProc Md Mc) t ω * addProc Vbv Vc t ω | 𝓕 s] := by
  have h := hm.valuation hZ hZm h𝓕 hs hst
  have e : (fun ω => ∫ u in s..t, addProc A (addProc Md Mc) u ω * (fun _ _ => (0 : ℝ)) u ω) =
      (0 : Ω → ℝ) := funext fun ω => by simp
  rw [e, condExp_zero, add_zero] at h
  exact h

/-- **Cochrane (2023), A1.5, p. 566: in the model, the bracket-free pricing condition holds iff
the full covariation has conditional mean zero.** In a `JumpDiffValuation`,
`E_s∫Λ_− dV_bv + E_s∫V_− dA = −E_s∫_s^tΛs` a.s. (the book's
`E_t[dΛ/Λ + dV/V] = −(s/V)dt`, dropping `dΛdV/(ΛV)`) iff
`E_s[∫σ_VK du + ΣΔΛΔV] = 0` a.s. -/
theorem bookForm_iff (hm : JumpDiffValuation μ 𝓕 Z s t Vbv Vc A Md Mc σV K Cσ CK sp) :
    (μ[intLeft s t (addProc A (addProc Md Mc)) Vbv | 𝓕 s]
        + μ[intLeft s t (addProc Vbv Vc) A | 𝓕 s] =ᵐ[μ]
      μ[fun ω => -∫ u in s..t, addProc A (addProc Md Mc) u ω * sp u ω | 𝓕 s]) ↔
      μ[fullCov s t σV K (addProc A (addProc Md Mc)) (addProc Vbv Vc) | 𝓕 s] =ᵐ[μ] 0 := by
  constructor
  · intro h0
    filter_upwards [hm.pricing, h0] with ω h1 h2
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
    linarith
  · intro h0
    filter_upwards [hm.pricing, h0] with ω h1 h2
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
    linarith

end JumpDiffValuation

end Cochrane.Generality.TidyR11A15JumpDiff
