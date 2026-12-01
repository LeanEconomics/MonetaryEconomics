/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR11StochWerningLocalEqm
import ZeroBound.TidyR11StochWerningLocalHeavy

/-!
# The representation of an equilibrium that is not square integrable

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, pp. 474–476
("indexed by the free constant `C`", p. 475). Non-vacuity of
`TidyR11StochWerningLocalEqm.swleqm_rep_natural` beyond the square-integrable case: the
`L¹`-bounded equilibrium of TidyR11StochWerningLocalHeavy on bmPath, whose `π_1` is not in
`L²` (so `TidyR9StochWerningInnovations.swinnov_eqm_rep` does not apply), is
`wPi(0) + e^{−λ^b t}(c + ∫_0^t H dW)` with the localised integral and `∫_0^T H² < ∞` a.s.

## Main results

* **`bmPath_swleqm_heavy`**.
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningLocalHeavyRep

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR8StochWerningMartingale
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianExist
  Cochrane.ZeroBound.TidyR7BrownianSchauder Cochrane.ZeroBound.TidyR11StochWerningLocalRep
  Cochrane.ZeroBound.TidyR11StochWerningLocalEqm Cochrane.ZeroBound.TidyR11StochWerningLocalHeavy

/-- **Cochrane (2023), §20.2.2, pp. 474–476 (non-vacuity): a non-square-integrable equilibrium
and its innovations.** On bmPath at the book's calibration (`ρ = 0.05`, `σ = κ = 1`, `T = 5`,
`u_r = −2%`, `g = 0`), the `L¹`-bounded equilibrium `π = wPi(0) + e^{−λ^b t}swlhM` of
TidyR11StochWerningLocalHeavy has `π_1 ∉ L²`, and still there are a jointly measurable `H` and
localising times `σ` with `∫_0^T H² < ∞` a.s. and
`π_t = wPi(0)_t + e^{−λ^b t}(E[π_0] − wPi(0)_0 + ∫_0^t H dW)` a.s. for every `t ≥ 0`. -/
theorem bmPath_swleqm_heavy :
    ∃ (H : ℝ → (ℕ → ℝ) → ℝ) (σ : ℕ → (ℕ → ℝ) → ℝ),
      SwlLocalising gaussSeq (bmFiltrationReal bmPath measurable_bmPath) H σ ∧
      (∀ T', ∀ᵐ ω ∂gaussSeq, IntegrableOn (fun u => H u ω ^ 2) (Set.Ioc 0 T')) ∧
      (∀ t, 0 ≤ t → (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 fun t ω =>
          Real.exp (-(lamb (1 / 20) 1 1 * t)) * swlhM bmPath t ω) t =ᵐ[gaussSeq] fun ω =>
        wPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 t + Real.exp (-(lamb (1 / 20) 1 1 * t)) *
          ((∫ ω, (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 fun t ω =>
            Real.exp (-(lamb (1 / 20) 1 1 * t)) * swlhM bmPath t ω) 0 ω ∂gaussSeq)
            - wPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 0 +
            swlLocInt gaussSeq (bmFiltrationReal bmPath measurable_bmPath) bmPath H σ t ω)) ∧
      ¬ MemLp ((zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 fun t ω =>
          Real.exp (-(lamb (1 / 20) 1 1 * t)) * swlhM bmPath t ω) 1) 2 gaussSeq := by
  have := isProbabilityMeasure_gaussSeq
  obtain ⟨heq, hrx, hrπ, hbx, hbπ, hn⟩ := swlh_eqm_not_L2 isPreBrownianReal_bmPath
    measurable_bmPath continuous_bmPath one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0
  obtain ⟨H, -, hloc, -, hsq, hrep, -⟩ := swleqm_rep_natural isPreBrownianReal_bmPath
    measurable_bmPath continuous_bmPath one_pos one_pos hrx hbx hrπ hbπ heq
  exact ⟨H, _, hloc, hsq, hrep, hn⟩

end Cochrane.ZeroBound.TidyR11StochWerningLocalHeavyRep
