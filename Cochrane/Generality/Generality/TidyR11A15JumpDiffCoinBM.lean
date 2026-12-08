/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Generality.TidyR11A15JumpDiff
import Generality.TidyR11JumpDiffCoinBMStep

/-!
# A1.5 with jumps and diffusion: a coin × Brownian-motion economy

Cochrane (2023), *The Fiscal Theory of the Price Level*, Online Appendix A1.5, pp. 565–566
(`E_t[d(Λ_tW_t)] = 0`, its expanded form with `dΛdW/(ΛW)`, and `V_tΛ_t = ∫_t^∞ Λ_τs_τ dτ`), and
Chapter 3, §3.6.3, (3.44)–(3.45), pp. 76–77 (`dz` a compensated jump or a diffusion).

The space is that of `TidyR11JumpDiffCoinBM`: a Brownian motion `Z` (`cbW`) and an independent
fair coin `ξ = ±1` revealed at time `1`, filtration `cbF`. On `[0, 2]`, for parameters
`l v c d e : ℝ`:
* the discount factor `Λ_u = l + e·ξ·1{u ≥ 1} + d·Z_u` (`A = l`, `M_d = e·ξ·1{u ≥ 1}`,
  `M_c = d·Z`);
* the value of debt / cumulative return `V_u = v + e·ξ·1{u ≥ 1} + c·Z_u` (`V_bv = v + eξ1{u ≥ 1}`,
  `jdvVbv`, `V_c = c·Z`): it jumps with `Λ` at the news date and diffuses with it.

## Results

* `jdvData`: the hypotheses of `TidyR11JumpDiffStep.JumpDiffData` hold for all `l v c d e`.
* `jdv_jumpCov`, `jdv_fullCov`: the jump covariation is `e²` and the full covariation
  `2cd + e²`, path by path.
* `jdv_condExp_intLeft`: **`E_0∫Λ_− dV_bv = 0`** (the first term of the step, which the Monetarism
  project left unevaluated): `∫Λ_− dV_bv = (l + dZ_1)eξ` splits into a martingale increment and
  `∫ dZ d(eξ1{u≥1})`, both of conditional mean zero.
* `jdv_expIncr`: **`E_0[Λ_2V_2 − Λ_0V_0] = 2cd + e²`** a.s.
* `jdv_model_iff`: the economy is a `TidyR11A15JumpDiff.JumpDiffValuation` with no surplus (so
  `V = W`, a cumulative return priced by `Λ` over `[0, 2]`) **iff `2cd + e² = 0`**.
* `jdv_cancel` (**the instance asked for**, `c = −1/2`, `d = e = 1`): the model holds, so
  `E_0[Λ_2W_2 − Λ_0W_0] = 0` and `Λ_0W_0 = lv = E_0[Λ_2W_2]` (the valuation identity on
  `[0, 2]`), while the jump covariation `ΣΔΛΔW` is `1` on every path and the diffusive
  covariation `∫σ_Wσ_Λ du` is `−1`: the two cancel in the full covariation. `jdv_fails`
  (`c = d = e = 1`): the model fails.
* `jdv_not_local`, `jdv_cancel_not_local`: the cancellation is over `[0, 2]` only: for `0 < t < 1`,
  `E_0[Λ_tW_t − Λ_0W_0] = cdt`, which is `−t/2 ≠ 0` in the cancelling economy — so it prices `ΛW`
  over `[0, 2]` but does not satisfy `E_t[d(ΛW)] = 0` at every date (a priced instance at every
  date, pure jump and positive, is `TidyR11A15JumpPriced.pj_headline`).

`Λ` here is not positive (`Z` is unbounded): see the module `TidyR11A15JumpDiff` and the report
for what positivity would need.
-/

namespace Cochrane.Generality.TidyR11A15JumpDiffCoinBM

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.Generality.TidyR7StieltjesIntegral Cochrane.Generality.TidyR7StieltjesSums
  Cochrane.Generality.TidyR7CondDominated Cochrane.Generality.TidyR7ProductStep
  Cochrane.Generality.TidyR7JumpSums Cochrane.Generality.TidyR7ProductStepJump
  Cochrane.Generality.TidyR7BrownianTools Cochrane.Generality.TidyR7BrownianQV
  Cochrane.Generality.TidyR7BrownianExist Cochrane.Generality.TidyR7ItoProcess
  Cochrane.Generality.TidyR7ItoProducts Cochrane.Generality.TidyR7ItoProductRule
  Cochrane.Generality.TidyR7ProductStepCoin Cochrane.Generality.TidyR7ProductStepJumpCoin
  Cochrane.Generality.TidyR10DoobProductStep Cochrane.Generality.TidyR11JumpDiffStep
  Cochrane.Generality.TidyR11JumpDiffCoinBM Cochrane.Generality.TidyR11JumpDiffCoinBMStep
  Cochrane.Generality.TidyR11A15JumpDiff
open scoped NNReal

/-- Cochrane (2023), A1.5, p. 566: the bounded-variation part of the value of debt,
`V_bv = v + e·ξ·1{u ≥ 1}`. -/
noncomputable def jdvVbv (v e : ℝ) (u : ℝ) (ω : (ℕ → ℝ) × Bool) : ℝ := v + cbJ e u ω

/-- Cochrane (2023), A1.5, p. 566: a constant path has bounded variation. -/
theorem bv_const_path (l a b : ℝ) : BoundedVariationOn (fun _ : ℝ => l) (Set.Icc a b) := by
  rw [BoundedVariationOn, eVariationOn.constant_on
    (Set.subsingleton_of_forall_eq l fun _ ⟨_, _, hy⟩ => hy.symm)]
  exact ENNReal.zero_ne_top

/-- Cochrane (2023), A1.5, p. 566: a constant process has path variation `0`. -/
theorem pathVar_const (s t l : ℝ) (ω : (ℕ → ℝ) × Bool) :
    pathVar s t (fun _ _ => l) ω = 0 := by
  simp only [pathVar]
  rw [eVariationOn.constant_on (Set.subsingleton_of_forall_eq l fun _ ⟨_, _, hy⟩ => hy.symm)]
  rfl

/-- Cochrane (2023), A1.5, p. 566: the paths of `V_bv` are `v + (eξ)·1{u ≥ 1}`. -/
theorem jdvVbv_path (v e : ℝ) (ω : (ℕ → ℝ) × Bool) :
    (fun u => jdvVbv v e u ω) = fun u => v + e * coinXi ω.2 * stepAt 1 u :=
  funext fun u => by simp [jdvVbv, cbJ]

/-- Cochrane (2023), A1.5, p. 566: the variation of `v + e·ξ·1{u ≥ 1}` on `[0, 2]` as a
function of the coin. -/
noncomputable def varV (v e : ℝ) (b : Bool) : ℝ :=
  (eVariationOn (fun u => v + e * coinXi b * stepAt 1 u) (Set.Icc 0 2)).toReal

/-- Cochrane (2023), A1.5, p. 566: `Var_{[0,2]}(V_bv)` depends on the coin only. -/
theorem pathVar_jdvVbv (v e : ℝ) : pathVar 0 2 (jdvVbv v e) = fun ω => varV v e ω.2 := rfl

/-- Cochrane (2023), A1.5, p. 566: `|V_bv| ≤ |v| + |e|`. -/
theorem abs_jdvVbv_le (v e u : ℝ) (ω : (ℕ → ℝ) × Bool) : |jdvVbv v e u ω| ≤ |v| + |e| :=
  (abs_add_le _ _).trans (add_le_add le_rfl (abs_cbJ_le e u ω))

/-- Cochrane (2023), A1.5, p. 566: the values of `V_bv` are measurable. -/
theorem measurable_jdvVbv (v e u : ℝ) : Measurable (jdvVbv v e u) :=
  measurable_const.add (measurable_cbJ e u)

/-- **Cochrane (2023), A1.5, pp. 565–566: the coin × Brownian-motion economy satisfies the
hypotheses of the jump-diffusion step** (`TidyR11JumpDiffStep.JumpDiffData`) on `[0, 2]`, for all
`l v c d e`: `Λ = l + eξ1{u ≥ 1} + dZ`, `V = v + eξ1{u ≥ 1} + cZ`. -/
theorem jdvData (l v c d e : ℝ) :
    JumpDiffData cbMeasure cbF cbW 0 2 (jdvVbv v e) (jdBc c) (fun _ _ => l) (cbJ e) (jdMc d)
      (fun _ _ => c) (fun _ _ => d) |c| |d| := by
  have := isProbabilityMeasure_cbMeasure
  have hB := isPreBrownianReal_cbW
  have hW := measurable_cbW
  have h𝓕 := cbF_isBM
  have mBc := martingale_const_mul_bm hB hW h𝓕 c
  have mJ := martingale_cbJ e
  have h02 : (0 : ℝ) < 2 := by norm_num
  have hX : Martingale (addProc (cbJ e) (jdMc d)) cbF cbMeasure :=
    mJ.add (martingale_const_mul_bm hB hW h𝓕 d)
  have hVm : Measurable (pathVar 0 2 (jdvVbv v e)) := by
    rw [pathVar_jdvVbv]
    exact (measurable_of_finite (varV v e)).comp measurable_snd
  have hVle : ∀ ω, pathVar 0 2 (jdvVbv v e) ω ≤ varV v e true + varV v e false := by
    intro ω
    rw [pathVar_jdvVbv]
    have h1 : 0 ≤ varV v e true := ENNReal.toReal_nonneg
    have h2 : 0 ≤ varV v e false := ENNReal.toReal_nonneg
    obtain ⟨x, b⟩ := ω
    cases b
    · change varV v e false ≤ _
      linarith
    · change varV v e true ≤ _
      linarith
  have hconst : ∀ (Y : ℝ → (ℕ → ℝ) × Bool → ℝ),
      Integrable (fun ω => pathSup 0 2 Y ω * pathVar 0 2 (fun _ _ => l) ω) cbMeasure := by
    intro Y
    simp only [pathVar_const, mul_zero]
    exact integrable_zero _ _ _
  exact { jdcbData c d e with
    bv := {
      le := h02.le
      B_adapted := fun u _ => stronglyMeasurable_const.add (mJ.1 u)
      B_cadlag := fun ω => by rw [jdvVbv_path]; exact isCadlag_affine v _ 1
      B_bv := fun ω => by rw [jdvVbv_path]; exact bv_affine v _ 1 0 2
      A_meas := fun _ _ => measurable_const
      A_cadlag := fun _ => IsCadlag.const
      A_bv := fun _ => bv_const_path l 0 2
      M_mart := hX
      M_cadlag := fun ω => (cadlag_cbJ e ω).fun_add (continuous_jdBc d ω).isCadlag
      int_XB := cb_integrable_pathSup_mul_pathVar hB hW h𝓕 continuous_cbW h02
        (add_nonneg (abs_nonneg l) (abs_nonneg e)) (abs_nonneg d)
        (fun u _ => measurable_const.add ((measurable_cbJ e u).add (measurable_jdBc d u)))
        (fun u _ ω => by
          simp only [addProc]
          refine (abs_add_le _ _).trans ?_
          refine (add_le_add le_rfl (abs_add_le _ _)).trans ?_
          have h1 := abs_cbJ_le e u ω
          have h2 : |jdMc d u ω| = |d| * |bmReal cbW u ω| := abs_mul _ _
          linarith)
        hVm hVle
      int_BA := hconst _
      int_BM := integrable_mul_incr_of_bound (fun u _ ω => abs_jdvVbv_le v e u ω)
        (fun u _ => measurable_jdvVbv v e u) hX.integrable }
    cA := {
      le := h02.le
      B_adapted := fun _ _ => stronglyMeasurable_const
      B_cadlag := fun _ => IsCadlag.const
      B_bv := fun _ => bv_const_path l 0 2
      A_meas := fun _ _ => measurable_const
      A_cadlag := fun _ => IsCadlag.const
      A_bv := fun _ => jdcb_bv_const_path 0 2
      M_mart := mBc
      M_cadlag := fun ω => (continuous_jdBc c ω).isCadlag
      int_XB := hconst _
      int_BA := jdcb_integrable_pathSup_mul_zero _
      int_BM := fun u w _ _ _ => ((mBc.integrable w).sub (mBc.integrable u)).const_mul l } }

/-- Cochrane (2023), A1.5, p. 566: **the jump covariation** of the economy:
`Σ_{0<u≤2} ΔΛ_uΔV_u = (eξ)² = e²` path by path. -/
theorem jdv_jumpCov (l v c d e : ℝ) (ω : (ℕ → ℝ) × Bool) :
    jumpCov 0 2 (addProc (fun _ _ => l) (addProc (cbJ e) (jdMc d)))
      (addProc (jdvVbv v e) (jdBc c)) ω = e ^ 2 := by
  rw [(jdvData l v c d e).jumpCov_eq_bv ω]
  set m := e * coinXi ω.2 with hm
  have hf : (fun u => addProc (fun _ _ => l) (cbJ e) u ω) = fun u => l + m * stepAt 1 u :=
    funext fun u => by simp [addProc, cbJ, hm]
  have hg : (fun u => jdvVbv v e u ω) = fun u => v + m * stepAt 1 u := jdvVbv_path v e ω
  simp only [jumpCov]
  rw [hf, hg, jumpSum_eq (by norm_num) (isCadlag_affine l m 1) (bv_affine v m 1 0 2)
    (isCadlag_affine v m 1), rsInt_affine _ v m (by norm_num) (by norm_num),
    rsInt_affine _ v m (by norm_num) (by norm_num), leftLim_affine]
  have h2 : m * m = e ^ 2 := by
    rw [hm]
    have := coinXi_mul_self ω.2
    calc e * coinXi ω.2 * (e * coinXi ω.2) = e ^ 2 * (coinXi ω.2 * coinXi ω.2) := by ring
      _ = e ^ 2 := by rw [this, mul_one]
  simp only [stepAt, le_refl, ↓reduceIte, lt_irrefl, mul_one]
  linarith

/-- Cochrane (2023), A1.5, p. 566: **the full covariation** of the economy:
`[Λ, V]_2 − [Λ, V]_0 = ∫_0^2 cd du + e² = 2cd + e²` path by path. -/
theorem jdv_fullCov (l v c d e : ℝ) :
    fullCov 0 2 (fun _ _ => c) (fun _ _ => d)
      (addProc (fun _ _ => l) (addProc (cbJ e) (jdMc d))) (addProc (jdvVbv v e) (jdBc c)) =
      fun _ => 2 * (c * d) + e ^ 2 := by
  funext ω
  have h := congrFun (jdcb_contCov c d) ω
  simp only [fullCov] at h ⊢
  rw [h, jdv_jumpCov]

/-- Cochrane (2023), A1.5, p. 566: the left limit of a continuous path is its value. -/
theorem leftLim_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    Function.leftLim g x = g x :=
  leftLim_eq_of_tendsto ((hg.tendsto x).mono_left nhdsWithin_le_nhds)

/-- Cochrane (2023), A1.5, p. 566: path by path,
`∫_{(0,2]} Λ_− dV_bv = Λ(1−)·eξ = l·(eξ) + (dZ_1)(eξ)`, i.e.
`l·(M_d(2) − M_d(0)) + ∫_{(0,2]} (dZ)_− dM_d`. -/
theorem jdv_intLeft (l v d e : ℝ) (ω : (ℕ → ℝ) × Bool) :
    intLeft 0 2 (addProc (fun _ _ => l) (addProc (cbJ e) (jdMc d))) (jdvVbv v e) ω =
      l * cbJ e 2 ω + intLeft 0 2 (jdBc d) (cbJ e) ω := by
  simp only [intLeft]
  rw [jdvVbv_path, rsInt_affine _ v _ (by norm_num) (by norm_num), cbJ_path,
    rsInt_affine _ 0 _ (by norm_num) (by norm_num),
    leftLim_of_continuous (continuous_jdBc d ω)]
  have e1 : (fun u => addProc (fun _ _ => l) (addProc (cbJ e) (jdMc d)) u ω) =
      fun u => (l + e * coinXi ω.2 * stepAt 1 u) + jdMc d u ω :=
    funext fun u => by simp only [addProc, cbJ]; ring
  have hcad : IsCadlag fun u => l + e * coinXi ω.2 * stepAt 1 u := isCadlag_affine l _ 1
  rw [e1, jd_leftLim_add_continuous (g := fun u => jdMc d u ω) hcad (continuous_jdBc d ω),
    leftLim_affine]
  simp only [lt_irrefl, ↓reduceIte, cbJ, stepAt, one_le_two, jdMc, jdBc]
  ring

/-- **Cochrane (2023), A1.5, p. 566: the first term of the step has conditional mean zero**,
`E_0∫_{(0,2]} Λ_− dV_bv = 0` a.s.: `l·E_0[M_d(2)] = l·M_d(0) = 0` (`M_d` a martingale) and
`E_0∫(dZ)_− dM_d = 0` (`TidyR11JumpDiffStep.JumpDiffData.condExp_intLeft_Bc_Md_zero`). -/
theorem jdv_condExp_intLeft (l v d e : ℝ) :
    cbMeasure[intLeft 0 2 (addProc (fun _ _ => l) (addProc (cbJ e) (jdMc d))) (jdvVbv v e)
      | cbF 0] =ᵐ[cbMeasure] 0 := by
  have := isProbabilityMeasure_cbMeasure
  have hd := jdcbData d d e
  have h0 := hd.condExp_intLeft_Bc_Md_zero
  have iI : Integrable (intLeft 0 2 (jdBc d) (cbJ e)) cbMeasure := by
    have h := hd.cM.integrable_intLeftXB
    rwa [jd_addProc_zero_left] at h
  have iJ : Integrable (fun ω => l * cbJ e 2 ω) cbMeasure :=
    ((martingale_cbJ e).integrable 2).const_mul l
  have e1 : intLeft 0 2 (addProc (fun _ _ => l) (addProc (cbJ e) (jdMc d))) (jdvVbv v e) =
      (fun ω => l * cbJ e 2 ω) + intLeft 0 2 (jdBc d) (cbJ e) :=
    funext fun ω => jdv_intLeft l v d e ω
  have hm : cbMeasure[cbJ e 2 | cbF 0] =ᵐ[cbMeasure] cbJ e 0 :=
    (martingale_cbJ e).condExp_ae_eq (by norm_num)
  have hsm : cbMeasure[fun ω => l * cbJ e 2 ω | cbF 0] =ᵐ[cbMeasure]
      fun ω => l * cbMeasure[cbJ e 2 | cbF 0] ω := by
    have es : (fun ω => l * cbJ e 2 ω) = l • cbJ e 2 := rfl
    rw [es]
    filter_upwards [condExp_smul (μ := cbMeasure) (m := cbF 0) l (cbJ e 2)] with ω hω
    rw [hω]
    rfl
  rw [e1]
  filter_upwards [condExp_add iJ iI (cbF 0), hsm, hm, h0] with ω h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, h4, cbJ_lt e (by norm_num : (0 : ℝ) < 1)]
  simp

/-- **Cochrane (2023), A1.5, p. 566: `E_0[Λ_2V_2 − Λ_0V_0] = 2cd + e²`** a.s. on the economy:
the drift terms have conditional mean zero (`jdv_condExp_intLeft`; `A = l` is constant), so the
whole expected increment is the full covariation (`jdv_fullCov`). -/
theorem jdv_expIncr (l v c d e : ℝ) :
    cbMeasure[fun ω => addProc (fun _ _ => l) (addProc (cbJ e) (jdMc d)) 2 ω *
        addProc (jdvVbv v e) (jdBc c) 2 ω -
        addProc (fun _ _ => l) (addProc (cbJ e) (jdMc d)) 0 ω *
          addProc (jdvVbv v e) (jdBc c) 0 ω | cbF 0] =ᵐ[cbMeasure]
      fun _ => 2 * (c * d) + e ^ 2 := by
  have := isProbabilityMeasure_cbMeasure
  have h := a15_step (jdvData l v c d e) isPreBrownianReal_cbW measurable_cbW cbF_isBM le_rfl
    (by norm_num)
  have e0 : intLeft 0 2 (addProc (jdvVbv v e) (jdBc c)) (fun _ _ => l) = 0 :=
    funext fun ω => rsInt_const_right (by norm_num) _ l
  rw [jdv_fullCov, e0, condExp_zero, condExp_const (cbF.le 0), add_zero] at h
  filter_upwards [h, jdv_condExp_intLeft l v d e] with ω h1 h2
  rw [h1, Pi.add_apply, h2]
  simp

/-- Cochrane (2023), A1.5, p. 566: at time `0`, `Λ_0V_0 = lv` (`Z_0 = 0`, no jump yet). -/
theorem jdv_lamV_zero (l v c d e : ℝ) (ω : (ℕ → ℝ) × Bool) :
    addProc (fun _ _ => l) (addProc (cbJ e) (jdMc d)) 0 ω * addProc (jdvVbv v e) (jdBc c) 0 ω =
      l * v := by
  have hz : bmReal cbW 0 ω = 0 := by simp [bmReal, cbW, bmPath_zero]
  simp [addProc, jdvVbv, jdMc, jdBc, hz, cbJ_lt e (by norm_num : (0 : ℝ) < 1)]

/-- Cochrane (2023), A1.5, p. 566: `Λ_uV_u` is integrable (both factors are in `L²`). -/
theorem jdv_integrable_lamV (l v c d e u : ℝ) :
    Integrable (fun ω => addProc (fun _ _ => l) (addProc (cbJ e) (jdMc d)) u ω *
      addProc (jdvVbv v e) (jdBc c) u ω) cbMeasure := by
  have := isProbabilityMeasure_cbMeasure
  have hB := isPreBrownianReal_cbW
  have hZ : MemLp (bmReal cbW u) 2 cbMeasure :=
    (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
  have hJ : MemLp (cbJ e u) 2 cbMeasure :=
    MemLp.of_bound (measurable_cbJ e u).aestronglyMeasurable |e|
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_cbJ_le e u ω)
  have h1 : MemLp (addProc (fun _ _ => l) (addProc (cbJ e) (jdMc d)) u) 2 cbMeasure :=
    (memLp_const l).add (hJ.add (hZ.const_mul d))
  have h2 : MemLp (addProc (jdvVbv v e) (jdBc c) u) 2 cbMeasure :=
    ((memLp_const v).add hJ).add (hZ.const_mul c)
  exact h1.integrable_mul h2

/-- **Cochrane (2023), A1.5, pp. 565–566: the economy is a jump-diffusion model of A1.5 with no
surplus (so `V = W` is a cumulative return priced over `[0, 2]`) iff `2cd + e² = 0`**, i.e. iff
the diffusive covariation `2cd` and the jump covariation `e²` cancel. -/
theorem jdv_model_iff (l v c d e : ℝ) :
    JumpDiffValuation cbMeasure cbF cbW 0 2 (jdvVbv v e) (jdBc c) (fun _ _ => l) (cbJ e)
      (jdMc d) (fun _ _ => c) (fun _ _ => d) |c| |d| (fun _ _ => 0) ↔
      2 * (c * d) + e ^ 2 = 0 := by
  have := isProbabilityMeasure_cbMeasure
  rw [JumpDiffValuation.iff_step (jdvData l v c d e) isPreBrownianReal_cbW measurable_cbW
    cbF_isBM le_rfl (by norm_num) (jdv_integrable_lamV l v c d e 0)
    (jdv_integrable_lamV l v c d e 2)]
  have ez : (fun ω => -∫ u in (0 : ℝ)..2,
      addProc (fun _ _ => l) (addProc (cbJ e) (jdMc d)) u ω * (fun _ _ => (0 : ℝ)) u ω) =
      (0 : (ℕ → ℝ) × Bool → ℝ) := funext fun ω => by simp
  rw [ez, condExp_zero]
  constructor
  · intro h
    exact (jdcb_const_ae_zero_iff _).1 ((jdv_expIncr l v c d e).symm.trans h)
  · intro h
    exact (jdv_expIncr l v c d e).trans ((jdcb_const_ae_zero_iff _).2 h)

/-- **Cochrane (2023), A1.5, p. 566, with jumps and diffusion: a priced return with a nonzero
jump covariation whose effect is cancelled by the diffusive covariation** (`c = −1/2`,
`d = e = 1`, any `l v`). The economy is a `TidyR11A15JumpDiff.JumpDiffValuation` with no surplus;
`E_0[Λ_2W_2 − Λ_0W_0] = 0` and `lv = Λ_0W_0 = E_0[Λ_2W_2]` a.s. (the valuation identity on
`[0, 2]`); the jump covariation `ΣΔΛΔW` is `1` on every path and the diffusive covariation
`∫_0^2 σ_Wσ_Λ du` is `−1`. -/
theorem jdv_cancel (l v : ℝ) :
    JumpDiffValuation cbMeasure cbF cbW 0 2 (jdvVbv v 1) (jdBc (-1 / 2)) (fun _ _ => l) (cbJ 1)
      (jdMc 1) (fun _ _ => -1 / 2) (fun _ _ => 1) |(-1 / 2 : ℝ)| |(1 : ℝ)| (fun _ _ => 0) ∧
    cbMeasure[fun ω => addProc (fun _ _ => l) (addProc (cbJ 1) (jdMc 1)) 2 ω *
        addProc (jdvVbv v 1) (jdBc (-1 / 2)) 2 ω -
        addProc (fun _ _ => l) (addProc (cbJ 1) (jdMc 1)) 0 ω *
          addProc (jdvVbv v 1) (jdBc (-1 / 2)) 0 ω | cbF 0] =ᵐ[cbMeasure] 0 ∧
    (fun _ => l * v) =ᵐ[cbMeasure]
      cbMeasure[fun ω => addProc (fun _ _ => l) (addProc (cbJ 1) (jdMc 1)) 2 ω *
        addProc (jdvVbv v 1) (jdBc (-1 / 2)) 2 ω | cbF 0] ∧
    (∀ ω, jumpCov 0 2 (addProc (fun _ _ => l) (addProc (cbJ 1) (jdMc 1)))
      (addProc (jdvVbv v 1) (jdBc (-1 / 2))) ω = 1) ∧
    (fun ω : (ℕ → ℝ) × Bool => ∫ u in (0 : ℝ)..2, (fun _ _ => (-1 / 2 : ℝ)) u ω *
      (fun _ _ => (1 : ℝ)) u ω) = (fun _ => -1) := by
  have hm := (jdv_model_iff l v (-1 / 2) 1 1).2 (by norm_num)
  refine ⟨hm, ?_, ?_, fun ω => by rw [jdv_jumpCov]; norm_num, by rw [jdcb_contCov]; norm_num⟩
  · refine (jdv_expIncr l v (-1 / 2) 1 1).trans (Eventually.of_forall fun _ => ?_)
    norm_num
  · have h := hm.valuation_return isPreBrownianReal_cbW measurable_cbW cbF_isBM le_rfl
      (by norm_num)
    have e : (fun ω => addProc (fun _ _ => l) (addProc (cbJ 1) (jdMc 1)) 0 ω *
        addProc (jdvVbv v 1) (jdBc (-1 / 2)) 0 ω) = fun _ => l * v :=
      funext (jdv_lamV_zero l v (-1 / 2) 1 1)
    rw [e] at h
    exact h

/-- **Cochrane (2023), A1.5, p. 566: when both covariations are present and do not cancel the
model fails** (`c = d = e = 1`: `2 + 1 ≠ 0`): `ΛW` is not priced over `[0, 2]`. -/
theorem jdv_fails (l v : ℝ) :
    ¬ JumpDiffValuation cbMeasure cbF cbW 0 2 (jdvVbv v 1) (jdBc 1) (fun _ _ => l) (cbJ 1)
      (jdMc 1) (fun _ _ => 1) (fun _ _ => 1) |(1 : ℝ)| |(1 : ℝ)| (fun _ _ => 0) := by
  rw [jdv_model_iff]
  norm_num

/-- **Cochrane (2023), A1.5, p. 566: the cancellation is over `[0, 2]` only.** Before the news
date the economy is purely diffusive: for `0 < t < 1`, `E_0[Λ_tV_t − Λ_0V_0] = cdt` a.s. (I5d's
product rule for `cZ·dZ`, the linear terms are martingale increments). In the cancelling economy
of `jdv_cancel` (`c = −1/2`, `d = 1`) this is `−t/2 ≠ 0`: `ΛW` is priced over `[0, 2]` but
`E_t[d(ΛW)] = 0` fails on `[0, t]`. -/
theorem jdv_not_local (l v c d e : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    cbMeasure[fun ω => addProc (fun _ _ => l) (addProc (cbJ e) (jdMc d)) t ω *
        addProc (jdvVbv v e) (jdBc c) t ω -
        addProc (fun _ _ => l) (addProc (cbJ e) (jdMc d)) 0 ω *
          addProc (jdvVbv v e) (jdBc c) 0 ω | cbF 0] =ᵐ[cbMeasure] fun _ => c * d * t := by
  have := isProbabilityMeasure_cbMeasure
  have hB := isPreBrownianReal_cbW
  have hW := measurable_cbW
  have h𝓕 := cbF_isBM
  have mX := martingale_const_mul_bm hB hW h𝓕 c
  have mY := martingale_const_mul_bm hB hW h𝓕 d
  have hz : ∀ ω, bmReal cbW 0 ω = 0 := fun ω => by simp [bmReal, cbW, bmPath_zero]
  have hZ : MemLp (bmReal cbW t) 2 cbMeasure :=
    (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
  have hXt : cbMeasure[jdBc c t | cbF 0] =ᵐ[cbMeasure] 0 := by
    refine (mX.condExp_ae_eq ht0.le).trans (Eventually.of_forall fun ω => ?_)
    simp [hz]
  have hYt : cbMeasure[jdMc d t | cbF 0] =ᵐ[cbMeasure] 0 := by
    refine (mY.condExp_ae_eq ht0.le).trans (Eventually.of_forall fun ω => ?_)
    simp [hz]
  have hp : cbMeasure[fun ω => jdBc c t ω * jdMc d t ω - jdBc c 0 ω * jdMc d 0 ω | cbF 0]
      =ᵐ[cbMeasure] fun _ => c * d * t := by
    have h := condExp_product_rule hB hW h𝓕 le_rfl ht0
      (itoProcess_const_mul_bm (t := t) hB hW h𝓕 le_rfl c)
      (itoProcess_const_mul_bm (t := t) hB hW h𝓕 le_rfl d)
    refine h.trans ((condExp_congr_ae ?_).trans
      (Eventually.of_forall fun ω => congrFun (condExp_const (cbF.le 0) (c * d * t)) ω))
    have z1 := dtInt_of_eq_zero (P := cbMeasure) (𝓕 := cbF) (s := 0) (t := t)
      (G := fun u ω => c * bmReal cbW u ω * 0) fun _ _ _ => mul_zero _
    have z2 := dtInt_of_eq_zero (P := cbMeasure) (𝓕 := cbF) (s := 0) (t := t)
      (G := fun u ω => d * bmReal cbW u ω * 0) fun _ _ _ => mul_zero _
    filter_upwards [z1, z2] with ω h1 h2
    simp only [Pi.zero_apply] at h1 h2
    rw [h1, h2]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  have iX : Integrable (l • jdBc c t) cbMeasure := (mX.integrable t).smul l
  have iY : Integrable (v • jdMc d t) cbMeasure := (mY.integrable t).smul v
  have iP : Integrable (fun ω => jdBc c t ω * jdMc d t ω - jdBc c 0 ω * jdMc d 0 ω)
      cbMeasure := by
    have e0 : (fun ω => jdBc c t ω * jdMc d t ω - jdBc c 0 ω * jdMc d 0 ω) =
        fun ω => jdBc c t ω * jdMc d t ω := funext fun ω => by simp [jdBc, jdMc, hz]
    rw [e0]
    exact (hZ.const_mul c).integrable_mul (hZ.const_mul d)
  have epath : (fun ω => addProc (fun _ _ => l) (addProc (cbJ e) (jdMc d)) t ω *
        addProc (jdvVbv v e) (jdBc c) t ω -
        addProc (fun _ _ => l) (addProc (cbJ e) (jdMc d)) 0 ω *
          addProc (jdvVbv v e) (jdBc c) 0 ω) =
      (l • jdBc c t + v • jdMc d t) +
        fun ω => jdBc c t ω * jdMc d t ω - jdBc c 0 ω * jdMc d 0 ω := by
    funext ω
    simp only [addProc, jdvVbv, jdMc, jdBc, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      cbJ_lt e ht1, cbJ_lt e (show (0 : ℝ) < 1 by norm_num), hz]
    ring
  rw [epath]
  filter_upwards [condExp_add (iX.add iY) iP (cbF 0), condExp_add iX iY (cbF 0),
    condExp_smul (μ := cbMeasure) (m := cbF 0) l (jdBc c t),
    condExp_smul (μ := cbMeasure) (m := cbF 0) v (jdMc d t), hXt, hYt, hp]
    with ω h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5, h6, h7]
  simp

/-- **Cochrane (2023), A1.5, p. 566: in the cancelling economy `E_t[d(ΛW)] = 0` fails before the
news date**: `E_0[Λ_{1/2}W_{1/2} − Λ_0W_0] = −1/4 ≠ 0` a.s. (`c = −1/2`, `d = e = 1`). -/
theorem jdv_cancel_not_local (l v : ℝ) :
    cbMeasure[fun ω => addProc (fun _ _ => l) (addProc (cbJ 1) (jdMc 1)) (1 / 2) ω *
        addProc (jdvVbv v 1) (jdBc (-1 / 2)) (1 / 2) ω -
        addProc (fun _ _ => l) (addProc (cbJ 1) (jdMc 1)) 0 ω *
          addProc (jdvVbv v 1) (jdBc (-1 / 2)) 0 ω | cbF 0] =ᵐ[cbMeasure] fun _ => -1 / 4 := by
  refine (jdv_not_local l v (-1 / 2) 1 1 (by norm_num) (by norm_num)).trans
    (Eventually.of_forall fun _ => ?_)
  norm_num

end Cochrane.Generality.TidyR11A15JumpDiffCoinBM
