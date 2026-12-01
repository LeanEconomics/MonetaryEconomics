/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR11StochWerningMultInnov
import ZeroBound.TidyR10StochWerningUnboundedGauss
import ZeroBound.TidyR8MonetarismItoDom

/-!
# The new-Keynesian conditional multiplier after the trap: a counterexample

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.5, p. 481 (the
standard multiplier of the `π_T = 0` equilibrium, `∂x_t/∂g = h(T − t) − 1` during the trap and `0`
after), under uncertainty, with the expectational model (20.5)–(20.6) of p. 474.

`TidyR11StochWerningMultInnov.swmi_nk_condExp_mult` shows that the new-Keynesian conditional
multiplier is `multNK_t` plus `(λ^f/κ)e^{−λ^b(t−s)}(ε_s(g) − ε_s(0))/g`, and that the innovation
term vanishes for `s ≤ T`. After `T` the selection `π_T = 0` does not restrict the innovations.
Here, on bmPath at the book's calibration (`ρ = 0.05`, `σ = κ = 1`, `T = 5`, `u_r = −2%`), two
new-Keynesian equilibria (both with `π_5 = 0` a.s.) are built: with `g = 1` and the continuous
loading `b(u) = min((u − 5)⁺, 1)`, which switches on at the end of the trap
(`swnkLoad`), and with `g = 0` and no innovations. At `s = 6`, `t = 7` the deterministic
multiplier is `multNK_7 = 0`, but the conditional multiplier `E_6x_7(1) − E_6x_7(0)` is
`C·∫_0^6 e^{λ^b u}b(u) dW_u` with `C > 0`, a centred Gaussian with positive variance
(`TidyR10StochWerningUnboundedGauss.swub_map_itoInt`): it is `> 0` with positive probability and
`< 0` with positive probability (`bmPath_swnk_cex`).

## Main results

* `swnkLoad`, `continuous_swnkLoad`, `abs_swnkLoad_le`, `swnkLoad_of_le`;
  `swnk_integral_pos` (the variance `∫_0^6 (e^{λ^b u}b(u))² du` is positive);
* `swnk_gaussian_pos` (a centred Gaussian with positive variance takes both signs);
* **`bmPath_swnk_cex`** (the counterexample, together with the facts that both processes are
  regular `L²`-bounded equilibria for the completed filtration with `π_5 = 0` a.s.).
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningMultNKCex

open MeasureTheory ProbabilityTheory Filter Topology
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR7StochWerningTrap
open Cochrane.ZeroBound.TidyR7StochWerningExist Cochrane.ZeroBound.Multipliers
open Cochrane.ZeroBound.TidyR8StochWerningMartingale
open Cochrane.ZeroBound.TidyR9StochWerningInnovations
open Cochrane.ZeroBound.TidyR11StochWerningMultInnov
open Cochrane.ZeroBound.TidyR10StochWerningUnboundedGauss
open Cochrane.ZeroBound.TidyR7OrnsteinUhlenbeck Cochrane.ZeroBound.TidyR7BrownianTools
open Cochrane.ZeroBound.TidyR7BrownianQV Cochrane.ZeroBound.TidyR7ItoIntegral
open Cochrane.ZeroBound.TidyR10DoobAugment Cochrane.ZeroBound.TidyR8MonetarismItoDom
open Cochrane.ZeroBound.TidyR7BrownianExist Cochrane.ZeroBound.TidyR7BrownianSchauder
open scoped NNReal

/-! ## The loading that switches on at the end of the trap -/

/-- Cochrane (2023), §20.2.5, p. 481 (non-vacuity): the innovation loading
`b(u) = min((u − 5)⁺, 1)`, zero during the trap `[0, 5]` and switching on after it. -/
noncomputable def swnkLoad (u : ℝ) : ℝ := min (max (u - 5) 0) 1

/-- Cochrane (2023), §20.2.5, p. 481: the loading is continuous. -/
theorem continuous_swnkLoad : Continuous swnkLoad := by
  unfold swnkLoad
  fun_prop

/-- Cochrane (2023), §20.2.5, p. 481: the loading is bounded by `1`. -/
theorem abs_swnkLoad_le (u : ℝ) : |swnkLoad u| ≤ 1 := by
  unfold swnkLoad
  rw [abs_le]
  constructor
  · exact le_min (by linarith [le_max_right (u - 5) 0]) (by norm_num)
  · exact min_le_right _ _

/-- Cochrane (2023), §20.2.5, p. 481: the loading vanishes during the trap. -/
theorem swnkLoad_of_le {u : ℝ} (hu : u ≤ 5) : swnkLoad u = 0 := by
  unfold swnkLoad
  rw [max_eq_right (by linarith), min_eq_left (by norm_num)]

/-- Cochrane (2023), §20.2.5, p. 481: the variance of `∫_0^6 e^{λu}b(u) dW` is positive,
`∫_0^6 (e^{λu}b(u))² du > 0`, for every `λ`. -/
theorem swnk_integral_pos (lam : ℝ) :
    0 < ∫ u in (0 : ℝ)..6, loadH lam swnkLoad u ^ 2 := by
  have hc : Continuous fun u => loadH lam swnkLoad u ^ 2 := by
    unfold loadH
    exact ((by fun_prop : Continuous fun u => Real.exp (lam * u)).mul continuous_swnkLoad).pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 5) (hc.intervalIntegrable 0 5)
    (hc.intervalIntegrable 5 6)]
  have h1 : 0 ≤ ∫ u in (0 : ℝ)..5, loadH lam swnkLoad u ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ => sq_nonneg _
  have h2 : 0 < ∫ u in (5 : ℝ)..6, loadH lam swnkLoad u ^ 2 := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable 5 6)
      (fun u hu => ?_) (by norm_num)
    have hb : swnkLoad u = u - 5 := by
      unfold swnkLoad
      rw [max_eq_left (by linarith [hu.1]), min_eq_left (by linarith [hu.2])]
    simp only [loadH, hb]
    have : 0 < u - 5 := by linarith [hu.1]
    positivity
  linarith

/-- Cochrane (2023), §20.2.5, p. 481 (tool): **a centred Gaussian with positive variance takes
both signs**: if `P.map Y = N(0, v)`, `v ≠ 0`, then `P(Y > 0) > 0` and `P(Y < 0) > 0`. -/
theorem swnk_gaussian_pos {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) {v : ℝ≥0} (hv : v ≠ 0) (hlaw : P.map Y = gaussianReal 0 v) :
    0 < P {ω | 0 < Y ω} ∧ 0 < P {ω | Y ω < 0} := by
  have h1 := Measure.map_apply_of_aemeasurable hY (measurableSet_Ioi (a := (0 : ℝ)))
  have h2 := Measure.map_apply_of_aemeasurable hY (measurableSet_Iio (a := (0 : ℝ)))
  rw [hlaw] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [show {ω | 0 < Y ω} = Y ⁻¹' Set.Ioi 0 from rfl, ← h1]
    exact gaussianReal_open_pos 0 hv isOpen_Ioi Set.nonempty_Ioi
  · rw [show {ω | Y ω < 0} = Y ⁻¹' Set.Iio 0 from rfl, ← h2]
    exact gaussianReal_open_pos 0 hv isOpen_Iio Set.nonempty_Iio

/-! ## The counterexample -/

/-- **Cochrane (2023), §20.2.5, p. 481, under uncertainty: the new-Keynesian conditional
multiplier after the trap is not the deterministic one (counterexample).** On bmPath at the
book's calibration (`ρ = 0.05`, `σ = κ = 1`, `T = 5`, `u_r = −2%`), with `𝓖` the completed
natural filtration: there is `M` with `M_t = ∫_0^t e^{λ^b u}b(u) dW_u` a.s. (`b = swnkLoad`)
such that `(x, π) = (wX(1)(0) + λ^f e^{−λ^b t}M, wPi(1)(0) + e^{−λ^b t}M)` (disturbance `g = 1`)
is a regular `L²`-bounded equilibrium for `𝓖` with `π_5 = 0` a.s.; `(x⁰, π⁰)` = the explicit
equilibrium with `g = 0`, `π_T = 0` and no innovation is one too (with `π⁰_5 = 0`); the
deterministic multiplier is `multNK_7 = 0`; and the conditional multiplier
`E_6x_7 − E_6x⁰_7` (divided by `g = 1`) is `> 0` with positive probability and `< 0` with positive
probability, so it is not `multNK_7` almost surely (compare
`TidyR11StochWerningMultInnov.swmi_nk_condMult_iff`: the innovations after `T` respond to `g`). -/
theorem bmPath_swnk_cex :
    ∃ M : ℝ → (ℕ → ℝ) → ℝ,
      (∀ t, 0 ≤ t → M t =ᵐ[gaussSeq] itoInt gaussSeq (bmFiltrationReal bmPath measurable_bmPath)
        bmPath (fun u _ => loadH (lamb (1 / 20) 1 1) swnkLoad u) 0 t) ∧
      IsStochEqm 1 (1 / 20) 1 gaussSeq (augment gaussSeq
          (bmFiltrationReal bmPath measurable_bmPath)) (fun _ => 0) (trapStep (-2 / 100) 5)
        (trapStep 1 5) (fun _ _ => 0)
        (zX 1 1 (1 / 20) 5 (-2 / 100) 1 0 (innovZeta (lamb (1 / 20) 1 1) M))
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 1 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      Regular (augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath))
        (zX 1 1 (1 / 20) 5 (-2 / 100) 1 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      Regular (augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath))
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 1 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      BddL2 gaussSeq (zX 1 1 (1 / 20) 5 (-2 / 100) 1 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      BddL2 gaussSeq (zPi 1 1 (1 / 20) 5 (-2 / 100) 1 0 (innovZeta (lamb (1 / 20) 1 1) M)) ∧
      zPi 1 1 (1 / 20) 5 (-2 / 100) 1 0 (innovZeta (lamb (1 / 20) 1 1) M) 5 =ᵐ[gaussSeq]
        (fun _ => 0) ∧
      IsStochEqm 1 (1 / 20) 1 gaussSeq (augment gaussSeq
          (bmFiltrationReal bmPath measurable_bmPath)) (fun _ => 0) (trapStep (-2 / 100) 5)
        (trapStep 0 5) (fun _ _ => 0) (eqX 1 1 (1 / 20) 5 (-2 / 100) 0 0 0 bmPath)
        (eqPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 0 bmPath) ∧
      Regular (augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath))
        (eqX 1 1 (1 / 20) 5 (-2 / 100) 0 0 0 bmPath) ∧
      Regular (augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath))
        (eqPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 0 bmPath) ∧
      BddL2 gaussSeq (eqX 1 1 (1 / 20) 5 (-2 / 100) 0 0 0 bmPath) ∧
      BddL2 gaussSeq (eqPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 0 bmPath) ∧
      (∀ ω, eqPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 0 bmPath 5 ω = 0) ∧
      multNK 1 1 (1 / 20) 5 7 = 0 ∧
      0 < gaussSeq {ω | 0 < gaussSeq[zX 1 1 (1 / 20) 5 (-2 / 100) 1 0
          (innovZeta (lamb (1 / 20) 1 1) M) 7 |
            augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath) 6] ω -
          gaussSeq[eqX 1 1 (1 / 20) 5 (-2 / 100) 0 0 0 bmPath 7 |
            augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath) 6] ω} ∧
      0 < gaussSeq {ω | gaussSeq[zX 1 1 (1 / 20) 5 (-2 / 100) 1 0
          (innovZeta (lamb (1 / 20) 1 1) M) 7 |
            augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath) 6] ω -
          gaussSeq[eqX 1 1 (1 / 20) 5 (-2 / 100) 0 0 0 bmPath 7 |
            augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath) 6] ω < 0} ∧
      ¬ (∀ᵐ ω ∂gaussSeq, (gaussSeq[zX 1 1 (1 / 20) 5 (-2 / 100) 1 0
          (innovZeta (lamb (1 / 20) 1 1) M) 7 |
            augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath) 6] ω -
          gaussSeq[eqX 1 1 (1 / 20) 5 (-2 / 100) 0 0 0 bmPath 7 |
            augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath) 6] ω) / 1 =
          multNK 1 1 (1 / 20) 5 7) := by
  have := isProbabilityMeasure_gaussSeq
  have hB := isPreBrownianReal_bmPath
  have h𝓕 := bmFiltrationReal_isBM hB measurable_bmPath
  set lam := lamb (1 / 20) 1 1 with hlam
  set 𝓖 := augment gaussSeq (bmFiltrationReal bmPath measurable_bmPath) with h𝓖
  obtain ⟨M, hMI, -, heq, hrx, hrπ, hbx, hbπ⟩ := swinnov_loading_continuous hB measurable_bmPath
    h𝓕 (ae_of_all _ continuous_bmPath) one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 1
    (b := swnkLoad) continuous_swnkLoad (B := 1) fun u _ => abs_swnkLoad_le u
  -- the equilibrium without innovations
  have heqB := swinnov_isStochEqm_augment (isStochEqm_eq (P := gaussSeq) hB measurable_bmPath
    continuous_bmPath one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0 0 0)
  have hrxB := swinnov_regular_augment (P := gaussSeq) (regular_eqX measurable_bmPath
    continuous_bmPath one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0 0 0)
  have hrπB := swinnov_regular_augment (P := gaussSeq) (regular_eqPi measurable_bmPath
    continuous_bmPath one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0 0 0)
  have hbxB := bddL2_eqX hB measurable_bmPath continuous_bmPath bmPath_zero one_pos one_pos
    (ρ := 1 / 20) 5 (-2 / 100) 0 0 0
  have hbπB := bddL2_eqPi hB measurable_bmPath continuous_bmPath bmPath_zero one_pos one_pos
    (ρ := 1 / 20) 5 (-2 / 100) 0 0 0
  have hπBdet : ∀ t ω, eqPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 0 bmPath t ω =
      wPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 t := fun t ω => by
    simp only [eqPi]
    rw [ouProc_loading, zero_mul, add_zero]
  have hπB5 : ∀ ω, eqPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 0 bmPath 5 ω = 0 := fun ω => by
    rw [hπBdet, wPi_T one_pos one_pos]
  -- the integral up to the end of the trap vanishes
  have hM5 : M 5 =ᵐ[gaussSeq] 0 := (hMI 5 (by norm_num)).trans (itoInt_ae_zero_of_vanish
    fun u hu _ => by simp only [loadH, swnkLoad_of_le hu.2, mul_zero])
  have hπA5 : zPi 1 1 (1 / 20) 5 (-2 / 100) 1 0 (innovZeta lam M) 5 =ᵐ[gaussSeq]
      (fun _ => 0) := by
    filter_upwards [hM5] with ω hω
    simp only [zPi, innovZeta, wPi_T one_pos one_pos]
    rw [hω]
    simp
  have hmult : multNK 1 1 (1 / 20) 5 7 = 0 := by
    simp [multNK, show ¬ ((7 : ℝ) ≤ 5) by norm_num]
  -- the Gaussian innovation
  set I := itoInt gaussSeq (bmFiltrationReal bmPath measurable_bmPath) bmPath
    (fun u _ => loadH lam swnkLoad u) 0 6 with hI
  have hhc : Continuous (loadH lam swnkLoad) := by
    unfold loadH
    exact (by fun_prop : Continuous fun u => Real.exp (lam * u)).mul continuous_swnkLoad
  obtain ⟨C, hC⟩ := swub_itoIntegrand_det (P := gaussSeq)
    (𝓕 := bmFiltrationReal bmPath measurable_bmPath) hhc 0 6
  have hIint : ∫ ω, I ω ∂gaussSeq = 0 := integral_itoInt hB measurable_bmPath h𝓕 le_rfl hC
  have hIi : Integrable I gaussSeq :=
    (memLp_itoInt hB measurable_bmPath h𝓕 le_rfl hC).integrable one_le_two
  have hlaw := swub_map_itoInt hB measurable_bmPath h𝓕 hhc le_rfl (by norm_num : (0 : ℝ) < 6)
  have hv : (∫ u in (0 : ℝ)..6, loadH lam swnkLoad u ^ 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact swnk_integral_pos lam
  have hIm : AEMeasurable I gaussSeq :=
    (memLp_itoInt hB measurable_bmPath h𝓕 le_rfl hC).aestronglyMeasurable.aemeasurable
  obtain ⟨g1, g2⟩ := swnk_gaussian_pos hIm hv hlaw
  -- the conditional multiplier
  have hTA : zPi 1 1 (1 / 20) 5 (-2 / 100) 1 0 (innovZeta lam M) 5 =ᵐ[gaussSeq] fun _ => 0 :=
    hπA5
  have hTB : eqPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 0 bmPath 5 =ᵐ[gaussSeq] fun _ => 0 :=
    ae_of_all _ hπB5
  have hc := swmi_nk_condExp_mult (P := gaussSeq) one_pos one_pos (by norm_num : (0 : ℝ) ≤ 5)
    hrx hbx.bddL1 hrπ hbπ.bddL1 heq hTA hrxB hbxB.bddL1 hrπB hbπB.bddL1 heqB hTB
    (by norm_num : (0 : ℝ) ≤ 6) (by norm_num : (6 : ℝ) ≤ 7)
  have hMeanA : ∫ ω, zPi 1 1 (1 / 20) 5 (-2 / 100) 1 0 (innovZeta lam M) 6 ω ∂gaussSeq =
      wPi 1 1 (1 / 20) 5 (-2 / 100) 1 0 6 := by
    have e : zPi 1 1 (1 / 20) 5 (-2 / 100) 1 0 (innovZeta lam M) 6 =ᵐ[gaussSeq]
        fun ω => wPi 1 1 (1 / 20) 5 (-2 / 100) 1 0 6 + Real.exp (-(lam * 6)) * I ω := by
      filter_upwards [hMI 6 (by norm_num)] with ω hω
      simp only [zPi, innovZeta, hω, hI, hlam]
    rw [integral_congr_ae e, integral_add (integrable_const _) (hIi.const_mul _),
      integral_const_mul, hIint]
    simp
  set Cc := lamf (1 / 20) 1 1 / 1 * (Real.exp (-(lam * (7 - 6))) * Real.exp (-(lam * 6)))
    with hCc
  have hCpos : 0 < Cc := mul_pos (div_pos (lamf_pos one_pos one_pos) one_pos)
    (mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hD : (fun ω => gaussSeq[zX 1 1 (1 / 20) 5 (-2 / 100) 1 0 (innovZeta lam M) 7 | 𝓖 6] ω -
      gaussSeq[eqX 1 1 (1 / 20) 5 (-2 / 100) 0 0 0 bmPath 7 | 𝓖 6] ω) =ᵐ[gaussSeq]
      fun ω => Cc * I ω := by
    filter_upwards [hc, hMI 6 (by norm_num)] with ω h1 h2
    rw [h1, hMeanA, hmult]
    simp only [hπBdet, integral_const, probReal_univ, one_smul, sub_self, sub_zero, zPi,
      innovZeta, h2, hI, hCc]
    ring
  refine ⟨M, hMI, heq, hrx, hrπ, hbx, hbπ, hπA5, heqB, hrxB, hrπB, hbxB, hbπB, hπB5, hmult,
    ?_, ?_, ?_⟩
  · refine g1.trans_le (measure_mono_ae ?_)
    filter_upwards [hD] with ω hω hmem
    rw [hω]
    exact mul_pos hCpos hmem
  · refine g2.trans_le (measure_mono_ae ?_)
    filter_upwards [hD] with ω hω hmem
    rw [hω]
    exact mul_neg_of_pos_of_neg hCpos hmem
  · intro hae
    have h0 : ∀ᵐ ω ∂gaussSeq, ¬ (0 < I ω) := by
      filter_upwards [hae, hD] with ω h1 h2
      rw [div_one, hmult, h2] at h1
      intro hpos
      exact (mul_pos hCpos hpos).ne' h1
    exact g1.ne' (measure_mono_null (fun ω (hω : 0 < I ω) => not_not.2 hω) (ae_iff.1 h0))

end Cochrane.ZeroBound.TidyR11StochWerningMultNKCex
