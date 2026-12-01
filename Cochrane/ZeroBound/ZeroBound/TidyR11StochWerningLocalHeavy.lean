/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import ZeroBound.TidyR8StochWerningMartingale
import ZeroBound.TidyR7BrownianQV

/-!
# An `L¹`-bounded equilibrium whose inflation is not square integrable

Cochrane (2023), *The Fiscal Theory of the Price Level*, Chapter 20, §20.2.2, pp. 474–476. The
book selects equilibria that "do not explode as time increases" (p. 474); under uncertainty
this is read as `sup_t E|π_t| < ∞` (`TidyR7StochWerning.BddL1`). The equilibria of the trap
experiment are `π = wPi(0) + e^{−λ^b t}M` with `M` a continuous martingale
(TidyR8StochWerningMartingale). Are they automatically square integrable? **No.** On the
natural filtration of a Brownian motion,

`M_t = √(3/(1 + 2t)) · exp(W_t²/(1 + 2t))` for `0 ≤ t ≤ 1`, `M_t = M_1 = exp(W_1²/3)` after,

is a positive martingale with every path continuous and `E[M_t] = √3` (a heat-equation
solution: `E[exp(a(x + Z)²)] = (1 − 2av)^{−1/2} exp(ax²/(1 − 2av))` for `Z ~ N(0, v)`,
`2av < 1`), but `E[M_1²] = E[exp(2W_1²/3)] = ∞`. The equilibrium it indexes is regular for the
uncompleted filtration `bmFiltrationReal W` itself, `L¹`-bounded, and `π_1 ∉ L²`.

## Main results

* `swlh_lintegral_gauss` (the Gaussian heat identity, in `ℝ≥0∞`),
  `swlh_lintegral_gauss_top` (`E[exp(bZ²)] = ∞` for `Z ~ N(0, 1)`, `b ≥ 1/2`).
* `swlh_freeze`: `∫_A F(X + (W_t − W_s)) dP = ∫_A ∫ F(X + z) N(0, t − s)(dz) dP` for `A`, `X`
  known at `s` (independence of the increment).
* `swlhM`, `swlh_martingale`, `swlh_integrable`, `swlh_not_memLp` (`M_1 ∉ L²`).
* **`swlh_eqm_not_L2`**: the equilibrium `wPi(0) + e^{−λ^b t}M` is a stochastic equilibrium of
  the trap experiment for `bmFiltrationReal W`, regular (every path continuous, adapted) and
  bounded in `L¹`, and `π_1` is not square integrable; `bmPath_swlh_eqm_not_L2` on bmPath.
-/

namespace Cochrane.ZeroBound.TidyR11StochWerningLocalHeavy

open MeasureTheory ProbabilityTheory Filter Topology Real
open Cochrane.ZeroBound.ContinuousTimeNK Cochrane.ZeroBound.WerningModel
open Cochrane.ZeroBound.TidyR7StochWerning Cochrane.ZeroBound.TidyR7StochWerningTrap
open Cochrane.ZeroBound.TidyR7StochWerningNaturalExist
  Cochrane.ZeroBound.TidyR8StochWerningMartingale
open Cochrane.ZeroBound.TidyR7BrownianTools Cochrane.ZeroBound.TidyR7BrownianQV
open scoped ENNReal NNReal

/-! ## Gaussian integrals -/

/-- **Cochrane (2023), §20.2.2, p. 475 (tool): the heat identity.** For `Z ~ N(0, v)` and
`2av < 1`, `E[exp(a(x + Z)²)] = (1 − 2av)^{−1/2} exp(ax²/(1 − 2av))` (as a lower integral). -/
theorem swlh_lintegral_gauss (a x : ℝ) (v : ℝ≥0) (hav : 2 * a * v < 1) :
    ∫⁻ z, ENNReal.ofReal (rexp (a * (x + z) ^ 2)) ∂gaussianReal 0 v =
      ENNReal.ofReal (√(1 / (1 - 2 * a * v)) * rexp (a * x ^ 2 / (1 - 2 * a * v))) := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var, lintegral_dirac]
    simp
  have hv0 : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (NNReal.coe_eq_zero.1 h.symm))
  set b : ℝ := 1 / (2 * v) - a with hb
  have hd : 0 < 1 - 2 * a * v := by linarith
  have hbpos : 0 < b := by
    rw [hb, sub_pos, lt_div_iff₀ (by positivity)]
    linarith
  set m : ℝ := a * x / b with hm
  set C : ℝ := (√(2 * π * v))⁻¹ * rexp (a * x ^ 2 / (1 - 2 * a * v)) with hC
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ z, gaussianPDFReal 0 v z * rexp (a * (x + z) ^ 2) =
      C * rexp (-b * (z - m) ^ 2) := fun z => by
    have hE : -(z - 0) ^ 2 / (2 * (v : ℝ)) + a * (x + z) ^ 2 =
        a * x ^ 2 / (1 - 2 * a * v) + -b * (z - m) ^ 2 := by
      have e2 : 1 - 2 * a * v = 2 * v * b := by rw [hb]; field_simp
      rw [e2, hm]
      field_simp
      rw [hb]
      field_simp
      ring
    rw [gaussianPDFReal, hC, mul_assoc (√(2 * π * (v : ℝ)))⁻¹,
      mul_assoc (√(2 * π * (v : ℝ)))⁻¹, ← Real.exp_add, ← Real.exp_add, hE]
  have hint : Integrable (fun z => C * rexp (-b * (z - m) ^ 2)) volume :=
    ((integrable_exp_neg_mul_sq hbpos).comp_sub_right m).const_mul C
  rw [gaussianReal_of_var_ne_zero 0 hv, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF 0 v) (by fun_prop)]
  have e1 : (fun z => (gaussianPDF 0 v * fun z => ENNReal.ofReal (rexp (a * (x + z) ^ 2))) z) =
      fun z => ENNReal.ofReal (C * rexp (-b * (z - m) ^ 2)) := by
    funext z
    simp only [Pi.mul_apply, gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v z), hpt]
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun z => by positivity)]
  congr 1
  rw [integral_const_mul, integral_sub_right_eq_self (fun z => rexp (-b * z ^ 2)) m,
    integral_gaussian, hC]
  have e2 : 1 - 2 * a * v = 2 * v * b := by rw [hb]; field_simp
  rw [e2]
  have h2 : (0 : ℝ) < 2 * π * v := by positivity
  rw [show √(1 / (2 * v * b)) = (√(2 * π * v))⁻¹ * √(π / b) by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 h2.le)]
    congr 1
    field_simp]
  ring

/-- Cochrane (2023), §20.2.2, p. 475 (tool): **`E[exp(bZ²)] = ∞` for `Z ~ N(0, 1)` and
`b ≥ 1/2`**: the density times `exp(bz²)` is at least `(2π)^{−1/2}` everywhere. -/
theorem swlh_lintegral_gauss_top {b : ℝ} (hb : 1 / 2 ≤ b) :
    ∫⁻ z, ENNReal.ofReal (rexp (b * z ^ 2)) ∂gaussianReal 0 1 = ∞ := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF 0 1) (by fun_prop)]
  have hc : (0 : ℝ) < (√(2 * π * (1 : ℝ≥0)))⁻¹ := by positivity
  have hle : ∀ z, ENNReal.ofReal (√(2 * π * (1 : ℝ≥0)))⁻¹ ≤
      (gaussianPDF 0 1 * fun z => ENNReal.ofReal (rexp (b * z ^ 2))) z := fun z => by
    simp only [Pi.mul_apply, gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal, mul_assoc (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹]
    refine le_mul_of_one_le_right hc.le ?_
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have : 0 ≤ (b - 1 / 2) * z ^ 2 := mul_nonneg (by linarith) (sq_nonneg z)
    push_cast
    linarith
  refine top_le_iff.1 ((le_of_eq ?_).trans (lintegral_mono hle))
  rw [lintegral_const, Real.volume_univ, ENNReal.mul_top]
  exact (ENNReal.ofReal_pos.2 hc).ne'

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ mΩ}

/-- **Cochrane (2023), §20.2.2, p. 475 (tool): freezing the past.** For `0 ≤ s ≤ t`, `X` and
`A` known at `s` and `F ≥ 0` measurable,
`∫_A F(X + (W_t − W_s)) dP = ∫_A ∫ F(X + z) N(0, t − s)(dz) dP`: the increment is independent of
`𝓕_s` with law `N(0, t − s)`. -/
theorem swlh_freeze [IsProbabilityMeasure P] (hB : IsPreBrownianReal W P)
    (hW : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration P W 𝓕) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {X : Ω → ℝ} (hX : StronglyMeasurable[𝓕 s] X) {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω in A, F (X ω + incr W s t ω) ∂P =
      ∫⁻ ω in A, ∫⁻ z, F (X ω + z) ∂gaussianReal 0 (t - s).toNNReal ∂P := by
  set Y : Ω → ℝ × ℝ := fun ω => (A.indicator (fun _ => (1 : ℝ)) ω, X ω) with hY
  have hYm : Measurable[𝓕 s] Y :=
    Measurable.prodMk (measurable_const.indicator hA) hX.measurable
  have hYm' : Measurable Y := hYm.mono (𝓕.le s) le_rfl
  have hΔm : Measurable (incr W s t) := measurable_incr hW s t
  have hind : IndepFun Y (incr W s t) P := by
    refine IndepFun.symm ?_
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (h𝓕.indep s t hst) hYm.comap_le
  have hlaw : P.map (incr W s t) = gaussianReal 0 (t - s).toNNReal := by
    have h := (hB.hasLaw_sub t.toNNReal s.toNNReal).map_eq
    have e : P.map (incr W s t) = P.map (W t.toNNReal - W s.toNNReal) := by
      congr 1
    rw [e, h]
    congr 1
    apply NNReal.eq
    rw [coe_nndist, Real.dist_eq]
    simp only [NNReal.val_eq_coe, Real.coe_toNNReal _ (hs.trans hst), Real.coe_toNNReal _ hs,
      abs_of_nonneg (sub_nonneg.2 hst), Real.coe_toNNReal _ (sub_nonneg.2 hst)]
  set G : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1.1 * F (p.1.2 + p.2) with hG
  have hGm : Measurable G :=
    (ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_fst)).mul
      (hF.comp ((measurable_snd.comp measurable_fst).add measurable_snd))
  have hK : Measurable fun w : ℝ => ∫⁻ z, F (w + z) ∂gaussianReal 0 (t - s).toNNReal :=
    (hF.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hYm'.aemeasurable
    hΔm.aemeasurable).1 hind
  have hl : ∫⁻ ω in A, F (X ω + incr W s t ω) ∂P = ∫⁻ ω, G (Y ω, incr W s t ω) ∂P := by
    rw [← lintegral_indicator (𝓕.le s _ hA)]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ A <;> simp [hG, hY, h]
  have hr : ∫⁻ ω in A, ∫⁻ z, F (X ω + z) ∂gaussianReal 0 (t - s).toNNReal ∂P =
      ∫⁻ ω, ENNReal.ofReal (Y ω).1 * ∫⁻ z, F ((Y ω).2 + z) ∂gaussianReal 0 (t - s).toNNReal ∂P := by
    rw [← lintegral_indicator (𝓕.le s _ hA)]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ A <;> simp [hY, h]
  rw [hl, hr, ← lintegral_map (f := G) hGm (hYm'.prodMk hΔm), hmap, hlaw,
    lintegral_prod _ hGm.aemeasurable,
    ← lintegral_map (f := fun y : ℝ × ℝ => ENNReal.ofReal y.1 *
      ∫⁻ z, F (y.2 + z) ∂gaussianReal 0 (t - s).toNNReal)
      ((ENNReal.measurable_ofReal.comp measurable_fst).mul (hK.comp measurable_snd)) hYm']
  refine lintegral_congr fun y => ?_
  simp only [hG]
  exact lintegral_const_mul _ (hF.comp (measurable_const.add measurable_id))

/-! ## The martingale `√(3/(1 + 2t)) exp(W_t²/(1 + 2t))` -/

/-- Cochrane (2023), §20.2.2, p. 475: the heat-equation solution
`u(t, x) = √(3/(1 + 2t)) exp(x²/(1 + 2t))`, `u(1, x) = exp(x²/3)`. -/
noncomputable def swlhU (t x : ℝ) : ℝ := √(3 / (1 + 2 * t)) * rexp (x ^ 2 / (1 + 2 * t))

/-- Cochrane (2023), §20.2.2, p. 475: the time `t` clipped to `[0, 1]`. -/
noncomputable def swlhClip (t : ℝ) : ℝ := max 0 (min t 1)

/-- Cochrane (2023), §20.2.2, p. 475: **the martingale** `M_t = u(t, W_t)` on `[0, 1]`, frozen
at `M_1 = exp(W_1²/3)` after `1` and at `M_0` before `0`. -/
noncomputable def swlhM (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  swlhU (swlhClip t) (bmReal W (swlhClip t) ω)

/-- Cochrane (2023), §20.2.2, p. 475 (tool): `u > 0`. -/
theorem swlhU_pos (t x : ℝ) (ht : 0 ≤ t) : 0 < swlhU t x :=
  mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.exp_pos _)

/-- **Cochrane (2023), §20.2.2, p. 475 (tool): `u` solves the backward heat equation in
integrated form**: `E[u(t, x + Z)] = u(s, x)` for `Z ~ N(0, t − s)`, `0 ≤ s ≤ t`. -/
theorem swlh_heat {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    ∫⁻ z, ENNReal.ofReal (swlhU t (x + z)) ∂gaussianReal 0 (t - s).toNNReal =
      ENNReal.ofReal (swlhU s x) := by
  have ht : 0 ≤ t := hs.trans hst
  have h1 : (0 : ℝ) < 1 + 2 * t := by linarith
  have h1s : (0 : ℝ) < 1 + 2 * s := by linarith
  set a : ℝ := 1 / (1 + 2 * t) with ha
  have hv : ((t - s).toNNReal : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.2 hst)
  have hav : 2 * a * (t - s).toNNReal < 1 := by
    have e2 : 2 * a * (t - s) = (2 * (t - s)) / (1 + 2 * t) := by rw [ha]; field_simp
    rw [hv, e2, div_lt_one h1]
    linarith
  have e : ∀ z, ENNReal.ofReal (swlhU t (x + z)) =
      ENNReal.ofReal (√(3 / (1 + 2 * t))) * ENNReal.ofReal (rexp (a * (x + z) ^ 2)) := fun z => by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), swlhU, ha, one_div_mul_eq_div]
  simp_rw [e]
  rw [lintegral_const_mul _ (by fun_prop), swlh_lintegral_gauss a x _ hav,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  have hd : 1 - 2 * a * ((t - s).toNNReal : ℝ) = (1 + 2 * s) / (1 + 2 * t) := by
    rw [hv, ha]
    field_simp
    ring
  rw [hd, swlhU, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
  congr 2
  · field_simp
  · rw [ha]
    field_simp

/-- Cochrane (2023), §20.2.2, p. 475 (tool): `u(t, ·)` is continuous for `t ≥ 0`. -/
theorem swlhU_continuous {t : ℝ} (ht : 0 ≤ t) : Continuous (swlhU t) := by
  have : (1 + 2 * t) ≠ 0 := by linarith
  unfold swlhU
  fun_prop (disch := assumption)

/-- **Cochrane (2023), §20.2.2, p. 475 (tool): `u(t, W_t)` has constant conditional means.**
For `0 ≤ s ≤ t` and `A ∈ 𝓕_s`, `∫_A u(t, W_t) dP = ∫_A u(s, W_s) dP` (lower integrals). -/
theorem swlh_setLIntegral [IsProbabilityMeasure P] (hB : IsPreBrownianReal W P)
    (hW : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration P W 𝓕) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, ENNReal.ofReal (swlhU t (bmReal W t ω)) ∂P =
      ∫⁻ ω in A, ENNReal.ofReal (swlhU s (bmReal W s ω)) ∂P := by
  have e : ∀ ω, bmReal W t ω = bmReal W s ω + incr W s t ω := fun ω => by simp [incr]
  simp_rw [e]
  rw [swlh_freeze hB hW h𝓕 hs hst (h𝓕.adapted s) hA (F := fun z => ENNReal.ofReal (swlhU t z))
    (ENNReal.measurable_ofReal.comp (swlhU_continuous (hs.trans hst)).measurable)]
  exact lintegral_congr fun ω => swlh_heat hs hst _

/-- **Cochrane (2023), §20.2.2, p. 475 (tool): `E[u(t, W_t)] = √3`**, so `u(t, W_t)` is
integrable, for every `t ≥ 0`. -/
theorem swlh_integrable [IsProbabilityMeasure P] (hB : IsPreBrownianReal W P)
    (hW : ∀ t, Measurable (W t)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω => swlhU t (bmReal W t ω)) P ∧
      ∫ ω, swlhU t (bmReal W t ω) ∂P = √3 := by
  have h𝓕 := bmFiltrationReal_isBM hB hW
  have hl := swlh_setLIntegral hB hW h𝓕 le_rfl ht (A := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hl
  have h0 : ∀ᵐ ω ∂P, bmReal W 0 ω = 0 := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    simpa [bmReal] using hω
  have hu0 : swlhU 0 0 = √3 := by simp [swlhU]
  have hl' : ∫⁻ ω, ENNReal.ofReal (swlhU t (bmReal W t ω)) ∂P = ENNReal.ofReal √3 := by
    rw [hl, lintegral_congr_ae (h0.mono fun ω hω => by rw [hω, hu0])]
    simp
  have hm : Measurable fun ω => swlhU t (bmReal W t ω) :=
    (swlhU_continuous ht).measurable.comp (hW _)
  have hnn : 0 ≤ᵐ[P] fun ω => swlhU t (bmReal W t ω) :=
    Eventually.of_forall fun ω => (swlhU_pos t _ ht).le
  have hint : Integrable (fun ω => swlhU t (bmReal W t ω)) P :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 (by rw [hl']; simp)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable, hl',
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Cochrane (2023), §20.2.2, p. 475 (tool): the clipped time lies in `[0, 1]`, equals `t` on
`[0, 1]`, is at most `max t 0`, and is monotone. -/
theorem swlh_clip_props (t : ℝ) : 0 ≤ swlhClip t ∧ swlhClip t ≤ 1 ∧
    (0 ≤ t → swlhClip t ≤ t) ∧ (0 ≤ t → t ≤ 1 → swlhClip t = t) ∧
    (1 ≤ t → swlhClip t = 1) := by
  unfold swlhClip
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _), fun ht =>
    max_le ht (min_le_left _ _), fun ht ht1 => by rw [min_eq_left ht1, max_eq_right ht],
    fun ht => by rw [min_eq_right ht, max_eq_right zero_le_one]⟩

/-- Cochrane (2023), §20.2.2, p. 475 (tool): `t ↦ clip(t)` is monotone and continuous. -/
theorem swlh_clip_mono_cont : Monotone swlhClip ∧ Continuous swlhClip :=
  ⟨fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl), by unfold swlhClip; fun_prop⟩

/-- **Cochrane (2023), §20.2.2, p. 475: `M` is a martingale** of every admissible filtration:
`E[M_t | 𝓕_s] = M_s` for `0 ≤ s ≤ t`. -/
theorem swlh_martingale [IsProbabilityMeasure P] (hB : IsPreBrownianReal W P)
    (hW : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration P W 𝓕) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : P[swlhM W t | 𝓕 s] =ᵐ[P] swlhM W s := by
  have hMi : ∀ r, Integrable (swlhM W r) P := fun r =>
    (swlh_integrable hB hW (swlh_clip_props r).1).1
  by_cases hs1 : 1 ≤ s
  · have e : swlhM W t = swlhM W s := by
      funext ω
      simp only [swlhM, (swlh_clip_props t).2.2.2.2 (hs1.trans hst),
        (swlh_clip_props s).2.2.2.2 hs1]
    rw [e]
    refine EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝓕.le s) ?_ (hMi s))
    have hc := (swlh_clip_props s).2.2.2.2 hs1
    have hsm : StronglyMeasurable[𝓕 s] (bmReal W (swlhClip s)) :=
      (h𝓕.adapted _).mono (𝓕.mono (by rw [hc]; exact hs1))
    exact ((swlhU_continuous (swlh_clip_props s).1).comp_stronglyMeasurable hsm)
  · push Not at hs1
    have hcs : swlhClip s = s := (swlh_clip_props s).2.2.2.1 hs hs1.le
    have hct : s ≤ swlhClip t := by
      rw [← hcs]; exact swlh_clip_mono_cont.1 hst
    have hsm : StronglyMeasurable[𝓕 s] (swlhM W s) := by
      have h1 : StronglyMeasurable[𝓕 s] (bmReal W s) := h𝓕.adapted s
      have e : swlhM W s = fun ω => swlhU s (bmReal W s ω) := by
        funext ω
        simp only [swlhM, hcs]
      rw [e]
      exact (swlhU_continuous hs).comp_stronglyMeasurable h1
    refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hMi t)
      (fun A _ _ => (hMi s).integrableOn) (fun A hA _ => ?_) hsm.aestronglyMeasurable).symm
    have hl := swlh_setLIntegral hB hW h𝓕 hs hct hA
    have hA' : MeasurableSet A := 𝓕.le s _ hA
    have hnn : ∀ r, 0 ≤ᵐ[P.restrict A] swlhM W r := fun r =>
      Eventually.of_forall fun ω => (swlhU_pos _ _ (swlh_clip_props r).1).le
    rw [integral_eq_lintegral_of_nonneg_ae (hnn s) (hMi s).1.restrict,
      integral_eq_lintegral_of_nonneg_ae (hnn t) (hMi t).1.restrict]
    congr 1
    simp only [swlhM, hcs] at hl ⊢
    exact hl.symm

/-- **Cochrane (2023), §20.2.2, p. 475: `M_1 = exp(W_1²/3)` is not square integrable**:
`E[M_1²] = E[exp(2W_1²/3)] = ∞`. -/
theorem swlh_not_memLp [IsProbabilityMeasure P] (hB : IsPreBrownianReal W P)
    (hW : ∀ t, Measurable (W t)) : ¬ MemLp (swlhM W 1) 2 P := by
  intro h
  have hsq := h.integrable_sq
  have hc : swlhClip 1 = 1 := (swlh_clip_props 1).2.2.2.2 le_rfl
  have e : ∀ ω, swlhM W 1 ω ^ 2 = rexp (2 / 3 * W 1 ω ^ 2) := fun ω => by
    simp only [swlhM, hc, swlhU, bmReal, Real.toNNReal_one]
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
    norm_num
    ring_nf
  have hfin := hsq.2
  rw [HasFiniteIntegral] at hfin
  have h2 : ∫⁻ ω, ‖swlhM W 1 ω ^ 2‖ₑ ∂P = ∞ := by
    have e2 : ∀ ω, ‖swlhM W 1 ω ^ 2‖ₑ = ENNReal.ofReal (rexp (2 / 3 * W 1 ω ^ 2)) := fun ω => by
      rw [e, Real.enorm_eq_ofReal (Real.exp_pos _).le]
    simp_rw [e2]
    rw [← lintegral_map (f := fun z => ENNReal.ofReal (rexp (2 / 3 * z ^ 2))) (by fun_prop)
      (hW 1), (hB.hasLaw_eval 1).map_eq]
    exact swlh_lintegral_gauss_top (by norm_num)
  exact absurd hfin (by rw [h2]; exact lt_irrefl _)

/-! ## The equilibrium -/

/-- **Cochrane (2023), §20.2.2, pp. 474–476: an `L¹`-bounded equilibrium with `π_1 ∉ L²`.** Let
`W` be pre-Brownian with measurable values and EVERY path continuous, `𝓕 = bmFiltrationReal W`
(not completed), `σ, κ > 0`. With `M = swlhM W` and `ζ_t = e^{−λ^b t}M_t`, the processes
`x = wX(0) + (λ^f/κ)ζ`, `π = wPi(0) + ζ` are a stochastic equilibrium of the trap experiment for
`𝓕`, both regular for `𝓕` (every path continuous, adapted) and bounded in `L¹`, and `π_1` is
NOT square integrable. So the `L¹` selection allows equilibria outside `L²`, and the hypothesis
`π_t ∈ L²` of `TidyR9StochWerningInnovations.swinnov_eqm_rep` is a genuine restriction (removed
in `TidyR11StochWerningLocalEqm.swleqm_rep`). -/
theorem swlh_eqm_not_L2 (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous fun t => W t ω) {σ ρ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (T u g : ℝ) :
    IsStochEqm σ ρ κ P (bmFiltrationReal W hW) (fun _ => 0) (trapStep u T) (trapStep g T)
        (fun _ _ => 0)
        (zX σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * swlhM W t ω)
        (zPi σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * swlhM W t ω) ∧
      Regular (bmFiltrationReal W hW)
        (zX σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * swlhM W t ω) ∧
      Regular (bmFiltrationReal W hW)
        (zPi σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * swlhM W t ω) ∧
      BddL1 P (zX σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * swlhM W t ω) ∧
      BddL1 P (zPi σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * swlhM W t ω) ∧
      ¬ MemLp ((zPi σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * swlhM W t ω) 1)
        2 P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have h𝓕 := bmFiltrationReal_isBM hB hW
  have hlam := lamb_pos (ρ := ρ) hκ hσ
  have hMc : ∀ ω, Continuous fun t => swlhM W t ω := fun ω => by
    have hc := swlh_clip_mono_cont.2
    have hW' : Continuous fun t => bmReal W (swlhClip t) ω := (continuous_bmReal (hcont ω)).comp hc
    have hpos : ∀ t, (1 + 2 * swlhClip t) ≠ 0 := fun t => by
      have := (swlh_clip_props t).1
      linarith
    unfold swlhM swlhU
    exact ((continuous_const.div (continuous_const.add (continuous_const.mul hc)) hpos).sqrt).mul
      (Real.continuous_exp.comp
        ((hW'.pow 2).div (continuous_const.add (continuous_const.mul hc)) hpos))
  have hMm : ∀ t, StronglyMeasurable[bmFiltrationReal W hW t] (swlhM W t) := fun t => by
    have hle : (swlhClip t).toNNReal ≤ t.toNNReal := by
      rcases le_or_gt 0 t with ht | ht
      · exact Real.toNNReal_le_toNNReal ((swlh_clip_props t).2.2.1 ht)
      · have hc0 : swlhClip t = 0 := by
          unfold swlhClip
          rw [min_eq_left (ht.le.trans zero_le_one), max_eq_left ht.le]
        rw [hc0, Real.toNNReal_zero]
        exact zero_le
    have h1 : StronglyMeasurable[bmFiltrationReal W hW t] (bmReal W (swlhClip t)) :=
      (stronglyAdapted_bmFiltration hW (swlhClip t).toNNReal).mono ((bmFiltration W hW).mono hle)
    exact (swlhU_continuous (swlh_clip_props t).1).comp_stronglyMeasurable h1
  have hmart : ∀ s t, 0 ≤ s → s ≤ t → P[swlhM W t | bmFiltrationReal W hW s] =ᵐ[P] swlhM W s :=
    fun s t hs hst => swlh_martingale hB hW h𝓕 hs hst
  have hζb : BddL1 P (fun t ω => Real.exp (-(lamb ρ κ σ * t)) * swlhM W t ω) := by
    refine ⟨√3, fun t ht => ⟨(swlh_integrable hB hW (swlh_clip_props t).1).1.const_mul _, ?_⟩⟩
    have hint := swlh_integrable hB hW (W := W) (swlh_clip_props t).1
    calc ∫ ω, |Real.exp (-(lamb ρ κ σ * t)) * swlhM W t ω| ∂P ≤ ∫ ω, swlhM W t ω ∂P := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hint.1
            (Eventually.of_forall fun ω => ?_)
          have hpos := swlhU_pos (swlhClip t) (bmReal W (swlhClip t) ω) (swlh_clip_props t).1
          have he : Real.exp (-(lamb ρ κ σ * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
          simp only [swlhM] at hpos ⊢
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hpos]
          exact mul_le_of_le_one_left hpos.le he
      _ = √3 := hint.2
  obtain ⟨heq, hrx, hrπ, hbx, hbπ⟩ := isStochEqm_of_martingale hσ hκ T u g hMc hMm hmart hζb
  refine ⟨heq, hrx, hrπ, hbx, hbπ, fun h => swlh_not_memLp hB hW ?_⟩
  have e : swlhM W 1 = fun ω => Real.exp (lamb ρ κ σ * 1) *
      ((zPi σ κ ρ T u g 0 fun t ω => Real.exp (-(lamb ρ κ σ * t)) * swlhM W t ω) 1 ω -
        wPi σ κ ρ T u g 0 1) := by
    funext ω
    simp only [zPi, add_sub_cancel_left, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
  rw [e]
  exact (h.sub (memLp_const _)).const_mul _

open Cochrane.ZeroBound.TidyR7BrownianExist Cochrane.ZeroBound.TidyR7BrownianSchauder

/-- **Cochrane (2023), §20.2.2, pp. 474–476 (non-vacuity): an `L¹`-bounded equilibrium with
`π_1 ∉ L²` on bmPath**, at the book's calibration (`ρ = 0.05`, `σ = κ = 1`, `T = 5`,
`u_r = −2%`, `g = 0`), regular for the uncompleted filtration `bmFiltrationReal bmPath`. -/
theorem bmPath_swlh_eqm_not_L2 :
    IsStochEqm 1 (1 / 20) 1 gaussSeq (bmFiltrationReal bmPath measurable_bmPath) (fun _ => 0)
        (trapStep (-2 / 100) 5) (trapStep 0 5) (fun _ _ => 0)
        (zX 1 1 (1 / 20) 5 (-2 / 100) 0 0 fun t ω =>
          Real.exp (-(lamb (1 / 20) 1 1 * t)) * swlhM bmPath t ω)
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 fun t ω =>
          Real.exp (-(lamb (1 / 20) 1 1 * t)) * swlhM bmPath t ω) ∧
      Regular (bmFiltrationReal bmPath measurable_bmPath)
        (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 fun t ω =>
          Real.exp (-(lamb (1 / 20) 1 1 * t)) * swlhM bmPath t ω) ∧
      BddL1 gaussSeq (zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 fun t ω =>
          Real.exp (-(lamb (1 / 20) 1 1 * t)) * swlhM bmPath t ω) ∧
      ¬ MemLp ((zPi 1 1 (1 / 20) 5 (-2 / 100) 0 0 fun t ω =>
          Real.exp (-(lamb (1 / 20) 1 1 * t)) * swlhM bmPath t ω) 1) 2 gaussSeq := by
  obtain ⟨heq, -, hrπ, -, hbπ, hn⟩ := swlh_eqm_not_L2 isPreBrownianReal_bmPath measurable_bmPath
    continuous_bmPath one_pos one_pos (ρ := 1 / 20) 5 (-2 / 100) 0
  exact ⟨heq, hrπ, hbπ, hn⟩

end Cochrane.ZeroBound.TidyR11StochWerningLocalHeavy
